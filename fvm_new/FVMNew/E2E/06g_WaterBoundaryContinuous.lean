import FVMNew.E2E.«06f_WaterBoundaryRates»

/-! # Continuous time data for the actual free-water boundary residual

The source shift uses the exact temperature/vapor differences multiplied
by the old-layer sensitivities, not a time difference of a pointwise
estimate for the full source. All constants are specified on the physical
time interval, before taking samples.
-/

noncomputable section

open Set FVM

namespace FVMNew.E2E

/-- A scalar coefficient and its first derivative on the physical interval. -/
structure WaterTimeCoefficient (Te B : ℝ) (f df : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ B
  value : ∀ t ∈ Icc 0 Te, |f t| ≤ B
  derivAt : ∀ t ∈ Icc 0 Te, HasDerivAt f (df t) t
  derivBound : ∀ t ∈ Icc 0 Te, |df t| ≤ B

/-- First and second derivatives of a trace, without a magnitude condition
on the trace itself. -/
structure WaterTimeIncrement (Te B : ℝ) (f df ddf : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ B
  derivAt : ∀ t ∈ Icc 0 Te, HasDerivAt f (df t) t
  derivDerivAt : ∀ t ∈ Icc 0 Te, HasDerivAt df (ddf t) t
  derivBound : ∀ t ∈ Icc 0 Te, |df t| ≤ B
  secondBound : ∀ t ∈ Icc 0 Te, |ddf t| ≤ B

variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {r : ℕ}

theorem WaterTimeCoefficient.sample {f df : ℝ → ℝ} {B : ℝ}
    (h : WaterTimeCoefficient m.Te B f df) (hr : r ≤ m.N) :
    PrefixRate r m.dt B (fun k => f (k * m.dt)) :=
  sampled_curve_rate m.dt_pos.le (waterBoundary_time_le m hr) h.nonneg h.value h.derivAt h.derivBound

theorem WaterTimeIncrement.sample {f df ddf : ℝ → ℝ} {B : ℝ}
    (h : WaterTimeIncrement m.Te B f df ddf) (hr : r + 1 ≤ m.N) :
    PrefixRate r m.dt (B * m.dt) (fun k => f ((k + 1 : ℕ) * m.dt) - f (k * m.dt)) :=
  sampled_curve_increment_rate m.dt_pos.le (waterBoundary_time_le m hr) h.nonneg
    h.derivAt h.derivDerivAt h.derivBound h.secondBound

/-- Sampling the continuous storage coefficient gives the *actual* old-time
node coefficient, including the physical density and porosity multiplier. -/
theorem waterBoundary_storageCoefficient_rate {s : WaterSide} {w : ℝ → ℝ → ℝ}
    {dρ : ℝ → ℝ} {B : ℝ}
    (d : WaterBoundaryExact m pm ex s w r) (hr : r ≤ m.N)
    (h : WaterTimeCoefficient m.Te B (fun t => pm.rho * (1 - pm.eps (w t (s.point m)))) dρ) :
    PrefixRate r m.dt B (fun k => rhoSN pm ex.Wex k (s.node m)) := by
  refine (h.sample hr).congr (fun k hk => ?_)
  unfold rhoSN epsN
  rw [d.samples k (by omega)]

/-- Trace data for the exact source linearization, with temperature and
vapor sampled through `r+1`. The water trace is the same one as in the PDE
cancellation interface, not an independent source argument. -/
theorem waterBoundary_sourceShift_rate_of_traces {s : WaterSide} {w : ℝ → ℝ → ℝ}
    {T Tt Ttt V Vt Vtt dSensT dSensC : ℝ → ℝ} {CT CC MT MC : ℝ}
    (d : WaterBoundaryExact m pm ex s w r) (hr : r + 1 ≤ m.N)
    (hTs : ∀ k ≤ r + 1, ex.Tex k (s.node m) = T (k * m.dt))
    (hVs : ∀ k ≤ r + 1, ex.Caex k (s.node m) = V (k * m.dt))
    (hTc : WaterTimeCoefficient m.Te CT (fun t => pm.dTGamCE (T t) (V t) (w t (s.point m))) dSensT)
    (hVc : WaterTimeCoefficient m.Te CC (fun t => pm.HGamCE (T t) (V t) (w t (s.point m))) dSensC)
    (hT : WaterTimeIncrement m.Te MT T Tt Ttt) (hV : WaterTimeIncrement m.Te MC V Vt Vtt) :
    PrefixRate r m.dt ((2 * CT * MT + 2 * CC * MC) * m.dt)
      (fun k => gamLin pm ex.Tex ex.Caex ex.Wex k (s.node m) - gamN pm ex.Tex ex.Caex ex.Wex k (s.node m)) := by
  apply waterBoundary_sourceShift_rate
  · refine (hTc.sample (show r ≤ m.N by omega)).congr (fun k hk => ?_)
    unfold dTGamN
    rw [hTs k (by omega), hVs k (by omega), d.samples k (by omega)]
  · refine (hVc.sample (show r ≤ m.N by omega)).congr (fun k hk => ?_)
    unfold HGamN
    rw [hTs k (by omega), hVs k (by omega), d.samples k (by omega)]
  · exact (hT.sample hr).congr (fun k hk => by rw [hTs (k + 1) (by omega), hTs k (by omega)])
  · exact (hV.sample hr).congr (fun k hk => by rw [hVs (k + 1) (by omega), hVs k (by omega)])

/-- All regularity used by the two Taylor defects, on the fixed physical
box. The endpoint trace and the three time derivatives of spatial slices
are explicitly bound to the same continuous water profile. The `ContDiff`
assumptions state the slice extensions used by the Taylor lemmas. -/
structure WaterBoundaryTaylorData (Te L x Bt Bx : ℝ) (w wt : ℝ → ℝ → ℝ) : Prop where
  nonnegTime : 0 ≤ Bt
  nonnegSpace : 0 ≤ Bx
  timeSmooth : ContDiff ℝ 2 (fun t => w t x)
  timeDerivSmooth : ContDiff ℝ 2 (deriv (fun t => w t x))
  timeBound2 : ∀ t ∈ Icc 0 Te, |iteratedDeriv 2 (fun t => w t x) t| ≤ Bt
  timeBound3 : ∀ t ∈ Icc 0 Te, |iteratedDeriv 2 (deriv (fun t => w t x)) t| ≤ Bt
  spaceSmooth : ∀ t ∈ Icc 0 Te, ContDiff ℝ 3 (w t)
  spaceBound3 : ∀ t ∈ Icc 0 Te, ∀ z ∈ Icc 0 L, |iteratedDeriv 3 (w t) z| ≤ Bx
  timeAt : ∀ t ∈ Icc 0 Te, ∀ z ∈ Icc 0 L, HasDerivAt (fun u => w u z) (wt t z) t
  timeSpaceAt : ∀ t ∈ Icc 0 Te, HasDerivAt (fun u => deriv (w u) x) (deriv (wt t) x) t
  timeSpace2At : ∀ t ∈ Icc 0 Te,
    HasDerivAt (fun u => iteratedDeriv 2 (w u) x) (iteratedDeriv 2 (wt t) x) t
  timeDerivSpaceSmooth : ∀ t ∈ Icc 0 Te, ContDiff ℝ 3 (wt t)
  timeDerivSpaceBound3 : ∀ t ∈ Icc 0 Te, ∀ z ∈ Icc 0 L, |iteratedDeriv 3 (wt t) z| ≤ Bx

theorem WaterBoundaryTaylorData.rates {s : WaterSide} {w wt : ℝ → ℝ → ℝ} {Bt Bx : ℝ}
    (d : WaterBoundaryTaylorData m.Te m.L (s.point m) Bt Bx w wt) (hr : r + 1 ≤ m.N) :
    PrefixRate r m.dt ((Bt / 2) * m.dt)
      (fun k => oldTimeDefect m.dt (fun u => w u (s.point m)) (k * m.dt)) ∧
    PrefixRate r m.dt ((Bx / 6) * m.dx ^ 2)
      (fun k => halfCellFluxDefect m.dx (s.point m) (s.inward m) (w ((k + 1 : ℕ) * m.dt))) := by
  have hspan := waterBoundary_time_le m hr
  obtain ⟨hx, hy, _⟩ := waterBoundary_geometry m s
  have hi : Icc m.dt (((r + 1 : ℕ) : ℝ) * m.dt) ⊆ Icc 0 m.Te :=
    fun _ h => ⟨m.dt_pos.le.trans h.1, h.2.trans hspan⟩
  have hj : Ioo 0 (((r + 1 : ℕ) : ℝ) * m.dt) ⊆ Icc 0 m.Te :=
    fun _ h => ⟨h.1.le, h.2.le.trans hspan⟩
  have hz : uIoo (s.point m) (s.inward m) ⊆ Icc 0 m.L :=
    uIoo_subset_uIcc_self.trans (uIcc_subset_Icc hx hy)
  constructor
  · simpa only [max_self] using oldTimeDefect_rate (m := m) (r := r) d.nonnegTime d.timeSmooth
      d.timeDerivSmooth (fun t ht => d.timeBound2 t (hj ht)) (fun t ht => d.timeBound3 t (hj ht))
  · exact waterBoundary_fluxDefect_rate d.nonnegSpace
      (fun t ht => d.spaceSmooth t (hi ht)) (fun t ht z hzin => d.spaceBound3 t (hi ht) z (hz hzin))
      (fun t ht => d.timeAt t (hi ht) _ hx) (fun t ht => d.timeAt t (hi ht) _ hy)
      (fun t ht => d.timeSpaceAt t (hi ht)) (fun t ht => d.timeSpace2At t (hi ht))
      (fun t ht => d.timeDerivSpaceSmooth t (hi ht))
      (fun t ht z hzin => d.timeDerivSpaceBound3 t (hi ht) z (hz hzin))

/-- Conditional continuous-to-discrete estimate for the two actual water
boundary channels. No input is a mesh-dependent defect rate: all continuous
bounds live on the physical box or its endpoint trace. Sample/PDE alignment
and the constitutive regularity used by these profiles are explicit. -/
theorem scaled_waterBoundaryResidual_rate_of_continuous
    {s : WaterSide} {w wt ft fx ftx : ℝ → ℝ → ℝ}
    {T Tt Ttt V Vt Vtt dSensT dSensC dρ qtt : ℝ → ℝ}
    {C B Cs Bt Bx CT CC MT MC : ℝ}
    (d : WaterBoundaryExact m pm ex s w r) (hr : r + 1 ≤ m.N) (hmesh : m.dx ≤ 1)
    (hTs : ∀ k ≤ r + 1, ex.Tex k (s.node m) = T (k * m.dt))
    (hVs : ∀ k ≤ r + 1, ex.Caex k (s.node m) = V (k * m.dt))
    (hDc : RectangularRate m.Te m.L C (fun t x => pm.Dw (w t x)) ft fx ftx)
    (hρ : WaterTimeCoefficient m.Te Cs (fun t => pm.rho * (1 - pm.eps (w t (s.point m)))) dρ)
    (hTc : WaterTimeCoefficient m.Te CT (fun t => pm.dTGamCE (T t) (V t) (w t (s.point m))) dSensT)
    (hVc : WaterTimeCoefficient m.Te CC (fun t => pm.HGamCE (T t) (V t) (w t (s.point m))) dSensC)
    (hT : WaterTimeIncrement m.Te MT T Tt Ttt) (hV : WaterTimeIncrement m.Te MC V Vt Vtt)
    (hw : WaterBoundaryTaylorData m.Te m.L (s.point m) Bt Bx w wt)
    (hq : WaterTimeIncrement m.Te B (fun t => iteratedDeriv 2 (w t) (s.point m))
      (fun t => iteratedDeriv 2 (wt t) (s.point m)) qtt)
    (hqb : ∀ t ∈ Icc 0 m.Te, |iteratedDeriv 2 (w t) (s.point m)| ≤ B) :
    PrefixRate r m.dt
      ((Cs * (Bt / 2) + C * B + (2 * CT * MT + 2 * CC * MC) / 2 + C / 2 * B + 2 * C * (Bx / 6)) *
        (m.dx ^ 2 + m.dt)) (fun k => m.dx / 2 * s.residual m pm ex k) := by
  obtain ⟨hst, hsp⟩ := hw.rates hr
  exact scaled_waterBoundaryResidual_rate_of_coefficients d hr hmesh hDc hq.nonneg hqb
    hq.derivAt hq.derivDerivAt hq.derivBound hq.secondBound
    (waterBoundary_storageCoefficient_rate d (by omega) hρ) hst
    (waterBoundary_sourceShift_rate_of_traces d hr hTs hVs hTc hVc hT hV) hsp

end FVMNew.E2E
