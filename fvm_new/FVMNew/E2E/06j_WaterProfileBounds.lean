import FVMNew.E2E.«06i_WaterConstitutive»

/-! # Mesh-independent derivative bounds for the macro profiles -/

noncomputable section

open Set

namespace FVMNew.E2E

private theorem waterBox_exists_abs_bound {Te L : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (waterBox Te L)) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, |f t x| ≤ B := by
  have hc : IsCompact (waterBox Te L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max 0 B, le_max_left _ _, fun t ht x hx => ?_⟩
  exact (by simpa only [Function.uncurry, Real.norm_eq_abs] using hB (t, x) ⟨ht, hx⟩ :
    |f t x| ≤ B).trans (le_max_right _ _)

def macroTimeDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun u => f u x) t

/-- A smooth time slice extension at each spatial point, with joint
continuity of the first two time derivatives on the physical box. -/
structure MacroTimeSlices (Te L : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  timeSmooth : ∀ x ∈ Icc 0 L, ContDiff ℝ 2 (fun t => f t x)
  time1Continuous : ContinuousOn (Function.uncurry (macroTimeDeriv f)) (waterBox Te L)
  time2Continuous : ContinuousOn (Function.uncurry (macroTimeDeriv (macroTimeDeriv f))) (waterBox Te L)

/-- The exact temperature and vapor trace increment bounds can use one
constant for every spatial point, chosen before the mesh. -/
theorem MacroTimeSlices.exists_increment {Te L : ℝ} {f : ℝ → ℝ → ℝ}
    (p : MacroTimeSlices Te L f) :
    ∃ B, ∀ x ∈ Icc 0 L, WaterTimeIncrement Te B (fun t => f t x)
      (fun t => macroTimeDeriv f t x) (fun t => macroTimeDeriv (macroTimeDeriv f) t x) := by
  obtain ⟨A, hA, h1⟩ := waterBox_exists_abs_bound p.time1Continuous
  obtain ⟨B, hB, h2⟩ := waterBox_exists_abs_bound p.time2Continuous
  refine ⟨max A B, fun x hx => ⟨hA.trans (le_max_left _ _), ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    exact ((p.timeSmooth x hx).differentiable (by norm_num) t).hasDerivAt
  · intro t _
    have hd : ContDiff ℝ 1 (deriv (fun u => f u x)) := (p.timeSmooth x hx).deriv'
    exact (hd.differentiable (by norm_num) t).hasDerivAt
  · exact fun t ht => (h1 t ht x hx).trans (le_max_left _ _)
  · exact fun t ht => (h2 t ht x hx).trans (le_max_right _ _)

def macroSpaceDeriv (n : ℕ) (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := iteratedDeriv n (w t) x

/-- High-order slice regularity needed specifically for the water defects.
The time derivatives of the spatial derivatives are bound to the spatial
derivatives of `W_t` and `W_tt`; they are not independent functions.
This interface states the chosen global slice extensions explicitly. -/
structure WaterHighPartials (Te L : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  timeSmooth : ∀ x ∈ Icc 0 L, ContDiff ℝ 3 (fun t => w t x)
  time2Continuous : ContinuousOn (Function.uncurry (fun t x => iteratedDeriv 2 (fun u => w u x) t))
    (waterBox Te L)
  time3Continuous : ContinuousOn (Function.uncurry (fun t x => iteratedDeriv 2 (deriv (fun u => w u x)) t))
    (waterBox Te L)
  spaceSmooth : ∀ t ∈ Icc 0 Te, ContDiff ℝ 3 (w t)
  spaceTimeSmooth : ∀ t ∈ Icc 0 Te, ContDiff ℝ 3 (macroTimeDeriv w t)
  space3Continuous : ContinuousOn (Function.uncurry (macroSpaceDeriv 3 w)) (waterBox Te L)
  space3TimeContinuous : ContinuousOn (Function.uncurry (macroSpaceDeriv 3 (macroTimeDeriv w))) (waterBox Te L)
  curvatureContinuous : ContinuousOn (Function.uncurry (macroSpaceDeriv 2 w)) (waterBox Te L)
  curvatureTimeContinuous : ContinuousOn (Function.uncurry (macroSpaceDeriv 2 (macroTimeDeriv w)))
    (waterBox Te L)
  curvatureTime2Continuous :
    ContinuousOn (Function.uncurry (macroSpaceDeriv 2 (macroTimeDeriv (macroTimeDeriv w)))) (waterBox Te L)
  spaceTimeAt : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L,
    HasDerivAt (fun u => deriv (w u) x) (deriv (macroTimeDeriv w t) x) t
  curvatureTimeAt : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L,
    HasDerivAt (fun u => macroSpaceDeriv 2 w u x) (macroSpaceDeriv 2 (macroTimeDeriv w) t x) t
  curvatureTime2At : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L,
    HasDerivAt (fun u => macroSpaceDeriv 2 (macroTimeDeriv w) u x)
      (macroSpaceDeriv 2 (macroTimeDeriv (macroTimeDeriv w)) t x) t

/-- Compactness yields both Taylor constants and a common curvature bound
for the two time derivatives and the curvature itself, uniformly in `x`. -/
theorem WaterHighPartials.exists_taylor_curvature {Te L : ℝ} {w : ℝ → ℝ → ℝ}
    (p : WaterHighPartials Te L w) : ∃ Bt Bx B, ∀ x ∈ Icc 0 L,
    WaterBoundaryTaylorData Te L x Bt Bx w (macroTimeDeriv w) ∧
    WaterTimeIncrement Te B (fun t => macroSpaceDeriv 2 w t x)
      (fun t => macroSpaceDeriv 2 (macroTimeDeriv w) t x)
      (fun t => macroSpaceDeriv 2 (macroTimeDeriv (macroTimeDeriv w)) t x) ∧
    (∀ t ∈ Icc 0 Te, |macroSpaceDeriv 2 w t x| ≤ B) := by
  obtain ⟨T2, hT2, ht2⟩ := waterBox_exists_abs_bound p.time2Continuous
  obtain ⟨T3, _, ht3⟩ := waterBox_exists_abs_bound p.time3Continuous
  obtain ⟨X3, hX3, hx3⟩ := waterBox_exists_abs_bound p.space3Continuous
  obtain ⟨XT3, _, hxt3⟩ := waterBox_exists_abs_bound p.space3TimeContinuous
  obtain ⟨Q, hQ, hq⟩ := waterBox_exists_abs_bound p.curvatureContinuous
  obtain ⟨Q1, _, hq1⟩ := waterBox_exists_abs_bound p.curvatureTimeContinuous
  obtain ⟨Q2, _, hq2⟩ := waterBox_exists_abs_bound p.curvatureTime2Continuous
  refine ⟨max T2 T3, max X3 XT3, max Q (max Q1 Q2), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · refine ⟨hT2.trans (le_max_left _ _), hX3.trans (le_max_left _ _),
      (p.timeSmooth x hx).of_le (by norm_num), (p.timeSmooth x hx).deriv',
      fun t ht => (ht2 t ht x hx).trans (le_max_left _ _),
      fun t ht => (ht3 t ht x hx).trans (le_max_right _ _), p.spaceSmooth,
      fun t ht z hz => (hx3 t ht z hz).trans (le_max_left _ _), ?_,
      fun t ht => p.spaceTimeAt t ht x hx, fun t ht => p.curvatureTimeAt t ht x hx,
      p.spaceTimeSmooth, fun t ht z hz => (hxt3 t ht z hz).trans (le_max_right _ _)⟩
    intro t _ z hz
    exact ((p.timeSmooth z hz).differentiable (by norm_num) t).hasDerivAt
  · exact ⟨hQ.trans (le_max_left _ _), fun t ht => p.curvatureTimeAt t ht x hx,
      fun t ht => p.curvatureTime2At t ht x hx,
      fun t ht => (hq1 t ht x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun t ht => (hq2 t ht x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · exact fun t ht => (hq t ht x hx).trans (le_max_left _ _)

/-- A single constant works for the two actual free-water boundary
residuals and every admissible time prefix. The remaining source inputs
here are uniform bounds for the *continuous* phase-change sensitivities;
neither source-shift nor Taylor-defect rates are assumed. -/
theorem scaled_waterBoundaryResidual_rate_of_wet_profiles
    {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}
    {T V w wx wtx dSensT dSensC : ℝ → ℝ → ℝ} {K CT CC : ℝ} {U : Set ℝ}
    (p : ContinuousWaterPDE m.Te m.L pm T V w (paperCapillary K))
    (d : MacroExactSamples ex T V w)
    (hfirst : WaterFirstPartials m.Te m.L w (macroTimeDeriv w) wx wtx)
    (hhigh : WaterHighPartials m.Te m.L w)
    (hU : IsOpen U) (hwet : U ⊆ Ioi 0)
    (hmap : MapsTo (Function.uncurry w) (waterBox m.Te m.L) U)
    (hε : EqOn pm.eps (paperPorosity pm) U)
    (hDw : ∀ v ∈ U, pm.Dw v = pm.rho * (1 - pm.eps v) * paperCapillary K v)
    (hT : MacroTimeSlices m.Te m.L T) (hV : MacroTimeSlices m.Te m.L V)
    (hTc : ∀ x ∈ Icc 0 m.L, WaterTimeCoefficient m.Te CT
      (fun t => pm.dTGamCE (T t x) (V t x) (w t x)) (fun t => dSensT t x))
    (hVc : ∀ x ∈ Icc 0 m.L, WaterTimeCoefficient m.Te CC
      (fun t => pm.HGamCE (T t x) (V t x) (w t x)) (fun t => dSensC t x))
    (hmesh : m.dx ≤ 1) :
    ∃ C₀, ∀ (s : WaterSide) r, r + 1 ≤ m.N → PrefixRate r m.dt (C₀ * (m.dx ^ 2 + m.dt))
      (fun k => m.dx / 2 * s.residual m pm ex k) := by
  obtain ⟨_, C, hc⟩ := hfirst.paper_dw_data hU hwet hmap hε hDw
  obtain ⟨Cs, hs⟩ := hfirst.paper_storage_data hU hmap hε
  obtain ⟨Bt, Bx, B, hw⟩ := hhigh.exists_taylor_curvature
  obtain ⟨MT, ht⟩ := hT.exists_increment
  obtain ⟨MC, hv⟩ := hV.exists_increment
  refine ⟨Cs * (Bt / 2) + C * B + (2 * CT * MT + 2 * CC * MC) / 2 + C / 2 * B + 2 * C * (Bx / 6),
    fun s r hr => ?_⟩
  have hx := (waterBoundary_geometry m s).1
  obtain ⟨hd, hTs, hVs⟩ := p.boundarySamples d s hr
  obtain ⟨hTaylor, hq, hqb⟩ := hw _ hx
  exact scaled_waterBoundaryResidual_rate_of_continuous hd hr hmesh hTs hVs hc (hs _ hx)
    (hTc _ hx) (hVc _ hx) (ht _ hx) (hv _ hx) hTaylor hq hqb

end FVMNew.E2E
