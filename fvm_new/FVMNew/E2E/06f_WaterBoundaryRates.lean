import FVMNew.E2E.«06e_WaterBoundary»

/-! # Continuous derivative bounds for water-boundary sample rates

The sampled second time difference and the difference of neighbouring
diffusivity increments must gain a second small factor. Both follow from
mean-value estimates for the *difference function* itself.
-/

noncomputable section

open Set

namespace FVMNew.E2E

private theorem abs_sub_le_of_hasDerivAt_Icc {f df : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hd : ∀ t ∈ Icc a b, HasDerivAt f (df t) t)
    (hM : ∀ t ∈ Ioo a b, |df t| ≤ M) : |f b - f a| ≤ M * (b - a) := by
  obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope f hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv] at hs
  rw [← ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs), abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hM t ht) (sub_nonneg.mpr hab.le)

/-- Mean-value bound for an oriented increment on a closed interval. -/
theorem abs_sub_le_of_derivBound {f df : ℝ → ℝ} {l u a b M : ℝ}
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hd : ∀ t ∈ Icc l u, HasDerivAt f (df t) t)
    (hM : ∀ t ∈ Icc l u, |df t| ≤ M) : |f b - f a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_pos (sub_pos.mpr hab)]
    exact abs_sub_le_of_hasDerivAt_Icc hab (fun t ht => hd t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
      (fun t ht => hM t ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩)
  · simp
  · rw [abs_sub_comm (f b), abs_sub_comm b, abs_of_pos (sub_pos.mpr hba)]
    exact abs_sub_le_of_hasDerivAt_Icc hba (fun t ht => hd t ⟨hb.1.trans ht.1, ht.2.trans ha.2⟩)
      (fun t ht => hM t ⟨hb.1.trans ht.1.le, ht.2.le.trans ha.2⟩)

private theorem sampleTime_mem {k n : ℕ} {dt Te : ℝ} (hdt : 0 ≤ dt)
    (hn : (n : ℝ) * dt ≤ Te) (hk : k ≤ n) : (k : ℝ) * dt ∈ Icc 0 Te :=
  ⟨mul_nonneg (Nat.cast_nonneg _) hdt,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdt).trans hn⟩

private theorem sampleTime_succ (dt : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring

/-- One time derivative and a magnitude bound give the sampled coefficient
rate with no dependence on the number of samples. -/
theorem sampled_curve_rate {f df : ℝ → ℝ} {r : ℕ} {dt Te B : ℝ}
    (hdt : 0 ≤ dt) (hr : (r : ℝ) * dt ≤ Te) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 Te, |f t| ≤ B)
    (hd : ∀ t ∈ Icc 0 Te, HasDerivAt f (df t) t)
    (hdf : ∀ t ∈ Icc 0 Te, |df t| ≤ B) :
    PrefixRate r dt B (fun k => f (k * dt)) := by
  refine ⟨hB, fun k hk => hf _ (sampleTime_mem hdt hr hk), ?_⟩
  intro k hk
  have h := abs_sub_le_of_derivBound (sampleTime_mem hdt hr hk.le)
    (sampleTime_mem hdt hr (show k + 1 ≤ r by omega)) hd hdf
  rw [sampleTime_succ, add_sub_cancel_left, abs_of_nonneg hdt, mul_comm B] at h
  simpa only [sampleTime_succ] using h

/-- The adjacent-step difference of a time increment uses the second time
derivative on the same fixed interval as the first derivative. -/
theorem sampled_curve_increment_rate {f df ddf : ℝ → ℝ} {r : ℕ} {dt Te B : ℝ}
    (hdt : 0 ≤ dt) (hr : ((r + 1 : ℕ) : ℝ) * dt ≤ Te) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Icc 0 Te, HasDerivAt f (df t) t)
    (hdd : ∀ t ∈ Icc 0 Te, HasDerivAt df (ddf t) t)
    (hdf : ∀ t ∈ Icc 0 Te, |df t| ≤ B)
    (hddf : ∀ t ∈ Icc 0 Te, |ddf t| ≤ B) :
    PrefixRate r dt (B * dt) (fun k => f ((k + 1 : ℕ) * dt) - f (k * dt)) := by
  let g := fun t => f (t + dt) - f t
  let dg := fun t => df (t + dt) - df t
  have hend : (r : ℝ) * dt + dt ≤ Te := by rwa [← sampleTime_succ]
  have hbox (t : ℝ) (ht : t ∈ Icc 0 ((r : ℝ) * dt)) :
      t ∈ Icc 0 Te ∧ t + dt ∈ Icc 0 Te := by
    exact ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨add_nonneg ht.1 hdt, by linarith [ht.2]⟩⟩
  have hshift (p dp : ℝ → ℝ) (hp : ∀ t ∈ Icc 0 Te, HasDerivAt p (dp t) t)
      (t : ℝ) (ht : t ∈ Icc 0 ((r : ℝ) * dt)) :
      HasDerivAt (fun u => p (u + dt) - p u) (dp (t + dt) - dp t) t := by
    have hj := ((hp _ (hbox t ht).2).comp t ((hasDerivAt_id t).add_const dt)).sub (hp _ (hbox t ht).1)
    convert hj using 1
    · funext u; rfl
    · simp
  have hdiff (p dp : ℝ → ℝ) (hp : ∀ t ∈ Icc 0 Te, HasDerivAt p (dp t) t)
      (hb : ∀ t ∈ Icc 0 Te, |dp t| ≤ B) (t : ℝ) (ht : t ∈ Icc 0 ((r : ℝ) * dt)) :
      |p (t + dt) - p t| ≤ B * dt := by
    simpa only [add_sub_cancel_left, abs_of_nonneg hdt] using
      abs_sub_le_of_derivBound (hbox t ht).1 (hbox t ht).2 hp hb
  exact (sampled_curve_rate (f := g) (df := dg) hdt le_rfl (mul_nonneg hB hdt)
    (hdiff f df hd hdf) (hshift f df hd) (hdiff df ddf hdd hddf)).congr
      (fun k _ => by rw [sampleTime_succ])

/-- Uniform bounds for a coefficient and its relevant derivatives on the
fixed physical rectangle, including the spatial derivative of its time
derivative. No mesh or time index occurs in these fields. -/
structure RectangularRate (Te L C : ℝ) (f ft fx ftx : ℝ → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ C
  value : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, |f t x| ≤ C
  time : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (fun u => f u x) (ft t x) t
  timeBound : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, |ft t x| ≤ C
  space : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (f t) (fx t x) x
  spaceBound : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, |fx t x| ≤ C
  timeSpace : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (ft t) (ftx t x) x
  timeSpaceBound : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, |ftx t x| ≤ C

/-- Compactness chooses a single bound before any mesh is specified. The
partial-derivative identities are kept separate from joint continuity. -/
theorem RectangularRate.exists_of_continuous {Te L : ℝ} {f ft fx ftx : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 Te ×ˢ Icc 0 L))
    (hft : ContinuousOn (Function.uncurry ft) (Icc 0 Te ×ˢ Icc 0 L))
    (hfx : ContinuousOn (Function.uncurry fx) (Icc 0 Te ×ˢ Icc 0 L))
    (hftx : ContinuousOn (Function.uncurry ftx) (Icc 0 Te ×ˢ Icc 0 L))
    (ht : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (fun u => f u x) (ft t x) t)
    (hx : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (f t) (fx t x) x)
    (htx : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (ft t) (ftx t x) x) :
    ∃ C, RectangularRate Te L C f ft fx ftx := by
  have hcompact : IsCompact (Icc (0 : ℝ) Te ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have bound (g : ℝ → ℝ → ℝ) (hg : ContinuousOn (Function.uncurry g) (Icc 0 Te ×ˢ Icc 0 L)) :
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, |g t x| ≤ B := by
    obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hg
    refine ⟨max 0 B, le_max_left _ _, fun t ht' x hx' => ?_⟩
    exact (by simpa only [Function.uncurry, Real.norm_eq_abs] using hB (t, x) ⟨ht', hx'⟩ :
      |g t x| ≤ B).trans (le_max_right _ _)
  obtain ⟨B₀, h₀, hB₀⟩ := bound f hf
  obtain ⟨B₁, h₁, hB₁⟩ := bound ft hft
  obtain ⟨B₂, h₂, hB₂⟩ := bound fx hfx
  obtain ⟨B₃, h₃, hB₃⟩ := bound ftx hftx
  refine ⟨B₀ + B₁ + B₂ + B₃, ⟨by linarith, ?_, ht, ?_, hx, ?_, htx, ?_⟩⟩
  · exact fun t ht' x hx' => (hB₀ t ht' x hx').trans (by linarith)
  · exact fun t ht' x hx' => (hB₁ t ht' x hx').trans (by linarith)
  · exact fun t ht' x hx' => (hB₂ t ht' x hx').trans (by linarith)
  · exact fun t ht' x hx' => (hB₃ t ht' x hx').trans (by linarith)

/-- Spatial coefficient differences have an O(dx) magnitude and, by taking
the spatial difference of `∂t f`, an O(dx·dt) time increment. -/
theorem sampled_neighbor_diff_rate {r : ℕ} {dt Te L C x y : ℝ}
    {f ft fx ftx : ℝ → ℝ → ℝ} (d : RectangularRate Te L C f ft fx ftx)
    (hdt : 0 ≤ dt) (hr : (r : ℝ) * dt ≤ Te) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    PrefixRate r dt (C * |x - y|) (fun k => f (k * dt) x - f (k * dt) y) :=
  sampled_curve_rate (df := fun t => ft t x - ft t y) hdt hr (mul_nonneg d.nonneg (abs_nonneg _))
    (fun t ht => abs_sub_le_of_derivBound hy hx (d.space t ht) (d.spaceBound t ht))
    (fun t ht => (d.time t ht x hx).sub (d.time t ht y hy))
    (fun t ht => abs_sub_le_of_derivBound hy hx (d.timeSpace t ht) (d.timeSpaceBound t ht))

private theorem waterBoundary_time_le (m : MeshSpec) {r : ℕ} (hr : r ≤ m.N) :
    (r : ℝ) * m.dt ≤ m.Te := by
  have hN : (m.N : ℝ) ≠ 0 := by exact_mod_cast (show m.N ≠ 0 by have := m.hN; omega)
  calc
    (r : ℝ) * m.dt ≤ (m.N : ℝ) * m.dt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) m.dt_pos.le
    _ = m.Te := by unfold MeshSpec.dt; field_simp

private theorem waterBoundary_geometry (m : MeshSpec) (s : WaterSide) :
    s.point m ∈ Icc 0 m.L ∧ s.inward m ∈ Icc 0 m.L ∧ |s.point m - s.inward m| = m.dx := by
  have hM : (1 : ℝ) ≤ (m.M : ℝ) := by exact_mod_cast (show 1 ≤ m.M by have := m.hM; omega)
  have hdx : m.dx ≤ m.L := by
    unfold MeshSpec.dx
    exact div_le_self m.hL.le hM
  cases s
  · exact ⟨⟨le_rfl, m.hL.le⟩, ⟨m.dx_pos.le, hdx⟩, by
      simp [WaterSide.point, WaterSide.inward, abs_of_pos m.dx_pos]⟩
  · exact ⟨⟨m.hL.le, le_rfl⟩, ⟨sub_nonneg.mpr hdx, sub_le_self _ m.dx_pos.le⟩, by
      simp [WaterSide.point, WaterSide.inward, abs_of_pos m.dx_pos]⟩

open FVM

/-- Rates for the actual old-layer face average and nodal-to-face mismatch
used by `scaled_waterBoundaryResidual_rate`. The continuous coefficient
profile here is `Dw ∘ w`, so the same profile is sampled in both factors. -/
theorem waterBoundary_dw_rates {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}
    {s : WaterSide} {w ft fx ftx : ℝ → ℝ → ℝ} {r : ℕ} {C : ℝ}
    (d : WaterBoundaryExact m pm ex s w r) (hr : r ≤ m.N)
    (hc : RectangularRate m.Te m.L C (fun t x => pm.Dw (w t x)) ft fx ftx) :
    PrefixRate r m.dt C (fun k => dwFace pm ex.Wex k (s.face m)) ∧
    PrefixRate r m.dt ((C / 2) * m.dx) (fun k => dwN pm ex.Wex k (s.node m) - dwFace pm ex.Wex k (s.face m)) := by
  obtain ⟨hx, hy, hxy⟩ := waterBoundary_geometry m s
  have hspan := waterBoundary_time_le m hr
  let f := fun t x => pm.Dw (w t x)
  have hs (k : ℕ) (hk : k ≤ r) : dwN pm ex.Wex k (s.node m) = f (k * m.dt) (s.point m) :=
    congrArg pm.Dw (d.samples _ (by omega))
  have hn (k : ℕ) (hk : k ≤ r) : dwN pm ex.Wex k (s.neighbor m) = f (k * m.dt) (s.inward m) :=
    congrArg pm.Dw (d.inwardSamples _ (by omega))
  constructor
  · have hpt (z : ℝ) (hz : z ∈ Icc 0 m.L) : PrefixRate r m.dt C (fun k => f (k * m.dt) z) :=
      sampled_curve_rate (df := fun t => ft t z) m.dt_pos.le hspan hc.nonneg
        (fun t ht => hc.value t ht z hz) (fun t ht => hc.time t ht z hz) (fun t ht => hc.timeBound t ht z hz)
    have havg := ((hpt _ hx).add (hpt _ hy)).const_mul (a := 1 / 2) (by norm_num)
    have hC : (1 / 2 : ℝ) * (C + C) = C := by ring
    rw [hC] at havg
    refine havg.congr (fun k hk => ?_)
    have hface := waterBoundary_dwN_sub_face (m := m) (pm := pm) (ex := ex) (s := s) (k := k)
    rw [hs k hk, hn k hk] at hface
    linarith
  · have hdiff := sampled_neighbor_diff_rate hc m.dt_pos.le hspan hx hy
    rw [hxy] at hdiff
    exact waterBoundary_mismatch_rate (hdiff.congr (fun k hk => by rw [hs k hk, hn k hk]))

/-- Both required rates for `W_xx` follow from its value and first and
second time derivatives at the boundary. The last required exact sample
is `r+1 ≤ N`, even for the second difference. -/
theorem waterBoundary_curvature_rates {m : MeshSpec} {s : WaterSide} {r : ℕ}
    {w : ℝ → ℝ → ℝ} {qt qtt : ℝ → ℝ} {B : ℝ} (hr : r + 1 ≤ m.N) (hB : 0 ≤ B) :
    let q := fun t => iteratedDeriv 2 (w t) (s.point m)
    (∀ t ∈ Icc 0 m.Te, |q t| ≤ B) →
    (∀ t ∈ Icc 0 m.Te, HasDerivAt q (qt t) t) →
    (∀ t ∈ Icc 0 m.Te, HasDerivAt qt (qtt t) t) →
    (∀ t ∈ Icc 0 m.Te, |qt t| ≤ B) →
    (∀ t ∈ Icc 0 m.Te, |qtt t| ≤ B) →
    PrefixRate r m.dt B (fun k => q (k * m.dt)) ∧
    PrefixRate r m.dt (B * m.dt) (fun k => q ((k + 1 : ℕ) * m.dt) - q (k * m.dt)) := by
  dsimp only
  intro hq hd hdd ht htt
  exact ⟨sampled_curve_rate m.dt_pos.le (waterBoundary_time_le m (by omega)) hB hq hd ht,
    sampled_curve_increment_rate m.dt_pos.le (waterBoundary_time_le m hr) hB hd hdd ht htt⟩

/-- Assemble the boundary residual from the continuous face-diffusivity
and curvature data. The storage, linearized-source and Taylor residual
rates remain separate inputs. -/
theorem scaled_waterBoundaryResidual_rate_of_coefficients
    {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}
    {s : WaterSide} {w ft fx ftx : ℝ → ℝ → ℝ} {qt qtt : ℝ → ℝ}
    {r : ℕ} {C B Cs Ct Cg Ce : ℝ}
    (d : WaterBoundaryExact m pm ex s w r) (hr : r + 1 ≤ m.N) (hmesh : m.dx ≤ 1)
    (hc : RectangularRate m.Te m.L C (fun t x => pm.Dw (w t x)) ft fx ftx) (hB : 0 ≤ B) :
    let j := s.node m
    let x := s.point m
    let q := fun t => iteratedDeriv 2 (w t) x
    (∀ t ∈ Icc 0 m.Te, |q t| ≤ B) →
    (∀ t ∈ Icc 0 m.Te, HasDerivAt q (qt t) t) →
    (∀ t ∈ Icc 0 m.Te, HasDerivAt qt (qtt t) t) →
    (∀ t ∈ Icc 0 m.Te, |qt t| ≤ B) →
    (∀ t ∈ Icc 0 m.Te, |qtt t| ≤ B) →
    PrefixRate r m.dt Cs (fun k => rhoSN pm ex.Wex k j) →
    PrefixRate r m.dt (Ct * m.dt) (fun k => oldTimeDefect m.dt (fun u => w u x) (k * m.dt)) →
    PrefixRate r m.dt (Cg * m.dt) (fun k => gamLin pm ex.Tex ex.Caex ex.Wex k j - gamN pm ex.Tex ex.Caex ex.Wex k j) →
    PrefixRate r m.dt (Ce * m.dx ^ 2)
      (fun k => halfCellFluxDefect m.dx x (s.inward m) (w ((k + 1 : ℕ) * m.dt))) →
    PrefixRate r m.dt ((Cs * Ct + C * B + Cg / 2 + C / 2 * B + 2 * C * Ce) * (m.dx ^ 2 + m.dt))
      (fun k => m.dx / 2 * s.residual m pm ex k) := by
  dsimp only
  intro hq hd hdd ht htt hs hstorage hg he
  obtain ⟨hface, hdiff⟩ := waterBoundary_dw_rates d (by omega) hc
  obtain ⟨hcurv, hstep⟩ := waterBoundary_curvature_rates (s := s) (w := w) hr hB hq hd hdd ht htt
  exact scaled_waterBoundaryResidual_rate d hmesh hs hstorage hface hdiff hcurv hstep hg he

end FVMNew.E2E
