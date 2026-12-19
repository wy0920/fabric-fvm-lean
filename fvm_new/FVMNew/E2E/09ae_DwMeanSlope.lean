import FVMNew.E2E.«09ad_DwC2Deriv»

noncomputable section

open FVM
open scoped BigOperators
open intervalIntegral
open MeasureTheory

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Mean derivative of `Dw` along the straight segment from `b` to `a`,
written as an integral over the unit parameter interval. -/
noncomputable def dwMean (pm : PhysModel) (a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv pm.Dw (b + t * (a - b))

theorem dwMean_mul_sub (hyp : H1H2H3 m pm) {a b : ℝ}
    (ha : a ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))
    (hb : b ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) :
    (a - b) * dwMean pm a b = pm.Dw a - pm.Dw b := by
  let s : Set ℝ := Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)
  have hsub : Set.uIcc b a ⊆ s := by
    rcases le_total b a with hba | hab
    · rw [Set.uIcc_of_le hba]
      intro x hx
      exact ⟨le_trans hb.1 hx.1, le_trans hx.2 ha.2⟩
    · rw [Set.uIcc_of_ge hab]
      intro x hx
      exact ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
  have h1 : ContDiffOn ℝ 1 pm.Dw (Set.uIcc b a) :=
    hyp.Dw_smooth.of_le (by norm_num) |>.mono hsub
  have hFTC : (∫ x in b..a, deriv pm.Dw x) = pm.Dw a - pm.Dw b :=
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc h1
  have hchange : (a - b) * dwMean pm a b = ∫ x in b..a, deriv pm.Dw x := by
    unfold dwMean
    have hpath : (fun t : ℝ => deriv pm.Dw (b + t * (a - b)))
        = fun t => deriv pm.Dw ((a - b) * t + b) := by
      funext t
      congr 1
      ring
    simp_rw [hpath]
    have h := intervalIntegral.smul_integral_comp_mul_add
      (f := fun x => deriv pm.Dw x) (a := (0 : ℝ)) (b := 1)
      (c := a - b) (d := b)
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, zero_add, sub_add_cancel] using h
  rw [hchange, hFTC]

/-- A convex combination of two points in the open expanded interval stays in
that interval. -/
theorem convex_combo_mem_Ioo {lo hi t a b : ℝ}
    (ha : lo < a ∧ a < hi) (hb : lo < b ∧ b < hi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lo < (1 - t) * b + t * a ∧ (1 - t) * b + t * a < hi := by
  constructor
  · have h1 : 0 ≤ 1 - t := by linarith
    by_cases ht : t = 0
    · subst t
      linarith [hb.1]
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have hb' : 0 ≤ (1 - t) * (b - lo) := mul_nonneg h1 (by linarith [hb.1])
      have ha' : 0 < t * (a - lo) := mul_pos htpos (by linarith [ha.1])
      nlinarith
  · have h1 : 0 ≤ 1 - t := by linarith
    by_cases ht : t = 1
    · subst t
      linarith [ha.2]
    · have htpos : 0 < 1 - t := lt_of_le_of_ne h1 (by
        intro hzero
        exact ht (by linarith))
      have hb' : 0 ≤ t * (hi - a) := mul_nonneg ht0 (by linarith [ha.2])
      have ha' : 0 < (1 - t) * (hi - b) := mul_pos htpos (by linarith [hb.2])
      nlinarith

/-- Lipschitz estimate for the mean derivative in both endpoints, on the open
expanded interval. -/
theorem dwMean_lipschitz_Ioo (hyp : H1H2H3 m pm) {a b c d : ℝ}
    (ha : a ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))
    (hb : b ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))
    (hc : c ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))
    (hd : d ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) :
    |dwMean pm a b - dwMean pm c d|
      ≤ dwDerivLip (m := m) (pm := pm) hyp * (|a - c| + |b - d|) := by
  let lo : ℝ := hyp.Wmin - hyp.delta
  let hi : ℝ := hyp.Wmax + hyp.delta
  let s : Set ℝ := Set.Icc lo hi
  have hlt : lo < hi := by
    dsimp only [lo, hi]
    linarith [hyp.Wmin_le, hyp.delta_pos]
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hlt
  have hcontDW : ContinuousOn (deriv pm.Dw) (Set.Ioo lo hi) := by
    have hc0 : ContinuousOn (derivWithin pm.Dw s) (Set.Ioo lo hi) :=
      (hyp.Dw_smooth.continuousOn_derivWithin hu (by norm_num)).mono
        Set.Ioo_subset_Icc_self
    refine hc0.congr ?_
    intro x hx
    simpa only [s] using (dw_deriv_eq_derivWithin hyp hx)
  have hpath_cont : ∀ u v : ℝ,
      ContinuousOn (fun t : ℝ => v + t * (u - v)) (Set.Icc 0 1) := by
    intro u v
    fun_prop
  have hpath_mem : ∀ u v : ℝ, u ∈ Set.Ioo lo hi → v ∈ Set.Ioo lo hi →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, v + t * (u - v) ∈ Set.Ioo lo hi := by
    intro u v hu' hv' t ht
    have := convex_combo_mem_Ioo (lo := lo) (hi := hi) (t := t) hu' hv' ht.1 ht.2
    have hEq : v + t * (u - v) = (1 - t) * v + t * u := by ring
    rw [hEq]
    exact this
  have hint1 : IntervalIntegrable (fun t : ℝ => deriv pm.Dw (b + t * (a - b))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact hcontDW.comp (hpath_cont a b) (hpath_mem a b ha hb)
  have hint2 : IntervalIntegrable (fun t : ℝ => deriv pm.Dw (d + t * (c - d))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact hcontDW.comp (hpath_cont c d) (hpath_mem c d hc hd)
  have hdiff : dwMean pm a b - dwMean pm c d
      = ∫ t in (0 : ℝ)..1,
          (deriv pm.Dw (b + t * (a - b)) - deriv pm.Dw (d + t * (c - d))) := by
    unfold dwMean
    rw [← intervalIntegral.integral_sub hint1 hint2]
  rw [hdiff]
  have hKnon := dwDerivLip_nonneg (m := m) (pm := pm) hyp
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |deriv pm.Dw (b + t * (a - b)) - deriv pm.Dw (d + t * (c - d))|
        ≤ dwDerivLip (m := m) (pm := pm) hyp * (|a - c| + |b - d|) := by
    intro t ht
    have hp1 : b + t * (a - b) ∈ Set.Ioo lo hi := hpath_mem a b ha hb t ht
    have hp2 : d + t * (c - d) ∈ Set.Ioo lo hi := hpath_mem c d hc hd t ht
    have hl := dw_deriv_lipschitz_on_Ioo (m := m) (pm := pm) hyp hp1 hp2
    have hdist : |(b + t * (a - b)) - (d + t * (c - d))|
        ≤ |a - c| + |b - d| := by
      have hEq : (b + t * (a - b)) - (d + t * (c - d))
          = (1 - t) * (b - d) + t * (a - c) := by ring
      rw [hEq]
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      calc |(1 - t) * (b - d) + t * (a - c)|
          ≤ |(1 - t) * (b - d)| + |t * (a - c)| := abs_add_le _ _
        _ = (1 - t) * |b - d| + t * |a - c| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht.1]
        _ ≤ |b - d| + |a - c| := by
            nlinarith [abs_nonneg (b - d), abs_nonneg (a - c), ht.1, ht.2, h1]
        _ = |a - c| + |b - d| := by ring
    have hK := mul_le_mul_of_nonneg_left hdist hKnon
    nlinarith [hl, hK]
  have hIntAbs : IntervalIntegrable
      (fun t : ℝ => |deriv pm.Dw (b + t * (a - b)) - deriv pm.Dw (d + t * (c - d))|)
      volume 0 1 := by
    have hc1 : ContinuousOn
        (fun t : ℝ => deriv pm.Dw (b + t * (a - b))) (Set.Icc 0 1) :=
      hcontDW.comp (hpath_cont a b) (hpath_mem a b ha hb)
    have hc2 : ContinuousOn
        (fun t : ℝ => deriv pm.Dw (d + t * (c - d))) (Set.Icc 0 1) :=
      hcontDW.comp (hpath_cont c d) (hpath_mem c d hc hd)
    exact (hc1.sub hc2).abs.intervalIntegrable
  have hIntConst : IntervalIntegrable
      (fun _ : ℝ => dwDerivLip (m := m) (pm := pm) hyp * (|a - c| + |b - d|))
      volume 0 1 := intervalIntegrable_const
  calc |∫ t in (0 : ℝ)..1,
        (deriv pm.Dw (b + t * (a - b)) - deriv pm.Dw (d + t * (c - d)))|
      ≤ ∫ t in (0 : ℝ)..1,
          |deriv pm.Dw (b + t * (a - b)) - deriv pm.Dw (d + t * (c - d))| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1,
          (dwDerivLip (m := m) (pm := pm) hyp * (|a - c| + |b - d|)) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hIntAbs hIntConst ?_
        exact hpt
    _ = dwDerivLip (m := m) (pm := pm) hyp * (|a - c| + |b - d|) := by simp

end E2E
end FVMNew
