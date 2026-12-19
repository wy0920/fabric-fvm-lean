import FVMNew.E2E.«09t_CleanJ4SmallD0»

set_option maxHeartbeats 1000000

/-!
# Absorb the clean `J4diff` small-`d0` bound

The `dx`-weighted `errW^k` gradient is controlled by the previous-layer
`HmacroNext (k-1)`.  Hence the clean `J4diff` estimate is rewritten as
`CT*Tdiss^k + CH*HmacroNext(k-1) + CD` with explicit nonnegative constants
depending only on the local `DwC2Local` fields and fixed model data.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem normDxSq_eq_dx_sum_dxDiff_sq (v : Grid) :
    normDxSq m v = m.dx * ∑ j ∈ Finset.range m.M, (dxDiff m.dx v j) ^ 2 := by
  rw [normDxSq_eq_slopeSq (ne_of_gt m.dx_pos)]
  unfold FVMNew.slopeSq dxDiff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [ne_of_gt m.dx_pos]

theorem normDxSq_le_two_Hmacro (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hk : 1 ≤ k)
    (hboxPrev : LayerInExpanded m pm hyp S (k - 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ ((k - 1 : ℕ) : ℝ) * m.dt)
    (htTe : ((k - 1 : ℕ) : ℝ) * m.dt ≤ m.Te) :
    normDxSq m (errW ex S k)
      ≤ 2 * HmacroNext m pm ex S (k - 1) / hyp.DwMin := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hW := HmacroNext_ge_Wgrad (m := m) (pm := pm) hyp ex S
    (k := k - 1) hboxPrev hx ht htTe
  rw [hk_eq] at hW
  have hcoef : 0 < hyp.DwMin := hyp.DwMin_pos
  have hsum : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        hyp.DwMin * (dxDiff m.dx (errW ex S k) j) ^ 2
      ≤ HmacroNext m pm ex S (k - 1) := by
    refine le_trans ?_ hW
    apply mul_le_mul_of_nonneg_left _ (div_nonneg m.dx_pos.le (by norm_num))
    apply Finset.sum_le_sum
    intro j hj
    have hw : hyp.DwMin ≤ j3WeightW S (k - 1) j :=
      j3WeightW_ge (m := m) (pm := pm) hyp S hboxPrev (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  rw [normDxSq_eq_dx_sum_dxDiff_sq]
  have hmul := mul_le_mul_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  have hEq : hyp.DwMin * (m.dx * ∑ j ∈ Finset.range m.M,
      (dxDiff m.dx (errW ex S k) j) ^ 2)
      = 2 * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
          hyp.DwMin * (dxDiff m.dx (errW ex S k) j) ^ 2) := by
    rw [show (∑ j ∈ Finset.range m.M,
        hyp.DwMin * (dxDiff m.dx (errW ex S k) j) ^ 2)
        = hyp.DwMin * (∑ j ∈ Finset.range m.M,
            (dxDiff m.dx (errW ex S k) j) ^ 2) by rw [Finset.mul_sum]]
    ring
  have hb : hyp.DwMin * (m.dx * ∑ j ∈ Finset.range m.M,
      (dxDiff m.dx (errW ex S k) j) ^ 2)
      ≤ 2 * HmacroNext m pm ex S (k - 1) := by
    nlinarith [hmul, hEq]
  rw [le_div_iff₀ hcoef]
  simpa only [mul_comm] using hb

theorem abs_J4diff_le_clean_absorbed (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hk1 : 1 ≤ k) (hboxPrev : LayerInExpanded m pm hyp S (k - 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (htPrev : 0 ≤ ((k - 1 : ℕ) : ℝ) * m.dt)
    (htTePrev : ((k - 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    (data : DwC2Local m pm hyp ex S k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ CT CH CD : ℝ, 0 ≤ CT ∧ 0 ≤ CH ∧ 0 ≤ CD ∧
      |J4diff m pm ex S k|
        ≤ CT * Tdiss m ex S k + CH * HmacroNext m pm ex S (k - 1) + CD := by
  let D : ℝ := deltaA m pm hyp * Real.sqrt m.dx
  let C1 : ℝ := data.M1 + data.M2 * D
  let cA : ℝ := (pm.Da / pm.tau) * hyp.epsSlope * reg.ECa
    * (hyp.alphaCaMax / (1 - pm.eps0))
  let CT : ℝ := cA / (2 * δ) + reg.EW * C1 / (2 * δ) + δ
  let CH : ℝ := δ * (cA + reg.EW * C1) / hyp.DwMin
  let CD : ℝ := m.L * (reg.EW * (data.M2 * D * (reg.EW + 1))) ^ 2 / (4 * δ)
  have hD : 0 ≤ D := mul_nonneg (deltaA_pos m pm hyp).le (Real.sqrt_nonneg _)
  have hC1 : 0 ≤ C1 := by
    dsimp only [C1]
    have hm2 : 0 ≤ data.M2 * D := mul_nonneg data.M2_nonneg hD
    linarith [data.M1_nonneg]
  have hcA : 0 ≤ cA := by
    dsimp only [cA]
    have hDaTau : 0 ≤ pm.Da / pm.tau := div_nonneg hyp.Da_pos.le hyp.tau_pos.le
    have hden : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
    have haC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
      div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le) hden.le
    exact mul_nonneg (mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg)
      reg.ECa_nonneg) haC
  have hCT : 0 ≤ CT := by
    dsimp only [CT]
    have h1 : 0 ≤ cA / (2 * δ) := div_nonneg hcA (by positivity)
    have h2 : 0 ≤ reg.EW * C1 / (2 * δ) := div_nonneg
      (mul_nonneg reg.EW_nonneg hC1) (by positivity)
    linarith
  have hCH : 0 ≤ CH := by
    dsimp only [CH]
    exact div_nonneg (mul_nonneg hδ.le
      (add_nonneg hcA (mul_nonneg reg.EW_nonneg hC1))) hyp.DwMin_pos.le
  have hCD : 0 ≤ CD := by
    dsimp only [CD]
    apply div_nonneg
    · apply mul_nonneg m.hL.le
      exact sq_nonneg _
    · positivity
  refine ⟨CT, CH, CD, hCT, hCH, hCD, ?_⟩
  have h := abs_J4diff_le_clean_energy_smallD0 (m := m) (pm := pm) hyp tb ex S
    reg hrange hE0 hmain hcond hdx1 hk hbox data hδ
  have hG := normDxSq_le_two_Hmacro (m := m) (pm := pm) hyp ex S hk1 hboxPrev
    hx htPrev htTePrev
  have hG' : normDxSq m (errW ex S k)
      ≤ 2 * HmacroNext m pm ex S (k - 1) / hyp.DwMin := by
    simpa only [normDxSq_eq_dx_sum_dxDiff_sq] using hG
  have hAcoef : 0 ≤ δ / 2 * (cA + reg.EW * C1) :=
    mul_nonneg (by positivity) (add_nonneg hcA (mul_nonneg reg.EW_nonneg hC1))
  have hA := mul_le_mul_of_nonneg_left hG' hAcoef
  have hAeq : δ / 2 * (cA + reg.EW * C1)
        * (2 * HmacroNext m pm ex S (k - 1) / hyp.DwMin)
      = CH * HmacroNext m pm ex S (k - 1) := by
    dsimp only [CH]
    field_simp [ne_of_gt hyp.DwMin_pos]
  have hA' : δ / 2 * (cA + reg.EW * C1)
        * normDxSq m (errW ex S k)
      ≤ CH * HmacroNext m pm ex S (k - 1) := by
    nlinarith [hA, hAeq]
  have hNC := normL2Sq_nonneg m (dtErrCa m ex S k)
  have hNW := normL2Sq_nonneg m (dtErrW m ex S k)
  have hNT := normL2Sq_nonneg m (dtErrT m ex S k)
  have hXR := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hTdissnn : 0 ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hr := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m.Rf)) hXR
    linarith
  have hBC : cA / (2 * δ) * normL2Sq m (dtErrCa m ex S k)
        + (reg.EW * C1 / (2 * δ) + δ) * normL2Sq m (dtErrW m ex S k)
      ≤ CT * Tdiss m ex S k := by
    have hcoef1 : cA / (2 * δ) ≤ CT := by
      dsimp only [CT]
      have h2 : 0 ≤ reg.EW * C1 / (2 * δ) := div_nonneg
        (mul_nonneg reg.EW_nonneg hC1) (by positivity)
      linarith
    have hcoef2 : reg.EW * C1 / (2 * δ) + δ ≤ CT := by
      dsimp only [CT]
      have h1 : 0 ≤ cA / (2 * δ) := div_nonneg hcA (by positivity)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef1 hNC
    have h2 := mul_le_mul_of_nonneg_right hcoef2 hNW
    have hNsum : normL2Sq m (dtErrCa m ex S k) + normL2Sq m (dtErrW m ex S k)
        ≤ Tdiss m ex S k := by
      unfold Tdiss
      have hr := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m.Rf)) hXR
      linarith
    have hCTnon := hCT
    nlinarith [h1, h2, hNsum, hCTnon]
  have hsmallEq : |J4diff m pm ex S k|
      ≤ δ / 2 * (cA + reg.EW * C1) * normDxSq m (errW ex S k)
        + cA / (2 * δ) * normL2Sq m (dtErrCa m ex S k)
        + (reg.EW * C1 / (2 * δ) + δ)
            * normL2Sq m (dtErrW m ex S k)
        + CD := by
    dsimp only [C1, CD, cA, D]
    rw [normDxSq_eq_dx_sum_dxDiff_sq (m := m) (v := errW ex S k)]
    exact h
  linarith [hsmallEq, hA', hBC]

/-- The same absorbed `J4diff` bound with the Young parameter fixed to `δ=1`. -/
theorem abs_J4diff_le_clean_absorbed_const (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hk1 : 1 ≤ k) (hboxPrev : LayerInExpanded m pm hyp S (k - 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (htPrev : 0 ≤ ((k - 1 : ℕ) : ℝ) * m.dt)
    (htTePrev : ((k - 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    (data : DwC2Local m pm hyp ex S k) :
    ∃ CT CH CD : ℝ, 0 ≤ CT ∧ 0 ≤ CH ∧ 0 ≤ CD ∧
      |J4diff m pm ex S k|
        ≤ CT * Tdiss m ex S k + CH * HmacroNext m pm ex S (k - 1) + CD :=
  abs_J4diff_le_clean_absorbed (m := m) (pm := pm) hyp tb ex S reg hrange hE0
    hmain hcond hdx1 hk hbox hk1 hboxPrev hx htPrev htTePrev data
    (δ := 1) one_pos

/-- Sum for layers `1..r` of a uniform absorbed `J4diff` bound. -/
theorem sum_J4diff_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (r : ℕ) {CT CH CD : ℝ} (hCT : 0 ≤ CT) (hCH : 0 ≤ CH) (hCD : 0 ≤ CD)
    (hJ4 : ∀ k ∈ Finset.Icc 1 r,
      |J4diff m pm ex S k|
        ≤ CT * Tdiss m ex S k + CH * HmacroNext m pm ex S (k - 1) + CD) :
    (∑ k ∈ Finset.Icc 1 r, |J4diff m pm ex S k|)
      ≤ CT * (∑ j ∈ Finset.range r, Tdiss m ex S (j + 1))
        + CH * (∑ j ∈ Finset.range r, HmacroNext m pm ex S j)
        + (r : ℝ) * CD := by
  have hsum := Finset.sum_le_sum hJ4
  have hsplit : (∑ k ∈ Finset.Icc 1 r,
        (CT * Tdiss m ex S k + CH * HmacroNext m pm ex S (k - 1) + CD))
      = CT * (∑ k ∈ Finset.Icc 1 r, Tdiss m ex S k)
        + CH * (∑ k ∈ Finset.Icc 1 r, HmacroNext m pm ex S (k - 1))
        + (∑ k ∈ Finset.Icc 1 r, CD) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hbijT : (∑ k ∈ Finset.Icc 1 r, Tdiss m ex S k)
      = ∑ j ∈ Finset.range r, Tdiss m ex S (j + 1) := by
    apply Finset.sum_bij (fun k _ => k - 1)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      refine ⟨j + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      have := Finset.mem_range.mp hj
      omega
    · intro k hk
      have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simpa only [Nat.sub_add_cancel hkpos]
  have hbijH : (∑ k ∈ Finset.Icc 1 r, HmacroNext m pm ex S (k - 1))
      = ∑ j ∈ Finset.range r, HmacroNext m pm ex S j := by
    apply Finset.sum_bij (fun k _ => k - 1)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      refine ⟨j + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      have := Finset.mem_range.mp hj
      omega
    · intro k hk
      have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simpa only [Nat.sub_add_cancel hkpos]
  have hcard : (∑ k ∈ Finset.Icc 1 r, CD) = (r : ℝ) * CD := by
    rw [Finset.sum_const, Nat.card_Icc]
    simp
  rw [hsplit, hbijT, hbijH, hcard] at hsum
  exact hsum

end E2E
end FVMNew
