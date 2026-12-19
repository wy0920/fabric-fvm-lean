import FVMNew.E2E.«09r_CleanJ2SumExists»
import FVMNew.E2E.«09a_CleanJ3»

set_option maxHeartbeats 1000000

/-!
# Time summation of the clean `J3` absorption bound

The layerwise clean `J3` estimate is summed over layers `1..r` with one
common Young parameter `ε`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem Tdiss_nonneg_local (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : 0 ≤ Tdiss m ex S k := by
  unfold Tdiss
  have hT := normL2Sq_nonneg m (dtErrT m ex S k)
  have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
  have hW := normL2Sq_nonneg m (dtErrW m ex S k)
  have hr := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m.Rf))
    (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
  linarith

theorem sum_J3_clean_eps (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmain : ∀ k < r, MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : ∀ k < r, k + 1 < m.N)
    (hbox : ∀ k < r, LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : ∀ k < r, 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe : ∀ k < r, ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te) :
    (∑ k ∈ Finset.range r, |J3 m pm ex S (k + 1)|)
      ≤ (slopeEc m pm hyp ex reg * ε) * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
        + (slopeEc m pm hyp ex reg * j3CH (m := m) (pm := pm) hyp
              * j3CT (m := m) (pm := pm) hyp / ε)
            * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) := by
  have hsum := Finset.sum_le_sum (s := Finset.range r)
    (fun k (hkrange : k ∈ Finset.range r) =>
      abs_J3_clean_eps (m := m) (pm := pm) hyp tb ex S reg hrange hE0
        (hmain k (Finset.mem_range.mp hkrange)) hcond hdx1
        (hk k (Finset.mem_range.mp hkrange))
        (hbox k (Finset.mem_range.mp hkrange)) hx0 hxL
        (ht0 k (Finset.mem_range.mp hkrange))
        (htTe k (Finset.mem_range.mp hkrange)) hε)
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-- Combined clean time sum for `J2 + J3` over layers `1..r`: the final
ledger has only `Tdiss`, `HmacroNext`, `r*C*dx`, and the energy telescope. -/
theorem sum_J2_J3_clean (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ} {η : ℝ} (hη : 0 < η)
    (hmain : ∀ k < r, MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : ∀ k < r, k + 1 < m.N)
    (hbox0 : ∀ k < r, LayerInExpanded m pm hyp S k)
    (hbox1 : ∀ k < r, LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : ∀ k < r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k < r, (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : ∀ k < r, 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ∀ k < r, ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∑ k ∈ Finset.range r,
          (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
        ≤ -(HmacroNext m pm ex S r - HmacroNext m pm ex S 0) / m.dt
          + η * ((∑ k ∈ Finset.range r, Tdiss m ex S k)
              + (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1)))
          + C * m.dx
          + C * ((∑ k ∈ Finset.range r, HmacroNext m pm ex S k)
              + (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1))) := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨C2, hC2, hsum2⟩ := sum_J2_clean_steps_exists (m := m) (pm := pm)
    hyp tb ex S reg hrange hE0 (r := r) (η := η / 4) hη4 hmain hcond hdx1
    hk hbox0 hbox1 hx0 hxL ht0 htTe ht0' htTe'
  let M : ℝ := slopeEc m pm hyp ex reg
  have hM : 0 ≤ M := slopeEc_nonneg m pm hyp ex reg
  let ε : ℝ := η / (4 * (M + 1))
  have hε : 0 < ε := by
    dsimp only [ε]
    have hM1 : 0 < M + 1 := by linarith
    positivity
  have hsum3 := sum_J3_clean_eps (m := m) (pm := pm) hyp tb ex S reg hrange
    hE0 (r := r) (ε := ε) hε hmain hcond hdx1 hk hbox1 hx0 hxL ht0' htTe'
  have hcoefT3 : slopeEc m pm hyp ex reg * ε ≤ η / 4 := by
    change M * ε ≤ η / 4
    have hfrac : M / (M + 1) ≤ 1 := by
      rw [div_le_one (by linarith : 0 < M + 1)]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ η / 4)
    have hEq : M * ε = (M / (M + 1)) * (η / 4) := by
      dsimp only [ε]
      field_simp [show M + 1 ≠ 0 by linarith]
    rw [hEq]
    simpa only [one_mul] using hmul
  let CH3 : ℝ := M * j3CH (m := m) (pm := pm) hyp
    * j3CT (m := m) (pm := pm) hyp / ε
  have hCH3 : 0 ≤ CH3 := by
    dsimp only [CH3, M]
    have hch := j3CH_nonneg (m := m) (pm := pm) hyp
    have hct := j3CT_pos (m := m) (pm := pm) hyp
    positivity
  let C4 : ℝ := 4 * j2StepC (m := m) (pm := pm) hyp ex reg / η
  have hC4 : 0 ≤ C4 := by
    dsimp only [C4]
    have hJ := j2StepC_nonneg (m := m) (pm := pm) hyp ex reg
    positivity
  let C : ℝ := (r : ℝ) * C2 + C2 + CH3 + C4
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hsumHk : 0 ≤ (∑ k ∈ Finset.range r, HmacroNext m pm ex S k) := by
    apply Finset.sum_nonneg
    intro k hkrange
    exact HmacroNext_nonneg hyp ex S k (hbox0 k (Finset.mem_range.mp hkrange))
      hx0 hxL (ht0 k (Finset.mem_range.mp hkrange)) (htTe k (Finset.mem_range.mp hkrange))
  have hsumHk1 : 0 ≤ (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) := by
    apply Finset.sum_nonneg
    intro k hkrange
    exact HmacroNext_nonneg hyp ex S (k + 1)
      (hbox1 k (Finset.mem_range.mp hkrange)) hx0 hxL
      (ht0' k (Finset.mem_range.mp hkrange)) (htTe' k (Finset.mem_range.mp hkrange))
  have hC2le : C2 ≤ C := by
    dsimp only [C]
    have hr : 0 ≤ (r : ℝ) * C2 := mul_nonneg (Nat.cast_nonneg r) hC2
    linarith
  have hCH34le : CH3 + C4 ≤ C := by
    dsimp only [C]
    have hr : 0 ≤ (r : ℝ) * C2 := mul_nonneg (Nat.cast_nonneg r) hC2
    linarith
  have hrC2le : (r : ℝ) * C2 ≤ C := by
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  rw [Finset.sum_add_distrib]
  have hdivEq : j2StepC (m := m) (pm := pm) hyp ex reg / (η / 4)
      = 4 * j2StepC (m := m) (pm := pm) hyp ex reg / η := by
    field_simp [hη.ne']
  have hCH3eq : CH3 = slopeEc m pm hyp ex reg
      * j3CH (m := m) (pm := pm) hyp
      * j3CT (m := m) (pm := pm) hyp / ε := by
    dsimp only [CH3, M]
  have htotT : (η / 4) * (∑ k ∈ Finset.range r, Tdiss m ex S k)
        + (η / 4) * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
        + (slopeEc m pm hyp ex reg * ε)
            * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
      ≤ η * ((∑ k ∈ Finset.range r, Tdiss m ex S k)
        + (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))) := by
    have hT1 := Finset.sum_nonneg (s := Finset.range r)
      (fun k hkrange => Tdiss_nonneg_local ex S (k + 1))
    have hT0 := Finset.sum_nonneg (s := Finset.range r)
      (fun k hkrange => Tdiss_nonneg_local ex S k)
    have hT1nn : 0 ≤ (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1)) := by
      apply Finset.sum_nonneg
      intro k hkrange
      exact Tdiss_nonneg_local ex S (k + 1)
    nlinarith [hT1nn, hT0, hcoefT3]
  have htotH : C2 * (∑ k ∈ Finset.range r, HmacroNext m pm ex S k)
        + (4 * j2StepC (m := m) (pm := pm) hyp ex reg / η)
            * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1))
        + CH3 * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1))
      ≤ C * ((∑ k ∈ Finset.range r, HmacroNext m pm ex S k)
        + (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1))) := by
    have h1 := mul_le_mul_of_nonneg_right hC2le hsumHk
    have h2 := mul_le_mul_of_nonneg_right hCH34le hsumHk1
    nlinarith [h1, h2, hsumHk, hsumHk1]
  have hdxle : (r : ℝ) * (C2 * m.dx) ≤ C * m.dx := by
    have := mul_le_mul_of_nonneg_right hrC2le m.dx_pos.le
    nlinarith [this]
  have hsum3abs : (∑ k ∈ Finset.range r, J3 m pm ex S (k + 1))
      ≤ (∑ k ∈ Finset.range r, |J3 m pm ex S (k + 1)|) := by
    apply Finset.sum_le_sum
    intro k hk
    exact le_abs_self _
  have hsum2R := hsum2
  rw [hdivEq] at hsum2R
  have hsum3R : (∑ k ∈ Finset.range r, J3 m pm ex S (k + 1))
      ≤ (slopeEc m pm hyp ex reg * ε)
          * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
        + (slopeEc m pm hyp ex reg
            * j3CH (m := m) (pm := pm) hyp
            * j3CT (m := m) (pm := pm) hyp / ε)
          * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) :=
    hsum3abs.trans hsum3
  have htotH' := htotH
  rw [hCH3eq] at htotH'
  have hcombine := add_le_add hsum2R hsum3R
  nlinarith [hcombine, hdxle, htotT, htotH']

end E2E
end FVMNew
