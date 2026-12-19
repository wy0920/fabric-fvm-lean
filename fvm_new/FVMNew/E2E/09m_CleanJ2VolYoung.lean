import FVMNew.E2E.«09l_CleanJ2VolScalar»

set_option maxHeartbeats 1000000

/-!
# Elementary absorption helpers for the `J2` volume scalar majorant

These lemmas are the finite-sum inequalities needed to use Young on the
explicit scalar majorant: the unweighted gradient sum is controlled by
`HmacroNext`, each squared gradient is at most one, and unweighted trapezoid
sums are bounded by twice the corresponding `L²` norm.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Unweighted macro gradient sum at layer `k+1`. -/
noncomputable def j2VolGradSum (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
    ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
      + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
      + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)

theorem j2VolGradSum_nonneg (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    0 ≤ j2VolGradSum (m := m) (pm := pm) ex S k := by
  unfold j2VolGradSum
  apply mul_nonneg (div_nonneg m.dx_pos.le (by norm_num))
  apply Finset.sum_nonneg
  intro j hj
  positivity

theorem j2VolGradSum_le_Hmacro (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ}
    (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    j2VolGradSum (m := m) (pm := pm) ex S k
      ≤ HmacroNext m pm ex S k / j2VolCmin (m := m) (pm := pm) hyp := by
  let cmin : ℝ := j2VolCmin (m := m) (pm := pm) hyp
  have hcpos : 0 < cmin := j2VolCmin_pos hyp
  have hfull := HmacroNext_ge_full_grad (m := m) (pm := pm) hyp ex S hbox hx ht htTe
  have hsum : j2VolGradSum (m := m) (pm := pm) ex S k * cmin
      ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
    unfold j2VolGradSum
    rw [mul_assoc]
    have hdxhalf : 0 ≤ m.dx / 2 := div_nonneg m.dx_pos.le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hdxhalf
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    let aT : ℝ := dxDiff m.dx (errT ex S (k + 1)) j
    let aC : ℝ := dxDiff m.dx (errCa ex S (k + 1)) j
    let aW : ℝ := dxDiff m.dx (errW ex S (k + 1)) j
    have hwT : cmin ≤ j3WeightT hyp S k j :=
      le_trans (j2VolCmin_le_T hyp)
        (j3WeightT_ge hyp S hbox (Finset.mem_range.mp hj) hx ht htTe)
    have hwC : cmin ≤ j3WeightC hyp S k j :=
      le_trans (j2VolCmin_le_C hyp)
        (j3WeightC_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
    have hwW : cmin ≤ j3WeightW S k j :=
      le_trans (j2VolCmin_le_W hyp)
        (j3WeightW_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
    have h1 := mul_le_mul_of_nonneg_right hwT (sq_nonneg aT)
    have h2 := mul_le_mul_of_nonneg_right hwC (sq_nonneg aC)
    have h3 := mul_le_mul_of_nonneg_right hwW (sq_nonneg aW)
    nlinarith
  have hdiv : j2VolGradSum (m := m) (pm := pm) ex S k
      ≤ ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)) / cmin := by
    rw [le_div_iff₀ hcpos]
    exact hsum
  refine hdiv.trans ?_
  exact div_le_div_of_nonneg_right hfull hcpos.le

theorem grad_sq_sum_le_three (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k j : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hj : j < m.M) :
    (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
      + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
      + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2 ≤ 3 := by
  have hT := abs_le.mp (abs_dxDiff_errT_le_one hyp tb ex S hE0 hmain hcond hj)
  have hC := abs_le.mp (abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmain hcond hj)
  have hW := abs_le.mp (abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hj)
  have hT2 : (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2 ≤ 1 := by
    nlinarith [hT.1, hT.2, sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)]
  have hC2 : (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2 ≤ 1 := by
    nlinarith [hC.1, hC.2, sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j)]
  have hW2 : (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2 ≤ 1 := by
    nlinarith [hW.1, hW.2, sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j)]
  linarith

theorem dx_sum_sq_le_two_normL2Sq (v : Grid) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1), (v j) ^ 2)
      ≤ 2 * normL2Sq m v := by
  unfold normL2Sq ip
  have hterm : ∀ j ∈ Finset.range (m.M + 1),
      m.dx * (v j) ^ 2
        ≤ 2 * (m.dx * (FVM.trapW m.M j * (v j) ^ 2)) := by
    intro j hj
    have hhalf : (1 / 2 : ℝ) ≤ FVM.trapW m.M j := FVM.trapW_ge_half m.M j
    have hle := mul_le_mul_of_nonneg_right hhalf (sq_nonneg (v j))
    have hdxle := mul_le_mul_of_nonneg_left hle m.dx_pos.le
    nlinarith [hdxle]
  calc m.dx * ∑ j ∈ Finset.range (m.M + 1), (v j) ^ 2
      = ∑ j ∈ Finset.range (m.M + 1), m.dx * (v j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (m.M + 1),
          2 * (m.dx * (FVM.trapW m.M j * (v j) ^ 2)) := by
        apply Finset.sum_le_sum; exact hterm
    _ = 2 * (m.dx * ∑ j ∈ Finset.range (m.M + 1),
          FVM.trapW m.M j * v j * v j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring

theorem dx_sum_normRadSq_le_two_normXRSq (U : ℕ → Grid) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j))
      ≤ 2 * normXRSq m U := by
  unfold normXRSq
  have hterm : ∀ j ∈ Finset.range (m.M + 1),
      m.dx * normRadSq m (U j)
        ≤ 2 * (m.dx * (FVM.trapW m.M j * normRadSq m (U j))) := by
    intro j hj
    have hhalf : (1 / 2 : ℝ) ≤ FVM.trapW m.M j := FVM.trapW_ge_half m.M j
    have hnn := normRadSq_nonneg m (U j)
    have hle := mul_le_mul_of_nonneg_right hhalf hnn
    have hdx := m.dx_pos
    have hdxle := mul_le_mul_of_nonneg_left hle hdx.le
    nlinarith [hdxle]
  calc m.dx * ∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j)
      = ∑ j ∈ Finset.range (m.M + 1), m.dx * normRadSq m (U j) := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (m.M + 1),
          2 * (m.dx * (FVM.trapW m.M j * normRadSq m (U j))) := by
        apply Finset.sum_le_sum; exact hterm
    _ = 2 * (m.dx * ∑ j ∈ Finset.range (m.M + 1),
          FVM.trapW m.M j * normRadSq m (U j)) := by
        simp only [Finset.mul_sum]

end E2E
end FVMNew
