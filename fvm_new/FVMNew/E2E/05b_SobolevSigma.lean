import FVMNew.E2E.«05_AprioriLemma2»
import FVMNew.WeightedCS

/-!
# E2E 05b: sharp discrete one-dimensional Sobolev bound

The auxiliary weighted C-S lemma is used to prove the σ-version
`|v j|^2 ≤ σ ‖δ_x v‖^2 + (1/σ + 1/L) ‖v‖^2`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec}

/-- Trapezoidal weights have total mass `M Δx`. -/
theorem sum_wMac_eq (M : ℕ) (hM : 1 ≤ M) (dx : ℝ) :
    (∑ j ∈ Finset.range (M + 1), FVMNew.wMac M dx j) = (M : ℝ) * dx := by
  induction M, hM using Nat.le_induction with
  | base =>
      simp [Finset.sum_range_succ, FVMNew.wMac]
  | succ M hM ih =>
      have hsplit_new : (∑ j ∈ Finset.range (M + 2), FVMNew.wMac (M + 1) dx j)
          = (∑ j ∈ Finset.range (M + 1), FVMNew.wMac (M + 1) dx j)
            + FVMNew.wMac (M + 1) dx (M + 1) := by
        rw [Finset.sum_range_succ]
      have hsplit_old : (∑ j ∈ Finset.range (M + 1), FVMNew.wMac M dx j)
          = (∑ j ∈ Finset.range M, FVMNew.wMac M dx j)
            + FVMNew.wMac M dx M := by
        rw [Finset.sum_range_succ]
      have hsplit_new' : (∑ j ∈ Finset.range (M + 1), FVMNew.wMac (M + 1) dx j)
          = (∑ j ∈ Finset.range M, FVMNew.wMac (M + 1) dx j)
            + FVMNew.wMac (M + 1) dx M := by
        rw [Finset.sum_range_succ]
      have hsame : (∑ j ∈ Finset.range M, FVMNew.wMac (M + 1) dx j)
          = ∑ j ∈ Finset.range M, FVMNew.wMac M dx j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjM : j < M := Finset.mem_range.mp hj
        unfold FVMNew.wMac
        by_cases h0 : j = 0
        · subst j
          simp
        · have h1 : j ≠ M := by omega
          have h2 : j ≠ M + 1 := by omega
          simp [h0, h1, h2]
      have hlast : FVMNew.wMac (M + 1) dx (M + 1) = dx / 2 := by
        unfold FVMNew.wMac
        simp
      have hmid : FVMNew.wMac (M + 1) dx M = dx := by
        unfold FVMNew.wMac
        have hne0 : M ≠ 0 := by omega
        have hne : M ≠ M + 1 := by omega
        simp [hne0, hne]
      have hold : FVMNew.wMac M dx M = dx / 2 := by
        unfold FVMNew.wMac
        simp
      rw [hsplit_new, hsplit_new', hsame, hmid, hlast]
      have hOld := hsplit_old
      rw [hold, ih] at hOld
      push_cast
      linarith

/-- For an E2E mesh the trapezoidal weight sum equals the interval length `L`. -/
theorem sum_wMac_mesh (m : MeshSpec) :
    (∑ j ∈ Finset.range (m.M + 1), FVMNew.wMac m.M m.dx j) = m.L := by
  have hM1 : 1 ≤ m.M := by
    have := m.hM
    omega
  rw [sum_wMac_eq m.M hM1 m.dx]
  unfold MeshSpec.dx
  field_simp [ne_of_gt (by
    have := m.hM
    omega : (0 : ℕ) < m.M)]

/-- Total absolute variation of the squared grid values. -/
def edgeAbsSum (M : ℕ) (v : Grid) : ℝ :=
  ∑ i ∈ Finset.range M, |v (i + 1) ^ 2 - v i ^ 2|

theorem edgeAbsSum_nonneg (M : ℕ) (v : Grid) : 0 ≤ edgeAbsSum M v := by
  unfold edgeAbsSum
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem abs_sq_sub_le_edgeAbsSum (M : ℕ) (v : Grid) {j k : ℕ}
    (hj : j ≤ M) (hk : k ≤ M) :
    |v j ^ 2 - v k ^ 2| ≤ edgeAbsSum M v := by
  rcases le_total k j with hkj | hjk
  · calc |v j ^ 2 - v k ^ 2|
        = |∑ i ∈ Finset.Ico k j, (v (i + 1) ^ 2 - v i ^ 2)| := by
          rw [Finset.sum_Ico_sub (fun i => v i ^ 2) hkj]
      _ ≤ ∑ i ∈ Finset.Ico k j, |v (i + 1) ^ 2 - v i ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range M, |v (i + 1) ^ 2 - v i ^ 2| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le hi.2 hj)
        · intro i _ _
          exact abs_nonneg _
  · rw [abs_sub_comm]
    calc |v k ^ 2 - v j ^ 2|
        = |∑ i ∈ Finset.Ico j k, (v (i + 1) ^ 2 - v i ^ 2)| := by
          rw [Finset.sum_Ico_sub (fun i => v i ^ 2) hjk]
      _ ≤ ∑ i ∈ Finset.Ico j k, |v (i + 1) ^ 2 - v i ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range M, |v (i + 1) ^ 2 - v i ^ 2| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le hi.2 hk)
        · intro i _ _
          exact abs_nonneg _

end E2E
end FVMNew
