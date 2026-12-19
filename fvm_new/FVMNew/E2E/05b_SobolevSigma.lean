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

/-- Splitting off the new endpoint in the trapezoidal `L²` norm. -/
theorem l2sq_succ (M : ℕ) (hM : 1 ≤ M) (dx : ℝ) (v : Grid) :
    FVMNew.l2sq (M + 1) dx v
      = FVMNew.l2sq M dx v + dx / 2 * v M ^ 2 + dx / 2 * v (M + 1) ^ 2 := by
  have hsame : (∑ j ∈ Finset.range M,
      FVMNew.wMac (M + 1) dx j * v j ^ 2)
      = ∑ j ∈ Finset.range M, FVMNew.wMac M dx j * v j ^ 2 := by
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
  have hnewM : FVMNew.wMac (M + 1) dx M = dx := by
    unfold FVMNew.wMac
    have hne0 : M ≠ 0 := by omega
    have hne : M ≠ M + 1 := by omega
    simp [hne0, hne]
  have holdM : FVMNew.wMac M dx M = dx / 2 := by
    unfold FVMNew.wMac
    simp
  have hnewLast : FVMNew.wMac (M + 1) dx (M + 1) = dx / 2 := by
    unfold FVMNew.wMac
    simp
  unfold FVMNew.l2sq
  rw [Finset.sum_range_succ (fun j => FVMNew.wMac (M + 1) dx j * v j ^ 2) (M + 1)]
  have hleft : (∑ j ∈ Finset.range (M + 1), FVMNew.wMac (M + 1) dx j * v j ^ 2)
      = (∑ j ∈ Finset.range (M + 1), FVMNew.wMac M dx j * v j ^ 2)
        + dx / 2 * v M ^ 2 := by
    rw [Finset.sum_range_succ (fun j => FVMNew.wMac (M + 1) dx j * v j ^ 2) M,
      Finset.sum_range_succ (fun j => FVMNew.wMac M dx j * v j ^ 2) M,
      hsame, hnewM, holdM]
    ring
  rw [hnewLast, hleft]

/-- Adjacent-square sum equals four times the trapezoidal `L²` energy. -/
theorem adj_sq_sum_eq (M : ℕ) (hM : 1 ≤ M) (dx : ℝ) (v : Grid) :
    2 * dx * (∑ i ∈ Finset.range M, (v i ^ 2 + v (i + 1) ^ 2))
      = 4 * FVMNew.l2sq M dx v := by
  induction M, hM using Nat.le_induction with
  | base =>
      unfold FVMNew.l2sq FVMNew.wMac
      norm_num [Finset.sum_range_succ]
      ring
  | succ M hM ih =>
      have hrec := l2sq_succ M hM dx v
      have hsplit : (∑ i ∈ Finset.range (M + 1),
          (v i ^ 2 + v (i + 1) ^ 2))
          = (∑ i ∈ Finset.range M, (v i ^ 2 + v (i + 1) ^ 2))
            + v M ^ 2 + v (M + 1) ^ 2 := by
        rw [Finset.sum_range_succ]
        ring
      rw [hsplit, hrec]
      nlinarith [ih]

theorem l2sq_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    0 ≤ FVMNew.l2sq M dx v := by
  unfold FVMNew.l2sq FVMNew.wMac
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> nlinarith [sq_nonneg (v j)]

theorem slopeSq_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    0 ≤ FVMNew.slopeSq M dx v := by
  unfold FVMNew.slopeSq
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- Sharp edge-variation bound used in the discrete Sobolev interpolation. -/
theorem edgeAbsSum_le (M : ℕ) (hM : 1 ≤ M) {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    edgeAbsSum M v
      ≤ Real.sqrt (4 * FVMNew.l2sq M dx v * FVMNew.slopeSq M dx v) := by
  have hsqrtpos : 0 < Real.sqrt dx := Real.sqrt_pos.mpr hdx
  have hsqrtne : Real.sqrt dx ≠ 0 := ne_of_gt hsqrtpos
  have hsq : (Real.sqrt dx) ^ 2 = dx := Real.sq_sqrt (le_of_lt hdx)
  let f : ℕ → ℝ := fun i => Real.sqrt dx * |v (i + 1) + v i|
  let g : ℕ → ℝ := fun i => |v (i + 1) - v i| / Real.sqrt dx
  have hfg : (∑ i ∈ Finset.range M, f i * g i) = edgeAbsSum M v := by
    unfold edgeAbsSum
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f, g]
    field_simp [hsqrtne]
    rw [← abs_mul]
    congr 1
    ring
  have hf2 : (∑ i ∈ Finset.range M, f i ^ 2)
      = dx * ∑ i ∈ Finset.range M, (v (i + 1) + v i) ^ 2 := by
    dsimp only [f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, sq_abs, hsq]
  have hf2le : (∑ i ∈ Finset.range M, f i ^ 2)
      ≤ 4 * FVMNew.l2sq M dx v := by
    rw [hf2]
    have hpoint : ∀ i ∈ Finset.range M,
        dx * (v (i + 1) + v i) ^ 2 ≤ 2 * dx * (v i ^ 2 + v (i + 1) ^ 2) := by
      intro i _
      nlinarith [sq_nonneg (v (i + 1) - v i), sq_nonneg (v (i + 1) + v i)]
    calc dx * (∑ i ∈ Finset.range M, (v (i + 1) + v i) ^ 2)
        = ∑ i ∈ Finset.range M, dx * (v (i + 1) + v i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range M, 2 * dx * (v i ^ 2 + v (i + 1) ^ 2) :=
        Finset.sum_le_sum hpoint
      _ = 2 * dx * (∑ i ∈ Finset.range M, (v i ^ 2 + v (i + 1) ^ 2)) := by
        rw [Finset.mul_sum]
      _ = 4 * FVMNew.l2sq M dx v := by rw [adj_sq_sum_eq M hM dx v]
  have hg2 : (∑ i ∈ Finset.range M, g i ^ 2) = FVMNew.slopeSq M dx v := by
    unfold FVMNew.slopeSq
    dsimp only [g]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, sq_abs, hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range M) (f := f) (g := g)
  rw [hfg] at hcs
  have hSsq : (edgeAbsSum M v) ^ 2
      ≤ 4 * FVMNew.l2sq M dx v * FVMNew.slopeSq M dx v := by
    rw [← hg2]
    exact hcs.trans (mul_le_mul_of_nonneg_right hf2le
      (Finset.sum_nonneg (fun i _ => sq_nonneg (g i))))
  have hSnonneg := edgeAbsSum_nonneg M v
  calc edgeAbsSum M v
      = Real.sqrt ((edgeAbsSum M v) ^ 2) := (Real.sqrt_sq hSnonneg).symm
    _ ≤ Real.sqrt (4 * FVMNew.l2sq M dx v * FVMNew.slopeSq M dx v) :=
      Real.sqrt_le_sqrt hSsq

end E2E
end FVMNew
