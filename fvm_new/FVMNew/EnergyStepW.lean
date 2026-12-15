import FVMNew.TestedEqW

/-!
# Stage D2e-4（零件）：把 `test_W_int` 化到能量形式所需的三条引理

1. `wMac_eq`：内点权 `wMac M dx j = dx`（`1 ≤ j ≤ M−1`）；
2. `weighted_time_ge`：对任意指标集 `s` 与权 `w ≥ 0`，
   `(Σ w a² − Σ w b²)/2 ≤ Σ w a(a−b)`（`l2sq_time_ge` 的推广）；
3. `sum_Ico_diffDiv_eq`：`Σ_{j∈Ico 1 M} z_j diffDiv_j = Σ_{j<M−1} z_{j+1} diffDiv_{j+1}`，
   把内部和与 `sbp_diff` 的中段对齐。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 内点权值：`wMac M dx j = dx`（`1 ≤ j ≤ M−1`）。 -/
theorem wMac_eq {M : ℕ} {dx : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≠ M) :
    wMac M dx j = dx := by
  unfold wMac
  rw [if_neg]
  omega

/-- **加权时间项（一般指标集）**：`s` 有限、`w ≥ 0`，则
`(Σ w a² − Σ w b²)/2 ≤ Σ w a(a−b)`。 -/
theorem weighted_time_ge {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (a b : ι → ℝ) :
    ((∑ j ∈ s, w j * a j ^ 2) - (∑ j ∈ s, w j * b j ^ 2)) / 2
      ≤ ∑ j ∈ s, w j * a j * (a j - b j) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hsq : a j ^ 2 - b j ^ 2 ≤ 2 * (a j * (a j - b j)) := by
    nlinarith [sq_nonneg (a j - b j)]
  nlinarith [hsq, hw j hj]

/-- 内点和的下标平移：`Σ_{j∈Ico 1 M} f j = Σ_{j<M−1} f (j+1)`。 -/
theorem sum_Ico_eq_range_succ {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico 1 M, f j) = (∑ j ∈ Finset.range (M - 1), f (j + 1)) := by
  have h1 : Finset.image (fun j : ℕ => j + 1) (Finset.range (M - 1)) = Finset.Ico 1 M := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
  rw [← h1, Finset.sum_image]
  intro a _ b _ h
  exact Nat.succ.inj h

end FVMNew
