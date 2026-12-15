import FVMNew.H2E0

/-!
# Stage D2e（预备）：半整数时间层的指标平移

md §4.3 第 1 步（第 471 行）：

`Σ_{k=1}^m 𝓣^{k−1/2} = Σ_{k=0}^{m−1} 𝓣^{k+1/2} ≤ Σ_{k=0}^m 𝓣^{k+1/2}`

（第二式用 `𝓣 ≥ 0`）。这是把 `ε`-账本里 `T^{k−1/2}` 的预算并入 `T^{k+1/2}` 所必需的指标平移。

**D2e 剩余**：定义网格层的 `J_1^k`–`J_7^k` 并给出各自估计（即 §4.1–§4.2 的标量定理在网格层的实例化），
然后用 `eps_ledger` 记账、求和得 `PreAbsorb`。
-/

noncomputable section

namespace FVMNew

/-- 指标平移：`Σ_{k=1}^m t(k−1) = Σ_{k=0}^{m−1} t k = Σ_{k<m} t k`。 -/
theorem sum_Icc_one_pred (t : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, t (k - 1)) = (∑ k ∈ Finset.range m, t k) := by
  have h1 : Finset.image (fun k : ℕ => k - 1) (Finset.Icc 1 m) = Finset.range m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
      omega
    · intro hx
      exact ⟨x + 1, ⟨by omega, by omega⟩, by omega⟩
  have hinj : ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a - 1 = b - 1 → a = b := by
    intro a ha b hb h
    simp only [Finset.mem_Icc] at ha hb
    omega
  rw [← h1]
  rw [Finset.sum_image]
  exact hinj

/-- **`md 第 471 行`**：`Σ_{k=1}^m t(k−1) ≤ Σ_{k=0}^m t k`（`t ≥ 0`）。 -/
theorem sum_half_shift_le (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, t (k - 1)) ≤ (∑ k ∈ Finset.range (m + 1), t k) := by
  rw [sum_Icc_one_pred]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hx) (Nat.lt_succ_self m))
  · intro x _ _
    exact ht x

end FVMNew
