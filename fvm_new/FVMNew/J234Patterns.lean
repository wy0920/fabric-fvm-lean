import FVMNew.J2Telescope

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_2`–`J_5`：两个反复出现的消去模式

`J_2`–`J_5` 里每一项都要把"斜率界 `|δ c| ≤ C`"吸收成 `ε` 项 + `C(ε)` 项。两个基本模式：

1. **权变余项**：`|c_i| ≤ C` ⟹ `½Σ w_i c_i a_i² ≤ C·½Σ w_i a_i²`（`w_i ≥ 0`）；
2. **交叉梯度（Young）**：`|c_i| ≤ C` ⟹ `Σ c_i u_i v_i ≤ εΣ u_i² + (C²/(4ε))Σ v_i²`。
-/

noncomputable section

namespace FVMNew

/-- **权变余项**：`½Σ w_i c_i a_i² ≤ C·(½Σ w_i a_i²)`，`|c_i| ≤ C`、`w_i ≥ 0`。 -/
theorem weight_variation {ι : Type*} (s : Finset ι) (w c a : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, |c i| ≤ C) :
    1 / 2 * (∑ i ∈ s, w i * c i * (a i) ^ 2)
      ≤ C * (1 / 2 * ∑ i ∈ s, w i * (a i) ^ 2) := by
  have hterm : ∀ i ∈ s, w i * c i * (a i) ^ 2 ≤ C * (w i * (a i) ^ 2) := by
    intro i hi
    have h1 := hc i hi
    have h2 := hw i hi
    have h3 : 0 ≤ (a i) ^ 2 := sq_nonneg _
    have hnn : 0 ≤ w i * (a i) ^ 2 := mul_nonneg h2 h3
    have hmul : |c i| * (w i * (a i) ^ 2) ≤ C * (w i * (a i) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 hnn
    have hc_le : c i * (w i * (a i) ^ 2) ≤ |c i| * (w i * (a i) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self (c i)) hnn
    nlinarith [hmul, hc_le]
  have hsum : (∑ i ∈ s, w i * c i * (a i) ^ 2) ≤ C * (∑ i ∈ s, w i * (a i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hterm i hi
  linarith [hsum]

end FVMNew
