import FVMNew.Lemma3Flux

/-!
# `section_4_lean_4.md` · Module 2.4 / Lemma 3(i)：`2a(a−b) ≥ a²−b²` 及其求和版

Lemma 3(i) 第二式（径向 `δ_t`-能量）用到两次基本事实：

* 标量版 `2a(a−b) ≥ a² − b²`（等价于 `(a−b)² ≥ 0`）；
* 加权求和版 `2Σ w_i g_i(g_i−h_i) ≥ Σ w_i g_i² − Σ w_i h_i²`（`w_i ≥ 0`）。

这两条正是 md 第 42 行"applying `2a(a−b) ≥ a²−b²`"所指的内容。
-/

noncomputable section

namespace FVMNew

/-- 标量版：`2a(a−b) ≥ a² − b²`。 -/
theorem two_mul_sub_ge (a b : ℝ) : a ^ 2 - b ^ 2 ≤ 2 * a * (a - b) := by
  nlinarith [sq_nonneg (a - b)]

/-- **加权求和版**：`2Σ w_i g_i(g_i−h_i) ≥ Σ w_i g_i² − Σ w_i h_i²`（`w_i ≥ 0`）。 -/
theorem sum_two_mul_sub {ι : Type*} (s : Finset ι) (w g h : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * g i ^ 2) - (∑ i ∈ s, w i * h i ^ 2)
      ≤ 2 * (∑ i ∈ s, w i * g i * (g i - h i)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hwi := hw i hi
  have hsq : 0 ≤ w i * (g i - h i) ^ 2 := mul_nonneg hwi (sq_nonneg _)
  nlinarith [hsq]

/-- 等价的"下降"形式：`Σ w_i g_i² − Σ w_i h_i² ≤ 2Σ w_i g_i(g_i−h_i)`。 -/
theorem sum_sq_diff_le {ι : Type*} (s : Finset ι) (w g h : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (g i ^ 2 - h i ^ 2)) ≤ 2 * ∑ i ∈ s, w i * g i * (g i - h i) := by
  have hmain := sum_two_mul_sub s w g h hw
  rw [← Finset.sum_sub_distrib] at hmain
  have hcongr : (∑ i ∈ s, w i * (g i ^ 2 - h i ^ 2))
      = ∑ i ∈ s, (w i * g i ^ 2 - w i * h i ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcongr]
  exact hmain

end FVMNew
