import FVMNew.J5Gamma

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_5`：储存权误差的径向均值界

md 第 265 行：`|C_f(x_j,t_k) − C_{f,j}^k| ≤ (√2/R_f)‖η_j‖_r + c_{\mathrm{avg}}Δr²`。

其中第一项来自
`C_f − C_f^h = (2/R_f²)Σ_i w_{r,i}η_i`，由加权 C–S（`weighted_cs_abs`）与
`Σw = R_f²/2`（`wR_sum`）得 `|(2/R_f²)Σ_i w_iη_i| ≤ (√2/R_f)‖η‖_r`；
第二项是求积误差 `c_{\mathrm{avg}}Δr²`（`lean_4.md` 的 Lemma 2.3）。
-/

noncomputable section

namespace FVMNew

/-- **径向均值的误差界**：`S² ≤ (R_f²/2)n²` ⟹ `|(2/R_f²)S| ≤ (√2/R_f)n`。 -/
theorem cf_mean_error {Rf S n : ℝ} (hRf : 0 < Rf) (hn : 0 ≤ n)
    (hS2 : S ^ 2 ≤ Rf ^ 2 / 2 * n ^ 2) :
    |2 / Rf ^ 2 * S| ≤ Real.sqrt 2 / Rf * n := by
  have h1 := weighted_sum_bound hRf hn hS2
  have h2pos : (0 : ℝ) < 2 / Rf ^ 2 := by positivity
  rw [abs_mul, abs_of_pos h2pos]
  have h3 : 2 / Rf ^ 2 * (Rf / Real.sqrt 2 * n) = Real.sqrt 2 / Rf * n := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hRf0 : Rf ≠ 0 := ne_of_gt hRf
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hs]
  have h4 : 2 / Rf ^ 2 * |S| ≤ 2 / Rf ^ 2 * (Rf / Real.sqrt 2 * n) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt h2pos)
  linarith [h4, h3.le, h3.ge]

/-- **`J_5`（储存权误差）**：均值误差 + 求积误差。 -/
theorem cf_storage_error {Rf n cavg dr A B : ℝ} (hRf : 0 < Rf) (hn : 0 ≤ n)
    (hcavg : 0 ≤ cavg) (hA2 : A ^ 2 ≤ Rf ^ 2 / 2 * n ^ 2) (hB : |B| ≤ cavg * dr ^ 2) :
    |2 / Rf ^ 2 * A + B| ≤ Real.sqrt 2 / Rf * n + cavg * dr ^ 2 := by
  have h1 := cf_mean_error hRf hn hA2
  calc |2 / Rf ^ 2 * A + B| ≤ |2 / Rf ^ 2 * A| + |B| := abs_add_le _ _
    _ ≤ Real.sqrt 2 / Rf * n + cavg * dr ^ 2 := by linarith [h1, hB]

end FVMNew
