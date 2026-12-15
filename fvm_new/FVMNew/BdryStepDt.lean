import FVMNew.GradTime

/-!
# Stage D2e′ 步 2e：边界行的能量步（与内点 `sbp_diff2` 的边界面项合并）

`wMac M dx 0 = wMac M dx M = Δx/2`，故边界行的 `(2/Δx)` 系数与权相乘为 1：

* 温度/水蒸气边界行含 `(2/Δx)(K δ_x z − z/R) v`（或右端 `(2/Δx)(−z/R − K δ_x z) v`），
  与内点 `sbp_diff2` 的边界面项 `∓K δ_x z·v` 相加，**K δ_x z 项抵消**，只剩 Robin 项
  `−(1/R) z v`（即 `J_2` 里的 `−(μ_{T,0}/R_{t0}) e_0^{k+1} δ_t e_0^{k+1/2}` 型项，因 `v = μ_T δ_t e`）。
* 自由液态水边界行只有 `±(2/Δx) D_w δ_x ζ·v`，与面项相加后**完全抵消**（Neumann 型边界）。

本文件给出这些组合恒等式。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 左端点权：`wMac M dx 0 = Δx/2`。 -/
theorem wMac_zero (M : ℕ) (dx : ℝ) : wMac M dx 0 = dx / 2 := by
  unfold wMac
  simp

/-- 右端点权：`wMac M dx M = Δx/2`。 -/
theorem wMac_last (M : ℕ) (dx : ℝ) : wMac M dx M = dx / 2 := by
  unfold wMac
  simp

/-- **左边界合并（有 Robin 项）**：`w_0 (2/Δx)(K x − x/R) v − K x v = −(1/R) x v`。 -/
theorem b0_combine {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K x v R : ℝ) :
    wMac M dx 0 * (2 / dx) * (K * x - x / R) * v - K * x * v = - (1 / R) * x * v := by
  rw [wMac_zero]
  field_simp
  ring

/-- **右边界合并（有 Robin 项）**：`w_M (2/Δx)(−x/R − K y) v + K y v = −(1/R) x v`。 -/
theorem bM_combine {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K x y v R : ℝ) :
    wMac M dx M * (2 / dx) * (-(x / R) - K * y) * v + K * y * v = - (1 / R) * x * v := by
  rw [wMac_last]
  field_simp
  ring

/-- **左边界合并（Neumann 型，`W` 行）**：`w_0 (2/Δx)(K x) v − K x v = 0`。 -/
theorem b0_combine_N {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K x v : ℝ) :
    wMac M dx 0 * (2 / dx) * (K * x) * v - K * x * v = 0 := by
  rw [wMac_zero]
  field_simp
  ring

/-- **右边界合并（Neumann 型，`W` 行）**：`w_M (2/Δx)(−K y) v + K y v = 0`。 -/
theorem bM_combine_N {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K y v : ℝ) :
    wMac M dx M * (2 / dx) * (-(K * y)) * v + K * y * v = 0 := by
  rw [wMac_last]
  field_simp
  ring

end FVMNew
