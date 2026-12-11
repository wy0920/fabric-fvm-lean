import FVMNew.H3Endpoint

/-!
# `section_4_lean_4.md` · Module 4.2 / H3(1)：`w·δ_tb·v` 项

md 第 278 行：`|w^{k−1}(δ_t b^{k−1/2})v^k| ≤ 𝓗^k + C(Δx²+Δt)²`。

先给可证的逐点/求和部分：`|w·b·v| ≤ w_max·B_1·D·|v|`，
时间累加后由 `ΔtΣ|v^k|` 与 `𝓗`/`𝓔₀` 的 Young 吸收（后者依赖具体能量定义，留待下一步）。
-/

noncomputable section

namespace FVMNew

/-- **H3(1) `δ_tb` 项（逐点）**：`|w·b·v| ≤ w_max·B_1·D·|v|`（`0 ≤ w ≤ w_max`、`|b| ≤ B_1D`、`D ≥ 0`）。 -/
theorem h3_bterm_point {w b v Wmax B1 D : ℝ} (hW : 0 ≤ w) (hWmax : w ≤ Wmax)
    (hB1 : 0 ≤ B1) (hD : 0 ≤ D) (hb : |b| ≤ B1 * D) :
    |w * b * v| ≤ Wmax * B1 * D * |v| := by
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hB1D : 0 ≤ B1 * D := mul_nonneg hB1 hD
  have h1 : |w * b| = w * |b| := by rw [abs_mul, abs_of_nonneg hW]
  rw [abs_mul, h1]
  have h2 : w * |b| ≤ Wmax * (B1 * D) := by
    calc w * |b| ≤ Wmax * |b| := by
          exact mul_le_mul_of_nonneg_right hWmax hb0
      _ ≤ Wmax * (B1 * D) := by
          exact mul_le_mul_of_nonneg_left hb (le_trans hW hWmax)
  calc w * |b| * |v| = (w * |b|) * |v| := by ring
    _ ≤ (Wmax * (B1 * D)) * |v| := mul_le_mul_of_nonneg_right h2 (abs_nonneg v)
    _ = Wmax * B1 * D * |v| := by ring

/-- **H3(1) `δ_tb` 项（求和）**：`|Σ_i w_i b_i v_i| ≤ w_max·B_1·D·Σ_i|v_i|`。 -/
theorem h3_bterm_sum {ι : Type*} (s : Finset ι) (w b v : ι → ℝ) {Wmax B1 D : ℝ}
    (hW : ∀ i ∈ s, 0 ≤ w i) (hWmax : ∀ i ∈ s, w i ≤ Wmax)
    (hB1 : 0 ≤ B1) (hD : 0 ≤ D) (hb : ∀ i ∈ s, |b i| ≤ B1 * D) :
    |∑ i ∈ s, w i * b i * v i| ≤ Wmax * B1 * D * (∑ i ∈ s, |v i|) := by
  have h1 : |∑ i ∈ s, w i * b i * v i| ≤ ∑ i ∈ s, |w i * b i * v i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ i ∈ s, |w i * b i * v i|) ≤ ∑ i ∈ s, Wmax * B1 * D * |v i| :=
    Finset.sum_le_sum (fun i hi =>
      h3_bterm_point (hW i hi) (hWmax i hi) hB1 hD (hb i hi))
  have h3 : (∑ i ∈ s, Wmax * B1 * D * |v i|) = Wmax * B1 * D * (∑ i ∈ s, |v i|) := by
    rw [Finset.mul_sum]
  linarith [h1, h2, h3.le, h3.ge]

end FVMNew
