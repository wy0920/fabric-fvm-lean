import FVMNew.H3Neumann

/-!
# `section_4_lean_4.md` · Module 4.2 / H3(1)：`δ_tw` 项

md 第 277 行：`|(δ_t w^{k−1/2})b^k v^k| ≤ ε_{dt}𝓣^{k−1/2} + 𝓗^k + C(ε_{dt})(Δx²+Δt)²`。

代数内核：`|w| ≤ W`、`|b| ≤ B_0D`、`v² ≤ C·𝓗`，Young 取 `α = 1/C`：

`|w·b·v| ≤ (W B_0D)|v| ≤ v²/C + C(WB_0D)²/4 ≤ 𝓗 + C(WB_0D)²/4`。
-/

noncomputable section

namespace FVMNew

/-- **H3(1) `δ_tw` 项（代数内核）**。 -/
theorem h3_dtw {w b v W B0 D C H : ℝ}
    (hB0 : 0 ≤ B0) (hD : 0 ≤ D) (hW : 0 ≤ W) (hC : 0 < C) (hH : 0 ≤ H)
    (hb : |b| ≤ B0 * D) (hw : |w| ≤ W) (hv : v ^ 2 ≤ C * H) :
    |w * b * v| ≤ H + C * (W * B0 * D) ^ 2 / 4 := by
  have hB0D : 0 ≤ B0 * D := mul_nonneg hB0 hD
  have hWBD : 0 ≤ W * (B0 * D) := mul_nonneg hW hB0D
  -- 第一步：`|w b v| ≤ (W B₀D)|v|`
  have hstep : |w * b * v| ≤ (W * (B0 * D)) * |v| := by
    have e1 : |w * b * v| = |w * b| * |v| := abs_mul _ _
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg v)
    rw [abs_mul]
    calc |w| * |b| ≤ W * |b| := mul_le_mul_of_nonneg_right hw (abs_nonneg b)
      _ ≤ W * (B0 * D) := mul_le_mul_of_nonneg_left hb (le_trans (abs_nonneg w) hw)
  -- 第二步：Young，`α = 1/C`
  have hα : 0 < 1 / C := by positivity
  have hy := abs_mul_le_young (q := v) (R := W * (B0 * D)) hα
  have habs : abs (v * (W * (B0 * D))) = |v| * (W * (B0 * D)) := by
    rw [abs_mul, abs_of_nonneg hWBD]
  rw [habs] at hy
  have hcomm : (W * (B0 * D)) * |v| = |v| * (W * (B0 * D)) := by ring
  have hq : |v| ^ 2 = v ^ 2 := sq_abs v
  have hval : (W * (B0 * D)) ^ 2 / (4 * (1 / C)) = C * (W * B0 * D) ^ 2 / 4 := by
    have hCne : C ≠ 0 := ne_of_gt hC
    field_simp
  have hαq : 1 / C * |v| ^ 2 ≤ H := by
    rw [hq]
    have step : 1 / C * v ^ 2 ≤ 1 / C * (C * H) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have heq : 1 / C * (C * H) = H := by
      have hCne : C ≠ 0 := ne_of_gt hC
      field_simp
    linarith [step, heq.le, heq.ge]
  have hαq' : 1 / C * |v| ^ 2 = 1 / C * v ^ 2 := by rw [hq]
  linarith [hstep, hy, hcomm.le, hcomm.ge, hval.le, hval.ge, hαq, hαq'.le, hαq'.ge]

end FVMNew
