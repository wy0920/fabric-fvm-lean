import FVMNew.SobolevFull

/-!
# `section_4_lean_4.md` · Module 4.2 / H3(2)：Neumann 端点项

md 第 282 行：Neumann 情形（`v ∈ {ζ_0, ζ_M}`、`w ≡ 1`）的端点项

`|b^m v^{m+1}| ≤ (ε/2)𝓗^{m+1} + C(ε)(Δx²+Δt)²`。

代数内核：`|b| ≤ B_0D`、`v² ≤ c·𝓗`，Young 取 `α = ε/(2c)`：

`|b·v| ≤ B_0D|v| ≤ (ε/(2c))v² + (B_0D)²·c/(2ε) ≤ (ε/2)𝓗 + cB_0²D²/(2ε)`。
-/

noncomputable section

namespace FVMNew

/-- **H3(2) 端点项**。 -/
theorem h3_neumann_endpoint {b v B0 D H eps c : ℝ}
    (hB0 : 0 ≤ B0) (hD : 0 ≤ D) (heps : 0 < eps) (hc : 0 < c) (hH : 0 ≤ H)
    (hb : |b| ≤ B0 * D) (hv : v ^ 2 ≤ c * H) :
    |b * v| ≤ eps / 2 * H + c * (B0 * D) ^ 2 / (2 * eps) := by
  have hB0D : 0 ≤ B0 * D := mul_nonneg hB0 hD
  have h1 : |b * v| ≤ (B0 * D) * |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg v)
  -- Young，`α = ε/(2c)`
  have hα : 0 < eps / (2 * c) := by positivity
  have hy := abs_mul_le_young (q := v) (R := B0 * D) hα
  have habs : abs (v * (B0 * D)) = |v| * (B0 * D) := by
    rw [abs_mul, abs_of_nonneg hB0D]
  rw [habs] at hy
  have hcomm : (B0 * D) * |v| = |v| * (B0 * D) := by ring
  have hq : |v| ^ 2 = v ^ 2 := sq_abs v
  have hval : (B0 * D) ^ 2 / (4 * (eps / (2 * c))) = c * (B0 * D) ^ 2 / (2 * eps) := by
    have hcne : c ≠ 0 := ne_of_gt hc
    have hene : eps ≠ 0 := ne_of_gt heps
    field_simp
    ring
  -- `(ε/(2c))v² ≤ (ε/2)𝓗`
  have hαq : eps / (2 * c) * v ^ 2 ≤ eps / 2 * H := by
    have step : eps / (2 * c) * v ^ 2 ≤ eps / (2 * c) * (c * H) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have heq : eps / (2 * c) * (c * H) = eps / 2 * H := by
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp
    linarith [step, heq.le, heq.ge]
  have hq' : eps / (2 * c) * |v| ^ 2 = eps / (2 * c) * v ^ 2 := by rw [hq]
  linarith [h1, hy, hcomm.le, hcomm.ge, hval.le, hval.ge, hαq, hq'.le, hq'.ge]

end FVMNew
