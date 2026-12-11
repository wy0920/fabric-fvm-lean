import FVMNew.H3SBP

/-!
# `section_4_lean_4.md` · Module 4.2 / H3(1)：端点项的 Young 估计

md 第 276 行。取 `0 < w`（物理上 `w^m = μ_T^m > 0`），避免退化分支。
-/

noncomputable section

namespace FVMNew

/-- **H3(1) 端点项**。 -/
theorem h3_endpoint {w wmax b v R B0 D eps : ℝ}
    (hR : 0 < R) (heps : 0 < eps) (hD : 0 ≤ D) (hwpos : 0 < w)
    (hwmax : w ≤ wmax) (hB0 : 0 ≤ B0) (hb : |b| ≤ B0 * D) :
    |w * b * v| ≤ eps * (w / (2 * R) * v ^ 2) + R * wmax * B0 ^ 2 / (2 * eps) * D ^ 2 := by
  have hw0 : 0 ≤ w := le_of_lt hwpos
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hB0D : 0 ≤ B0 * D := mul_nonneg hB0 hD
  -- 第一步：`|w b v| ≤ (w·B₀D)·|v|`
  have hstep : |w * b * v| ≤ (w * (B0 * D)) * |v| := by
    have h1 : |w * b| = w * |b| := by rw [abs_mul, abs_of_nonneg hw0]
    rw [abs_mul, h1]
    have h2 : w * |b| ≤ w * (B0 * D) := mul_le_mul_of_nonneg_left hb hw0
    calc w * |b| * |v| = (w * |b|) * |v| := by ring
      _ ≤ (w * (B0 * D)) * |v| := mul_le_mul_of_nonneg_right h2 (abs_nonneg v)
  -- 第二步：AM–GM，`α = εw/(2R)`
  have hα : 0 < eps * w / (2 * R) := by positivity
  have hy := abs_mul_le_young (q := v) (R := w * (B0 * D)) hα
  have habs : |v * (w * (B0 * D))| = |v| * (w * (B0 * D)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw0 hB0D)]
  rw [habs] at hy
  have hcomm : (w * (B0 * D)) * |v| = |v| * (w * (B0 * D)) := by ring
  -- 第三步：剩余项的化简与放大
  have hkey : (w * (B0 * D)) ^ 2 / (4 * (eps * w / (2 * R)))
      = R * w * B0 ^ 2 / (2 * eps) * D ^ 2 := by
    have hwne : w ≠ 0 := ne_of_gt hwpos
    field_simp
    ring
  have hmono : R * w * B0 ^ 2 / (2 * eps) * D ^ 2
      ≤ R * wmax * B0 ^ 2 / (2 * eps) * D ^ 2 := by
    have hcoef : R * w * B0 ^ 2 / (2 * eps) ≤ R * wmax * B0 ^ 2 / (2 * eps) := by
      apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2 * eps)
      have h1 : R * w ≤ R * wmax := mul_le_mul_of_nonneg_left hwmax (le_of_lt hR)
      nlinarith [h1, sq_nonneg B0, hB0]
    exact mul_le_mul_of_nonneg_right hcoef hD2
  have hfinal : eps * w / (2 * R) * v ^ 2 = eps * (w / (2 * R) * v ^ 2) := by ring
  linarith [hstep, hy, hkey.le, hkey.ge, hmono, hfinal.le, hfinal.ge, hcomm.le, hcomm.ge]

end FVMNew
