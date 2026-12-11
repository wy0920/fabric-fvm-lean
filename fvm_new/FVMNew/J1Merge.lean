import FVMNew.J6Combine

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_1`：最终合并（无常数重排的最小形式）

`eq:est_J1` 的实质是两条吸收的**并置**：

`|q̂·R_b| + (2/R_f²)n₂n₁ ≤ [ (1/(4R_f²))(n₁²+n₂²) + 4C_b(S²+D²) ] + [ n₁² + n₂²/R_f⁴ ]`，

其中第一个方括号由 `(1/16)q̂² + 4R_b²` 得到，第二个由 Young 得到。
md 的 `E_c(ε)` 只是把这些系数合并记号的写法。
-/

noncomputable section

namespace FVMNew

/-- **`J_1` 最终合并**。 -/
theorem est_J1 {q Rb n1 n2 Rf Cb S D : ℝ}
    (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (hq : |q * Rb| ≤ 1 / 16 * q ^ 2 + 4 * Rb ^ 2)
    (hq2 : q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb2 : Rb ^ 2 ≤ Cb * (S ^ 2 + D ^ 2)) :
    |q * Rb| + 2 / Rf ^ 2 * (n2 * n1)
      ≤ (1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2))
        + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4) := by
  have hRf2 : 0 < Rf ^ 2 := by positivity
  -- (1) `(1/16)q̂² ≤ (1/(4R_f²))(n₁²+n₂²)`
  have hA1 : 1 / 16 * q ^ 2 ≤ 1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) := by
    have hstep : 1 / 16 * q ^ 2 ≤ 1 / 16 * (4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2)) :=
      mul_le_mul_of_nonneg_left hq2 (by norm_num)
    have heq : 1 / 16 * (4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
        = 1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) := by
      field_simp
      ring
    linarith [hstep, heq.le, heq.ge]
  -- (2) `4R_b² ≤ 4C_b(S²+D²)`
  have hA2 : 4 * Rb ^ 2 ≤ 4 * Cb * (S ^ 2 + D ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hRb2 (by norm_num : (0 : ℝ) ≤ 4)
    linarith [h]
  -- (3) `|q̂R_b|` 的两项吸收
  have hA : |q * Rb| ≤ 1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2) := by
    linarith [hq, hA1, hA2]
  -- (4) Young
  have hB : 2 / Rf ^ 2 * (n2 * n1) ≤ n1 ^ 2 + n2 ^ 2 / Rf ^ 4 := by
    have h := sq_nonneg (n1 - n2 / Rf ^ 2)
    have hRf2ne : Rf ^ 2 ≠ 0 := ne_of_gt hRf2
    field_simp at h ⊢
    nlinarith [h]
  linarith [hA, hB]

end FVMNew
