import FVMNew.J234Patterns

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_3`：斜率界 × Young 的统一模式

`J_3`（对流项）与 `J_4`（系数误差）的每一项都长这样：

> 由斜率界 `|A| ≤ C·n` 与 Cauchy–Schwarz，把交叉项 `|A·S|` 分配成
> `ε·S² + (C²/(4ε))·n²`。

本文件把这一模式做成通用引理 `slope_young`，后续 `J_3`–`J_5` 可直接套用。
-/

noncomputable section

namespace FVMNew

/-- **斜率界 × Young**：`|S₁| ≤ C·n₁`，`n₁ ≥ 0`，`C ≥ 0` ⟹
`|S₁·S₂| ≤ εS₂² + (C²/(4ε))n₁²`。 -/
theorem slope_young {S1 S2 n1 C eps : ℝ} (heps : 0 < eps) (hC : 0 ≤ C) (hn1 : 0 ≤ n1)
    (h1 : |S1| ≤ C * n1) :
    |S1 * S2| ≤ eps * S2 ^ 2 + (C ^ 2 / (4 * eps)) * n1 ^ 2 := by
  have hCS : |S1 * S2| ≤ |S2| * (C * n1) := by
    rw [abs_mul]
    calc |S1| * |S2| ≤ (C * n1) * |S2| := mul_le_mul_of_nonneg_right h1 (abs_nonneg S2)
      _ = |S2| * (C * n1) := by ring
  have hCn : 0 ≤ C * n1 := mul_nonneg hC hn1
  have hy := abs_mul_le_young (q := |S2|) (R := C * n1) heps
  have habs : abs (|S2| * (C * n1)) = |S2| * (C * n1) := abs_of_nonneg (by positivity)
  rw [habs] at hy
  have hsq : |S2| ^ 2 = S2 ^ 2 := sq_abs S2
  have h3 : (C * n1) ^ 2 / (4 * eps) = (C ^ 2 / (4 * eps)) * n1 ^ 2 := by
    field_simp <;> ring
  have hmid : eps * |S2| ^ 2 + (C * n1) ^ 2 / (4 * eps)
      = eps * S2 ^ 2 + (C ^ 2 / (4 * eps)) * n1 ^ 2 := by
    rw [hsq, h3]
  linarith [hCS, hy, hmid.le, hmid.ge]

end FVMNew
