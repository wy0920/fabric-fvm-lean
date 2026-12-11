import FVMNew.H3Sum

/-!
# `section_4_lean_4.md` · Module 4.2 / `J_6`：四个端点项的预算合并

md 第 292–296 行：四个端点项各分配 `ε/4·𝓗^{m+1}`，合计 `ε·𝓗^{m+1}`。

本文件给出这条纯算术合并。
-/

noncomputable section

namespace FVMNew

/-- **`J_6` 端点预算合并**：四项各 `≤ (ε/4)𝓗 + C_iD` ⟹ 合计 `≤ ε𝓗 + (ΣC_i)D`。 -/
theorem j6_combine {H D eps C1 C2 C3 C4 S1 S2 S3 S4 : ℝ}
    (h1 : |S1| ≤ eps / 4 * H + C1 * D) (h2 : |S2| ≤ eps / 4 * H + C2 * D)
    (h3 : |S3| ≤ eps / 4 * H + C3 * D) (h4 : |S4| ≤ eps / 4 * H + C4 * D) :
    |S1 + S2 + S3 + S4| ≤ eps * H + (C1 + C2 + C3 + C4) * D := by
  have htri : |S1 + S2 + S3 + S4| ≤ |S1| + |S2| + |S3| + |S4| := by
    have a : |S1 + S2| ≤ |S1| + |S2| := abs_add_le _ _
    have b : |S1 + S2 + S3| ≤ |S1 + S2| + |S3| := abs_add_le _ _
    have c : |S1 + S2 + S3 + S4| ≤ |S1 + S2 + S3| + |S4| := abs_add_le _ _
    have n1 := abs_nonneg S1
    have n2 := abs_nonneg S2
    have n3 := abs_nonneg S3
    have n4 := abs_nonneg S4
    linarith
  linarith [htri, h1, h2, h3, h4]

/-- **`J_6` 端点预算（`ε/4 × 4 = ε` 的形式）**：四项都是同一个 `ε/4·𝓗` 时。 -/
theorem j6_combine_uniform {H D eps C S1 S2 S3 S4 : ℝ}
    (h1 : |S1| ≤ eps / 4 * H + C * D) (h2 : |S2| ≤ eps / 4 * H + C * D)
    (h3 : |S3| ≤ eps / 4 * H + C * D) (h4 : |S4| ≤ eps / 4 * H + C * D) :
    |S1 + S2 + S3 + S4| ≤ eps * H + 4 * C * D := by
  have h := j6_combine h1 h2 h3 h4
  linarith [h]

end FVMNew
