import FVMNew.Apriori

/-!
# `section_4_lean_4.md` · Module 2.1：宏观半单元分部求和恒等式 `eq:sbp_macro`

md 第 82–91 行：对界面网格函数 `v = {v_{j+1/2}}` 与节点网格函数 `z = {z_j}`，

`v_{1/2}z_0 + Δx Σ_{j=1}^{M−1}(δ_x̄v_j)z_j − v_{M−1/2}z_M = −Δx Σ_{j=0}^{M−1} v_{j+1/2}δ_xz_{j+1/2}`。

本文件用 `v j ↔ v_{j+1/2}`、`z j ↔ z_j`，并把左端的 `Δx` 与 `δ_x̄` 的分母约去，
给出等价的整数形式（`Icc` 平移后写成 `range (M−1)`）：

`v_0z_0 + Σ_{j<M−1}(v_{j+1}−v_j)z_{j+1} − v_{M−1}z_M = −Σ_{j<M} v_j(z_{j+1}−z_j)`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`eq:sbp_macro`（宏观半单元分部求和）**。 -/
theorem sbp_macro {M : ℕ} (v : ℕ → ℝ) (z : Grid) (hM : 1 ≤ M) :
    v 0 * z 0 + (∑ j ∈ Finset.range (M - 1), (v (j + 1) - v j) * z (j + 1))
        - v (M - 1) * z M
      = -∑ j ∈ Finset.range M, v j * (z (j + 1) - z j) := by
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
  -- `S`：首项拆分
  have hS : (∑ j ∈ Finset.range M, v j * z j)
      = v 0 * z 0 + ∑ j ∈ Finset.range (M - 1), v (j + 1) * z (j + 1) := by
    conv_lhs => rw [← hM1]
    rw [Finset.sum_range_succ']
    ring
  -- `T`：末项拆分
  have hT : (∑ j ∈ Finset.range M, v j * z (j + 1))
      = (∑ j ∈ Finset.range (M - 1), v j * z (j + 1)) + v (M - 1) * z M := by
    conv_lhs => rw [← hM1]
    rw [Finset.sum_range_succ, hM1]
  -- 左端求和拆分
  have hsplit : (∑ j ∈ Finset.range (M - 1), (v (j + 1) - v j) * z (j + 1))
      = (∑ j ∈ Finset.range (M - 1), v (j + 1) * z (j + 1))
        - (∑ j ∈ Finset.range (M - 1), v j * z (j + 1)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- 右端求和拆分
  have hR : (∑ j ∈ Finset.range M, v j * (z (j + 1) - z j))
      = (∑ j ∈ Finset.range M, v j * z (j + 1)) - (∑ j ∈ Finset.range M, v j * z j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hR, hS, hT]
  ring

end FVMNew
