import FVMNew.SobolevInterp

/-!
# `section_4_lean_4.md` · Module 2.2 / Lemma 1(b)(c)：任意两点间的界（第 1 步）

论文 `lm:Sobolev`(c) 的第 1 步：任意两点 `j,k` 满足

`|v_j − v_k| ≤ √L·‖δ_xv‖`

本文件先给一个不含 `√` 的粗版（常数差 2 倍，后续被 `ε` 吸收）：

`|v_j − v_k| ≤ 2·Σ_{i<M}|v_{i+1} − v_i|`。

路线：`v_j − v_0 = Σ_{i<j}(v_{i+1}−v_i)`（`Finset.sum_range_sub`），
再用三角不等式与 `range j ⊆ range M`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **任意两点的界**：`|v_j − v_k| ≤ 2Σ_{i<M}|v_{i+1}−v_i|`（`j,k ≤ M`）。 -/
theorem two_point_bound {M : ℕ} {v : Grid} {j k : ℕ} (hj : j ≤ M) (hk : k ≤ M) :
    |v j - v k| ≤ 2 * (∑ i ∈ Finset.range M, |v (i + 1) - v i|) := by
  -- 单点误差：`|v_j − v_0| ≤ Σ_{i<M}|Δ_i|`
  have hsingle : ∀ j, j ≤ M → |v j - v 0| ≤ ∑ i ∈ Finset.range M, |v (i + 1) - v i| := by
    intro j hj
    have htel : v j - v 0 = ∑ i ∈ Finset.range j, (v (i + 1) - v i) := by
      have h := Finset.sum_range_sub v j
      linarith [h]
    rw [htel]
    calc |∑ i ∈ Finset.range j, (v (i + 1) - v i)|
        ≤ ∑ i ∈ Finset.range j, |v (i + 1) - v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range M, |v (i + 1) - v i| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hj)
          · intro x _ _
            exact abs_nonneg _
  have hj' := hsingle j hj
  have hk' := hsingle k hk
  have htri : |v j - v k| ≤ |v j - v 0| + |v 0 - v k| := by
    have h : v j - v k = (v j - v 0) + (v 0 - v k) := by ring
    rw [h]
    exact abs_add_le _ _
  have hsym : |v 0 - v k| = |v k - v 0| := by rw [abs_sub_comm]
  rw [hsym] at htri
  linarith [htri, hj', hk']

end FVMNew
