import FVMNew.DiffSBP
import FVMNew.ErrorEq2

/-!
# Stage D2e-3：测试后的误差方程（模板：`W_int` 行）

把 `error_eq_W_int`（每个内部节点 `1 ≤ j ≤ M−1`）乘以权 `wMac_j · ζ^{k+1}_j` 并求和：

`Σ_{j∈Ico 1 M} w_j ζ^{k+1}_j · [ρ(1−ε)δ_t ζ_j]`
`  = Σ_{j∈Ico 1 M} w_j ζ^{k+1}_j · [diffDiv + (−divX·Δ) + gamCEerr + RT_j]`。

这是能量恒等式的"测试"步骤；下一步用 `l2sq_dt_ge`（时间项）与 `sbp_diff`（空间项）
把它化成能量的增量不等式。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **D2e-3（`W_int` 行模板）**：加权测试后误差方程的求和形式。 -/
theorem test_W_int {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
        * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j))
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            + gamCEerr co k j Tex T Caex Ca + RT j) := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 (by omega)]

end FVMNew
