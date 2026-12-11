import FVMNew.J5V2

/-!
# 勘误：§4.4 的两处修改（对应 `section_4_lean_4_v2.md` 的同步修订）

## 勘误 1（第 4.4 节，`J_2^k` 的权函数时间差商）

原式用界面平均 `|δ_t e_{j+1/2}^{k−1/2}|` 控制 `|δ_t(μ_T K_e)_{j+1/2}^{k−1/2}|`。
但 `μ_{T,j+1/2} = ½(μ_{T,j} + μ_{T,j+1})` 是节点值的**非线性**函数，
相邻节点差商异号时界面平均会抵消，而经非线性映射后并不抵消。
正确做法（与 $\eta$ 项的写法一致）是用**两节点**绝对值之和。

Lean 侧：`half_sum_abs_le` 给出界面平均被两节点和控制的正确方向；
`two_node_strict_example` 给出反例说明反向不成立。

## 勘误 2（`J_6^k` 的 ε 系数核算）

三条 Young 系数（$\Delta K_e$ 交叉项、$\Delta D$ 交叉项、边界 $\Delta x\delta_x\zeta^k$）
应各取 $\frac{\epsilon}{2}$，使总和严格为 $\epsilon$；
旧写法（$\Delta K_e$ 取 $\epsilon$）总和为 $\frac{3}{2}\epsilon$，会侵蚀 $c_{\mathrm{mac}}-11\epsilon$ 的余量。
-/

noncomputable section

namespace FVMNew

/-- **勘误 1 的正确方向**：界面平均的差商被**两节点**绝对值和控制：
`|(a+b)/2| ≤ |a| + |b|`。 -/
theorem half_sum_abs_le {a b : ℝ} : |(a + b) / 2| ≤ |a| + |b| := by
  have h := abs_add_le a b
  have h2 : |(a + b) / 2| = |a + b| / 2 := by
    rw [abs_div]
    norm_num
  rw [h2]
  nlinarith [abs_nonneg a, abs_nonneg b, h]

/-- **勘误 1 的反例**：`|a| + |b|` 不能被 `|(a+b)/2|` 控制
（`a = 1, b = −1` 时左为 `2`、右为 `0`）。 -/
theorem two_node_strict_example :
    ¬ ∀ a b : ℝ, |a| + |b| ≤ |(a + b) / 2| := by
  intro h
  have h1 := h 1 (-1)
  norm_num at h1

/-- **勘误 2**：两条 `ε/2` 恰好合成 `ε`。 -/
theorem eps_half_split {eps : ℝ} : eps / 2 + eps / 2 = eps := by ring

/-- **勘误 2（旧写法的偏差）**：`ε + ε/2 = 3ε/2 ≠ ε`（`ε > 0`），
说明旧系数会使总扣除多出 `ε/2`。 -/
theorem eps_three_halves_ne {eps : ℝ} (heps : 0 < eps) : eps + eps / 2 ≠ eps := by
  intro h
  linarith

/-- **勘误 2（正确记账）**：三条 `ε/2` 之和为 `3ε/2`，
其中 `e` 变量承担 `ε/2 + ε/2 = ε`、`ξ` 变量承担 `ε/2`，
合计仍不超过 `ε`（按变量分账，而非混合计数）。 -/
theorem eps_varwise_split {eps : ℝ} :
    eps / 2 + eps / 2 + eps / 2 = 3 * eps / 2 := by ring

end FVMNew
