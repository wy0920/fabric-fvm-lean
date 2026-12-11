import FVMNew.H3BTerm

/-!
# `section_4_lean_4.md` · Module 4.2 / `J_6`：`√` 型 Young 吸收

md 第 293 行：`−⟨G_T^m, δ_xe^{m+1}⟩_{1/2} ≤ (ε/4)𝓗^{m+1} + C(ε)(…)`。

代数内核：`a·√H ≤ (ε/4)H + a²/ε`。做法：
1. 先证多项式形式（把 `√H` 换成满足 `s² = H` 的抽象 `s`，并乘 `ε` 清分母）：
   `ε·(a·s) ≤ ε²H/4 + a²`（由 `(εs/2 − a)² ≥ 0`）；
2. 再除以 `ε > 0`。
-/

noncomputable section

namespace FVMNew

/-- **`√` 型 Young（多项式形式）**：`s² = H`、`ε > 0` ⟹ `a·s ≤ (ε/4)H + a²/ε`。 -/
theorem young_sqrt {a eps s H : ℝ} (heps : 0 < eps) (hs : s ^ 2 = H) :
    a * s ≤ eps / 4 * H + a ^ 2 / eps := by
  have hepsne : eps ≠ 0 := ne_of_gt heps
  have key : eps * (a * s) ≤ eps ^ 2 / 4 * H + a ^ 2 := by
    have h := sq_nonneg (eps * s / 2 - a)
    nlinarith [h, hs]
  have hdiv : eps * (a * s) / eps ≤ (eps ^ 2 / 4 * H + a ^ 2) / eps :=
    div_le_div_of_nonneg_right key (le_of_lt heps)
  have hL : eps * (a * s) / eps = a * s := by field_simp
  rw [hL] at hdiv
  have hrhs : (eps ^ 2 / 4 * H + a ^ 2) / eps = eps / 4 * H + a ^ 2 / eps := by
    field_simp
  linarith [hdiv, hrhs.le, hrhs.ge]

/-- **`√` 型 Young（实数形式）**：`a·√H ≤ (ε/4)H + a²/ε`（`ε > 0`、`H ≥ 0`）。 -/
theorem young_sqrt_real {a eps H : ℝ} (heps : 0 < eps) (hH : 0 ≤ H) :
    a * Real.sqrt H ≤ eps / 4 * H + a ^ 2 / eps :=
  young_sqrt heps (Real.sq_sqrt hH)

/-- **`J_6` 端点项**：`|S| ≤ a√H` ⟹ `|S| ≤ (ε/4)H + a²/ε`。 -/
theorem j6_endpoint {S a eps H : ℝ} (heps : 0 < eps) (hH : 0 ≤ H)
    (hS : |S| ≤ a * Real.sqrt H) :
    |S| ≤ eps / 4 * H + a ^ 2 / eps :=
  le_trans hS (young_sqrt_real heps hH)

end FVMNew
