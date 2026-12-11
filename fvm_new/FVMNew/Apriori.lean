import FVMNew.ModelAndScheme

/-!
# `section_4_lean_4.md` · Module 2.3：Lemma 2 的先验界（(a)(b) 版本）

论文 `lm:apriori`：由归纳假设 `eq:main_H1_bound`（`‖e‖_{H1}² ≤ s_0²`）推出
`‖e‖_∞ ≤ sqrt(1+L^{-1})s_0`、`‖δ_xe‖_∞ ≤ s_0/sqrt(Δx)`。

本文件用已证的 Sobolev (a)(b) 给出对应的（略粗但等价阶）版本：

* `linf_sq_le`：`(e j)² ≤ (2/Δx)·s_0²`（对应 `‖e‖_∞ ≤ sqrt(2/Δx)s_0`）；
* `slope_sq_le`：`((e_{j+1}−e_j)/Δx)² ≤ (1/Δx)·s_0²`。

要得到论文的 `sqrt(1+L^{-1})` 常数需要 Sobolev (c) 的插值不等式（下一步）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `s_0 := sqrt(E_0)(Δx² + Δt + Δr²)`（md 第 67 行）。 -/
def preS0 (E0 dx dt dr : ℝ) : ℝ := Real.sqrt E0 * (dx ^ 2 + dt + dr ^ 2)

/-- **Lemma 2（L∞ 部分，(a) 常数）**：由 `‖e‖² ≤ s_0²` 得 `(e j)² ≤ (2/Δx)s_0²`。 -/
theorem lemma2_linf {M : ℕ} {dx s0v : ℝ} (hdx : 0 < dx) {e : Grid}
    (hH1 : l2sq M dx e ≤ s0v ^ 2) :
    ∀ j, j ≤ M → (e j) ^ 2 ≤ 2 / dx * s0v ^ 2 := by
  intro j hj
  have h1 := sobolev_linf (M := M) hdx (v := e) (j := j) hj
  have h2 : 2 / dx * l2sq M dx e ≤ 2 / dx * s0v ^ 2 := by
    have : (0 : ℝ) < 2 / dx := by positivity
    exact mul_le_mul_of_nonneg_left hH1 (le_of_lt this)
  linarith

/-- **Lemma 2（斜率部分）**：由 `‖δ_xe‖² ≤ s_0²` 得 `((e_{j+1}−e_j)/Δx)² ≤ (1/Δx)s_0²`。 -/
theorem lemma2_slope {M : ℕ} {dx s0v : ℝ} (hdx : 0 < dx) {e : Grid}
    (hH1 : slopeSq M dx e ≤ s0v ^ 2) :
    ∀ j, j < M → ((e (j + 1) - e j) / dx) ^ 2 ≤ 1 / dx * s0v ^ 2 := by
  intro j hj
  have h1 := sobolev_slope (M := M) hdx (v := e) (j := j) hj
  have h2 : 1 / dx * slopeSq M dx e ≤ 1 / dx * s0v ^ 2 := by
    have : (0 : ℝ) < 1 / dx := by positivity
    exact mul_le_mul_of_nonneg_left hH1 (le_of_lt this)
  linarith

/-- **步长条件 ⇒ 斜率界 ≤ 1**：若 `s_0/sqrt(Δx) ≤ 1` 且 `‖δ_xe‖² ≤ s_0²`，则 `|δ_xe| ≤ 1`。 -/
theorem lemma2_slope_le_one {M : ℕ} {dx s0v : ℝ} (hdx : 0 < dx) {e : Grid}
    (hH1 : slopeSq M dx e ≤ s0v ^ 2) (hs : s0v ^ 2 / dx ≤ 1) :
    ∀ j, j < M → ((e (j + 1) - e j) / dx) ^ 2 ≤ 1 := by
  intro j hj
  have h1 := lemma2_slope hdx (e := e) hH1 j hj
  have h2 : 1 / dx * s0v ^ 2 = s0v ^ 2 / dx := by ring
  rw [h2] at h1
  linarith

end FVMNew
