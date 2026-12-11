import FVMNew.BasicDefs

/-!
# `section_4_lean_4.md` · Module 2.2（Lemma 1(b)）：离散 Sobolev / 逆不等式

按 md §1.2 的宏观梯形权 `ω_0 = ω_M = Δx/2`、`ω_j = Δx` 定义离散 `L²` 范数，

`‖v‖² = Σ_j ω_j v_j²`、`‖δ_xv‖² = Δx Σ_{j=0}^{M-1} ((v_{j+1} − v_j)/Δx)²`，

并证明论文 `lm:Sobolev`(b) 的三条：

* (a) `|v_j| ≤ sqrt(2/Δx)·‖v‖`；
* (b) `|(δ_xv)_{j+1/2}| ≤ Δx^{-1/2}·‖δ_xv‖`。

（(c) 的插值不等式留待下一步：它需要 `‖v‖_∞² ≤ ε‖δ_xv‖² + (1/ε+1/L)‖v‖²` 的
离散 Nirenberg 论证。）
-/

noncomputable section

open FVM

namespace FVMNew

/-- 宏观梯形权：`ω_0 = ω_M = Δx/2`，其余 `Δx`。 -/
def wMac (M : ℕ) (dx : ℝ) (j : ℕ) : ℝ :=
  if j = 0 ∨ j = M then dx / 2 else dx

/-- 离散 `L²` 范数平方（梯形权）。 -/
def l2sq (M : ℕ) (dx : ℝ) (v : Grid) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), wMac M dx j * v j ^ 2

/-- 离散斜率范数平方：`‖δ_xv‖² = Δx Σ_{j<M} ((v_{j+1}−v_j)/Δx)²`。 -/
def slopeSq (M : ℕ) (dx : ℝ) (v : Grid) : ℝ :=
  ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 / dx

theorem wMac_ge {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (j : ℕ) :
    dx / 2 ≤ wMac M dx j := by
  unfold wMac
  split <;> linarith

/-- **Lemma 1(b)(a)**：`|v_j|² ≤ (2/Δx)‖v‖²`，即 `‖v‖_∞ ≤ sqrt(2/Δx)‖v‖`。 -/
theorem sobolev_linf {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {v : Grid} {j : ℕ} (hj : j ≤ M) :
    v j ^ 2 ≤ 2 / dx * l2sq M dx v := by
  have hnonneg : ∀ i ∈ Finset.range (M + 1), 0 ≤ wMac M dx i * v i ^ 2 := by
    intro i _
    have := wMac_ge (M := M) hdx i
    nlinarith [sq_nonneg (v i)]
  have hjmem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : wMac M dx j * v j ^ 2 ≤ l2sq M dx v :=
    Finset.single_le_sum hnonneg hjmem
  have hge := wMac_ge (M := M) hdx j
  have hstep : dx / 2 * v j ^ 2 ≤ l2sq M dx v :=
    le_trans (by nlinarith [sq_nonneg (v j)]) hsingle
  have hsq : 0 ≤ v j ^ 2 := sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hdx]
  nlinarith [hstep, hsq]

/-- **Lemma 1(b)(b)**：`|(v_{j+1}−v_j)/Δx|² ≤ (1/Δx)‖δ_xv‖²`，即
`‖δ_xv‖_∞ ≤ Δx^{-1/2}‖δ_xv‖`。 -/
theorem sobolev_slope {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {v : Grid} {j : ℕ} (hj : j < M) :
    ((v (j + 1) - v j) / dx) ^ 2 ≤ 1 / dx * slopeSq M dx v := by
  have hnonneg : ∀ i ∈ Finset.range M, 0 ≤ (v (i + 1) - v i) ^ 2 / dx := by
    intro i _
    positivity
  have hjmem : j ∈ Finset.range M := Finset.mem_range.mpr hj
  have hsingle : (v (j + 1) - v j) ^ 2 / dx ≤ slopeSq M dx v :=
    Finset.single_le_sum hnonneg hjmem
  -- `(d/dx)² = d²/dx²`，而 `d²/dx ≤ ‖δ‖²` ⇒ `d²/dx² ≤ ‖δ‖²/dx`
  have hkey : ((v (j + 1) - v j) / dx) ^ 2 = (v (j + 1) - v j) ^ 2 / dx / dx := by
    field_simp <;> ring
  rw [hkey]
  have hrw : (1 : ℝ) / dx * slopeSq M dx v = slopeSq M dx v / dx := by ring
  rw [hrw]
  exact div_le_div_of_nonneg_right hsingle (le_of_lt hdx)

end FVMNew
