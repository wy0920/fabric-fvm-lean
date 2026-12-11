import FVMNew.TanBound

/-!
# `section_4_lean_4.md` · Module 3：单步唯一可解性（显式阈值 `Δt_sol`）

md 第 169–185 行。其代数内核是两条"阈值排斥"引理：

1. 若 `c/Δt²·E ≤ C_sol/Δt·E` 且 `Δt·C_sol < c`，则 `E = 0`（温度/水蒸气/束缚水齐零）；
2. 若 `ρ(1−ε_0)/Δt·W ≤ S²/(4D_{w,min})·W` 且 `Δt·S²/(4D_{w,min}) < ρ(1−ε_0)`，则 `W = 0`（自由液态水齐零）。

以及阈值本身

`Δt_sol := ½·min{c_min/C_sol, ρ(1−ε_0)/C_W}`，`C_W := S_{D_w}²/(4D_{w,min})`。
-/

noncomputable section

namespace FVMNew

/-- `C_W := S_{D_w}²/(4D_{w,min})`（md 第 183 行）。 -/
def CW (SDw Dwmin : ℝ) : ℝ := SDw ^ 2 / (4 * Dwmin)

/-- `Δt_sol` 的显式定义（md 第 184 行）。 -/
def dtSol (cmin Csol rho eps0 SDw Dwmin : ℝ) : ℝ :=
  1 / 2 * min (cmin / Csol) (rho * (1 - eps0) / CW SDw Dwmin)

/-- **唯一可解性内核 1**：`c/Δt²·E ≤ C/Δt·E` 且 `Δt·C < c` ⟹ `E = 0`。 -/
theorem unique_core {c C dt E : ℝ} (hdt : 0 < dt) (hE : 0 ≤ E)
    (hineq : c / dt ^ 2 * E ≤ C / dt * E) (hthr : dt * C < c) : E = 0 := by
  rcases eq_or_lt_of_le hE with h0 | hpos
  · exact h0.symm
  · exfalso
    have hdt2 : (0 : ℝ) < dt ^ 2 := by positivity
    have hclear : c * E ≤ C * dt * E := by
      have h := hineq
      field_simp at h
      linarith [h]
    nlinarith [hclear, hpos, hthr]

/-- **唯一可解性内核 2**：`a/Δt·W ≤ b·W` 且 `Δt·b < a` ⟹ `W = 0`。 -/
theorem unique_core_W {a b dt W : ℝ} (hdt : 0 < dt) (hW : 0 ≤ W)
    (hineq : a / dt * W ≤ b * W) (hthr : dt * b < a) : W = 0 := by
  rcases eq_or_lt_of_le hW with h0 | hpos
  · exact h0.symm
  · exfalso
    have hclear : a * W ≤ b * dt * W := by
      have h := hineq
      field_simp at h
      linarith [h]
    nlinarith [hclear, hpos, hthr]

/-- `Δt_sol` 的两条直接推论：`2Δt_sol ≤ c_min/C_sol` 与 `2Δt_sol ≤ ρ(1−ε_0)/C_W`。 -/
theorem dtSol_le_left {cmin Csol rho eps0 SDw Dwmin : ℝ} :
    2 * dtSol cmin Csol rho eps0 SDw Dwmin ≤ cmin / Csol := by
  unfold dtSol
  have := min_le_left (cmin / Csol) (rho * (1 - eps0) / CW SDw Dwmin)
  linarith

theorem dtSol_le_right {cmin Csol rho eps0 SDw Dwmin : ℝ} :
    2 * dtSol cmin Csol rho eps0 SDw Dwmin ≤ rho * (1 - eps0) / CW SDw Dwmin := by
  unfold dtSol
  have := min_le_right (cmin / Csol) (rho * (1 - eps0) / CW SDw Dwmin)
  linarith

end FVMNew
