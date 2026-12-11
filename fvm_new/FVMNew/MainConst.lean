import FVMNew.EpsLedger

/-!
# `section_4_lean_4.md` · §4.3 第 3–4 步：`E_*` 与步长条件的常数链

md 第 361–372 行：

* `E_* := (1/c_𝓎 + (3 + R_f²/2)/c_0)·4M_2·e^{8M_0T_e} + 2c_4²LT_e`，并令 `E_0 := E_*`；
* `κ := (1/(3√E_0))·min{δ/√(1+L^{-1}), 1, R_fδ_f/4, ½√(ε/C_tan*)}`；
* 在步长条件下 `Δx² + Δt + Δr² ≤ 3κΔx^{1/2}`，从而 `s_0/√Δx ≤ 3√E_0·κ ≤ min{…}`。

本文件给出这些常数与两条代数链（`stepSum_le`、`s0_div_le`、`s0_le`）。
-/

noncomputable section

namespace FVMNew

/-- `E_*` 的显式定义（md 第 361 行）。 -/
def Estar (cY M2 M0 Te c0 Rf c4 L : ℝ) : ℝ :=
  (1 / cY + (3 + Rf ^ 2 / 2) / c0) * 4 * M2 * Real.exp (8 * M0 * Te) + 2 * c4 ^ 2 * L * Te

/-- `κ` 的显式定义（md 第 366 行）。 -/
def kappaConst (E0 delta L Rf deltaf eps CTan : ℝ) : ℝ :=
  1 / (3 * Real.sqrt E0)
    * min (delta / Real.sqrt (1 + 1 / L))
        (min 1 (min (Rf * deltaf / 4) (1 / 2 * Real.sqrt (eps / CTan))))

/-- **步长条件 ⇒ 三者和**：`Δx²+Δt+Δr² ≤ 3κ√Δx`。 -/
theorem stepSum_le {dx dt dr kap : ℝ} (hdx : 0 ≤ dx)
    (h1 : dx ^ 2 ≤ kap * Real.sqrt dx) (h2 : dt ≤ kap * Real.sqrt dx)
    (h3 : dr ^ 2 ≤ kap * Real.sqrt dx) :
    dx ^ 2 + dt + dr ^ 2 ≤ 3 * (kap * Real.sqrt dx) := by
  linarith

/-- **`s_0/√Δx ≤ 3√E_0·κ`**（md 第 369 行）。 -/
theorem s0_div_le {E0 dx dt dr kap : ℝ} (hdx : 0 < dx) (hE0 : 0 ≤ E0)
    (hsum : dx ^ 2 + dt + dr ^ 2 ≤ 3 * (kap * Real.sqrt dx)) :
    preS0 E0 dx dt dr / Real.sqrt dx ≤ 3 * Real.sqrt E0 * kap := by
  have hs : 0 < Real.sqrt dx := Real.sqrt_pos.mpr hdx
  have hE : 0 ≤ Real.sqrt E0 := Real.sqrt_nonneg E0
  unfold preS0
  rw [div_le_iff₀ hs]
  have h1 : Real.sqrt E0 * (dx ^ 2 + dt + dr ^ 2) ≤ Real.sqrt E0 * (3 * (kap * Real.sqrt dx)) :=
    mul_le_mul_of_nonneg_left hsum hE
  have h2 : Real.sqrt E0 * (3 * (kap * Real.sqrt dx)) = 3 * Real.sqrt E0 * kap * Real.sqrt dx := by
    ring
  linarith [h1, h2.le, h2.ge]

/-- **`s_0 ≤ 3√E_0κ√Δx`**。 -/
theorem s0_le {E0 dx dt dr kap : ℝ} (hdx : 0 ≤ dx)
    (hsum : dx ^ 2 + dt + dr ^ 2 ≤ 3 * (kap * Real.sqrt dx)) :
    preS0 E0 dx dt dr ≤ 3 * Real.sqrt E0 * kap * Real.sqrt dx := by
  have hE : 0 ≤ Real.sqrt E0 := Real.sqrt_nonneg E0
  unfold preS0
  have h1 : Real.sqrt E0 * (dx ^ 2 + dt + dr ^ 2) ≤ Real.sqrt E0 * (3 * (kap * Real.sqrt dx)) :=
    mul_le_mul_of_nonneg_left hsum hE
  have h2 : Real.sqrt E0 * (3 * (kap * Real.sqrt dx)) = 3 * Real.sqrt E0 * kap * Real.sqrt dx := by
    ring
  linarith [h1, h2.le, h2.ge]

/-- **`κ` 的定义保证先验条件**：若 `3√E_0κ ≤ m` 则 `s_0/√Δx ≤ m`。 -/
theorem s0_div_le_of_kappa {E0 dx dt dr kap m : ℝ} (hdx : 0 < dx) (hE0 : 0 ≤ E0)
    (hsum : dx ^ 2 + dt + dr ^ 2 ≤ 3 * (kap * Real.sqrt dx))
    (hm : 3 * Real.sqrt E0 * kap ≤ m) :
    preS0 E0 dx dt dr / Real.sqrt dx ≤ m :=
  le_trans (s0_div_le hdx hE0 hsum) hm

end FVMNew
