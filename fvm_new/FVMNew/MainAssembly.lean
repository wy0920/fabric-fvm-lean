import FVMNew.J1Young

/-!
# `section_4_lean_4.md` · §4.3 第 3 步末 / §4.4：`E_*` 的最终汇总

md 第 356–362 行：

* `c_𝓎 := min{1, ½μ_{T,min}K_min, ½μ_{C,min}D_min, ½D_{w,min}, d_f/R_f²} > 0`；
* 由 `𝓨^{l+1} ≤ 4M_2e^{8M_0T_e}(Δx²+Δt+Δr²)²`、`‖e‖²_{H1}+… ≤ 𝓨^{l+1}/c_𝓎`、
  `‖q̂_η‖² ≤ 2𝓣 + 2c_4²L(Δx²+Δt+Δr²)²` 得
  `‖e‖²_{H1}+… + ΔtΣ𝓣 ≤ E_*(Δx²+Δt+Δr²)²`。

本文件给出 `c_𝓎` 的定义与这条"能量 → `E_*`"的汇总代数。
-/

noncomputable section

namespace FVMNew

/-- `c_𝓎` 的显式定义（md 第 356 行）。 -/
def cY (muTmin Kmin muCmin Dmin Dwmin df Rf : ℝ) : ℝ :=
  min 1 (min (1 / 2 * muTmin * Kmin)
    (min (1 / 2 * muCmin * Dmin) (min (1 / 2 * Dwmin) (df / Rf ^ 2))))

theorem cY_pos {muTmin Kmin muCmin Dmin Dwmin df Rf : ℝ}
    (h1 : 0 < muTmin) (h2 : 0 < Kmin) (h3 : 0 < muCmin) (h4 : 0 < Dmin)
    (h5 : 0 < Dwmin) (h6 : 0 < df) (h7 : 0 < Rf) :
    0 < cY muTmin Kmin muCmin Dmin Dwmin df Rf := by
  unfold cY
  have hR2 : (0 : ℝ) < Rf ^ 2 := by positivity
  refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))

/-- `c_𝓎 ≤ 1`（md 用来把 `𝓨` 直接控住 `‖e‖²_{H1}`）。 -/
theorem cY_le_one {muTmin Kmin muCmin Dmin Dwmin df Rf : ℝ} :
    cY muTmin Kmin muCmin Dmin Dwmin df Rf ≤ 1 := by
  unfold cY
  exact min_le_left _ _

/-- **§4.3 末 / §4.4 首（能量 → `E_*` 的汇总）**：

若能量 `E_s ≤ (1/c_𝓎)·(4M_2e^{8M_0T_e})·D²`、耗散
`D_t ≤ ((3+R_f²/2)/c_0)·(4M_2e^{8M_0T_e})·D² + 2c_4²LT_e·D²`，
则 `E_s + D_t ≤ E_*·D²`。 -/
theorem main_energy_bound {cYv M2 M0 Te c0 Rf c4 L D2 Es Dt : ℝ}
    (hcY : 0 < cYv) (hc0 : 0 < c0) (hD2 : 0 ≤ D2)
    (hY : Es ≤ 1 / cYv * (4 * M2 * Real.exp (8 * M0 * Te)) * D2)
    (hDt : Dt ≤ (3 + Rf ^ 2 / 2) / c0 * (4 * M2 * Real.exp (8 * M0 * Te)) * D2
      + 2 * c4 ^ 2 * L * Te * D2) :
    Es + Dt ≤ Estar cYv M2 M0 Te c0 Rf c4 L * D2 := by
  unfold Estar
  have hkey : (1 / cYv + (3 + Rf ^ 2 / 2) / c0) * 4 * M2 * Real.exp (8 * M0 * Te) * D2
      = 1 / cYv * (4 * M2 * Real.exp (8 * M0 * Te)) * D2
        + (3 + Rf ^ 2 / 2) / c0 * (4 * M2 * Real.exp (8 * M0 * Te)) * D2 := by
    ring
  linarith [hY, hDt, hkey.le, hkey.ge]

end FVMNew
