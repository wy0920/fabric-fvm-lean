import FVMNew.KappaBounds

/-!
# Module E：静态凝聚的显式代数

* `qhat`：守恒径向通量
  `q̂ = (2/R_f²)[d_f r_{M_r−1/2}(C'_{M_r}−C'_{M_r−1})/Δr + w_{M_r}(C'_{M_r}−C'^k_{M_r})/Δt]`；
* `betaR`：显式部分 `β_{r,j}^k = (2/R_f²)[d_f r_{M_r−1/2}Ĉ_{M_r−1}/Δr + w_{M_r}C'^k_{M_r}/Δt]`；
* `qhat_eq`：`q̂ = κ_r C'_{M_r} − β_r`（线性叠加 + 通量消元）；
* `qhat_affine` / `gammas_eq`：切线边界条件代入后
  `q̂ = κ_rα_{C_a}C_a − κ_rα_T T + q_0`，`Γ_s = s_{C_a}C_a − s_T T + s_0`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 守恒径向通量 `q̂`。 -/
def qhat (Mr : ℕ) (df dt dr : ℝ) (CM : ℝ) (CMold : ℝ) (Cm1 : ℝ) : ℝ :=
  (2 / ((Mr : ℝ) * dr) ^ 2)
    * (df * (((Mr : ℝ) - 1 / 2) * dr) * (CM - Cm1) / dr
      + radW Mr dr Mr * dr * (CM - CMold) / dt)

/-- 静态凝聚的显式部分 `β_{r,j}^k`（`Ĉ_{M_r−1}` 为齐次解的分量）。 -/
def betaRJ (Mr : ℕ) (df dt dr : ℝ) (Cm1hat : ℝ) (CMold : ℝ) : ℝ :=
  (2 / ((Mr : ℝ) * dr) ^ 2)
    * (df * (((Mr : ℝ) - 1 / 2) * dr) * Cm1hat / dr
      + radW Mr dr Mr * dr * CMold / dt)

/-- **E.1（通量消元）**：`q̂ = κ_r C'_{M_r} − β_r`（代入 `C'_{M_r−1} = Ĉ_{M_r−1} + φ_{M_r−1}C'_{M_r}`）。 -/
theorem qhat_eq {Mr : ℕ} {df dt dr CM CMold Cm1hat phi : ℝ} (hdr : dr ≠ 0) :
    qhat Mr df dt dr CM CMold (Cm1hat + phi * CM)
      = kappaR Mr df dt dr (fun _ => phi) * CM - betaRJ Mr df dt dr Cm1hat CMold := by
  unfold qhat betaRJ kappaR
  field_simp
  ring

/-- **E.1（切线线性化）**：`q̂ = κ_rα_{C_a}C_a − κ_rα_T T + q_0`。 -/
theorem qhat_affine {Mr : ℕ} {df dt dr kappa g aCa aT Ca CaOld T TOld beta : ℝ} :
    kappa * (g + aCa * (Ca - CaOld) - aT * (T - TOld)) - beta
      = kappa * aCa * Ca - kappa * aT * T
        + (kappa * (g - aCa * CaOld + aT * TOld) - beta) := by
  ring

/-- **E.1（吸湿/解吸速率）**：`Γ_s = s_{C_a}C_a − s_T T + s_0`。 -/
theorem gammas_eq {eps kappa aCa aT Ca CaOld T TOld g beta : ℝ} :
    (1 - eps) * (kappa * aCa * Ca - kappa * aT * T
        + (kappa * (g - aCa * CaOld + aT * TOld) - beta))
      = (1 - eps) * kappa * aCa * Ca - (1 - eps) * kappa * aT * T
        + (1 - eps) * (kappa * (g - aCa * CaOld + aT * TOld) - beta) := by
  ring

end FVMNew
