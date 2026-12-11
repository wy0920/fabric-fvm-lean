import FVMNew.Condensation

/-!
# Module A：平衡表面结合水浓度 `g(T,C_a)` 的链式法则与正定性

`RH(T,C_a) = R_v C_a T / P_sat(T)`，`g = ρ W_eq(RH)`。
* `alphaCa = ρ W_eq'(RH) R_v T / P_sat(T) > 0`；
* `alphaT = ρ W_eq'(RH) RH (P_sat'(T)/P_sat(T) − 1/T) > 0`
  （由 Clausius–Clapeyron 严格条件 `0 < T P_sat'(T) − P_sat(T)`）。
-/

noncomputable section

namespace FVMNew

/-- 相对湿度。 -/
def RH (Rv Ca T Psat : ℝ) : ℝ := Rv * Ca * T / Psat

/-- `α_{C_a} := ∂g/∂C_a` 的显式公式。 -/
def alphaCa (rho Weq' Rv T Psat : ℝ) : ℝ := rho * Weq' * (Rv * T / Psat)

/-- `α_T := −∂g/∂T` 的显式公式。 -/
def alphaT (rho Weq' RHv Psat PsatT T : ℝ) : ℝ :=
  rho * Weq' * RHv * (PsatT / Psat - 1 / T)

/-- **引理 A.1（`α_{C_a} > 0`）**。 -/
theorem alphaCa_pos {rho Weq' Rv T Psat : ℝ}
    (hrho : 0 < rho) (hWeq : 0 < Weq') (hRv : 0 < Rv) (hT : 0 < T) (hPsat : 0 < Psat) :
    0 < alphaCa rho Weq' Rv T Psat := by
  unfold alphaCa
  have : 0 < Rv * T / Psat := by positivity
  positivity

/-- **引理 A.1（`α_T > 0`）**：Clausius–Clapeyron 条件 `0 < T P_sat' − P_sat`。 -/
theorem alphaT_pos {rho Weq' RHv Psat PsatT T : ℝ}
    (hrho : 0 < rho) (hWeq : 0 < Weq') (hRH : 0 < RHv)
    (hT : 0 < T) (hPsat : 0 < Psat) (hCC : 0 < T * PsatT - Psat) :
    0 < alphaT rho Weq' RHv Psat PsatT T := by
  unfold alphaT
  have hdiff : 0 < PsatT / Psat - 1 / T := by
    rw [div_sub_div _ _ (ne_of_gt hPsat) (ne_of_gt hT)]
    apply div_pos _ (by positivity)
    linarith
  have : 0 < rho * Weq' * RHv := by positivity
  exact mul_pos this hdiff

/-- `∂RH/∂C_a = R_v T / P_sat`。 -/
theorem hasDerivAt_RH_Ca {Rv T Psat Ca : ℝ} (hPsat : Psat ≠ 0) :
    HasDerivAt (fun Ca => RH Rv Ca T Psat) (Rv * T / Psat) Ca := by
  unfold RH
  have h1 : HasDerivAt (fun Ca : ℝ => Rv * Ca * T) (Rv * T) Ca := by
    have := (hasDerivAt_id Ca).const_mul Rv
    have := this.mul_const T
    simpa [mul_assoc] using this
  have h2 : HasDerivAt (fun Ca : ℝ => Rv * Ca * T) (Rv * T) Ca := h1
  exact h2.div_const Psat

/-- `∂RH/∂T = −RH (P_sat'/P_sat − 1/T)`。 -/
theorem hasDerivAt_RH_T {Rv Ca T : ℝ} {Psat : ℝ → ℝ} {PsatT : ℝ}
    (hP : HasDerivAt Psat PsatT T) (hne : Psat T ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T => RH Rv Ca T (Psat T))
      (-(Rv * Ca * T / Psat T) * (PsatT / Psat T - 1 / T)) T := by
  have hnum : HasDerivAt (fun T : ℝ => Rv * Ca * T) (Rv * Ca) T := by
    have := (hasDerivAt_id T).const_mul (Rv * Ca)
    simpa [mul_assoc] using this
  have hquot := hnum.div hP hne
  have hder : ((Rv * Ca) * Psat T - (Rv * Ca * T) * PsatT) / (Psat T) ^ 2
      = -(Rv * Ca * T / Psat T) * (PsatT / Psat T - 1 / T) := by
    field_simp
    ring
  rw [hder] at hquot
  exact hquot

end FVMNew
