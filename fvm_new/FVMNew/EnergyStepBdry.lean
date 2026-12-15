import FVMNew.EnergyStepInst

/-!
# Stage D2e-5c：边界行的能量步（模板：`T_b0`）

边界节点 `j = 0` 的权是 `wMac M dx 0 = Δx/2`。把 `error_eq_T_b0` 乘 `w_j ζ^{k+1}_j`
（`s = {0}`），用 `energy_step_of_pointwise`（单点版）得

`cc·(w_0 (ζ^{k+1}_0)² − w_0 (ζ^k_0)²)/(2Δt) ≤ w_0 ζ^{k+1}_0 · (T_b0 的右端)`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`T_b0` 行的能量步**。 -/
theorem energy_step_T_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : co.Cv k 0 = cc)
    (h : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
        = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
          + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
              - sub2 Tex T (k + 1) 0 / p.Rt0)
          + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
          + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
          + RT) :
    cc * ((wMac M dx 0 * sub2 Tex T (k + 1) 0 ^ 2
        - wMac M dx 0 * sub2 Tex T k 0 ^ 2) / (2 * dt))
      ≤ wMac M dx 0 * sub2 Tex T (k + 1) 0
          * ((-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
            + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
                - sub2 Tex T (k + 1) 0 / p.Rt0)
            + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
            + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
            + RT) := by
  have hgen := energy_step_of_pointwise (s := {0}) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun _ => co.Cv k 0) (hcap := fun _ _ => hcap)
    (z := sub2 Tex T) (rhs := fun _ =>
      (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            - sub2 Tex T (k + 1) 0 / p.Rt0)
        + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
        + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
        + RT) (k := k) (by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h)
  simpa [Finset.sum_singleton] using hgen

end FVMNew