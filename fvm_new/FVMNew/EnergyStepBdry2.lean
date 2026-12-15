import FVMNew.EnergyStepBdry

/-!
# Stage D2e-5c（续）：其余 5 个边界行的能量步

`T_bM`（`s = {M}`）、`Ca_b0`（`{0}`）、`Ca_bM`（`{M}`）、`W_b0`（`{0}`）、`W_bM`（`{M}`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`T_bM` 行的能量步**。 -/
theorem energy_step_T_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : co.Cv k M = cc)
    (h : co.Cv k M * dtDiff dt (sub2 Tex T) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
            * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
          + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
              - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
          + co.lam k M * gamCEerr co k M Tex T Caex Ca
          + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
          + RT) :
    cc * ((wMac M dx M * sub2 Tex T (k + 1) M ^ 2
        - wMac M dx M * sub2 Tex T k M ^ 2) / (2 * dt))
      ≤ wMac M dx M * sub2 Tex T (k + 1) M
          * ((-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
              * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
            + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
                - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
            + co.lam k M * gamCEerr co k M Tex T Caex Ca
            + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
            + RT) := by
  have hgen := energy_step_of_pointwise (s := {M}) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun _ => co.Cv k M) (hcap := fun _ _ => hcap)
    (z := sub2 Tex T) (rhs := fun _ =>
      (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
        + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
        + co.lam k M * gamCEerr co k M Tex T Caex Ca
        + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
        + RT) (k := k) (by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h)
  simpa [Finset.sum_singleton] using hgen

/-- **`Ca_b0` 行的能量步**。 -/
theorem energy_step_Ca_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : co.eps k 0 = cc)
    (h : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
        = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          - gamCEerr co k 0 Tex T Caex Ca
          - gamSerr p nc co k 0 Tex T Caex Ca
          + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - sub2 Caex Ca (k + 1) 0 / p.Rd0)
          + RT) :
    cc * ((wMac M dx 0 * sub2 Caex Ca (k + 1) 0 ^ 2
        - wMac M dx 0 * sub2 Caex Ca k 0 ^ 2) / (2 * dt))
      ≤ wMac M dx 0 * sub2 Caex Ca (k + 1) 0
          * ((-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - gamCEerr co k 0 Tex T Caex Ca
            - gamSerr p nc co k 0 Tex T Caex Ca
            + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
                - sub2 Caex Ca (k + 1) 0 / p.Rd0)
            + RT) := by
  have hgen := energy_step_of_pointwise (s := {0}) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun _ => co.eps k 0) (hcap := fun _ _ => hcap)
    (z := sub2 Caex Ca) (rhs := fun _ =>
      (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        - gamCEerr co k 0 Tex T Caex Ca
        - gamSerr p nc co k 0 Tex T Caex Ca
        + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - sub2 Caex Ca (k + 1) 0 / p.Rd0)
        + RT) (k := k) (by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h)
  simpa [Finset.sum_singleton] using hgen

/-- **`Ca_bM` 行的能量步**。 -/
theorem energy_step_Ca_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : co.eps k M = cc)
    (h : co.eps k M * dtDiff dt (sub2 Caex Ca) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1)))
            * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
          - gamCEerr co k M Tex T Caex Ca
          - gamSerr p nc co k M Tex T Caex Ca
          + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
              - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
          + RT) :
    cc * ((wMac M dx M * sub2 Caex Ca (k + 1) M ^ 2
        - wMac M dx M * sub2 Caex Ca k M ^ 2) / (2 * dt))
      ≤ wMac M dx M * sub2 Caex Ca (k + 1) M
          * ((-(co.epsH k (M - 1) * co.u k (M - 1)))
              * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            - gamCEerr co k M Tex T Caex Ca
            - gamSerr p nc co k M Tex T Caex Ca
            + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
                - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
            + RT) := by
  have hgen := energy_step_of_pointwise (s := {M}) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun _ => co.eps k M) (hcap := fun _ _ => hcap)
    (z := sub2 Caex Ca) (rhs := fun _ =>
      (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        - gamCEerr co k M Tex T Caex Ca
        - gamSerr p nc co k M Tex T Caex Ca
        + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
            - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
        + RT) (k := k) (by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h)
  simpa [Finset.sum_singleton] using hgen

/-- **`W_b0` 行的能量步**。 -/
theorem energy_step_W_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : p.rho * (1 - co.eps k 0) = cc)
    (h : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
        = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
          + gamCEerr co k 0 Tex T Caex Ca
          + RT) :
    cc * ((wMac M dx 0 * sub2 Wex W (k + 1) 0 ^ 2
        - wMac M dx 0 * sub2 Wex W k 0 ^ 2) / (2 * dt))
      ≤ wMac M dx 0 * sub2 Wex W (k + 1) 0
          * ((2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
            + gamCEerr co k 0 Tex T Caex Ca
            + RT) := by
  have hgen := energy_step_of_pointwise (s := {0}) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun _ => p.rho * (1 - co.eps k 0))
    (hcap := fun _ _ => hcap)
    (z := sub2 Wex W) (rhs := fun _ =>
      (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
        + gamCEerr co k 0 Tex T Caex Ca
        + RT) (k := k) (by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h)
  simpa [Finset.sum_singleton] using hgen

/-- **`W_bM` 行的能量步**。 -/
theorem energy_step_W_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : p.rho * (1 - co.eps k M) = cc)
    (h : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
        = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
          + gamCEerr co k M Tex T Caex Ca
          + RT) :
    cc * ((wMac M dx M * sub2 Wex W (k + 1) M ^ 2
        - wMac M dx M * sub2 Wex W k M ^ 2) / (2 * dt))
      ≤ wMac M dx M * sub2 Wex W (k + 1) M
          * (-(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
            + gamCEerr co k M Tex T Caex Ca
            + RT) := by
  have hgen := energy_step_of_pointwise (s := {M}) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun _ => p.rho * (1 - co.eps k M))
    (hcap := fun _ _ => hcap)
    (z := sub2 Wex W) (rhs := fun _ =>
      -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
        + gamCEerr co k M Tex T Caex Ca
        + RT) (k := k) (by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h)
  simpa [Finset.sum_singleton] using hgen

end FVMNew
