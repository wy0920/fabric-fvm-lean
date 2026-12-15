import FVMNew.EnergyStepGeneric
import FVMNew.ErrorEq2

/-!
# Stage D2e-5b：`T_int` 行的内部能量步（`energy_step_of_pointwise` 的实例化）
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`T_int` 行的内部能量步**。 -/
theorem energy_step_T_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : ∀ j ∈ Finset.Ico 1 M, co.Cv k j = cc)
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      co.Cv k j * dtDiff dt (sub2 Tex T) k j
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
          + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
          + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
          + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
              + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
          + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
              - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
              + (1 - co.eps k j) * nc.kappa k j
                  * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j))
          + RT j) :
    cc * (((∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Tex T (k + 1) j ^ 2)
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Tex T k j ^ 2)) / (2 * dt))
      ≤ ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Tex T (k + 1) j
          * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
            + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
            + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
            + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
                + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
            + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
                - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
                + (1 - co.eps k j) * nc.kappa k j
                    * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j))
            + RT j) := by
  refine energy_step_of_pointwise (s := Finset.Ico 1 M) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun j => co.Cv k j) hcap
    (z := sub2 Tex T) (rhs := fun j =>
      fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
        + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
        + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
            + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
        + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
            - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
            + (1 - co.eps k j) * nc.kappa k j
                * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j))
        + RT j) (k := k) ?_
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact h j hj.1 (by omega)

/-- **`Ca_int` 行的内部能量步**。 -/
theorem energy_step_Ca_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : ∀ j ∈ Finset.Ico 1 M, co.eps k j = cc)
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      co.eps k j * dtDiff dt (sub2 Caex Ca) k j
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
          + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
          - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          - gamCEerr co k j Tex T Caex Ca
          - gamSerr p nc co k j Tex T Caex Ca
          + RT j) :
    cc * (((∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Caex Ca (k + 1) j ^ 2)
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Caex Ca k j ^ 2)) / (2 * dt))
      ≤ ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Caex Ca (k + 1) j
          * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
            + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
            + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
            - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            - gamCEerr co k j Tex T Caex Ca
            - gamSerr p nc co k j Tex T Caex Ca
            + RT j) := by
  refine energy_step_of_pointwise (s := Finset.Ico 1 M) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun j => co.eps k j) hcap
    (z := sub2 Caex Ca) (rhs := fun j =>
      fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
        + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
        - gamCEerr co k j Tex T Caex Ca
        - gamSerr p nc co k j Tex T Caex Ca
        + RT j) (k := k) ?_
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact h j hj.1 (by omega)

/-- **`W_int` 行的内部能量步**。 -/
theorem energy_step_W_int' {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ} {cc : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcc : 0 ≤ cc)
    (hcap : ∀ j ∈ Finset.Ico 1 M, p.rho * (1 - co.eps k j) = cc)
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca
          + RT j) :
    cc * (((∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j ^ 2)
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W k j ^ 2)) / (2 * dt))
      ≤ ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            + gamCEerr co k j Tex T Caex Ca
            + RT j) := by
  refine energy_step_of_pointwise (s := Finset.Ico 1 M) (w := fun j => wMac M dx j)
    (hw := fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j))
    (hdt := hdt) (hcc := hcc) (cap := fun j => p.rho * (1 - co.eps k j)) hcap
    (z := sub2 Wex W) (rhs := fun j =>
      diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
        + gamCEerr co k j Tex T Caex Ca
        + RT j) (k := k) ?_
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact h j hj.1 (by omega)
end FVMNew
