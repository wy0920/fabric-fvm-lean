import FVMNew.LedgerReductions
import FVMNew.ExactBudget
import FVMNew.ExactBudgetCW

/-!
# Consequence of `hD2b` when `D2 = 0` (for `2 ≤ M`)

This is the elementary algebraic part of the still-open `D2 = 0` branch:
if `2 ≤ M`, `D2 = 0`, and the `hD2b` inequality holds with nonnegative
`K1s,K2s,K3s,A`, then the `Ico 1 M` sum is strictly positive and forces
`K1s = K2s = K3s = 0`.

It is independent of the endpoint proof; it records a necessary condition
for the degenerate branch.
-/

namespace FVMNew

open FVM

theorem Ksum_eq_zero_of_hD2b_D2_zero {M : ℕ} (hM2 : 2 ≤ M)
    {dx eps CD D2 K1s K2s K3s A : ℝ}
    (heps : 0 < eps) (hdx : 0 < dx) (hA : 0 ≤ A)
    (hK1 : 0 ≤ K1s) (hK2 : 0 ≤ K2s) (hK3 : 0 ≤ K3s)
    (hD2b : A + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
        * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hD2 : D2 = 0) :
    K1s = 0 ∧ K2s = 0 ∧ K3s = 0 := by
  have heps5 : 0 < epsScale5 eps := by
    unfold epsScale5
    linarith
  have hmem : (1 : ℕ) ∈ Finset.Ico 1 M :=
    Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
  have hsumpos : 0 < ∑ j ∈ Finset.Ico 1 M, (1 : ℝ) :=
    Finset.sum_pos (fun j _ => by norm_num) ⟨1, hmem⟩
  have hKsum_nonneg : 0 ≤ K1s + K2s + K3s := by
    linarith
  have hterm_nonneg : 0 ≤ dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
      * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
    apply mul_nonneg hdx.le
    apply mul_nonneg
    · exact div_nonneg hKsum_nonneg (by positivity)
    · exact hsumpos.le
  have hsum0 : A + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
      * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) = 0 := by
    apply le_antisymm
    · simpa [hD2] using hD2b
    · exact add_nonneg hA hterm_nonneg
  have hterm0 : dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
      * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) = 0 := by
    nlinarith
  have hcoeffpos : 0 < dx * (1 / (4 * epsScale5 eps)
      * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
    apply mul_pos hdx
    apply mul_pos
    · exact one_div_pos.mpr (by positivity)
    · exact hsumpos
  have hprod : (K1s + K2s + K3s) * (dx * (1 / (4 * epsScale5 eps)
      * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))) = 0 := by
    rw [← hterm0]
    field_simp
  have hKsum0 : K1s + K2s + K3s = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hcoeffpos)
  have h1 : K1s = 0 := by linarith
  have h2 : K2s = 0 := by linarith
  have h3 : K3s = 0 := by linarith
  exact ⟨h1, h2, h3⟩

/-- At `D2 = 0`, `hD2b` (at `k = 0`) plus `2 ≤ M` forces all three coefficient
differences `dKeT`, `dDCa`, `dDwW` to vanish on every `j ∈ range M`. -/
theorem coeff_diff_eq_zero_of_hD2b_D2_zero
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {hfam : ∀ k, ExactInteriorData p M N dx dt co k}
    {eps c1 c2 c3 CD D2 K1s K2s K3s : ℝ}
    (hM2 : 2 ≤ M) (heps : 0 < eps) (hdx : 0 < dx) (hD2 : D2 = 0)
    (hD2b0 :
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0))
      + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
          * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hdKe6 : ∀ k j, j ∈ Finset.range M → (dKeT (hfam k) j) ^ 2 ≤ K1s)
    (hdD6 : ∀ k j, j ∈ Finset.range M → (dDCa (hfam k) j) ^ 2 ≤ K2s)
    (hdDw6 : ∀ k j, j ∈ Finset.range M → (dDwW (hfam k) j) ^ 2 ≤ K3s) :
    ∀ k j, j ∈ Finset.range M →
      dKeT (hfam k) j = 0 ∧ dDCa (hfam k) j = 0 ∧ dDwW (hfam k) j = 0 := by
  have hl2 : ∀ f : Grid, 0 ≤ l2sq M dx f := by
    intro f
    unfold l2sq wMac
    apply Finset.sum_nonneg
    intro j hj
    have hw : 0 ≤ (if j = 0 ∨ j = M then dx / 2 else dx) := by
      split_ifs <;> linarith
    exact mul_nonneg hw (sq_nonneg (f j))
  have hA : 0 ≤ (epsScale5 eps / 2)
      * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0)) := by
    apply mul_nonneg
    · unfold epsScale5; linarith
    · apply add_nonneg
      · apply add_nonneg
        · exact mul_nonneg (sq_nonneg c1) (hl2 _)
        · exact mul_nonneg (sq_nonneg c2) (hl2 _)
      · exact mul_nonneg (sq_nonneg c3) (hl2 _)
  have hK1 : 0 ≤ K1s := by
    have hle := hdKe6 0 0 (Finset.mem_range.mpr (by omega))
    linarith [sq_nonneg (dKeT (hfam 0) 0)]
  have hK2 : 0 ≤ K2s := by
    have hle := hdD6 0 0 (Finset.mem_range.mpr (by omega))
    linarith [sq_nonneg (dDCa (hfam 0) 0)]
  have hK3 : 0 ≤ K3s := by
    have hle := hdDw6 0 0 (Finset.mem_range.mpr (by omega))
    linarith [sq_nonneg (dDwW (hfam 0) 0)]
  have hK := Ksum_eq_zero_of_hD2b_D2_zero (A := (epsScale5 eps / 2)
      * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0)))
    hM2 heps hdx hA hK1 hK2 hK3 hD2b0 hD2
  rcases hK with ⟨hK1eq, hK2eq, hK3eq⟩
  intro k j hj
  have h1 : dKeT (hfam k) j = 0 := by
    have hle := hdKe6 k j hj
    have hsq : (dKeT (hfam k) j) ^ 2 = 0 :=
      le_antisymm (by simpa [hK1eq] using hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  have h2 : dDCa (hfam k) j = 0 := by
    have hle := hdD6 k j hj
    have hsq : (dDCa (hfam k) j) ^ 2 = 0 :=
      le_antisymm (by simpa [hK2eq] using hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  have h3 : dDwW (hfam k) j = 0 := by
    have hle := hdDw6 k j hj
    have hsq : (dDwW (hfam k) j) ^ 2 = 0 :=
      le_antisymm (by simpa [hK3eq] using hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  exact ⟨h1, h2, h3⟩

end FVMNew
