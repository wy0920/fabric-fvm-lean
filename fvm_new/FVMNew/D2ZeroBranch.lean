import FVMNew.LedgerReductions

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
    {dx eps c1 c2 c3 CD D2 K1s K2s K3s A : ℝ}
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

end FVMNew
