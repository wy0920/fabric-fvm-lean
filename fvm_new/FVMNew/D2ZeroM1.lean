import FVMNew.M1Branch
import FVMNew.D2ZeroBranch

/-!
# Necessary conditions for `D2 = 0` in the `M = 1` branch

In this branch the `Ico 1 M` sum in `hD2b` is empty.  With `D2 = 0` the
remaining error-square part is therefore nonnegative and bounded above
by zero; the three time-difference `l2sq` terms must vanish separately
when `c1,c2,c3 ≠ 0`.  This is the `M = 1` counterpart of
`D2_zero_necessary_conditions` (which assumes `2 ≤ M`), and does not use
the coefficient-difference bounds since the `Ico` sum disappears.
-/

noncomputable section

namespace FVMNew

open FVM

/-- At `M=1` and `D2=0`, the error-square part of `hD2b` at layer `k`
forces all three time-difference `l2sq` terms to vanish. -/
theorem l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {hfam : ∀ k, ExactInteriorData p M N dx dt co k}
    {eps c1 c2 c3 CD D2 K1s K2s K3s : ℝ} (k : ℕ)
    (hM1 : M = 1) (heps : 0 < eps) (hdx : 0 < dx)
    (hD2bk :
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k))
      + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
          * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hD2 : D2 = 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k) = 0 ∧
    l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k) = 0 ∧
    l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k) = 0 := by
  let L1 := l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k)
  let L2 := l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
  let L3 := l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k)
  have hl2 : ∀ f : Grid, 0 ≤ l2sq M dx f := by
    intro f
    unfold l2sq wMac
    apply Finset.sum_nonneg
    intro j _
    have hw : 0 ≤ (if j = 0 ∨ j = M then dx / 2 else dx) := by
      split_ifs <;> linarith
    exact mul_nonneg hw (sq_nonneg (f j))
  have hsum : (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)) = 0 := by
    subst hM1
    simp
  have hA_nonneg : 0 ≤ (epsScale5 eps / 2) * (c1 ^ 2 * L1 + c2 ^ 2 * L2 + c3 ^ 2 * L3) := by
    apply mul_nonneg
    · unfold epsScale5; linarith
    · exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg c1) (hl2 _))
        (mul_nonneg (sq_nonneg c2) (hl2 _))) (mul_nonneg (sq_nonneg c3) (hl2 _))
  have hA_le : (epsScale5 eps / 2) * (c1 ^ 2 * L1 + c2 ^ 2 * L2 + c3 ^ 2 * L3) ≤ 0 := by
    have h := hD2bk
    rw [hsum, hD2] at h
    simpa using h
  have hA0 : (epsScale5 eps / 2) * (c1 ^ 2 * L1 + c2 ^ 2 * L2 + c3 ^ 2 * L3) = 0 :=
    le_antisymm hA_le hA_nonneg
  have hsum0 : c1 ^ 2 * L1 + c2 ^ 2 * L2 + c3 ^ 2 * L3 = 0 := by
    rcases mul_eq_zero.mp hA0 with h | h
    · exfalso; unfold epsScale5 at h; linarith
    · exact h
  have ht1 : c1 ^ 2 * L1 = 0 := by
    have h1 := mul_nonneg (sq_nonneg c1) (hl2 ((fun k => dtDiff dt (hfam k).Tex k) k))
    have h2 := mul_nonneg (sq_nonneg c2) (hl2 ((fun k => dtDiff dt (hfam k).Caex k) k))
    have h3 := mul_nonneg (sq_nonneg c3) (hl2 ((fun k => dtDiff dt (hfam k).Wex k) k))
    nlinarith
  have ht2 : c2 ^ 2 * L2 = 0 := by
    have h1 := mul_nonneg (sq_nonneg c1) (hl2 ((fun k => dtDiff dt (hfam k).Tex k) k))
    have h2 := mul_nonneg (sq_nonneg c2) (hl2 ((fun k => dtDiff dt (hfam k).Caex k) k))
    have h3 := mul_nonneg (sq_nonneg c3) (hl2 ((fun k => dtDiff dt (hfam k).Wex k) k))
    nlinarith
  have ht3 : c3 ^ 2 * L3 = 0 := by
    have h1 := mul_nonneg (sq_nonneg c1) (hl2 ((fun k => dtDiff dt (hfam k).Tex k) k))
    have h2 := mul_nonneg (sq_nonneg c2) (hl2 ((fun k => dtDiff dt (hfam k).Caex k) k))
    have h3 := mul_nonneg (sq_nonneg c3) (hl2 ((fun k => dtDiff dt (hfam k).Wex k) k))
    nlinarith
  have hL1 : L1 = 0 := by
    rcases mul_eq_zero.mp ht1 with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hc1
    · exact h
  have hL2 : L2 = 0 := by
    rcases mul_eq_zero.mp ht2 with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hc2
    · exact h
  have hL3 : L3 = 0 := by
    rcases mul_eq_zero.mp ht3 with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hc3
    · exact h
  exact ⟨hL1, hL2, hL3⟩

/-- At `M=1`, `D2=0`, if `hD2b` holds at every layer then all three exact
time differences vanish pointwise for every `j ≤ M`. -/
theorem dtDiff_eq_zero_all_of_hD2b_D2_zero_M1
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {hfam : ∀ k, ExactInteriorData p M N dx dt co k}
    {eps c1 c2 c3 CD D2 K1s K2s K3s : ℝ}
    (hM1 : M = 1) (heps : 0 < eps) (hdx : 0 < dx) (hD2 : D2 = 0)
    (hD2b : ∀ k,
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k))
      + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
          * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    ∀ k j, j ≤ M →
      dtDiff dt (hfam k).Tex k j = 0 ∧
      dtDiff dt (hfam k).Caex k j = 0 ∧
      dtDiff dt (hfam k).Wex k j = 0 := by
  intro k j hj
  have hL := l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1 (k := k)
    hM1 heps hdx (hD2b k) hD2 hc1 hc2 hc3
  have h1 := eq_zero_of_l2sq_eq_zero hdx hL.1 j hj
  have h2 := eq_zero_of_l2sq_eq_zero hdx hL.2.1 j hj
  have h3 := eq_zero_of_l2sq_eq_zero hdx hL.2.2 j hj
  exact ⟨h1, h2, h3⟩

/-- Single-layer pointwise version at `M=1, D2=0`. -/
theorem dtDiff_eq_zero_of_hD2b_D2_zero_M1
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {hfam : ∀ k, ExactInteriorData p M N dx dt co k}
    {eps c1 c2 c3 CD D2 K1s K2s K3s : ℝ} (k : ℕ)
    (hM1 : M = 1) (heps : 0 < eps) (hdx : 0 < dx) (hD2 : D2 = 0)
    (hD2bk :
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k))
      + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
          * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    ∀ j, j ≤ M →
      dtDiff dt (hfam k).Tex k j = 0 ∧
      dtDiff dt (hfam k).Caex k j = 0 ∧
      dtDiff dt (hfam k).Wex k j = 0 := by
  intro j hj
  have hL := l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1 (k := k)
    hM1 heps hdx hD2bk hD2 hc1 hc2 hc3
  have h1 := eq_zero_of_l2sq_eq_zero hdx hL.1 j hj
  have h2 := eq_zero_of_l2sq_eq_zero hdx hL.2.1 j hj
  have h3 := eq_zero_of_l2sq_eq_zero hdx hL.2.2 j hj
  exact ⟨h1, h2, h3⟩

end FVMNew
