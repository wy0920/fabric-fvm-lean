import FVMNew.LedgerReductions

/-!
# Elementary `M = 1` branch facts

When `M = 1`, the interior index set `Finset.Ico 1 M` is empty, so the
`hDivD3,hDivW3,hdD4,hdDw4` bounds (which quantify over `Ico 1 M`) become
vacuous and the `Ksum` term in `hD2b` disappears.  This file records the
elementary combinatorial facts for the still-open `M = 1` branch.
-/

namespace FVMNew

open FVM

theorem Ico_one_one_eq_empty : Finset.Ico 1 1 = ∅ := by
  simp

theorem sum_Ico_one_one : (∑ j ∈ Finset.Ico 1 1, (1 : ℝ)) = 0 := by
  simp

theorem range_one_eq_singleton : Finset.range 1 = {0} := by
  simp

/-- At `M = 1`, the `hD2b` `Ico 1 M` contribution vanishes, so `hD2b` reduces
to `A ≤ CD * D2`. -/
theorem M1_hD2b_reduce {M : ℕ} (hM : M = 1)
    {A dx eps Ksum CD D2 : ℝ} :
    (A + dx * (Ksum / (4 * epsScale5 eps)
        * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
      ↔ A ≤ CD * D2 := by
  subst hM
  simp [sum_Ico_one_one]

end FVMNew
