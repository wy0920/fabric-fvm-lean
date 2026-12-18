import FVMNew.Lemma21

/-!
# Taylor time-difference bridge

`FVM.Consistency.InstantiateTime.time_taylor_data` (exposed as
`FVMNew.time_part_bound`) bounds the one-sided time difference by the time
derivative plus `Mtt * dt / 2`.  The following lemma rewrites it in the
`FVMNew` operator `dtDiff` on a sampled time table
`(k,j) ↦ ψ (t + k*dt)`.
-/

namespace FVMNew

open Set
open FVM

/-- Time-Taylor remainder in `dtDiff` form on a sampled time table. -/
theorem abs_dtDiff_sub_deriv_le {ψ : ℝ → ℝ} {t dt Mtt : ℝ} (hdt : 0 < dt)
    (hs : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hc : ContDiffOn ℝ 2 ψ (uIcc t (t + dt)))
    (hM : ∀ s ∈ uIoo t (t + dt), |iteratedDeriv 2 ψ s| ≤ Mtt) :
    |dtDiff dt (fun k (_ : ℕ) => ψ (t + (k : ℝ) * dt)) 0 0 - deriv ψ t|
      ≤ Mtt * dt / 2 := by
  have h := time_part_bound (ψ := ψ) (t := t) (dt := dt) (Mtt := Mtt) hdt hs hc hM
  have hsub : (fun k (_ : ℕ) => ψ (t + (k : ℝ) * dt)) 1 0 = ψ (t + dt) := by
    simp
  have hsub0 : (fun k (_ : ℕ) => ψ (t + (k : ℝ) * dt)) 0 0 = ψ t := by
    simp
  simpa [dtDiff, hsub, hsub0] using h

end FVMNew
