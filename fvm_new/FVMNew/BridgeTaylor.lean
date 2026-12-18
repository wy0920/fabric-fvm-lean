import FVMNew.Lemma21
import FVM.Consistency.RadialTrunc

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

/-- Time-layer version: on the sampled table `m ↦ ψ(m*dt)`, the difference at
layer `k` approximates `ψ'(k*dt)` to `Mtt*dt/2`. -/
theorem abs_dtDiff_at_sub_deriv_le {ψ : ℝ → ℝ} {dt Mtt : ℝ} (hdt : 0 < dt)
    {k : ℕ}
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc ((k : ℝ) * dt) ((k : ℝ) * dt + dt)))
    (hψM : ∀ s ∈ uIoo ((k : ℝ) * dt) ((k : ℝ) * dt + dt),
      |iteratedDeriv 2 ψ s| ≤ Mtt) :
    |dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - deriv ψ ((k : ℝ) * dt)| ≤ Mtt * dt / 2 := by
  have hbase := abs_dtDiff_sub_deriv_le
    (ψ := ψ) (t := (k : ℝ) * dt) (dt := dt) (Mtt := Mtt) hdt hψ1 hψc hψM
  have hk : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by
    push_cast
    ring
  have hEq : dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
      = dtDiff dt (fun m (_ : ℕ) => ψ ((k : ℝ) * dt + (m : ℝ) * dt)) 0 0 := by
    unfold dtDiff
    simp only [zero_add, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
    rw [hk]
  rw [hEq]
  simpa using hbase

/-- Spatial one-sided Taylor remainder in `dxDiff` form on a sampled grid:
`dxDiff dx (j ↦ ψ (j*dx)) j` differs from `deriv ψ (j*dx)` by at most
`M2 * dx / 2`. -/
theorem abs_dxDiff_sub_deriv_le {ψ : ℝ → ℝ} {dx M2 R : ℝ} (hdx : 0 < dx)
    (hR : |R| ≤ M2 * dx ^ 2 / 2)
    (h : ∀ x, ψ (x + dx) = ψ x + dx * deriv ψ x + R) (j : ℕ) :
    |dxDiff dx (fun i : ℕ => ψ ((i : ℝ) * dx)) j - deriv ψ ((j : ℝ) * dx)|
      ≤ M2 * dx / 2 := by
  have hj := time_diff_taylor (dt := dx) hdx (t := (j : ℝ) * dx) hR (h ((j : ℝ) * dx))
  have hcast : ((j + 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx + dx := by
    push_cast
    ring
  have hdiff : dxDiff dx (fun i : ℕ => ψ ((i : ℝ) * dx)) j
      = (ψ ((j : ℝ) * dx + dx) - ψ ((j : ℝ) * dx)) / dx := by
    unfold dxDiff
    simp only [hcast]
  rw [hdiff]
  exact hj

/-- Constant-coefficient `diffDiv` is the three-point central second
difference times `K` (for interior index `j ≥ 1`). -/
theorem diffDiv_const {dx K : ℝ} (hdx : dx ≠ 0) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    diffDiv dx (fun _ => K) v j
      = K * (v (j + 1) - 2 * v j + v (j - 1)) / dx ^ 2 := by
  have hjm : j - 1 + 1 = j := by omega
  unfold diffDiv divX dxDiff
  simp only [hjm]
  field_simp [hdx]
  ring

theorem dxDiff_sample (ψ : ℝ → ℝ) (dx : ℝ) (j : ℕ) :
    dxDiff dx (fun i : ℕ => ψ ((i : ℝ) * dx)) j
      = (ψ (((j + 1 : ℕ) : ℝ) * dx) - ψ ((j : ℝ) * dx)) / dx := by
  unfold dxDiff
  rfl

theorem DeltaX_sample (ψ : ℝ → ℝ) (dx : ℝ) (j : ℕ) :
    DeltaX dx (fun i : ℕ => ψ ((i : ℝ) * dx)) j
      = (ψ (((j + 1 : ℕ) : ℝ) * dx) - ψ (((j - 1 : ℕ) : ℝ) * dx)) / (2 * dx) := by
  unfold DeltaX
  rfl

end FVMNew
