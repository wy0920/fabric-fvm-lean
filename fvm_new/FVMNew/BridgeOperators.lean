import FVMNew.BridgeTaylor2

/-!
# Elementary FVMNew operator identities

Constant-coefficient flux/divergence and central-difference identities used
when comparing the discrete operators with continuous counterparts.
-/

namespace FVMNew

open FVM

theorem divX_const (dx a : ℝ) (j : ℕ) :
    divX dx (fun _ : ℕ => a) j = 0 := by
  unfold divX
  ring

/-- `DeltaX` is the average of the forward differences at `j` and `j-1`
(for `j ≥ 1`). -/
theorem DeltaX_eq_dxDiff_add {dx : ℝ} (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    DeltaX dx v j = (dxDiff dx v j + dxDiff dx v (j - 1)) / 2 := by
  have hjm : j - 1 + 1 = j := by omega
  unfold DeltaX dxDiff
  rw [hjm]
  field_simp
  ring

/-- Constant-coefficient `fluxDiv` is `a * DeltaX`. -/
theorem fluxDiv_const {dx a : ℝ} (hdx : dx ≠ 0) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    fluxDiv dx (fun _ : ℕ => a) v j = a * DeltaX dx v j := by
  have hjm : j - 1 + 1 = j := by omega
  unfold fluxDiv avg DeltaX
  rw [hjm]
  field_simp [hdx]
  ring

/-- Constant-coefficient `fluxDiv` consistency: on a sampled `C^3` grid it
approximates `a * φ'` to `|a| * M3 * dx^2 / 6`. -/
theorem abs_fluxDiv_const_sample_sub_deriv_le
    {φ : ℝ → ℝ} {dx a M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - a * deriv φ ((j : ℝ) * dx)| ≤ |a| * (M3 * dx ^ 2 / 6) := by
  rw [fluxDiv_const (ne_of_gt hdx) (fun i : ℕ => φ ((i : ℝ) * dx)) hj]
  have hd := abs_DeltaX_sample_sub_deriv_le (φ := φ) (dx := dx) (M3 := M3) hdx hφ hM hj
  have hfac : a * DeltaX dx (fun i : ℕ => φ ((i : ℝ) * dx)) j
      - a * deriv φ ((j : ℝ) * dx)
      = a * (DeltaX dx (fun i : ℕ => φ ((i : ℝ) * dx)) j - deriv φ ((j : ℝ) * dx)) := by
    ring
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg a)

/-- Variable-coefficient `diffDiv` decomposed into a constant-coefficient
central second difference plus the coefficient-variation correction term. -/
theorem diffDiv_variable_eq {dx : ℝ} (hdx : dx ≠ 0) (K v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    diffDiv dx K v j
      = K j * (v (j + 1) - 2 * v j + v (j - 1)) / dx ^ 2
        + (K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2 := by
  have hjm : j - 1 + 1 = j := by omega
  unfold diffDiv divX dxDiff
  simp only [hjm]
  field_simp [hdx]
  ring

end FVMNew
