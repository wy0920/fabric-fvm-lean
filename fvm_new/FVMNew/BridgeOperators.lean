import FVMNew.BridgeTaylor2

/-!
# Elementary FVMNew operator identities

Constant-coefficient flux/divergence and central-difference identities used
when comparing the discrete operators with continuous counterparts.
-/

namespace FVMNew

open FVM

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

end FVMNew
