import FVMNew.BridgeTaylor2

/-!
# Elementary FVMNew operator identities

Constant-coefficient flux/divergence and central-difference identities used
when comparing the discrete operators with continuous counterparts.
-/

namespace FVMNew

open Set
open FVM

theorem divX_const (dx a : ℝ) (j : ℕ) :
    divX dx (fun _ : ℕ => a) j = 0 := by
  unfold divX
  ring

/-- Discrete product rule for `divX` (for `j ≥ 1`). -/
theorem divX_mul_eq {dx : ℝ} (hdx : dx ≠ 0) (a v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    divX dx (fun i : ℕ => a i * v i) j
      = a j * divX dx v j + v (j - 1) * divX dx a j := by
  have hjm : j - 1 + 1 = j := by omega
  unfold divX
  simp only [hjm]
  field_simp [hdx]
  ring

theorem fluxDiv_eq_divX_avg (dx : ℝ) (K v : Grid) (j : ℕ) :
    fluxDiv dx K v j = divX dx (fun i : ℕ => K i * avg v i) j := by
  unfold fluxDiv divX
  rfl

/-- Product form of the variable-coefficient flux:
`fluxDiv = K_j * divX(avg v) + avg v_{j-1} * divX K` (for `j ≥ 1`). -/
theorem fluxDiv_divX_mul_eq {dx : ℝ} (hdx : dx ≠ 0) (K v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    fluxDiv dx K v j
      = K j * divX dx (avg v) j + avg v (j - 1) * divX dx K j := by
  rw [fluxDiv_eq_divX_avg, divX_mul_eq hdx K (avg v) hj]

/-- `divX` of the cell average is the centred slope `DeltaX` (for `j ≥ 1`). -/
theorem divX_avg_eq_DeltaX (dx : ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    divX dx (avg v) j = DeltaX dx v j := by
  have hjm : j - 1 + 1 = j := by omega
  unfold divX avg DeltaX
  simp only [hjm]
  field_simp
  ring

/-- `divX` at `j` is the forward difference `dxDiff` at `j-1` (for `j ≥ 1`). -/
theorem divX_eq_dxDiff_pred (dx : ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    divX dx v j = dxDiff dx v (j - 1) := by
  have hjm : j - 1 + 1 = j := by omega
  unfold divX dxDiff
  simp only [hjm]

/-- A sampled coefficient's `divX` approximates its derivative with the
one-sided Taylor error `M2*dx/2`. -/
theorem abs_divX_sample_sub_deriv_le
    {κ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hκ : ContDiff ℝ 2 κ)
    (hM2 : ∀ y, |iteratedDeriv 2 κ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j
        - deriv κ (((j - 1 : ℕ) : ℝ) * dx)|
      ≤ M2 * dx / 2 := by
  let x : ℝ := ((j - 1 : ℕ) : ℝ) * dx
  have hxeq : (j : ℝ) * dx = x + dx := by
    dsimp [x]
    rw [Nat.cast_sub hj]
    norm_num
    ring
  have hsmooth : ∀ y, ContDiffAt ℝ 1 κ y := by
    intro y
    exact (hκ.contDiffAt (x := y)).of_le (by norm_num)
  have h := taylor1_bound (f := κ) (x₀ := x) (x := x + dx) (M := M2)
    (by linarith [hdx]) hsmooth hκ.contDiffOn (fun y _ => hM2 y)
  rw [show x + dx - x = dx by ring, abs_of_pos hdx] at h
  rw [divX_eq_dxDiff_pred dx (fun i : ℕ => κ ((i : ℝ) * dx)) hj]
  unfold dxDiff
  have hjm : j - 1 + 1 = j := by omega
  simp only [hjm]
  rw [hxeq]
  have hdiv : (κ (x + dx) - κ x) / dx - deriv κ x
      = (κ (x + dx) - (κ x + dx * deriv κ x)) / dx := by
    field_simp [ne_of_gt hdx]
    ring
  rw [hdiv, abs_div, abs_of_pos hdx]
  calc
    |κ (x + dx) - (κ x + dx * deriv κ x)| / dx
        ≤ (M2 * dx ^ 2 / 2) / dx := div_le_div_of_nonneg_right h hdx.le
    _ = M2 * dx / 2 := by
      field_simp [ne_of_gt hdx]

/-- Absolute bound on a sampled coefficient's `divX` via its derivative and
the one-sided Taylor error `M2*dx/2`. -/
theorem abs_divX_sample_le
    {κ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hκ : ContDiff ℝ 2 κ)
    (hM2 : ∀ y, |iteratedDeriv 2 κ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j|
      ≤ |deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2 := by
  have h := abs_divX_sample_sub_deriv_le (κ := κ) (dx := dx) (M2 := M2) hdx hκ hM2 hj
  have heq : divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j
      = (divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j
          - deriv κ (((j - 1 : ℕ) : ℝ) * dx)) + deriv κ (((j - 1 : ℕ) : ℝ) * dx) := by ring
  rw [heq]
  calc
    |(divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j
        - deriv κ (((j - 1 : ℕ) : ℝ) * dx))
        + deriv κ (((j - 1 : ℕ) : ℝ) * dx)|
        ≤ |divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j
            - deriv κ (((j - 1 : ℕ) : ℝ) * dx)|
          + |deriv κ (((j - 1 : ℕ) : ℝ) * dx)| := abs_add_le _ _
    _ ≤ M2 * dx / 2 + |deriv κ (((j - 1 : ℕ) : ℝ) * dx)| := by linarith [h]
    _ = |deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2 := by ring

/-- `dxDiff` at `j-1` is `divX` at `j`: derivative Taylor corollary. -/
theorem abs_dxDiff_sample_pred_sub_deriv_le
    {φ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - deriv φ (((j - 1 : ℕ) : ℝ) * dx)|
      ≤ M2 * dx / 2 := by
  rw [← divX_eq_dxDiff_pred dx (fun i : ℕ => φ ((i : ℝ) * dx)) hj]
  exact abs_divX_sample_sub_deriv_le hdx hφ hM2 hj

/-- Absolute bound on `dxDiff` at `j-1` via the derivative and `M2*dx/2`. -/
theorem abs_dxDiff_sample_pred_le
    {φ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
      ≤ |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2 := by
  rw [← divX_eq_dxDiff_pred dx (fun i : ℕ => φ ((i : ℝ) * dx)) hj]
  exact abs_divX_sample_le hdx hφ hM2 hj

/-- Boundary (`j = 0`) one-sided derivative approximation. -/
theorem abs_dxDiff_sample_zero_sub_deriv_le
    {φ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0 - deriv φ 0|
      ≤ M2 * dx / 2 := by
  simpa using abs_dxDiff_sample_pred_sub_deriv_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ hM2 (j := 1) (by norm_num)

/-- Absolute boundary one-sided difference bound. -/
theorem abs_dxDiff_sample_zero_le
    {φ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0|
      ≤ |deriv φ 0| + M2 * dx / 2 := by
  simpa using abs_dxDiff_sample_pred_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ hM2 (j := 1) (by norm_num)

/-- Boundary diffusion flux at the left boundary: the `(2/dx)*D0*dxDiff 0`
term approximates `(2/dx)*D0*φ'(0)` with error `|D0|*M2`. -/
theorem abs_boundary_diffusion_flux_zero_sub_deriv_le
    {φ : ℝ → ℝ} {D0 dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |(2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - (2 / dx) * D0 * deriv φ 0|
      ≤ |D0| * M2 := by
  have h := abs_dxDiff_sample_zero_sub_deriv_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ hM2
  have hfac : (2 / dx) * D0 * (dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - deriv φ 0)
      = (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - (2 / dx) * D0 * deriv φ 0 := by ring
  rw [← hfac]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / dx)]
  have hle := mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ (2 / dx) * |D0|)
  calc
    (2 / dx) * |D0|
        * |dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0 - deriv φ 0|
        ≤ (2 / dx) * |D0| * (M2 * dx / 2) := hle
    _ = |D0| * M2 := by
      field_simp [ne_of_gt hdx]

/-- Boundary diffusion flux at the right boundary (`j ≥ 1`, `dxDiff` at
`j-1`): approximates `(2/dx)*D0*φ'((j-1)dx)` with error `|D0|*M2`. -/
theorem abs_boundary_diffusion_flux_pred_sub_deriv_le
    {φ : ℝ → ℝ} {D0 dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |(2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)|
      ≤ |D0| * M2 := by
  have h := abs_dxDiff_sample_pred_sub_deriv_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ hM2 hj
  have hfac : (2 / dx) * D0 * (dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - deriv φ (((j - 1 : ℕ) : ℝ) * dx))
      = (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx) := by ring
  rw [← hfac]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / dx)]
  have hle := mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ (2 / dx) * |D0|)
  calc
    (2 / dx) * |D0|
        * |dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
            - deriv φ (((j - 1 : ℕ) : ℝ) * dx)|
        ≤ (2 / dx) * |D0| * (M2 * dx / 2) := hle
    _ = |D0| * M2 := by
      field_simp [ne_of_gt hdx]

/-- Boundary convection-diffusion combination appearing in the T/C boundary
equations: `a*dxDiff + (2/dx)*D0*dxDiff` approximates its continuous
counterpart with error `|a|*M2*dx/2 + |D0|*M2`. -/
theorem abs_boundary_convection_diffusion_zero_sub_deriv_le
    {φ : ℝ → ℝ} {a D0 dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - (a * deriv φ 0 + (2 / dx) * D0 * deriv φ 0)|
      ≤ |a| * (M2 * dx / 2) + |D0| * M2 := by
  have h1 := abs_dxDiff_sample_zero_sub_deriv_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ hM2
  have h2 := abs_boundary_diffusion_flux_zero_sub_deriv_le
    (φ := φ) (D0 := D0) (dx := dx) (M2 := M2) hdx hφ hM2
  have hA : |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - a * deriv φ 0| ≤ |a| * (M2 * dx / 2) := by
    have heq : a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0 - a * deriv φ 0
        = a * (dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0 - deriv φ 0) := by ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have htri : |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - (a * deriv φ 0 + (2 / dx) * D0 * deriv φ 0)|
      ≤ |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0 - a * deriv φ 0|
        + |(2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
            - (2 / dx) * D0 * deriv φ 0| := by
    have heq : a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
          + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
          - (a * deriv φ 0 + (2 / dx) * D0 * deriv φ 0)
        = (a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0 - a * deriv φ 0)
          + ((2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
              - (2 / dx) * D0 * deriv φ 0) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, h2]

/-- Right-boundary (`dxDiff` at `j-1`) version of the convection-diffusion
Taylor combination. -/
theorem abs_boundary_convection_diffusion_pred_sub_deriv_le
    {φ : ℝ → ℝ} {a D0 dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
            + (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx))|
      ≤ |a| * (M2 * dx / 2) + |D0| * M2 := by
  have h1 := abs_dxDiff_sample_pred_sub_deriv_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ hM2 hj
  have h2 := abs_boundary_diffusion_flux_pred_sub_deriv_le
    (φ := φ) (D0 := D0) (dx := dx) (M2 := M2) hdx hφ hM2 hj
  have hA : |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)|
      ≤ |a| * (M2 * dx / 2) := by
    have heq : a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
          - a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
        = a * (dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
            - deriv φ (((j - 1 : ℕ) : ℝ) * dx)) := by ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have htri : |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
            + (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx))|
      ≤ |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
            - a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)|
        + |(2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
            - (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)| := by
    have heq : a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
          + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
          - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
              + (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx))
        = (a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
              - a * deriv φ (((j - 1 : ℕ) : ℝ) * dx))
          + ((2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
              - (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, h2]

/-- Left-boundary convection-diffusion plus Robin term, as in `hTb0` and
`hCab0`: adding the algebraic Robin term does not change the Taylor error. -/
theorem abs_boundary_robin_zero_sub_deriv_le
    {φ : ℝ → ℝ} {a D0 B Rt dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        + (2 / dx) * (D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
            - (φ 0 - B) / Rt)
        - (a * deriv φ 0
            + (2 / dx) * (D0 * deriv φ 0 - (φ 0 - B) / Rt))|
      ≤ |a| * (M2 * dx / 2) + |D0| * M2 := by
  have h := abs_boundary_convection_diffusion_zero_sub_deriv_le
    (φ := φ) (a := a) (D0 := D0) (dx := dx) (M2 := M2) hdx hφ hM2
  have hEq : a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        + (2 / dx) * (D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
            - (φ 0 - B) / Rt)
        - (a * deriv φ 0
            + (2 / dx) * (D0 * deriv φ 0 - (φ 0 - B) / Rt))
      = a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        + (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - (a * deriv φ 0 + (2 / dx) * D0 * deriv φ 0) := by
    field_simp [ne_of_gt hdx]
    ring
  rw [hEq]
  exact h

/-- Right-boundary version with the Robin term `(B - φ(j*dx))/Rt`, as in
`hTbM` and `hCabM` (`j=M`). -/
theorem abs_boundary_robin_pred_sub_deriv_le
    {φ : ℝ → ℝ} {a D0 B Rt dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
            - D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1))
        - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
            + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
                - D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)))|
      ≤ |a| * (M2 * dx / 2) + |D0| * M2 := by
  have h := abs_boundary_convection_diffusion_pred_sub_deriv_le
    (φ := φ) (a := a) (D0 := -D0) (dx := dx) (M2 := M2) hdx hφ hM2 hj
  have hEq : a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
            - D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1))
        - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
            + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
                - D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)))
      = a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        + (2 / dx) * (-D0) * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
            + (2 / dx) * (-D0) * deriv φ (((j - 1 : ℕ) : ℝ) * dx)) := by
    field_simp [ne_of_gt hdx]
    ring
  rw [hEq]
  simpa [abs_neg] using h

/-- Right-boundary W equation has the opposite diffusion sign:
`-(2/dx)*D0*dxDiff` approximates `-(2/dx)*D0*φ'` with the same error. -/
theorem abs_boundary_diffusion_flux_pred_neg_sub_deriv_le
    {φ : ℝ → ℝ} {D0 dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |-((2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1))
        - (-((2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)))|
      ≤ |D0| * M2 := by
  have h := abs_boundary_diffusion_flux_pred_sub_deriv_le
    (φ := φ) (D0 := D0) (dx := dx) (M2 := M2) hdx hφ hM2 hj
  have heq : -((2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1))
        - (-((2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)))
      = -((2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
          - (2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx)) := by ring
  rw [heq, abs_neg]
  exact h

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

/-- Constant-coefficient diffusion estimate: the `M3*dx/3` bound scaled by
`|d|` (with no coefficient-variation term). -/
theorem abs_diffDiv_const_sub_second_le
    {φ : ℝ → ℝ} {d dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - d * iteratedDeriv 2 φ ((j : ℝ) * dx)|
      ≤ |d| * (M3 * dx / 3) := by
  rw [diffDiv_const (ne_of_gt hdx) (fun i : ℕ => φ ((i : ℝ) * dx)) hj]
  have h := abs_centralSecondDiff_sub_iteratedDeriv_two_le
    (φ := φ) (x := (j : ℝ) * dx) (dx := dx) (M3 := M3) hdx hφ hM
  have hcastp : ((j + 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx + dx := by push_cast; ring
  have hcastm : ((j - 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx - dx := by
    rw [Nat.cast_sub hj]
    norm_num
    ring
  rw [hcastp, hcastm]
  have hfac : d * (φ ((j : ℝ) * dx + dx) - 2 * φ ((j : ℝ) * dx)
        + φ ((j : ℝ) * dx - dx)) / dx ^ 2
      - d * iteratedDeriv 2 φ ((j : ℝ) * dx)
      = d * (((φ ((j : ℝ) * dx + dx) - 2 * φ ((j : ℝ) * dx)
        + φ ((j : ℝ) * dx - dx)) / dx ^ 2) - iteratedDeriv 2 φ ((j : ℝ) * dx)) := by ring
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Variable-coefficient `fluxDiv` decomposed into a constant-coefficient
centred flux plus a coefficient-variation correction at the left face. -/
theorem fluxDiv_variable_eq {dx : ℝ} (hdx : dx ≠ 0) (K v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    fluxDiv dx K v j
      = K j * DeltaX dx v j
        + (K j - K (j - 1)) * avg v (j - 1) / dx := by
  have hjm : j - 1 + 1 = j := by omega
  unfold fluxDiv avg DeltaX
  rw [hjm]
  field_simp [hdx]
  ring

/-- Residual of the variable-coefficient `diffDiv` against `K_j * φ''`
bounded by the constant-coefficient Taylor error plus the coefficient-
variation term. -/
theorem abs_diffDiv_variable_sub_const_second_le
    {φ : ℝ → ℝ} {K : Grid} {dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |diffDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * iteratedDeriv 2 φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx / 3)
        + |(K j - K (j - 1))
            * (φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx))| / dx ^ 2 := by
  let v : Grid := fun i : ℕ => φ ((i : ℝ) * dx)
  have hdec := diffDiv_variable_eq (ne_of_gt hdx) K v hj
  rw [hdec]
  have hcenter : K j * (v (j + 1) - 2 * v j + v (j - 1)) / dx ^ 2
      = K j * diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j := by
    rw [diffDiv_const (ne_of_gt hdx) v hj]
    ring
  rw [hcenter]
  have hc := abs_diffDiv_one_sample_second_deriv_le
    (φ := φ) (dx := dx) (M3 := M3) hdx hφ hM hj
  have hc' : |diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
      - iteratedDeriv 2 φ ((j : ℝ) * dx)| ≤ M3 * dx / 3 := hc
  have htri : |K j * diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
        + (K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2
        - K j * iteratedDeriv 2 φ ((j : ℝ) * dx)|
      ≤ |K j * diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
          + (K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2
          - K j * iteratedDeriv 2 φ ((j : ℝ) * dx)| := le_refl _
  have heq : K j * diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
        + (K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2
        - K j * iteratedDeriv 2 φ ((j : ℝ) * dx)
      = K j * (diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
          - iteratedDeriv 2 φ ((j : ℝ) * dx))
        + (K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2 := by
    ring
  rw [heq]
  have hle := abs_add_le
    (K j * (diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
      - iteratedDeriv 2 φ ((j : ℝ) * dx)))
    ((K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2)
  have hmul : |K j * (diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
      - iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |K j| * (M3 * dx / 3) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
  have hterm : |(K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2|
      = |(K j - K (j - 1)) * (v j - v (j - 1))| / dx ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < dx ^ 2)]
  calc
    |K j * (diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
        - iteratedDeriv 2 φ ((j : ℝ) * dx))
        + (K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2|
        ≤ |K j * (diffDiv dx (fun _ : ℕ => (1 : ℝ)) v j
            - iteratedDeriv 2 φ ((j : ℝ) * dx))|
          + |(K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2| := hle
    _ ≤ |K j| * (M3 * dx / 3)
          + |(K j - K (j - 1)) * (v j - v (j - 1)) / dx ^ 2| := by
        linarith [hmul]
    _ = |K j| * (M3 * dx / 3)
          + |(K j - K (j - 1))
              * (φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx))| / dx ^ 2 := by
        rw [hterm]

/-- Quantified form of `abs_diffDiv_variable_sub_const_second_le`: if the
coefficient difference is `O(LK*dx)` and the sampled value difference is
`O(G*dx)`, the coefficient-variation correction is bounded by `LK*G`. -/
theorem abs_diffDiv_variable_sub_const_second_le_of_bounds
    {φ : ℝ → ℝ} {K : Grid} {dx M3 LK G : ℝ}
    (hdx : 0 < dx) (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx)
    (hφdiff : |φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx)| ≤ G * dx) :
    |diffDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * iteratedDeriv 2 φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx / 3) + LK * G := by
  have hbase := abs_diffDiv_variable_sub_const_second_le
    (φ := φ) (K := K) (dx := dx) (M3 := M3) hdx hφ hM hj
  have hLK0 : 0 ≤ LK := by
    by_contra hneg
    push_neg at hneg
    have : LK * dx < 0 := mul_neg_of_neg_of_pos hneg hdx
    linarith [abs_nonneg (K j - K (j - 1)), hKdiff]
  have hG0 : 0 ≤ G := by
    by_contra hneg
    push_neg at hneg
    have : G * dx < 0 := mul_neg_of_neg_of_pos hneg hdx
    linarith [abs_nonneg (φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx)), hφdiff]
  have hdx2 : 0 < dx ^ 2 := by positivity
  have hcorr :
      |(K j - K (j - 1))
          * (φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx))| / dx ^ 2
        ≤ LK * G := by
    rw [abs_mul]
    have hnum : |K j - K (j - 1)|
        * |φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx)|
        ≤ (LK * dx) * (G * dx) :=
      mul_le_mul hKdiff hφdiff (abs_nonneg _) (mul_nonneg hLK0 hdx.le)
    calc
      |K j - K (j - 1)|
          * |φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx)| / dx ^ 2
          ≤ (LK * dx) * (G * dx) / dx ^ 2 :=
            div_le_div_of_nonneg_right hnum hdx2.le
      _ = LK * G := by
        field_simp [ne_of_gt hdx]
  linarith [hbase, hcorr]

/-- First-order Taylor bound for a sampled forward difference:
`|φ(x+dx)-φ x| ≤ dx*|φ'(x)| + M2*dx²/2`. -/
theorem abs_sampled_shift_diff_le
    {φ : ℝ → ℝ} {x dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |φ (x + dx) - φ x| ≤ dx * |deriv φ x| + M2 * dx ^ 2 / 2 := by
  have hsmooth : ∀ y, ContDiffAt ℝ 1 φ y := by
    intro y
    exact (hφ.contDiffAt (x := y)).of_le (by norm_num)
  have h := taylor1_bound (f := φ) (x₀ := x) (x := x + dx) (M := M2)
    (by linarith [hdx]) hsmooth hφ.contDiffOn (fun y _ => hM2 y)
  rw [show x + dx - x = dx by ring, abs_of_pos hdx] at h
  have htri : |φ (x + dx) - φ x|
      ≤ |φ (x + dx) - (φ x + dx * deriv φ x)| + |dx * deriv φ x| := by
    have heq : φ (x + dx) - φ x
        = (φ (x + dx) - (φ x + dx * deriv φ x)) + dx * deriv φ x := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_mul, abs_of_pos hdx] at htri
  linarith [htri, h]

/-- The quantified variable-coefficient bound with `G` expanded into the
one-step derivative and second-derivative Taylor terms. -/
theorem abs_diffDiv_variable_sub_const_second_le_of_smooth
    {φ : ℝ → ℝ} {K : Grid} {dx M2 M3 LK : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx) :
    |diffDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * iteratedDeriv 2 φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx / 3)
        + LK * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hshift := abs_sampled_shift_diff_le
    (φ := φ) (x := ((j - 1 : ℕ) : ℝ) * dx) (dx := dx) (M2 := M2) hdx hφ2 hM2
  have hxeq : ((j - 1 : ℕ) : ℝ) * dx + dx = (j : ℝ) * dx := by
    rw [Nat.cast_sub hj]
    norm_num
    ring
  rw [hxeq] at hshift
  have hG : |φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx)|
      ≤ (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2) * dx := by
    have heq : dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2
        = (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2) * dx := by ring
    linarith [hshift]
  exact abs_diffDiv_variable_sub_const_second_le_of_bounds hdx hφ hM3 hj hKdiff hG

/-- Variable-coefficient `fluxDiv` against `K_j * φ'`: the constant-coefficient
central-difference Taylor error plus the face coefficient-variation term. -/
theorem abs_fluxDiv_variable_sub_const_deriv_le
    {φ : ℝ → ℝ} {K : Grid} {dx M3 LK : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * deriv φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + LK * |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)| := by
  let v : Grid := fun i : ℕ => φ ((i : ℝ) * dx)
  rw [fluxDiv_variable_eq (ne_of_gt hdx) K v hj]
  have hdelta := abs_DeltaX_sample_sub_deriv_le
    (φ := φ) (dx := dx) (M3 := M3) hdx hφ hM hj
  have hK0 : 0 ≤ LK := by
    by_contra hneg
    push_neg at hneg
    have : LK * dx < 0 := mul_neg_of_neg_of_pos hneg hdx
    linarith [abs_nonneg (K j - K (j - 1)), hKdiff]
  have hc : |K j * DeltaX dx v j - K j * deriv φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx ^ 2 / 6) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hdelta (abs_nonneg _)
  have hcorr : |(K j - K (j - 1)) * avg v (j - 1) / dx|
      ≤ LK * |avg v (j - 1)| := by
    rw [abs_div, abs_of_pos hdx, abs_mul]
    have hnum : |K j - K (j - 1)| * |avg v (j - 1)|
        ≤ (LK * dx) * |avg v (j - 1)| :=
      mul_le_mul_of_nonneg_right hKdiff (abs_nonneg _)
    calc
      |K j - K (j - 1)| * |avg v (j - 1)| / dx
          ≤ (LK * dx) * |avg v (j - 1)| / dx :=
            div_le_div_of_nonneg_right hnum hdx.le
      _ = LK * |avg v (j - 1)| := by
        field_simp [ne_of_gt hdx]
  have hsum := abs_add_le
    (K j * DeltaX dx v j - K j * deriv φ ((j : ℝ) * dx))
    ((K j - K (j - 1)) * avg v (j - 1) / dx)
  have heq : K j * DeltaX dx v j
        + (K j - K (j - 1)) * avg v (j - 1) / dx
        - K j * deriv φ ((j : ℝ) * dx)
      = (K j * DeltaX dx v j - K j * deriv φ ((j : ℝ) * dx))
        + (K j - K (j - 1)) * avg v (j - 1) / dx := by ring
  rw [heq]
  linarith [hsum, hc, hcorr]

/-- Product-rule form of the variable-coefficient flux estimate, with no
coefficient Lipschitz assumption: the coefficient variation is kept as
`|avg v(j-1)| * |divX K j|`. -/
theorem abs_fluxDiv_variable_sub_const_deriv_le_divX
    {φ : ℝ → ℝ} {K : Grid} {dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * deriv φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
          * |divX dx K j| := by
  let v : Grid := fun i : ℕ => φ ((i : ℝ) * dx)
  rw [fluxDiv_divX_mul_eq (ne_of_gt hdx) K v hj]
  rw [divX_avg_eq_DeltaX dx v hj]
  have hdelta := abs_DeltaX_sample_sub_deriv_le
    (φ := φ) (dx := dx) (M3 := M3) hdx hφ hM hj
  have htri : |K j * DeltaX dx v j + avg v (j - 1) * divX dx K j
        - K j * deriv φ ((j : ℝ) * dx)|
      ≤ |K j * (DeltaX dx v j - deriv φ ((j : ℝ) * dx))|
        + |avg v (j - 1) * divX dx K j| := by
    have heq : K j * DeltaX dx v j + avg v (j - 1) * divX dx K j
          - K j * deriv φ ((j : ℝ) * dx)
        = K j * (DeltaX dx v j - deriv φ ((j : ℝ) * dx))
          + avg v (j - 1) * divX dx K j := by ring
    rw [heq]
    exact abs_add_le _ _
  have h1 : |K j * (DeltaX dx v j - deriv φ ((j : ℝ) * dx))|
      ≤ |K j| * (M3 * dx ^ 2 / 6) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdelta (abs_nonneg _)
  have h2 : |avg v (j - 1) * divX dx K j|
      = |avg v (j - 1)| * |divX dx K j| := abs_mul _ _
  dsimp [v] at htri h1 h2 ⊢
  rw [h2] at htri
  exact le_trans htri (add_le_add h1 le_rfl)

/-- Variable-coefficient flux estimate with a sampled smooth coefficient `κ`:
the coefficient-variation term is written with `κ'((j-1)dx)` plus its
`M2*dx/2` Taylor error. -/
theorem abs_fluxDiv_variable_sample_sub_const_deriv_le
    {φ κ : ℝ → ℝ} {dx M2κ M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    (hκ : ContDiff ℝ 2 κ)
    (hM2κ : ∀ y, |iteratedDeriv 2 κ y| ≤ M2κ)
    {j : ℕ} (hj : 1 ≤ j) :
    |fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
        (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)|
      ≤ |κ ((j : ℝ) * dx)| * (M3 * dx ^ 2 / 6)
        + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
          * (|deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2κ * dx / 2) := by
  have h := abs_fluxDiv_variable_sub_const_deriv_le_divX
    (φ := φ) (K := fun i : ℕ => κ ((i : ℝ) * dx)) (dx := dx) (M3 := M3)
    hdx hφ hM3 hj
  have hK := abs_divX_sample_le (κ := κ) (dx := dx) (M2 := M2κ) hdx hκ hM2κ hj
  have hmul : |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
        * |divX dx (fun i : ℕ => κ ((i : ℝ) * dx)) j|
      ≤ |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
        * (|deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2κ * dx / 2) :=
    mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  linarith [h, hmul]

/-- Diffusion estimate with a sampled smooth coefficient `δ`: the
coefficient-variation term is written via `δ'((j-1)dx)` and `φ'((j-1)dx)`
with their `M2*dx/2` Taylor errors. -/
theorem abs_diffDiv_variable_sample_sub_const_second_le
    {φ δ : ℝ → ℝ} {dx M2φ M2δ M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM2φ : ∀ y, |iteratedDeriv 2 φ y| ≤ M2φ)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    (hδ : ContDiff ℝ 2 δ)
    (hM2δ : ∀ y, |iteratedDeriv 2 δ y| ≤ M2δ)
    {j : ℕ} (hj : 1 ≤ j) :
    |diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
        (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx)|
      ≤ |δ ((j : ℝ) * dx)| * (M3 * dx / 3)
        + (|deriv δ (((j - 1 : ℕ) : ℝ) * dx)| + M2δ * dx / 2)
          * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2φ * dx / 2) := by
  let D : Grid := fun i : ℕ => δ ((i : ℝ) * dx)
  let v : Grid := fun i : ℕ => φ ((i : ℝ) * dx)
  have hbase := abs_diffDiv_variable_sub_const_second_le
    (φ := φ) (K := D) (dx := dx) (M3 := M3) hdx hφ hM3 hj
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hD := abs_divX_sample_le (κ := δ) (dx := dx) (M2 := M2δ) hdx hδ hM2δ hj
  have hV := abs_dxDiff_sample_pred_le (φ := φ) (dx := dx) (M2 := M2φ) hdx hφ2 hM2φ hj
  have hM2δ0 : 0 ≤ M2δ := le_trans (abs_nonneg _) (hM2δ 0)
  have hM2φ0 : 0 ≤ M2φ := le_trans (abs_nonneg _) (hM2φ 0)
  have hcorr_eq : |(D j - D (j - 1)) * (v j - v (j - 1))| / dx ^ 2
      = |divX dx D j| * |dxDiff dx v (j - 1)| := by
    have hjm : j - 1 + 1 = j := by omega
    have hv : dxDiff dx v (j - 1) = (v j - v (j - 1)) / dx := by
      unfold dxDiff
      simp only [hjm]
    rw [hv]
    unfold divX
    rw [abs_mul, abs_div, abs_of_pos hdx, abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  have hcorr_le : |(D j - D (j - 1)) * (v j - v (j - 1))| / dx ^ 2
      ≤ (|deriv δ (((j - 1 : ℕ) : ℝ) * dx)| + M2δ * dx / 2)
        * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2φ * dx / 2) := by
    rw [hcorr_eq]
    exact mul_le_mul hD hV (abs_nonneg _) (by positivity)
  dsimp [D, v] at hbase ⊢
  linarith [hbase, hcorr_le]

theorem abs_avg_le (v : Grid) (j : ℕ) :
    |avg v j| ≤ (|v j| + |v (j + 1)|) / 2 := by
  unfold avg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- The sampled average at `j-1` differs from the node value `φ(j*dx)` by
half the one-step Taylor remainder bound. -/
theorem abs_avg_sample_sub_point_le
    {φ : ℝ → ℝ} {dx M2 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    {j : ℕ} (hj : 1 ≤ j) :
    |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1) - φ ((j : ℝ) * dx)|
      ≤ (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2 := by
  have hshift := abs_sampled_shift_diff_le
    (φ := φ) (x := ((j - 1 : ℕ) : ℝ) * dx) (dx := dx) (M2 := M2) hdx hφ hM2
  have hxeq : ((j - 1 : ℕ) : ℝ) * dx + dx = (j : ℝ) * dx := by
    rw [Nat.cast_sub hj]
    norm_num
    ring
  rw [hxeq] at hshift
  have hjm : j - 1 + 1 = j := by omega
  unfold avg
  simp only [hjm]
  have heq : (φ (((j - 1 : ℕ) : ℝ) * dx) + φ ((j : ℝ) * dx)) / 2
        - φ ((j : ℝ) * dx)
      = -(φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx)) / 2 := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [hshift]

/-- Centered form of the variable-coefficient `fluxDiv` estimate: the
`avg` residue is written around the node value `φ(j*dx)` using
`abs_avg_sample_sub_point_le`. -/
theorem abs_fluxDiv_variable_sub_const_deriv_le_centered
    {φ : ℝ → ℝ} {K : Grid} {dx M2 M3 LK : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * deriv φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + LK * (|φ ((j : ℝ) * dx)|
            + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2) := by
  have h := abs_fluxDiv_variable_sub_const_deriv_le
    (φ := φ) (K := K) (dx := dx) (M3 := M3) (LK := LK) hdx hφ hM3 hj hKdiff
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have havg := abs_avg_sample_sub_point_le
    (φ := φ) (dx := dx) (M2 := M2) hdx hφ2 hM2 hj
  have hK0 : 0 ≤ LK := by
    by_contra hneg
    push_neg at hneg
    have : LK * dx < 0 := mul_neg_of_neg_of_pos hneg hdx
    linarith [abs_nonneg (K j - K (j - 1)), hKdiff]
  have hbound_avg :
      |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
        ≤ |φ ((j : ℝ) * dx)|
          + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2 := by
    have heq : avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
        = φ ((j : ℝ) * dx)
          + (avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1) - φ ((j : ℝ) * dx)) := by ring
    rw [heq]
    calc
      |φ ((j : ℝ) * dx)
          + (avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1) - φ ((j : ℝ) * dx))|
          ≤ |φ ((j : ℝ) * dx)|
            + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1) - φ ((j : ℝ) * dx)| :=
              abs_add_le _ _
      _ ≤ |φ ((j : ℝ) * dx)|
          + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2 := by
            linarith [havg]
  have hmul := mul_le_mul_of_nonneg_left hbound_avg hK0
  linarith [h, hmul]

/-- Pointwise (explicit-sample) form of
`abs_fluxDiv_variable_sub_const_deriv_le`, replacing the average by its
triangle bound. -/
theorem abs_fluxDiv_variable_sub_const_deriv_le_pointwise
    {φ : ℝ → ℝ} {K : Grid} {dx M3 LK : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - K j * deriv φ ((j : ℝ) * dx)|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + LK * (|φ (((j - 1 : ℕ) : ℝ) * dx)|
            + |φ ((j : ℝ) * dx)|) / 2 := by
  have h := abs_fluxDiv_variable_sub_const_deriv_le
    (φ := φ) (K := K) (dx := dx) (M3 := M3) (LK := LK) hdx hφ hM hj hKdiff
  have havg := abs_avg_le (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
  have hjm : j - 1 + 1 = j := by omega
  rw [hjm] at havg
  have hK0 : 0 ≤ LK := by
    by_contra hneg
    push_neg at hneg
    have : LK * dx < 0 := mul_neg_of_neg_of_pos hneg hdx
    linarith [abs_nonneg (K j - K (j - 1)), hKdiff]
  have hmul : LK * |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
      ≤ LK * (|φ (((j - 1 : ℕ) : ℝ) * dx)| + |φ ((j : ℝ) * dx)|) / 2 := by
    have := mul_le_mul_of_nonneg_left havg hK0
    linarith [this]
  linarith [h, hmul]

/-- Combined spatial variable-coefficient advection + diffusion residual
against `K_j*φ' + D_j*φ''`. -/
theorem abs_spatial_variable_operator_sub_le
    {φ : ℝ → ℝ} {K D : Grid} {dx M2 M3 LK LD : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx)
    (hDdiff : |D j - D (j - 1)| ≤ LD * dx) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + LK * (|φ (((j - 1 : ℕ) : ℝ) * dx)| + |φ ((j : ℝ) * dx)|) / 2
        + |D j| * (M3 * dx / 3)
        + LD * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2) := by
  have hA := abs_fluxDiv_variable_sub_const_deriv_le_pointwise
    (φ := φ) (K := K) (dx := dx) (M3 := M3) (LK := LK) hdx hφ hM3 hj hKdiff
  have hB := abs_diffDiv_variable_sub_const_second_le_of_smooth
    (φ := φ) (K := D) (dx := dx) (M2 := M2) (M3 := M3) (LK := LD)
    hdx hφ hM2 hM3 hj hDdiff
  have htri : |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - K j * deriv φ ((j : ℝ) * dx)|
        + |diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - D j * iteratedDeriv 2 φ ((j : ℝ) * dx)| := by
    have heq : fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (K j * deriv φ ((j : ℝ) * dx)
              + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - K j * deriv φ ((j : ℝ) * dx))
          + (diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - D j * iteratedDeriv 2 φ ((j : ℝ) * dx)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, hB]

/-- Node-centered combined spatial residual bound: uses the centered
variable-flux estimate, so only `φ(j*dx)` (not the old `avg`) appears in the
advection coefficient-variation term. -/
theorem abs_spatial_variable_operator_sub_le_centered
    {φ : ℝ → ℝ} {K D : Grid} {dx M2 M3 LK LD : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx)
    (hDdiff : |D j - D (j - 1)| ≤ LD * dx) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + LK * (|φ ((j : ℝ) * dx)|
            + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2)
        + |D j| * (M3 * dx / 3)
        + LD * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2) := by
  have hA := abs_fluxDiv_variable_sub_const_deriv_le_centered
    (φ := φ) (K := K) (dx := dx) (M2 := M2) (M3 := M3) (LK := LK)
    hdx hφ hM2 hM3 hj hKdiff
  have hB := abs_diffDiv_variable_sub_const_second_le_of_smooth
    (φ := φ) (K := D) (dx := dx) (M2 := M2) (M3 := M3) (LK := LD)
    hdx hφ hM2 hM3 hj hDdiff
  have htri : |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - K j * deriv φ ((j : ℝ) * dx)|
        + |diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - D j * iteratedDeriv 2 φ ((j : ℝ) * dx)| := by
    have heq : fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (K j * deriv φ ((j : ℝ) * dx)
              + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - K j * deriv φ ((j : ℝ) * dx))
          + (diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - D j * iteratedDeriv 2 φ ((j : ℝ) * dx)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, hB]

/-- No-Lipschitz combined spatial residual bound: the coefficient variations
are kept explicit as `|avg v_{j-1}|*|divX K_j|` and
`|(D_j-D_{j-1})*(φ(jdx)-φ((j-1)dx))|/dx²`. -/
theorem abs_spatial_variable_operator_sub_le_noLip
    {φ : ℝ → ℝ} {K D : Grid} {dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |K j| * (M3 * dx ^ 2 / 6)
        + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)| * |divX dx K j|
        + |D j| * (M3 * dx / 3)
        + |(D j - D (j - 1))
            * (φ ((j : ℝ) * dx) - φ (((j - 1 : ℕ) : ℝ) * dx))| / dx ^ 2 := by
  have hA := abs_fluxDiv_variable_sub_const_deriv_le_divX
    (φ := φ) (K := K) (dx := dx) (M3 := M3) hdx hφ hM hj
  have hB := abs_diffDiv_variable_sub_const_second_le
    (φ := φ) (K := D) (dx := dx) (M3 := M3) hdx hφ hM hj
  have htri : |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - K j * deriv φ ((j : ℝ) * dx)|
        + |diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - D j * iteratedDeriv 2 φ ((j : ℝ) * dx)| := by
    have heq : fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (K j * deriv φ ((j : ℝ) * dx)
              + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - K j * deriv φ ((j : ℝ) * dx))
          + (diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - D j * iteratedDeriv 2 φ ((j : ℝ) * dx)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, hB]

/-- Constant-coefficient spatial advection + diffusion residual bound. -/
theorem abs_spatial_const_operator_sub_le
    {φ : ℝ → ℝ} {a d dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (a * deriv φ ((j : ℝ) * dx)
            + d * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |a| * (M3 * dx ^ 2 / 6) + |d| * (M3 * dx / 3) := by
  have hA := abs_fluxDiv_const_sample_sub_deriv_le
    (φ := φ) (dx := dx) (a := a) (M3 := M3) hdx hφ hM hj
  have hB := abs_diffDiv_const_sub_second_le
    (φ := φ) (d := d) (dx := dx) (M3 := M3) hdx hφ hM hj
  have htri : |fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (a * deriv φ ((j : ℝ) * dx)
            + d * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - a * deriv φ ((j : ℝ) * dx)|
        + |diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - d * iteratedDeriv 2 φ ((j : ℝ) * dx)| := by
    have heq : fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (a * deriv φ ((j : ℝ) * dx)
              + d * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - a * deriv φ ((j : ℝ) * dx))
          + (diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - d * iteratedDeriv 2 φ ((j : ℝ) * dx)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, hB]

/-- Time-space separable prototype of the semidiscrete residual: the time
Taylor bound, the centered variable-coefficient flux bound and the
variable-coefficient diffusion bound are combined into one residual estimate. -/
theorem abs_time_plus_spatial_residual_le
    {ψ φ : ℝ → ℝ} {K D : Grid} {dx dt Mtt M2 M3 LK LD : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt)
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc 0 dt))
    (hψM : ∀ s ∈ uIoo 0 dt, |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 3 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j)
    (hKdiff : |K j - K (j - 1)| ≤ LK * dx)
    (hDdiff : |D j - D (j - 1)| ≤ LD * dx) :
    |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
        + fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (deriv ψ 0 + K j * deriv φ ((j : ℝ) * dx)
            + D j * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ Mtt * dt / 2
        + (|K j| * (M3 * dx ^ 2 / 6)
          + LK * (|φ ((j : ℝ) * dx)|
              + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2)
          + |D j| * (M3 * dx / 3)
          + LD * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2)) := by
  have hψc' : ContDiffOn ℝ 2 ψ (uIcc 0 (0 + dt)) := by simpa using hψc
  have hψM' : ∀ s ∈ uIoo 0 (0 + dt), |iteratedDeriv 2 ψ s| ≤ Mtt := by
    simpa using hψM
  have ht0 := abs_dtDiff_sub_deriv_le
    (ψ := ψ) (t := 0) (dt := dt) (Mtt := Mtt) hdt hψ1 hψc' hψM'
  have htj : dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
      = dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 0 := rfl
  have ht : |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0|
      ≤ Mtt * dt / 2 := by
    rw [htj]
    simpa using ht0
  have hs := abs_spatial_variable_operator_sub_le_centered
    (φ := φ) (K := K) (D := D) (dx := dx) (M2 := M2) (M3 := M3)
    (LK := LK) (LD := LD) hdx hφ hM2 hM3 hj hKdiff hDdiff
  let A := dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
  let B := fluxDiv dx K (fun i : ℕ => φ ((i : ℝ) * dx)) j
  let C := diffDiv dx D (fun i : ℕ => φ ((i : ℝ) * dx)) j
  let A0 := deriv ψ 0
  let B0 := K j * deriv φ ((j : ℝ) * dx)
  let C0 := D j * iteratedDeriv 2 φ ((j : ℝ) * dx)
  have htri : |A + B + C - (A0 + B0 + C0)|
      ≤ |A - A0| + |B - B0| + |C - C0| := by
    have heq : A + B + C - (A0 + B0 + C0) = (A - A0) + (B - B0) + (C - C0) := by ring
    rw [heq]
    calc
      |(A - A0) + (B - B0) + (C - C0)|
          ≤ |(A - A0) + (B - B0)| + |C - C0| := abs_add_le _ _
      _ ≤ (|A - A0| + |B - B0|) + |C - C0| := by
        have := abs_add_le (A - A0) (B - B0)
        linarith
      _ = |A - A0| + |B - B0| + |C - C0| := by ring
  have hB : |B - B0| ≤ |K j| * (M3 * dx ^ 2 / 6)
      + LK * (|φ ((j : ℝ) * dx)|
          + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2) := by
    simpa [B, B0] using
      (abs_fluxDiv_variable_sub_const_deriv_le_centered
        (φ := φ) (K := K) (dx := dx) (M2 := M2) (M3 := M3) (LK := LK)
        hdx hφ hM2 hM3 hj hKdiff).trans_eq rfl
  have hC : |C - C0| ≤ |D j| * (M3 * dx / 3)
      + LD * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2) := by
    simpa [C, C0] using
      (abs_diffDiv_variable_sub_const_second_le_of_smooth
        (φ := φ) (K := D) (dx := dx) (M2 := M2) (M3 := M3) (LK := LD)
        hdx hφ hM2 hM3 hj hDdiff)
  have hsum : |A - A0| + |B - B0| + |C - C0|
      ≤ Mtt * dt / 2
        + (|K j| * (M3 * dx ^ 2 / 6)
          + LK * (|φ ((j : ℝ) * dx)|
              + (dx * |deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx ^ 2 / 2) / 2)
          + |D j| * (M3 * dx / 3)
          + LD * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2 * dx / 2)) := by
    linarith [ht, hB, hC]
  exact htri.trans hsum

/-- Constant-coefficient time-space semidiscrete residual prototype:
`|dtDiff + a*Δx + d*δxx − (ψ' + a φ' + d φ'')|` bounded by
`Mtt*dt/2 + |a|*M3*dx²/6 + |d|*M3*dx/3`. -/
theorem abs_time_plus_spatial_const_residual_le
    {ψ φ : ℝ → ℝ} {a d dx dt Mtt M3 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt)
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc 0 dt))
    (hψM : ∀ s ∈ uIoo 0 dt, |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
        + fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (deriv ψ 0 + a * deriv φ ((j : ℝ) * dx)
            + d * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ Mtt * dt / 2 + |a| * (M3 * dx ^ 2 / 6) + |d| * (M3 * dx / 3) := by
  have hψc' : ContDiffOn ℝ 2 ψ (uIcc 0 (0 + dt)) := by simpa using hψc
  have hψM' : ∀ s ∈ uIoo 0 (0 + dt), |iteratedDeriv 2 ψ s| ≤ Mtt := by
    simpa using hψM
  have ht0 := abs_dtDiff_sub_deriv_le
    (ψ := ψ) (t := 0) (dt := dt) (Mtt := Mtt) hdt hψ1 hψc' hψM'
  have htj : dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
      = dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 0 := rfl
  have ht : |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0|
      ≤ Mtt * dt / 2 := by
    rw [htj]
    simpa using ht0
  have hs := abs_spatial_const_operator_sub_le
    (φ := φ) (a := a) (d := d) (dx := dx) (M3 := M3) hdx hφ hM hj
  have htri : |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
        + fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (deriv ψ 0 + a * deriv φ ((j : ℝ) * dx)
            + d * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0|
        + |fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
            + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - (a * deriv φ ((j : ℝ) * dx)
                + d * iteratedDeriv 2 φ ((j : ℝ) * dx))| := by
    have heq : dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
          + fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (deriv ψ 0 + a * deriv φ ((j : ℝ) * dx)
              + d * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0)
          + (fluxDiv dx (fun _ : ℕ => a) (fun i : ℕ => φ ((i : ℝ) * dx)) j
              + diffDiv dx (fun _ : ℕ => d) (fun i : ℕ => φ ((i : ℝ) * dx)) j
              - (a * deriv φ ((j : ℝ) * dx)
                  + d * iteratedDeriv 2 φ ((j : ℝ) * dx))) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, ht, hs]

/-- Combined continuous-coefficient spatial residual bound: both advection
and diffusion use sampled smooth coefficients `κ` and `δ`, with all
coefficient-variation terms expressed via their derivatives and
`M2*dx/2` Taylor errors. -/
theorem abs_spatial_variable_sample_operator_sub_le
    {φ κ δ : ℝ → ℝ} {dx M2φ M2κ M2δ M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM2φ : ∀ y, |iteratedDeriv 2 φ y| ≤ M2φ)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    (hκ : ContDiff ℝ 2 κ)
    (hM2κ : ∀ y, |iteratedDeriv 2 κ y| ≤ M2κ)
    (hδ : ContDiff ℝ 2 δ)
    (hM2δ : ∀ y, |iteratedDeriv 2 δ y| ≤ M2δ)
    {j : ℕ} (hj : 1 ≤ j) :
    |fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
          (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
          (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
            + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |κ ((j : ℝ) * dx)| * (M3 * dx ^ 2 / 6)
        + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
          * (|deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2κ * dx / 2)
        + |δ ((j : ℝ) * dx)| * (M3 * dx / 3)
        + (|deriv δ (((j - 1 : ℕ) : ℝ) * dx)| + M2δ * dx / 2)
          * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2φ * dx / 2) := by
  have hA := abs_fluxDiv_variable_sample_sub_const_deriv_le
    (φ := φ) (κ := κ) (dx := dx) (M2κ := M2κ) (M3 := M3)
    hdx hφ hM3 hκ hM2κ hj
  have hB := abs_diffDiv_variable_sample_sub_const_second_le
    (φ := φ) (δ := δ) (dx := dx) (M2φ := M2φ) (M2δ := M2δ) (M3 := M3)
    hdx hφ hM2φ hM3 hδ hM2δ hj
  have htri : |fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
          (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
          (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
            + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)|
        + |diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx)| := by
    have heq : fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
              + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
              (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx))
          + (diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
              (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, hA, hB]

/-- Fully continuous-coefficient time-space semidiscrete residual prototype:
time Taylor bound plus the sampled-smooth-coefficient spatial residual bound. -/
theorem abs_time_plus_spatial_variable_sample_residual_le
    {ψ φ κ δ : ℝ → ℝ} {dx dt Mtt M2φ M2κ M2δ M3 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt)
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc 0 dt))
    (hψM : ∀ s ∈ uIoo 0 dt, |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 3 φ)
    (hM2φ : ∀ y, |iteratedDeriv 2 φ y| ≤ M2φ)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    (hκ : ContDiff ℝ 2 κ)
    (hM2κ : ∀ y, |iteratedDeriv 2 κ y| ≤ M2κ)
    (hδ : ContDiff ℝ 2 δ)
    (hM2δ : ∀ y, |iteratedDeriv 2 δ y| ≤ M2δ)
    {j : ℕ} (hj : 1 ≤ j) :
    |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
        + fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (deriv ψ 0 + κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
            + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ Mtt * dt / 2
        + (|κ ((j : ℝ) * dx)| * (M3 * dx ^ 2 / 6)
          + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
            * (|deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2κ * dx / 2)
          + |δ ((j : ℝ) * dx)| * (M3 * dx / 3)
          + (|deriv δ (((j - 1 : ℕ) : ℝ) * dx)| + M2δ * dx / 2)
            * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2φ * dx / 2)) := by
  have hψc' : ContDiffOn ℝ 2 ψ (uIcc 0 (0 + dt)) := by simpa using hψc
  have hψM' : ∀ s ∈ uIoo 0 (0 + dt), |iteratedDeriv 2 ψ s| ≤ Mtt := by
    simpa using hψM
  have ht0 := abs_dtDiff_sub_deriv_le
    (ψ := ψ) (t := 0) (dt := dt) (Mtt := Mtt) hdt hψ1 hψc' hψM'
  have htj : dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
      = dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 0 := rfl
  have ht : |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0|
      ≤ Mtt * dt / 2 := by
    rw [htj]
    simpa using ht0
  have hs := abs_spatial_variable_sample_operator_sub_le
    (φ := φ) (κ := κ) (δ := δ) (dx := dx) (M2φ := M2φ)
    (M2κ := M2κ) (M2δ := M2δ) (M3 := M3)
    hdx hφ hM2φ hM3 hκ hM2κ hδ hM2δ hj
  have htri : |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
        + fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (deriv ψ 0 + κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
            + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ |dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0|
        + |fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
              (fun i : ℕ => φ ((i : ℝ) * dx)) j
            + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
              (fun i : ℕ => φ ((i : ℝ) * dx)) j
            - (κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
                + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))| := by
    have heq : dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j
          + fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
              (fun i : ℕ => φ ((i : ℝ) * dx)) j
          + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
              (fun i : ℕ => φ ((i : ℝ) * dx)) j
          - (deriv ψ 0 + κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
              + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))
        = (dtDiff dt (fun k (_ : ℕ) => ψ ((k : ℝ) * dt)) 0 j - deriv ψ 0)
          + (fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
                (fun i : ℕ => φ ((i : ℝ) * dx)) j
              + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
                (fun i : ℕ => φ ((i : ℝ) * dx)) j
              - (κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
                  + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith [htri, ht, hs]

/-- Arbitrary-layer version of the continuous-coefficient time-space residual
prototype. -/
theorem abs_time_plus_spatial_variable_sample_residual_at_le
    {ψ φ κ δ : ℝ → ℝ} {dx dt Mtt M2φ M2κ M2δ M3 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {k : ℕ}
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc ((k : ℝ) * dt) ((k : ℝ) * dt + dt)))
    (hψM : ∀ s ∈ uIoo ((k : ℝ) * dt) ((k : ℝ) * dt + dt),
      |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 3 φ)
    (hM2φ : ∀ y, |iteratedDeriv 2 φ y| ≤ M2φ)
    (hM3 : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    (hκ : ContDiff ℝ 2 κ)
    (hM2κ : ∀ y, |iteratedDeriv 2 κ y| ≤ M2κ)
    (hδ : ContDiff ℝ 2 δ)
    (hM2δ : ∀ y, |iteratedDeriv 2 δ y| ≤ M2δ)
    {j : ℕ} (hj : 1 ≤ j) :
    |dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k j
        + fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
        + diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
            (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - (deriv ψ ((k : ℝ) * dt) + κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
            + δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx))|
      ≤ Mtt * dt / 2
        + (|κ ((j : ℝ) * dx)| * (M3 * dx ^ 2 / 6)
          + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
            * (|deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2κ * dx / 2)
          + |δ ((j : ℝ) * dx)| * (M3 * dx / 3)
          + (|deriv δ (((j - 1 : ℕ) : ℝ) * dx)| + M2δ * dx / 2)
            * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2φ * dx / 2)) := by
  have ht := abs_dtDiff_at_sub_deriv_le
    (ψ := ψ) (dt := dt) (Mtt := Mtt) hdt (k := k) hψ1 hψc hψM
  have htj : dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k j
      = dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0 := rfl
  rw [htj]
  have hs := abs_spatial_variable_sample_operator_sub_le
    (φ := φ) (κ := κ) (δ := δ) (dx := dx) (M2φ := M2φ)
    (M2κ := M2κ) (M2δ := M2δ) (M3 := M3)
    hdx hφ hM2φ hM3 hκ hM2κ hδ hM2δ hj
  let A := dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
  let A0 := deriv ψ ((k : ℝ) * dt)
  let B := fluxDiv dx (fun i : ℕ => κ ((i : ℝ) * dx))
      (fun i : ℕ => φ ((i : ℝ) * dx)) j
  let C := diffDiv dx (fun i : ℕ => δ ((i : ℝ) * dx))
      (fun i : ℕ => φ ((i : ℝ) * dx)) j
  let B0 := κ ((j : ℝ) * dx) * deriv φ ((j : ℝ) * dx)
  let C0 := δ ((j : ℝ) * dx) * iteratedDeriv 2 φ ((j : ℝ) * dx)
  have htri : |A + B + C - (A0 + B0 + C0)|
      ≤ |A - A0| + |B + C - (B0 + C0)| := by
    have heq : A + B + C - (A0 + B0 + C0) = (A - A0) + (B + C - (B0 + C0)) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hA : |A - A0| ≤ Mtt * dt / 2 := ht
  have hBC : |B + C - (B0 + C0)|
      ≤ |κ ((j : ℝ) * dx)| * (M3 * dx ^ 2 / 6)
        + |avg (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)|
          * (|deriv κ (((j - 1 : ℕ) : ℝ) * dx)| + M2κ * dx / 2)
        + |δ ((j : ℝ) * dx)| * (M3 * dx / 3)
        + (|deriv δ (((j - 1 : ℕ) : ℝ) * dx)| + M2δ * dx / 2)
          * (|deriv φ (((j - 1 : ℕ) : ℝ) * dx)| + M2φ * dx / 2) := hs
  linarith [htri, hA, hBC]

/-- Complete left-boundary T-equation prototype: combines the time difference
with the boundary convection-diffusion-Robin operator (excluding the
algebraic coupling/source terms). -/
theorem abs_boundary_T_zero_residual_le
    {ψ φ : ℝ → ℝ} {C0 a D0 B Rt dx dt Mtt M2 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {k : ℕ}
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc ((k : ℝ) * dt) ((k : ℝ) * dt + dt)))
    (hψM : ∀ s ∈ uIoo ((k : ℝ) * dt) ((k : ℝ) * dt + dt),
      |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |C0 * dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - (a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
            + (2 / dx) * (D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
                - (φ 0 - B) / Rt))
        - (C0 * deriv ψ ((k : ℝ) * dt)
            - (a * deriv φ 0
                + (2 / dx) * (D0 * deriv φ 0 - (φ 0 - B) / Rt)))|
      ≤ |C0| * (Mtt * dt / 2) + |a| * (M2 * dx / 2) + |D0| * M2 := by
  have ht := abs_dtDiff_at_sub_deriv_le
    (ψ := ψ) (dt := dt) (Mtt := Mtt) hdt (k := k) hψ1 hψc hψM
  have hs := abs_boundary_robin_zero_sub_deriv_le
    (φ := φ) (a := a) (D0 := D0) (B := B) (Rt := Rt)
    (dx := dx) (M2 := M2) hdx hφ hM2
  have htC : |C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - deriv ψ ((k : ℝ) * dt))| ≤ |C0| * (Mtt * dt / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  let E := C0 * dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
  let S := a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
      + (2 / dx) * (D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
          - (φ 0 - B) / Rt)
  let E0 := C0 * deriv ψ ((k : ℝ) * dt)
  let S0 := a * deriv φ 0
      + (2 / dx) * (D0 * deriv φ 0 - (φ 0 - B) / Rt)
  have htri : |E - S - (E0 - S0)|
      ≤ |C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
          - deriv ψ ((k : ℝ) * dt))| + |S - S0| := by
    have heq : E - S - (E0 - S0)
        = C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
            - deriv ψ ((k : ℝ) * dt)) - (S - S0) := by
      dsimp [E, E0]
      ring
    rw [heq]
    rw [sub_eq_add_neg]
    simpa [abs_sub_comm] using abs_add_le
      (C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - deriv ψ ((k : ℝ) * dt))) (-(S - S0))
  have hS : |S - S0| ≤ |a| * (M2 * dx / 2) + |D0| * M2 := hs
  dsimp [E, S, E0, S0] at htri htC hS ⊢
  linarith [htri, htC, hS]

/-- Complete right-boundary T/C-equation prototype: time difference plus the
boundary convection-diffusion-Robin operator (`dxDiff` at `j-1`, as in
`hTbM` and `hCabM`). -/
theorem abs_boundary_T_pred_residual_le
    {ψ φ : ℝ → ℝ} {C0 a D0 B Rt dx dt Mtt M2 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {k : ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc ((k : ℝ) * dt) ((k : ℝ) * dt + dt)))
    (hψM : ∀ s ∈ uIoo ((k : ℝ) * dt) ((k : ℝ) * dt + dt),
      |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |C0 * dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - (a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
            + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
                - D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)))
        - (C0 * deriv ψ ((k : ℝ) * dt)
            - (a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
                + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
                    - D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx))))|
      ≤ |C0| * (Mtt * dt / 2) + |a| * (M2 * dx / 2) + |D0| * M2 := by
  have ht := abs_dtDiff_at_sub_deriv_le
    (ψ := ψ) (dt := dt) (Mtt := Mtt) hdt (k := k) hψ1 hψc hψM
  have hs := abs_boundary_robin_pred_sub_deriv_le
    (φ := φ) (a := a) (D0 := D0) (B := B) (Rt := Rt)
    (dx := dx) (M2 := M2) hdx hφ hM2 hj
  have htC : |C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - deriv ψ ((k : ℝ) * dt))| ≤ |C0| * (Mtt * dt / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  let E := C0 * dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
  let S := a * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)
      + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
          - D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1))
  let E0 := C0 * deriv ψ ((k : ℝ) * dt)
  let S0 := a * deriv φ (((j - 1 : ℕ) : ℝ) * dx)
      + (2 / dx) * ((B - φ ((j : ℝ) * dx)) / Rt
          - D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx))
  have htri : |E - S - (E0 - S0)|
      ≤ |C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
          - deriv ψ ((k : ℝ) * dt))| + |S - S0| := by
    have heq : E - S - (E0 - S0)
        = C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
            - deriv ψ ((k : ℝ) * dt)) - (S - S0) := by
      dsimp [E, E0]
      ring
    rw [heq, sub_eq_add_neg]
    simpa [abs_sub_comm] using abs_add_le
      (C0 * (dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - deriv ψ ((k : ℝ) * dt))) (-(S - S0))
  have hS : |S - S0| ≤ |a| * (M2 * dx / 2) + |D0| * M2 := hs
  dsimp [E, S, E0, S0] at htri htC hS ⊢
  linarith [htri, htC, hS]

/-- W-equation left-boundary time-space prototype, obtained from the T/C
prototype with zero advection and a `B = φ 0` Robin choice (the Robin
algebraic term cancels). -/
theorem abs_boundary_W_zero_residual_le
    {ψ φ : ℝ → ℝ} {C0 D0 dx dt Mtt M2 Rt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {k : ℕ}
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc ((k : ℝ) * dt) ((k : ℝ) * dt + dt)))
    (hψM : ∀ s ∈ uIoo ((k : ℝ) * dt) ((k : ℝ) * dt + dt),
      |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |C0 * dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - (2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) 0
        - (C0 * deriv ψ ((k : ℝ) * dt)
            - (2 / dx) * D0 * deriv φ 0)|
      ≤ |C0| * (Mtt * dt / 2) + |D0| * M2 := by
  have h := abs_boundary_T_zero_residual_le
    (ψ := ψ) (φ := φ) (C0 := C0) (a := 0) (D0 := D0) (B := φ 0)
    (Rt := Rt) (dx := dx) (dt := dt) (Mtt := Mtt) (M2 := M2)
    hdx hdt hψ1 hψc hψM hφ hM2
  simpa [mul_assoc] using h

/-- W-equation right-boundary time-space prototype (`dxDiff` at `j-1`). -/
theorem abs_boundary_W_pred_residual_le
    {ψ φ : ℝ → ℝ} {C0 D0 dx dt Mtt M2 Rt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {k : ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hψ1 : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hψc : ContDiffOn ℝ 2 ψ (uIcc ((k : ℝ) * dt) ((k : ℝ) * dt + dt)))
    (hψM : ∀ s ∈ uIoo ((k : ℝ) * dt) ((k : ℝ) * dt + dt),
      |iteratedDeriv 2 ψ s| ≤ Mtt)
    (hφ : ContDiff ℝ 2 φ)
    (hM2 : ∀ y, |iteratedDeriv 2 φ y| ≤ M2) :
    |C0 * dtDiff dt (fun m (_ : ℕ) => ψ ((m : ℝ) * dt)) k 0
        - (-((2 / dx) * D0 * dxDiff dx (fun i : ℕ => φ ((i : ℝ) * dx)) (j - 1)))
        - (C0 * deriv ψ ((k : ℝ) * dt)
            - (-((2 / dx) * D0 * deriv φ (((j - 1 : ℕ) : ℝ) * dx))))|
      ≤ |C0| * (Mtt * dt / 2) + |D0| * M2 := by
  have h := abs_boundary_T_pred_residual_le
    (ψ := ψ) (φ := φ) (C0 := C0) (a := 0) (D0 := D0) (B := φ ((j : ℝ) * dx))
    (Rt := Rt) (dx := dx) (dt := dt) (Mtt := Mtt) (M2 := M2)
    hdx hdt (k := k) hj hψ1 hψc hψM hφ hM2
  simpa [mul_assoc] using h

end FVMNew
