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

end FVMNew
