import FVMNew.BridgeTaylor
import FVM.Consistency.TaylorOrder1

/-!
# Second-order central-difference Taylor bridge

For a `C^3` function with `|φ'''| ≤ M3`, the three-point central second
difference differs from `φ''` by at most `M3 * dx / 3`.  Combined with
`BridgeTaylor.diffDiv_const`, this gives the FVMNew `diffDiv` form on the
sampled grid `i ↦ φ (i*dx)`.
-/

namespace FVMNew

open Set
open FVM

theorem abs_centralSecondDiff_sub_iteratedDeriv_two_le
    {φ : ℝ → ℝ} {x dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3) :
    |(φ (x + dx) - 2 * φ x + φ (x - dx)) / dx ^ 2 - iteratedDeriv 2 φ x|
      ≤ M3 * dx / 3 := by
  have hM3 : 0 ≤ M3 := le_trans (abs_nonneg _) (hM 0)
  have hsmooth : ∀ k : ℕ, k ≤ 2 → ∀ y, ContDiffAt ℝ (k : WithTop ℕ∞) φ y := by
    intro k hk y
    exact (hφ.contDiffAt (x := y)).of_le (by
      exact_mod_cast (le_trans hk (by norm_num : (2 : ℕ) ≤ 3)))
  have hplus := taylorN_bound (f := φ) (x₀ := x) (x := x + dx) (M := M3) (n := 2)
    (by linarith [hdx]) hsmooth (hφ.contDiffOn) (fun y _ => hM y)
  have hminus := taylorN_bound (f := φ) (x₀ := x) (x := x - dx) (M := M3) (n := 2)
    (by linarith [hdx]) hsmooth (hφ.contDiffOn) (fun y _ => hM y)
  have hsumplus :
      (∑ k ∈ Finset.range (2 + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x + dx - x) ^ k * iteratedDeriv k φ x))
        = φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  have hsumminus :
      (∑ k ∈ Finset.range (2 + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x - dx - x) ^ k * iteratedDeriv k φ x))
        = φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  rw [hsumplus, show x + dx - x = dx by ring, abs_of_pos hdx] at hplus
  rw [hsumminus, show x - dx - x = -dx by ring, abs_neg, abs_of_pos hdx] at hminus
  have hA : |φ (x + dx) - (φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x)|
      ≤ M3 * dx ^ 3 / 6 := by
    simpa [Nat.factorial] using hplus
  have hB : |φ (x - dx) - (φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x)|
      ≤ M3 * dx ^ 3 / 6 := by
    simpa [Nat.factorial] using hminus
  have hE :
      (φ (x + dx) - (φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x))
        + (φ (x - dx) - (φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x))
      = φ (x + dx) - 2 * φ x + φ (x - dx) - dx ^ 2 * iteratedDeriv 2 φ x := by
    ring
  have hEbound :
      |φ (x + dx) - 2 * φ x + φ (x - dx) - dx ^ 2 * iteratedDeriv 2 φ x|
        ≤ M3 * dx ^ 3 / 3 := by
    rw [← hE]
    calc
      |(φ (x + dx) - (φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x))
          + (φ (x - dx) - (φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x))|
          ≤ _ + _ := abs_add_le _ _
      _ ≤ M3 * dx ^ 3 / 6 + M3 * dx ^ 3 / 6 := add_le_add hA hB
      _ = M3 * dx ^ 3 / 3 := by ring
  have hdx2 : 0 < dx ^ 2 := by positivity
  have hdiv : (φ (x + dx) - 2 * φ x + φ (x - dx)) / dx ^ 2 - iteratedDeriv 2 φ x
      = (φ (x + dx) - 2 * φ x + φ (x - dx) - dx ^ 2 * iteratedDeriv 2 φ x) / dx ^ 2 := by
    field_simp [ne_of_gt hdx]
  rw [hdiv, abs_div, abs_of_pos hdx2]
  calc
    |φ (x + dx) - 2 * φ x + φ (x - dx) - dx ^ 2 * iteratedDeriv 2 φ x| / dx ^ 2
        ≤ (M3 * dx ^ 3 / 3) / dx ^ 2 :=
          div_le_div_of_nonneg_right hEbound (le_of_lt hdx2)
    _ = M3 * dx / 3 := by
      field_simp [ne_of_gt hdx]

theorem abs_diffDiv_one_sample_second_deriv_le
    {φ : ℝ → ℝ} {dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |diffDiv dx (fun _ : ℕ => (1 : ℝ)) (fun i : ℕ => φ ((i : ℝ) * dx)) j
        - iteratedDeriv 2 φ ((j : ℝ) * dx)| ≤ M3 * dx / 3 := by
  rw [diffDiv_const (ne_of_gt hdx) _ hj]
  have h := abs_centralSecondDiff_sub_iteratedDeriv_two_le
    (φ := φ) (x := (j : ℝ) * dx) (dx := dx) (M3 := M3) hdx hφ hM
  have hcastp : ((j + 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx + dx := by push_cast; ring
  have hcastm : ((j - 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx - dx := by
    rw [Nat.cast_sub hj]
    norm_num
    ring
  rw [hcastp, hcastm]
  simpa using h

/-- Central first-difference Taylor bound: for a `C^3` function with
`|φ'''| ≤ M3`, the symmetric difference quotient approximates `φ'` to
`M3 * dx ^ 2 / 6`. -/
theorem abs_centralDiff_sub_deriv_le
    {φ : ℝ → ℝ} {x dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3) :
    |(φ (x + dx) - φ (x - dx)) / (2 * dx) - deriv φ x|
      ≤ M3 * dx ^ 2 / 6 := by
  have hM3 : 0 ≤ M3 := le_trans (abs_nonneg _) (hM 0)
  have hsmooth : ∀ k : ℕ, k ≤ 2 → ∀ y, ContDiffAt ℝ (k : WithTop ℕ∞) φ y := by
    intro k hk y
    exact (hφ.contDiffAt (x := y)).of_le (by
      exact_mod_cast (le_trans hk (by norm_num : (2 : ℕ) ≤ 3)))
  have hplus := taylorN_bound (f := φ) (x₀ := x) (x := x + dx) (M := M3) (n := 2)
    (by linarith [hdx]) hsmooth (hφ.contDiffOn) (fun y _ => hM y)
  have hminus := taylorN_bound (f := φ) (x₀ := x) (x := x - dx) (M := M3) (n := 2)
    (by linarith [hdx]) hsmooth (hφ.contDiffOn) (fun y _ => hM y)
  have hsumplus :
      (∑ k ∈ Finset.range (2 + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x + dx - x) ^ k * iteratedDeriv k φ x))
        = φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  have hsumminus :
      (∑ k ∈ Finset.range (2 + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x - dx - x) ^ k * iteratedDeriv k φ x))
        = φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  rw [hsumplus, show x + dx - x = dx by ring, abs_of_pos hdx] at hplus
  rw [hsumminus, show x - dx - x = -dx by ring, abs_neg, abs_of_pos hdx] at hminus
  have hA : |φ (x + dx) - (φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x)|
      ≤ M3 * dx ^ 3 / 6 := by
    simpa [Nat.factorial] using hplus
  have hB : |φ (x - dx) - (φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x)|
      ≤ M3 * dx ^ 3 / 6 := by
    simpa [Nat.factorial] using hminus
  have hE :
      (φ (x + dx) - (φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x))
        - (φ (x - dx) - (φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x))
      = φ (x + dx) - φ (x - dx) - 2 * dx * deriv φ x := by
    ring
  have hEbound : |φ (x + dx) - φ (x - dx) - 2 * dx * deriv φ x|
      ≤ M3 * dx ^ 3 / 3 := by
    rw [← hE]
    let A := φ (x + dx) - (φ x + dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x)
    let B := φ (x - dx) - (φ x - dx * deriv φ x + dx ^ 2 / 2 * iteratedDeriv 2 φ x)
    have htri : |A - B| ≤ |A| + |B| := by
      rw [sub_eq_add_neg]
      calc
        |A + -B| ≤ |A| + |-B| := abs_add_le _ _
        _ = |A| + |B| := by rw [abs_neg]
    calc
      |A - B| ≤ |A| + |B| := htri
      _ ≤ M3 * dx ^ 3 / 6 + M3 * dx ^ 3 / 6 := add_le_add hA hB
      _ = M3 * dx ^ 3 / 3 := by ring
  have hdx2 : 0 < 2 * dx := by positivity
  have hdiv : (φ (x + dx) - φ (x - dx)) / (2 * dx) - deriv φ x
      = (φ (x + dx) - φ (x - dx) - 2 * dx * deriv φ x) / (2 * dx) := by
    field_simp [ne_of_gt hdx]
  rw [hdiv, abs_div, abs_of_pos hdx2]
  calc
    |φ (x + dx) - φ (x - dx) - 2 * dx * deriv φ x| / (2 * dx)
        ≤ (M3 * dx ^ 3 / 3) / (2 * dx) :=
          div_le_div_of_nonneg_right hEbound (le_of_lt hdx2)
    _ = M3 * dx ^ 2 / 6 := by
      field_simp [ne_of_gt hdx]
      ring

/-- `DeltaX` of a sampled function satisfies the `M3*dx^2/6` central
first-difference Taylor bound (for `j ≥ 1`). -/
theorem abs_DeltaX_sample_sub_deriv_le
    {φ : ℝ → ℝ} {dx M3 : ℝ} (hdx : 0 < dx)
    (hφ : ContDiff ℝ 3 φ)
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M3)
    {j : ℕ} (hj : 1 ≤ j) :
    |DeltaX dx (fun i : ℕ => φ ((i : ℝ) * dx)) j - deriv φ ((j : ℝ) * dx)|
      ≤ M3 * dx ^ 2 / 6 := by
  rw [DeltaX_sample]
  have h := abs_centralDiff_sub_deriv_le
    (φ := φ) (x := (j : ℝ) * dx) (dx := dx) (M3 := M3) hdx hφ hM
  have hcastp : ((j + 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx + dx := by push_cast; ring
  have hcastm : ((j - 1 : ℕ) : ℝ) * dx = (j : ℝ) * dx - dx := by
    rw [Nat.cast_sub hj]
    norm_num
    ring
  rw [hcastp, hcastm]
  simpa using h

end FVMNew
