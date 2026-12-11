import Mathlib.Analysis.Calculus.Taylor
import FVM.Radial.RowSum

/-!
# 1D Taylor 余项与 `radLap` 的二次精确性

* `taylor_remainder_bound`：`|f x − P_n(x)| ≤ M|x−x₀|^{n+1}/(n+1)!`，
  其中 `M` 控制 `f^{(n+1)}`；
* `radLap` 对 `r`、`r²` 的精确值：`radLap r i = d_f/r_i`、`radLap r² i = 4d_f`（`1≤i≤M_r−1`）。

这两条合起来给出 `radLap` 的一致性阶：对 `C⁴` 函数，误差 `O(Δr²)`
（正式展开在 `Consistency/RadialTrunc.lean`）。
-/

noncomputable section

open Set

namespace FVM

/-- **Taylor 余项界**（Landau 形式，`n` 阶）。 -/
theorem taylor_remainder_bound {f : ℝ → ℝ} {x₀ x M : ℝ} (hx : x ≠ x₀) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f (uIcc x₀ x))
    (hM : ∀ y ∈ uIoo x₀ x, |iteratedDeriv (n + 1) f y| ≤ M) :
    |f x - taylorWithinEval f n (uIcc x₀ x) x₀ x|
      ≤ M * |x - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hf' : ContDiffOn ℝ (n + 1) f (uIcc x₀ x) := hf
  rcases taylor_mean_remainder_lagrange_iteratedDeriv (x := x) (x₀ := x₀) hx.symm hf'
    with ⟨y, hy, h⟩
  rw [h]
  have hyM : |iteratedDeriv (n + 1) f y| ≤ M := hM y hy
  have hfac : (0 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by positivity
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hfac]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyM (by positivity)) hfac

/-- `radLap` 作用在 `r` 上：`d_f/r_i`（`1≤i≤M_r−1`）。 -/
theorem radLap_id {df dr : ℝ} (hdr : dr ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    radLap df dr (fun j => (j : ℝ) * dr) i = df / ((i : ℝ) * dr) := by
  rw [radLap_interior_row hdr hi]
  have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi]
    norm_num
  have h2 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  simp only [h1, h2]
  field_simp [hdr, hcast]
  ring

/-- `radLap` 作用在 `r²` 上：`4d_f`（`1≤i≤M_r−1`）——二次精确性。 -/
theorem radLap_sq {df dr : ℝ} (hdr : dr ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    radLap df dr (fun j => ((j : ℝ) * dr) ^ 2) i = 4 * df := by
  rw [radLap_interior_row hdr hi]
  have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi]
    norm_num
  have h2 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  simp only [h1, h2]
  field_simp [hdr, hcast]
  ring

end FVM
