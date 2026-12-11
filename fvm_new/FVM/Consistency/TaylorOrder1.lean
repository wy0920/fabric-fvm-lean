import FVM.Consistency.Taylor1D

/-!
# 显式多项式形式的 Taylor 界

`|f(x) − Σ_{k≤n} f^{(k)}(x₀)(x−x₀)^k/k!| ≤ M|x−x₀|^{n+1}/(n+1)!`，`M` 控 `f^{(n+1)}`。

关键是把 `taylorWithinEval`（多项式模块）与显式求和对齐：
`taylor_within_apply` + `iteratedDerivWithin_eq_iteratedDeriv`（需要 `ContDiffAt` 与
`UniqueDiffOn (uIcc x₀ x)`）。

这是 `R̂₁–R̂₃` 的乘积 Taylor 展开（G14）的基础。
-/

noncomputable section

open Set

namespace FVM

/-- **`n` 阶 Taylor 界（显式求和形式）**。 -/
theorem taylorN_bound {f : ℝ → ℝ} {x₀ x M : ℝ} (hx : x ≠ x₀) {n : ℕ}
    (hsmooth : ∀ k : ℕ, k ≤ n → ∀ y, ContDiffAt ℝ (k : WithTop ℕ∞) f y)
    (hf : ContDiffOn ℝ (n + 1) f (uIcc x₀ x))
    (hM : ∀ y ∈ uIoo x₀ x, |iteratedDeriv (n + 1) f y| ≤ M) :
    |f x - (∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀))|
      ≤ M * |x - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hxne : x₀ ≠ x := hx.symm
  have h := taylor_remainder_bound (f := f) (x₀ := x₀) (x := x) (M := M) hx (n := n) hf hM
  have hpoly : taylorWithinEval f n (uIcc x₀ x) x₀ x
      = ∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxne)
      (hsmooth k hkn x₀) left_mem_uIcc]
    simp only [smul_eq_mul, mul_assoc]
  rwa [hpoly] at h

/-- 一阶特例：`|f x − (f x₀ + (x−x₀)f'x₀)| ≤ M|x−x₀|²/2`。 -/
theorem taylor1_bound {f : ℝ → ℝ} {x₀ x M : ℝ} (hx : x ≠ x₀)
    (hsmooth : ∀ y, ContDiffAt ℝ 1 f y)
    (hf : ContDiffOn ℝ 2 f (uIcc x₀ x))
    (hM : ∀ y ∈ uIoo x₀ x, |iteratedDeriv 2 f y| ≤ M) :
    |f x - (f x₀ + (x - x₀) * deriv f x₀)| ≤ M * |x - x₀| ^ 2 / 2 := by
  have hs : ∀ k : ℕ, k ≤ 1 → ∀ y, ContDiffAt ℝ (k : WithTop ℕ∞) f y := by
    intro k hk y
    interval_cases k
    · exact (hsmooth y).of_le (by simp)
    · exact hsmooth y
  have h := taylorN_bound (f := f) (x₀ := x₀) (x := x) (M := M) hx (n := 1) hs hf hM
  have hsum : (∑ k ∈ Finset.range (1 + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀))
      = f x₀ + (x - x₀) * deriv f x₀ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      iteratedDeriv_zero]
    rw [iteratedDeriv_one]
    ring
  rwa [hsum] at h

end FVM
