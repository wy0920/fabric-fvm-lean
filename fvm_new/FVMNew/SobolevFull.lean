import FVMNew.CSTelescope

/-!
# `section_4_lean_4.md` · Module 2.2 / Lemma 1(b)(c)：组装成完整插值不等式

三段拼装：`two_point_bound`（两点界）+ `sum_abs_sq_le`（C–S）+ `interp_average`（加权平均）。

结论：`(v_j)² ≤ (2/L)‖v‖² + 8L·‖δ_xv‖²`（`L = MΔx`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **组装后的插值不等式**。 -/
theorem sobolev_interp {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (hM : 1 ≤ M) {v : Grid} {j : ℕ}
    (hj : j ≤ M)
    (hL : ((M : ℝ) * dx) = ∑ i ∈ Finset.range (M + 1), wMac M dx i) :
    (v j) ^ 2 ≤ 2 / ((M : ℝ) * dx) * l2sq M dx v
      + 8 * ((M : ℝ) * dx) * slopeSq M dx v := by
  have hLpos : 0 < (M : ℝ) * dx := by
    have h1 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    positivity
  -- 逐点：`(v_j)² ≤ 2(v_k)² + 8L·slopeSq`
  have hpoint : ∀ k, k ≤ M →
      (v j) ^ 2 ≤ 2 * (v k) ^ 2 + 2 * ((M : ℝ) * dx) * (4 * slopeSq M dx v) := by
    intro k hk
    have h2 : (v j) ^ 2 ≤ 2 * (v k) ^ 2 + 2 * (v j - v k) ^ 2 := by
      nlinarith [sq_nonneg (v k - (v j - v k))]
    have h3 := two_point_bound (M := M) (v := v) (j := j) (k := k) hj hk
    have h5 : |v j - v k| ^ 2
        ≤ (2 * (∑ i ∈ Finset.range M, |v (i + 1) - v i|)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hcs := sum_abs_sq_le (M := M) (dx := dx) (v := v) hdx
    have h6 : (2 * (∑ i ∈ Finset.range M, |v (i + 1) - v i|)) ^ 2
        ≤ 4 * (((M : ℝ) * dx) * slopeSq M dx v) := by
      nlinarith [hcs]
    have hs : |v j - v k| ^ 2 = (v j - v k) ^ 2 := sq_abs _
    nlinarith [h2, h5, h6, hs]
  have hres := interp_average (M := M) (dx := dx) (v := v)
    (L := (M : ℝ) * dx) (G := 4 * slopeSq M dx v) (V := (v j) ^ 2)
    hdx hLpos hL hpoint
  have hsimp : 2 * ((M : ℝ) * dx) * (4 * slopeSq M dx v)
      = 8 * ((M : ℝ) * dx) * slopeSq M dx v := by ring
  linarith [hres, hsimp.le, hsimp.ge]

end FVMNew
