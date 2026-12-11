import FVMNew.WeightedCS

/-!
# `section_4_lean_4.md` · Module 2.4 / Lemma 3(i)：保守通量界

`|q̂_η| ≤ (√2/R_f)(‖δ_tη‖_r + ‖R̂_4‖_{r,int})`

其中 `q̂_η = (2/R_f²)(S₁ − S₂)`、`S₁ = Σ_{i≤M_r} w_i δ_tη_i`、`S₂ = Σ_{i<M_r} w_i R̂_{4,i}`，
两个加权和在 `wR_sum`（`Σw = R_f²/2`）与 `weighted_cs_abs` 下满足
`S₁² ≤ (R_f²/2)‖δ_tη‖_r²`、`S₂² ≤ (R_f²/2)‖R̂_4‖²`。
-/

noncomputable section

namespace FVMNew

/-- **单个加权和的界**：`S² ≤ (R_f²/2)n²` ⟹ `|S| ≤ (R_f/√2)n`。 -/
theorem weighted_sum_bound {Rf S n : ℝ} (hRf : 0 < Rf) (hn : 0 ≤ n)
    (h : S ^ 2 ≤ Rf ^ 2 / 2 * n ^ 2) :
    |S| ≤ Rf / Real.sqrt 2 * n := by
  have hc : 0 ≤ Rf / Real.sqrt 2 * n := by positivity
  have hkey : Rf ^ 2 / 2 * n ^ 2 = (Rf / Real.sqrt 2 * n) ^ 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [h2, hRf]
  calc |S| = Real.sqrt (S ^ 2) := (Real.sqrt_sq_eq_abs S).symm
    _ ≤ Real.sqrt ((Rf / Real.sqrt 2 * n) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [← hkey]
        exact h
    _ = Rf / Real.sqrt 2 * n := Real.sqrt_sq hc

/-- **Lemma 3(i)（保守通量界）**：`|q̂_η| ≤ (√2/R_f)(n₁ + n₂)`。 -/
theorem lemma3_qeta {Rf S1 S2 n1 n2 : ℝ} (hRf : 0 < Rf)
    (h1 : S1 ^ 2 ≤ Rf ^ 2 / 2 * n1 ^ 2) (h2 : S2 ^ 2 ≤ Rf ^ 2 / 2 * n2 ^ 2)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) :
    |(2 / Rf ^ 2) * (S1 - S2)| ≤ Real.sqrt 2 / Rf * (n1 + n2) := by
  have hRf2 : (0 : ℝ) < 2 / Rf ^ 2 := by positivity
  have hS1 := weighted_sum_bound hRf hn1 h1
  have hS2 := weighted_sum_bound hRf hn2 h2
  have htri : |S1 - S2| ≤ |S1| + |S2| := by
    have h := abs_add_le S1 (-S2)
    rw [sub_eq_add_neg]
    simpa [abs_neg] using h
  rw [abs_mul, abs_of_pos hRf2]
  have hstep : 2 / Rf ^ 2 * |S1 - S2| ≤ 2 / Rf ^ 2 * (Rf / Real.sqrt 2 * n1 + Rf / Real.sqrt 2 * n2) := by
    have hle : |S1| + |S2| ≤ Rf / Real.sqrt 2 * n1 + Rf / Real.sqrt 2 * n2 := by linarith
    calc 2 / Rf ^ 2 * |S1 - S2| ≤ 2 / Rf ^ 2 * (|S1| + |S2|) := by
          exact mul_le_mul_of_nonneg_left htri (le_of_lt hRf2)
      _ ≤ 2 / Rf ^ 2 * (Rf / Real.sqrt 2 * n1 + Rf / Real.sqrt 2 * n2) := by
          exact mul_le_mul_of_nonneg_left hle (le_of_lt hRf2)
  have hval : 2 / Rf ^ 2 * (Rf / Real.sqrt 2 * n1 + Rf / Real.sqrt 2 * n2)
      = Real.sqrt 2 / Rf * (n1 + n2) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [h2]
  linarith [hstep, hval.le, hval.ge]

end FVMNew
