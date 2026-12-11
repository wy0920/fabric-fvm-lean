import FVMNew.TwoPoint

/-!
# `section_4_lean_4.md` · Module 2.2 / Lemma 1(b)(c)：C–S 步

论文 `lm:Sobolev`(c) 的第 2 步：`Σ_{i<M}|v_{i+1}−v_i| ≤ √(MΔx)·√(‖δ_xv‖²)`。

用离散 Cauchy–Schwarz（`Finset.sum_mul_sq_le_sq_mul_sq`）取
`g_i = √Δx`、`h_i = |Δ_i|/√Δx`：

`(Σ|Δ_i|)² ≤ (MΔx)·(Σ|Δ_i|²/Δx) = (MΔx)·slopeSq`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **C–S 步（平方形式）**：`(Σ_{i<M}|Δ_i|)² ≤ (MΔx)·‖δ_xv‖²`。 -/
theorem sum_abs_sq_le {M : ℕ} {dx : ℝ} {v : Grid} (hdx : 0 < dx) :
    (∑ i ∈ Finset.range M, |v (i + 1) - v i|) ^ 2
      ≤ ((M : ℝ) * dx) * slopeSq M dx v := by
  have hspos : 0 < Real.sqrt dx := Real.sqrt_pos.mpr hdx
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range M)
    (f := fun _ : ℕ => Real.sqrt dx)
    (g := fun i : ℕ => |v (i + 1) - v i| / Real.sqrt dx)
  have hL : (∑ i ∈ Finset.range M, Real.sqrt dx * (|v (i + 1) - v i| / Real.sqrt dx))
      = ∑ i ∈ Finset.range M, |v (i + 1) - v i| := by
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have hR1 : (∑ _i ∈ Finset.range M, (Real.sqrt dx) ^ 2) = (M : ℝ) * dx := by
    rw [Real.sq_sqrt (le_of_lt hdx), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR2 : (∑ i ∈ Finset.range M, (|v (i + 1) - v i| / Real.sqrt dx) ^ 2)
      = slopeSq M dx v := by
    unfold slopeSq
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hdx)]
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- **C–S 步（开方形式）**：`Σ_{i<M}|Δ_i| ≤ √(MΔx)·√(‖δ_xv‖²)`。 -/
theorem sum_abs_le_sqrt {M : ℕ} {dx : ℝ} {v : Grid} (hdx : 0 < dx) :
    (∑ i ∈ Finset.range M, |v (i + 1) - v i|)
      ≤ Real.sqrt ((M : ℝ) * dx) * Real.sqrt (slopeSq M dx v) := by
  have h := sum_abs_sq_le (M := M) (dx := dx) (v := v) hdx
  have hsum : 0 ≤ ∑ i ∈ Finset.range M, |v (i + 1) - v i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hsq : 0 ≤ slopeSq M dx v := by
    unfold slopeSq
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hMd : 0 ≤ (M : ℝ) * dx := by positivity
  calc (∑ i ∈ Finset.range M, |v (i + 1) - v i|)
      = Real.sqrt ((∑ i ∈ Finset.range M, |v (i + 1) - v i|) ^ 2) :=
        (Real.sqrt_sq hsum).symm
    _ ≤ Real.sqrt (((M : ℝ) * dx) * slopeSq M dx v) := Real.sqrt_le_sqrt h
    _ = Real.sqrt ((M : ℝ) * dx) * Real.sqrt (slopeSq M dx v) := Real.sqrt_mul hMd _

end FVMNew
