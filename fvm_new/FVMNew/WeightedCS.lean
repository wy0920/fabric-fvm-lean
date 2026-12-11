import FVMNew.GronwallClosure

/-!
# `section_4_lean_4.md` · Module 2.4 / Lemma 3(i)：加权 Cauchy–Schwarz

Lemma 3(i) 的第一个不等式

`|q̂_η| ≤ (√2/R_f)(‖δ_tη‖_r + ‖R̂_4‖_{r,int})`

的关键是加权 C–S：

`(Σ_i w_i a_i)² ≤ (Σ_i w_i)(Σ_i w_i a_i²)`（`w_i ≥ 0`），

配合 `Σ_{i≤M_r} w_{r,i} = R_f²/2`（`wR_sum`）即得 `√(R_f²/2) = R_f/√2`。
-/

noncomputable section

namespace FVMNew

/-- **加权 Cauchy–Schwarz**：`(Σ w a)² ≤ (Σ w)(Σ w a²)`，`w ≥ 0`。 -/
theorem weighted_cs {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i ^ 2) := by
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i))
      = ∑ i ∈ s, w i * a i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have h2 : (∑ i ∈ s, (Real.sqrt (w i)) ^ 2) = ∑ i ∈ s, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.sq_sqrt (hw i hi)]
  have h3 : (∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2) = ∑ i ∈ s, w i * a i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := s)
    (f := fun i => Real.sqrt (w i)) (g := fun i => Real.sqrt (w i) * a i)
  rw [h1, h2, h3] at hcs
  exact hcs

/-- 加权 C–S 的绝对值形式：`|Σ w a| ≤ √(Σw)·√(Σ w a²)`。 -/
theorem weighted_cs_abs {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 ≤ ∑ i ∈ s, w i)
    (hA : 0 ≤ ∑ i ∈ s, w i * a i ^ 2) :
    |∑ i ∈ s, w i * a i| ≤ Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * a i ^ 2) := by
  have hsq := weighted_cs s w a hw
  have habs : Real.sqrt ((∑ i ∈ s, w i * a i) ^ 2) = |∑ i ∈ s, w i * a i| :=
    Real.sqrt_sq_eq_abs _
  calc |∑ i ∈ s, w i * a i|
      = Real.sqrt ((∑ i ∈ s, w i * a i) ^ 2) := habs.symm
    _ ≤ Real.sqrt ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * a i ^ 2) :=
        Real.sqrt_mul hW _

end FVMNew
