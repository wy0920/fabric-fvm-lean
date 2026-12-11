import FVMNew.J4Coeff

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_5`：相变源项的 `Δt` 小量吸收

md 第 263 行：`|⟨λ^k∂_TΓ_{ce}^k(e^{k+1}−e^k), μ_T^kδ_te⟩| ≤ C_{Γ,T}Δt‖δ_te‖² ≤ ε‖δ_te‖²`
（当 `C_{Γ,T}Δt ≤ ε`）。

做法：先 `ring` 把四因子乘积重组成"标量 × 非负二次型"，再逐层 `abs_mul`。
-/

noncomputable section

namespace FVMNew

/-- **单因子吸收**：`|c| ≤ C`、`dt ≥ 0` ⟹ `|c·dt·d·d| ≤ C·dt·d²`。 -/
theorem abs_mul_sq_le {c dt d C : ℝ} (hdt : 0 ≤ dt) (hc : |c| ≤ C) :
    |c * dt * d * d| ≤ C * dt * d ^ 2 := by
  have e1 : c * dt * d * d = c * (dt * (d * d)) := by ring
  have e2 : |dt * (d * d)| = dt * d ^ 2 := by
    rw [abs_mul, abs_of_nonneg hdt, abs_mul, ← pow_two, sq_abs]
  calc |c * dt * d * d|
      = |c| * |dt * (d * d)| := by rw [e1, abs_mul]
    _ = |c| * (dt * d ^ 2) := by rw [e2]
    _ ≤ C * (dt * d ^ 2) := by
        have hnn : 0 ≤ dt * d ^ 2 := mul_nonneg hdt (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hc hnn
    _ = C * dt * d ^ 2 := by ring

/-- **`J_5`（相变源项，求和级）**。 -/
theorem j5_gamma_T {ι : Type*} (s : Finset ι) (cT dte : ι → ℝ) {CGT dt eps : ℝ}
    (hdt : 0 ≤ dt) (hthr : CGT * dt ≤ eps)
    (hc : ∀ i ∈ s, |cT i| ≤ CGT) :
    |∑ i ∈ s, cT i * dt * dte i * dte i| ≤ eps * (∑ i ∈ s, (dte i) ^ 2) := by
  have h1 : |∑ i ∈ s, cT i * dt * dte i * dte i|
      ≤ ∑ i ∈ s, |cT i * dt * dte i * dte i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ i ∈ s, |cT i * dt * dte i * dte i|)
      ≤ ∑ i ∈ s, CGT * dt * (dte i) ^ 2 :=
    Finset.sum_le_sum (fun i hi => abs_mul_sq_le hdt (hc i hi))
  have h3 : (∑ i ∈ s, CGT * dt * (dte i) ^ 2) = (CGT * dt) * (∑ i ∈ s, (dte i) ^ 2) := by
    rw [Finset.mul_sum]
  have h4 : (CGT * dt) * (∑ i ∈ s, (dte i) ^ 2) ≤ eps * (∑ i ∈ s, (dte i) ^ 2) := by
    have hnn : 0 ≤ ∑ i ∈ s, (dte i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hthr hnn
  linarith [h1, h2, h3.le, h3.ge, h4]

/-- 阈值条件：`Δt ≤ ε/C_{Γ,T}` ⟹ `C_{Γ,T}Δt ≤ ε`（`C_{Γ,T} > 0`）。 -/
theorem CGT_threshold {CGT dt eps : ℝ} (hC : 0 < CGT) (hdt : 0 ≤ dt)
    (h : dt ≤ eps / CGT) : CGT * dt ≤ eps := by
  have h2 : CGT * dt ≤ CGT * (eps / CGT) := mul_le_mul_of_nonneg_left h (le_of_lt hC)
  rw [mul_div_cancel₀ eps (ne_of_gt hC)] at h2
  exact h2

end FVMNew
