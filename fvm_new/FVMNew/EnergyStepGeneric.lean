import FVMNew.DiffStep

/-!
# Stage D2e-5：通用内部能量步

**通用引理**：给定点态误差方程 `cap_j · δ_t z_j = rhs_j` 且 `cap` 在指标集 `s` 上为常数 `cc ≥ 0`，
权 `w ≥ 0`，则

`cc · ((Σ_{j∈s} w_j (z^{k+1}_j)² − Σ_{j∈s} w_j (z^k_j)²) / (2Δt)) ≤ Σ_{j∈s} w_j z^{k+1}_j rhs_j`。

它由 `weighted_time_ge`（`a(a−b) ≥ ½(a²−b²)`）逐点应用并乘以 `cc ≥ 0` 得到。
这样 `T_int`、`Ca_int`、`W_int` 各行只需一次实例化。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **通用内部能量步**。 -/
theorem energy_step_of_pointwise {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) {dt : ℝ} (hdt : 0 < dt) {cc : ℝ} (hcc : 0 ≤ cc)
    (cap : ι → ℝ) (hcap : ∀ j ∈ s, cap j = cc)
    (z : ℕ → ι → ℝ) (rhs : ι → ℝ) (k : ℕ)
    (h : ∀ j ∈ s, cap j * ((z (k + 1) j - z k j) / dt) = rhs j) :
    cc * (((∑ j ∈ s, w j * (z (k + 1) j) ^ 2) - (∑ j ∈ s, w j * (z k j) ^ 2)) / (2 * dt))
      ≤ ∑ j ∈ s, w j * (z (k + 1) j) * rhs j := by
  have htime := weighted_time_ge (s := s) (w := w) hw
    (a := fun j => z (k + 1) j) (b := fun j => z k j)
  have h1 : (((∑ j ∈ s, w j * (z (k + 1) j) ^ 2) - (∑ j ∈ s, w j * (z k j) ^ 2)) / 2) / dt
      ≤ (∑ j ∈ s, w j * (z (k + 1) j) * (z (k + 1) j - z k j)) / dt :=
    div_le_div_of_nonneg_right htime hdt.le
  have h2 : (((∑ j ∈ s, w j * (z (k + 1) j) ^ 2) - (∑ j ∈ s, w j * (z k j) ^ 2)) / 2) / dt
      = ((∑ j ∈ s, w j * (z (k + 1) j) ^ 2) - (∑ j ∈ s, w j * (z k j) ^ 2)) / (2 * dt) := by
    field_simp
  rw [h2] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 hcc
  have h3 : cc * ((∑ j ∈ s, w j * (z (k + 1) j) * (z (k + 1) j - z k j)) / dt)
      = ∑ j ∈ s, w j * (z (k + 1) j) * rhs j := by
    rw [show cc * ((∑ j ∈ s, w j * (z (k + 1) j) * (z (k + 1) j - z k j)) / dt)
        = cc * (∑ j ∈ s, w j * (z (k + 1) j) * (z (k + 1) j - z k j)) / dt by ring,
      Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : cc * ((z (k + 1) j - z k j) / dt) = rhs j := by
      rw [← hcap j hj]
      exact h j hj
    rw [show cc * (w j * (z (k + 1) j) * (z (k + 1) j - z k j)) / dt
        = w j * (z (k + 1) j) * (cc * ((z (k + 1) j - z k j) / dt)) by ring, hc]
  rw [h3] at hmul
  exact hmul

end FVMNew
