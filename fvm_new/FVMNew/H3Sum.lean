import FVMNew.H3Dtw

/-!
# `section_4_lean_4.md` · Module 4.2 / H3：时间求和的预算合并

md 第 280、282 行把逐层界沿 `k` 求和。本文件给出精确式与放大式。
-/

noncomputable section

namespace FVMNew

/-- **时间求和的精确预算式**。 -/
theorem h3_sum_budget {T H : ℕ → ℝ} {m : ℕ} {dt eps C1 D : ℝ} :
    dt * (∑ k ∈ Finset.range m, (eps * T k + H k + C1 * D))
      = eps * (dt * (∑ k ∈ Finset.range m, T k))
        + dt * (∑ k ∈ Finset.range m, H k)
        + ((m : ℝ) * dt) * C1 * D := by
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range m,
      dt * (eps * T i + H i + C1 * D)
        = eps * (dt * T i) + dt * H i + dt * (C1 * D) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **时间求和的放大式**：用 `(m)Δt ≤ T_e` 把层数换成 `T_e`。 -/
theorem h3_sum_budget_le {T H : ℕ → ℝ} {m : ℕ} {dt eps C1 D Te : ℝ}
    (hC1 : 0 ≤ C1) (hD : 0 ≤ D) (hTe : ((m : ℝ)) * dt ≤ Te) :
    dt * (∑ k ∈ Finset.range m, (eps * T k + H k + C1 * D))
      ≤ eps * (dt * (∑ k ∈ Finset.range m, T k))
        + dt * (∑ k ∈ Finset.range m, H k)
        + Te * C1 * D := by
  rw [h3_sum_budget]
  have hC1D : 0 ≤ C1 * D := mul_nonneg hC1 hD
  have h1 : ((m : ℝ) * dt) * C1 * D ≤ Te * C1 * D := by
    nlinarith [hTe, hC1D]
  linarith [h1]

end FVMNew
