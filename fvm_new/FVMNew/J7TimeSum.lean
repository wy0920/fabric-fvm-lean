import FVMNew.J5Storage

/-!
# `section_4_lean_4.md` · Module 4.2 / `J_7`：边界半单元 LTE 的时间累加

md §4.2(6)：六个边界半单元的截断余项 `r̃_{m,j}^k`（`m=1,2,3`，`j=0,M`）满足
`|r̃_{m,j}^k| ≤ c̃_m(Δx²+Δt)`，于是其时间累加

`Δt Σ_{k=0}^{m} |r̃^k| ≤ T_e·c̃(Δx²+Δt)`（用 `(m+1)Δt ≤ T_e`）。

本文件把这步时间求和做成定理。余项本身由 `lean_4.md` 的
`weighted_remainder_bound`（`|r̃| = (Δx/2)|R̂|`）给出。
-/

noncomputable section

namespace FVMNew

/-- **`J_7`（时间累加）**：逐层 `|r^k| ≤ c(Δx²+Δt)` ⟹ `ΔtΣ|r| ≤ T_e·c(Δx²+Δt)`。 -/
theorem j7_time_sum {r : ℕ → ℝ} {c dx dt Te : ℝ} {m : ℕ}
    (hdt : 0 ≤ dt) (hc : 0 ≤ c) (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (hr : ∀ k, k ≤ m → |r k| ≤ c * (dx ^ 2 + dt)) :
    dt * (∑ k ∈ Finset.range (m + 1), |r k|) ≤ Te * (c * (dx ^ 2 + dt)) := by
  have hnn : 0 ≤ c * (dx ^ 2 + dt) := by
    have h1 : 0 ≤ dx ^ 2 := sq_nonneg dx
    positivity
  have hsum : (∑ k ∈ Finset.range (m + 1), |r k|) ≤ ((m : ℝ) + 1) * (c * (dx ^ 2 + dt)) := by
    calc (∑ k ∈ Finset.range (m + 1), |r k|)
        ≤ ∑ k ∈ Finset.range (m + 1), c * (dx ^ 2 + dt) := by
          apply Finset.sum_le_sum
          intro k hk
          exact hr k (by simpa using Finset.mem_range.mp hk)
      _ = ((m : ℝ) + 1) * (c * (dx ^ 2 + dt)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  calc dt * (∑ k ∈ Finset.range (m + 1), |r k|)
      ≤ dt * (((m : ℝ) + 1) * (c * (dx ^ 2 + dt))) :=
        mul_le_mul_of_nonneg_left hsum hdt
    _ = (((m : ℝ) + 1) * dt) * (c * (dx ^ 2 + dt)) := by ring
    _ ≤ Te * (c * (dx ^ 2 + dt)) := mul_le_mul_of_nonneg_right hTe hnn

end FVMNew
