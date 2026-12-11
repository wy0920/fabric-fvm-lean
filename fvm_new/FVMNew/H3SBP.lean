import FVMNew.J7TimeSum

/-!
# `section_4_lean_4.md` · Module 4.2 / 内部辅助引理 H3：时间分部求和恒等式

md 第 274 行：若 `v^0 = 0`，则

`Δt Σ_{k=0}^{m} w^k b^k δ_t v^{k+1/2}
  = w^m b^m v^{m+1} − Δt Σ_{k=1}^{m} [(δ_t w^{k−1/2})b^k + w^{k−1}(δ_t b^{k−1/2})] v^k`。

本文件先证更一般的 `time_sbp`（对任意序列 `A`），再取 `A^k := w^k b^k` 得到 md 的形式。
-/

noncomputable section

namespace FVMNew

/-- **时间分部求和（一般形式）**：
`Σ_{k≤m} A^k(v^{k+1}−v^k) = A^m v^{m+1} − Σ_{k<m}(A^{k+1}−A^k)v^{k+1}`（`v^0 = 0`）。 -/
theorem time_sbp {A v : ℕ → ℝ} (hv0 : v 0 = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), A k * (v (k + 1) - v k))
      = A m * v (m + 1) - ∑ k ∈ Finset.range m, (A (k + 1) - A k) * v (k + 1) := by
  induction m with
  | zero => simp [hv0]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- **H3（md 形式）**：`A^k = w^k b^k` 的时间分部求和。 -/
theorem time_sbp_wb {w b v : ℕ → ℝ} (hv0 : v 0 = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), w k * b k * (v (k + 1) - v k))
      = w m * b m * v (m + 1)
        - ∑ k ∈ Finset.range m,
            (((w (k + 1) - w k) * b (k + 1)) + w k * (b (k + 1) - b k)) * v (k + 1) := by
  have h := time_sbp (A := fun k => w k * b k) (v := v) hv0 m
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- **H3（带 `Δt` 的形式，`δ_t` 展开）**：`Δt Σ w^k b^k δ_t v^{k+1/2} = …`。 -/
theorem time_sbp_dt {w b v : ℕ → ℝ} {dt : ℝ} (hdt : dt ≠ 0) (hv0 : v 0 = 0) (m : ℕ) :
    dt * (∑ k ∈ Finset.range (m + 1), w k * b k * ((v (k + 1) - v k) / dt))
      = w m * b m * v (m + 1)
        - dt * (∑ k ∈ Finset.range m,
            (((w (k + 1) - w k) / dt * b (k + 1)) + w k * ((b (k + 1) - b k) / dt)) * v (k + 1)) := by
  have h := time_sbp_wb (w := w) (b := b) (v := v) hv0 m
  have hL : dt * (∑ k ∈ Finset.range (m + 1), w k * b k * ((v (k + 1) - v k) / dt))
      = ∑ k ∈ Finset.range (m + 1), w k * b k * (v (k + 1) - v k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  have hR : dt * (∑ k ∈ Finset.range m,
        (((w (k + 1) - w k) / dt * b (k + 1)) + w k * ((b (k + 1) - b k) / dt)) * v (k + 1))
      = ∑ k ∈ Finset.range m,
          (((w (k + 1) - w k) * b (k + 1)) + w k * (b (k + 1) - b k)) * v (k + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  rw [hL, hR, h]

end FVMNew
