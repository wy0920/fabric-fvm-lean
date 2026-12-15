import FVMNew.TestedEqDtBdry

/-!
# Stage D2e′ 步 2：梯度能的时间步恒等式

用 `sbp_diff2`（取 `u = z^{k+1}`、`v = δ_t z`）后，出现

`Σ_{j<M} K_j (δ_x z^{k+1}_j)(δ_x δ_t z_j) Δx`。

由 `δ_x δ_t = δ_t δ_x`（`dxDiff_dtDiff`）与逐点恒等式

`a(a−b)/Δt = (a²−b²)/(2Δt) + (Δt/2)((a−b)/Δt)²`，

得**梯度能的时间步恒等式**：

`Σ_{j<M} K_j (δ_x z^{k+1}_j)(δ_x δ_t z_j) Δx
   = ((S_{k+1} − S_k)/(2Δt)) + (Δt/2)Σ_{j<M} K_j (δ_x δ_t z_j)² Δx`，

其中 `S_m := Σ_{j<M} K_j (δ_x z^m_j)² Δx`。

含 `−(1/Δt)(𝓗^{k+1}−𝓗^k)` 型的项即由此而来（`𝓗` 的梯度部分），第二项为非负"好项"。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `δ_x` 对时间差商的线性：`δ_x(δ_t z)(j) = (δ_x z^{k+1}(j) − δ_x z^k(j))/Δt`。 -/
theorem dxDiff_dtDiff {dx dt : ℝ} (hdt : dt ≠ 0) (z : ℕ → Grid) (k j : ℕ) :
    dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j
      = (dxDiff dx (z (k + 1)) j - dxDiff dx (z k) j) / dt := by
  unfold dxDiff
  field_simp
  ring

/-- 逐点恒等式 `a(a−b)/Δt = (a²−b²)/(2Δt) + (Δt/2)((a−b)/Δt)²`。 -/
theorem prod_dt_step {a b dt : ℝ} (hdt : dt ≠ 0) :
    a * ((a - b) / dt) = (a ^ 2 - b ^ 2) / (2 * dt) + dt / 2 * ((a - b) / dt) ^ 2 := by
  field_simp
  ring

/-- **梯度能的时间步恒等式**（`S_m := Σ_{j<M} K_j (δ_x z^m_j)² Δx`）。 -/
theorem grad_time_step {M : ℕ} {dx dt : ℝ} (hdt : dt ≠ 0) (K : ℕ → ℝ) (z : ℕ → Grid) (k : ℕ) :
    (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j * dx)
      = ((∑ j ∈ Finset.range M, K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
          - (∑ j ∈ Finset.range M, K j * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M,
            K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx) := by
  have hterm : ∀ j ∈ Finset.range M,
      K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j * dx
      = (K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx
            - K j * (dxDiff dx (z k) j) ^ 2 * dx) / (2 * dt)
        + dt / 2 * (K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx) := by
    intro j _
    rw [dxDiff_dtDiff hdt z k j]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
  · rw [← Finset.mul_sum]

end FVMNew
