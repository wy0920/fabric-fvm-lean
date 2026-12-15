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

/-- **扩散项的时间步 SBP 恒等式**：把 `sbp_diff2`（`u = z^{k+1}`、`v = δ_t z`）
与 `grad_time_step` 合并：

`Σ_{j∈Ico 1 M} w_j diffDiv dx K (z^{k+1})_j δ_t z_j
   = −((S_{k+1}−S_k)/(2Δt) + (Δt/2)Σ_{j<M} K_j (δ_x δ_t z_j)²Δx)
     − K_0 δ_x z^{k+1}_0 δ_t z_0 + K_{M−1} δ_x z^{k+1}_{M−1} δ_t z_M`。 -/
theorem diffDiv_sum_time_step {M : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (hM : 1 ≤ M) (K : ℕ → ℝ) (z : ℕ → Grid) (k : ℕ) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx K (z (k + 1)) j
        * dtDiff dt z k j)
      = - (((∑ j ∈ Finset.range M, K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, K j * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M,
                K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx))
        - K 0 * dxDiff dx (z (k + 1)) 0 * dtDiff dt z k 0
        + K (M - 1) * dxDiff dx (z (k + 1)) (M - 1) * dtDiff dt z k M := by
  have hs := sbp_diff2 hdx hM K (z (k + 1)) (dtDiff dt z k)
  have hg := grad_time_step (M := M) (dx := dx) hdt K z k
  rw [show (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx K (z (k + 1)) j
        * dtDiff dt z k j)
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * dtDiff dt z k j
          * diffDiv dx K (z (k + 1)) j) by
    apply Finset.sum_congr rfl
    intro j _
    ring]
  have hg' : (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (dtDiff dt z k) j * dx)
      = ((∑ j ∈ Finset.range M, K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
            - (∑ j ∈ Finset.range M, K j * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M,
            K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx) := hg
  rw [hs, hg']
end FVMNew
