import FVMNew.PreAbsorbInit

/-!
# Stage D2e-1：能量恒等式的两个代数零件

1. **时间项**（`a(a−b) ≥ ½(a²−b²)` 的加权网格形式）：

   `(‖z^{k+1}‖² − ‖z^k‖²)/2 ≤ Σ_j w_j z^{k+1}_j (z^{k+1}_j − z^k_j)`，

   以及除以 `Δt` 后的 `δ_t` 形式。

这对应 md 中把误差方程乘以测试函数 `z^{k+1}` 后用 `a(a−b) ≥ ½(a²−b²)` 得到
`½(‖z^{k+1}‖² − ‖z^k‖²)/Δt` 的那一步（`l2sq` 是梯形权 `wMac` 的加权范数）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **时间项（网格层加权）**：`(l2sq z^{k+1} − l2sq z^k)/2 ≤ Σ_j w_j z^{k+1}_j (z^{k+1}_j − z^k_j)`。 -/
theorem l2sq_time_ge {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {z : ℕ → Grid} (k : ℕ) :
    (l2sq M dx (z (k + 1)) - l2sq M dx (z k)) / 2
      ≤ ∑ j ∈ Finset.range (M + 1),
          wMac M dx j * (z (k + 1) j) * (z (k + 1) j - z k j) := by
  unfold l2sq
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j)
  have hsq : (z (k + 1) j) ^ 2 - (z k j) ^ 2
      ≤ 2 * (z (k + 1) j * (z (k + 1) j - z k j)) := by
    nlinarith [sq_nonneg (z (k + 1) j - z k j)]
  nlinarith [hsq, hw]

/-- **时间项（含 `δ_t`）**：`(l2sq z^{k+1} − l2sq z^k)/(2Δt) ≤ Σ_j w_j z^{k+1}_j · (z^{k+1}_j − z^k_j)/Δt`。 -/
theorem l2sq_dt_ge {M : ℕ} {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) {z : ℕ → Grid} (k : ℕ) :
    (l2sq M dx (z (k + 1)) - l2sq M dx (z k)) / (2 * dt)
      ≤ ∑ j ∈ Finset.range (M + 1),
          wMac M dx j * (z (k + 1) j) * ((z (k + 1) j - z k j) / dt) := by
  have h := l2sq_time_ge (M := M) (dx := dx) hdx (z := z) k
  have hB : (∑ j ∈ Finset.range (M + 1),
        wMac M dx j * (z (k + 1) j) * ((z (k + 1) j - z k j) / dt))
      = (∑ j ∈ Finset.range (M + 1),
          wMac M dx j * (z (k + 1) j) * (z (k + 1) j - z k j)) / dt := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hB]
  have h2 : (l2sq M dx (z (k + 1)) - l2sq M dx (z k)) / (2 * dt)
      = (l2sq M dx (z (k + 1)) - l2sq M dx (z k)) / 2 / dt := by
    field_simp
  rw [h2]
  exact div_le_div_of_nonneg_right h hdt.le

end FVMNew
