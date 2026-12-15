import FVMNew.EnergyStepW2

/-!
# Stage D2e-4（收尾）：内部扩散和的 SBP 形式

`Σ_{j∈Ico 1 M} w_j z_j diffDiv dx K z j`
`  = −Σ_{j<M} K_j (δ_x z_{j+1/2})² Δx − K_0 δ_x z_{1/2} z_0 + K_{M−1} δ_x z_{M−1/2} z_M`

即 `energy_step_W_int` 右端的 `diffDiv` 项用 `sbp_diff` 化为**负梯度能 + 两个边界面项**。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **内部扩散和的 SBP 形式**。 -/
theorem diffDiv_Ico_sum {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (hM : 1 ≤ M)
    (K : ℕ → ℝ) (z : Grid) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * z j * diffDiv dx K z j)
      = - (∑ j ∈ Finset.range M, K j * (dxDiff dx z j) ^ 2 * dx)
        - K 0 * dxDiff dx z 0 * z 0
        + K (M - 1) * dxDiff dx z (M - 1) * z M := by
  have hw : ∀ j ∈ Finset.Ico 1 M, wMac M dx j = dx := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact wMac_eq (M := M) (dx := dx) hj.1 (by omega)
  have h1 : (∑ j ∈ Finset.Ico 1 M, wMac M dx j * z j * diffDiv dx K z j)
      = dx * (∑ j ∈ Finset.Ico 1 M, z j * diffDiv dx K z j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hw j hj]
    ring
  rw [h1, sum_Ico_eq_range_succ hM (fun j => z j * diffDiv dx K z j)]
  have hs := sbp_diff hdx hM K z
  linarith [hs]

end FVMNew
