import FVMNew.EnergyIdentity

/-!
# Stage D2e-2：守恒扩散项的离散分部求和（`sbp_macro` 的实例化）

把 `sbp_macro` 取 `v_j := K_j δ_x z_{j+1/2}`：

`dx Σ_{j=1}^{M−1} z_j diffDiv dx K z j
   = −Σ_{j<M} K_j (δ_x z_{j+1/2})² dx
     − K_0 δ_x z_{1/2}·z_0 + K_{M−1} δ_x z_{M−1/2}·z_M`。

即能量恒等式中的空间项：内部守恒扩散项的内积等于负的加权梯度能（加两个边界面项）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **守恒扩散项的 SBP**（`sbp_macro` 取 `v j = K j * dxDiff dx z j`）。 -/
theorem sbp_diff {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (hM : 1 ≤ M) (K : ℕ → ℝ) (z : Grid) :
    (K 0 * dxDiff dx z 0) * z 0
      + dx * (∑ j ∈ Finset.range (M - 1), z (j + 1) * diffDiv dx K z (j + 1))
      - (K (M - 1) * dxDiff dx z (M - 1)) * z M
    = - ∑ j ∈ Finset.range M, K j * (dxDiff dx z j) ^ 2 * dx := by
  have h := sbp_macro (v := fun j => K j * dxDiff dx z j) (z := z) hM
  -- 左端中段：`(v(j+1) − v j) z(j+1) = dx * z(j+1) * diffDiv`
  have hmid : (∑ j ∈ Finset.range (M - 1),
        (K (j + 1) * dxDiff dx z (j + 1) - K j * dxDiff dx z j) * z (j + 1))
      = dx * (∑ j ∈ Finset.range (M - 1), z (j + 1) * diffDiv dx K z (j + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold diffDiv divX
    have h1 : j + 1 - 1 = j := by omega
    field_simp
    rw [h1]
    ring
  -- 右端：`v j (z(j+1) − z j) = K j (dxDiff)² dx`
  have hR : (∑ j ∈ Finset.range M, K j * dxDiff dx z j * (z (j + 1) - z j))
      = (∑ j ∈ Finset.range M, K j * (dxDiff dx z j) ^ 2 * dx) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold dxDiff
    field_simp
  rw [hmid, hR] at h
  linarith [h]

end FVMNew
