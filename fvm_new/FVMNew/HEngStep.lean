import FVMNew.HEngAlign
import FVMNew.SourceSplit

/-!
# Stage D2e-8c：梯度能项 ↔ `slopeSq`

能量步右端的“负梯度能”项是 `−Σ_{j<M} K_j (δ_x z_{j+1/2})² Δx`（`diffDiv_Ico_sum`/`Jdiff_eq`）。
系数在网格上为常数 `K_j ≡ d` 时，它等于 `−d·slopeSq`：

`Σ_{j<M} d (δ_x z)² Δx = Σ_{j<M} d (z_{j+1}−z_j)²/Δx = d·slopeSq z`。

于是 `J_2` 里的 `−(1/Δt)(𝓗_mac^{k+1} − 𝓗_mac^k)` 与能量步的梯度能项对应起来
（`𝓗_mac` 的 `aT,aC,aW` 与 `μ_T K_e/2`、`μ_C D/2`、`D_w/2` 对应，见 `HEngAlign`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **梯度能项的斜率形式**：`Σ_{j<M} c_j (δ_x z)² Δx = d·slopeSq z`（`c_j ≡ d`）。 -/
theorem gradTerm_eq_slopeSq {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) {c : ℕ → ℝ} {d : ℝ}
    (hc : ∀ j, j < M → c j = d) (z : Grid) :
    (∑ j ∈ Finset.range M, c j * (dxDiff dx z j) ^ 2 * dx) = d * slopeSq M dx z := by
  unfold slopeSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hc j (Finset.mem_range.mp hj)]
  unfold dxDiff
  field_simp

end FVMNew
