import FVMNew.EnergyAssembly

/-!
# Stage D2b：H2 的网格层加权形式

`zero_init_L2_absorb`（标量）对每个节点 `j` 使用，再乘梯形权 `wMac` 求和，得

`l2sq(v^m) ≤ ε Δt Σ_{k<m} l2sq(δ_t v_k) + Δt/(2ε) Σ_{k<m}(l2sq v_{k+1} + l2sq v_k)`

（`v : ℕ → Grid`、`v 0 = 0`）。

这是 `H2Absorb` 中 `e`、`ξ`、`ζ` 三个分量的来源（`η` 分量用径向范数的对应版本）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **H2（网格层，单个分量）**：

`l2sq(v^m) ≤ ε Δt Σ_{k<m} l2sq(δ_t v_k) + Δt/(2ε) Σ_{k<m}(l2sq v_{k+1} + l2sq v_k)`

对零初值 `v 0 = 0`。 -/
theorem h2_l2sq {M : ℕ} {dx dt eps : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps)
    {v : ℕ → Grid} (hv0 : v 0 = fun _ => 0) {m : ℕ} :
    l2sq M dx (v m)
      ≤ eps * dt * (∑ k ∈ Finset.range m, l2sq M dx (fun j => (v (k + 1) j - v k j) / dt))
        + dt / (2 * eps) * (∑ k ∈ Finset.range m, (l2sq M dx (v (k + 1)) + l2sq M dx (v k))) := by
  unfold l2sq
  have hw : ∀ j, 0 ≤ wMac M dx j :=
    fun j => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j)
  -- 逐节点：乘权后的标量 H2
  have hterm : ∀ j, wMac M dx j * (v m j) ^ 2
      ≤ wMac M dx j * (eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) j - v k j) / dt) ^ 2)
        + dt / (2 * eps) * (∑ k ∈ Finset.range m, ((v (k + 1) j) ^ 2 + (v k j) ^ 2))) := by
    intro j
    apply mul_le_mul_of_nonneg_left _ (hw j)
    have h0 : (fun k => v k j) 0 = 0 := by
      have := congr_fun hv0 j
      simpa using this
    exact zero_init_L2_absorb hdt heps h0
  refine le_trans (Finset.sum_le_sum (fun j _ => hterm j)) ?_
  -- 分配并交换求和
  have hdist : ∀ j, wMac M dx j * (eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) j - v k j) / dt) ^ 2)
        + dt / (2 * eps) * (∑ k ∈ Finset.range m, ((v (k + 1) j) ^ 2 + (v k j) ^ 2)))
      = eps * dt * (∑ k ∈ Finset.range m, wMac M dx j * ((v (k + 1) j - v k j) / dt) ^ 2)
        + dt / (2 * eps) * (∑ k ∈ Finset.range m, wMac M dx j * ((v (k + 1) j) ^ 2 + (v k j) ^ 2)) := by
    intro j
    rw [mul_add]
    congr 1
    · rw [show wMac M dx j * (eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) j - v k j) / dt) ^ 2))
          = eps * dt * (wMac M dx j * (∑ k ∈ Finset.range m, ((v (k + 1) j - v k j) / dt) ^ 2)) by ring,
        ← Finset.mul_sum]
    · rw [show wMac M dx j * (dt / (2 * eps) * (∑ k ∈ Finset.range m, ((v (k + 1) j) ^ 2 + (v k j) ^ 2)))
          = dt / (2 * eps) * (wMac M dx j * (∑ k ∈ Finset.range m, ((v (k + 1) j) ^ 2 + (v k j) ^ 2))) by ring,
        ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hdist j), Finset.sum_add_distrib]
  have hgoal1 : (∑ j ∈ Finset.range (M + 1), eps * dt
        * (∑ k ∈ Finset.range m, wMac M dx j * ((v (k + 1) j - v k j) / dt) ^ 2))
      = eps * dt * (∑ k ∈ Finset.range m,
          ∑ j ∈ Finset.range (M + 1), wMac M dx j * ((v (k + 1) j - v k j) / dt) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hX : (∑ j ∈ Finset.range (M + 1),
        ∑ k ∈ Finset.range m, wMac M dx j * ((v (k + 1) j) ^ 2 + (v k j) ^ 2))
      = (∑ k ∈ Finset.range m,
          ((∑ j ∈ Finset.range (M + 1), wMac M dx j * (v (k + 1) j) ^ 2)
            + (∑ j ∈ Finset.range (M + 1), wMac M dx j * (v k j) ^ 2))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hgoal2 : (∑ j ∈ Finset.range (M + 1), dt / (2 * eps)
        * (∑ k ∈ Finset.range m, wMac M dx j * ((v (k + 1) j) ^ 2 + (v k j) ^ 2)))
      = dt / (2 * eps) * (∑ k ∈ Finset.range m,
          ((∑ j ∈ Finset.range (M + 1), wMac M dx j * (v (k + 1) j) ^ 2)
            + (∑ j ∈ Finset.range (M + 1), wMac M dx j * (v k j) ^ 2))) := by
    rw [← Finset.mul_sum, hX]
  rw [hgoal1, hgoal2]

end FVMNew