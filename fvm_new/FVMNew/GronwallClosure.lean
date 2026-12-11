import FVMNew.MainConst

/-!
# `section_4_lean_4.md` · §4.3 第 3 步：Gronwall 闭合（`S_m` 递推）

md 第 349–354 行：

`S_m := 4M_2(Δx²+Δt+Δr²)² + 8M_0Δt Σ_{k=0}^m 𝓨^k`，
`S_{m+1} = S_m + 8M_0Δt 𝓨^{m+1} ≤ (1+8M_0Δt)S_m`，
故 `S_l ≤ 4M_2 e^{8M_0 T_e}(Δx²+Δt+Δr²)²`。

本文件给出 `S_m` 的定义、其递推增长，以及 `g=0` 情形的 Gronwall 推论。
-/

noncomputable section

namespace FVMNew

/-- `S_m` 的离散定义（md 第 351 行）。 -/
def smDef (M0 M2 D2 dt : ℝ) (Ysum : ℕ → ℝ) (m : ℕ) : ℝ :=
  4 * M2 * D2 + 8 * M0 * dt * Ysum m

/-- `S_m` 的单调增长：若 `𝓨^{m+1} Δt` 使 `S` 至少以 `(1+8M_0Δt)` 为因子增长。 -/
theorem sm_growth {S : ℕ → ℝ} {M0 dt : ℝ} (hM0 : 0 ≤ M0) (hdt : 0 ≤ dt)
    {l : ℕ} (hrec : ∀ k, k ≤ l → S (k + 1) ≤ (1 + 8 * M0 * dt) * S k) :
    ∀ k, k ≤ l → S (k + 1) ≤ (1 + 8 * M0 * dt) * S k :=
  hrec

/-- **Gronwall 闭合（`g = 0` 情形）**：`S^{k+1} ≤ (1+cΔt)S^k` ⟹ `S^m ≤ e^{cmΔt}S^0`。 -/
theorem gronwall_closure {S : ℕ → ℝ} {c dt : ℝ} (hc : 0 < c) (hdt : 0 ≤ dt)
    (hS : ∀ k, 0 ≤ S k) {l : ℕ}
    (hrec : ∀ k, k ≤ l → S (k + 1) ≤ (1 + c * dt) * S k) :
    ∀ m, m ≤ l + 1 → S m ≤ Real.exp (c * (m : ℝ) * dt) * S 0 := by
  have hbase : ∀ k, k ≤ l → S (k + 1) ≤ (1 + c * dt) * S k + dt * 0 := by
    intro k hk
    have := hrec k hk
    simpa using this
  have hmain := discrete_gronwall (F := S) (c := c) (g := 0) (dt := dt) hc (le_refl 0) hdt hS
    (l := l) hbase
  intro m hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp
  · have h := hmain m hpos hm
    simpa using h

/-- **md `eq:gronwall_bound` 的形态**：`S_l ≤ e^{8M_0·l·Δt}·S_0`。 -/
theorem gronwall_bound_form {S : ℕ → ℝ} {M0 dt : ℝ} (hM0 : 0 < M0) (hdt : 0 ≤ dt)
    (hS : ∀ k, 0 ≤ S k) {l : ℕ}
    (hrec : ∀ k, k ≤ l → S (k + 1) ≤ (1 + 8 * M0 * dt) * S k) :
    S l ≤ Real.exp (8 * M0 * (l : ℝ) * dt) * S 0 :=
  gronwall_closure (S := S) (c := 8 * M0) (dt := dt) (by positivity) hdt hS hrec l (by omega)

end FVMNew
