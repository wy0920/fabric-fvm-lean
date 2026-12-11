import FVMNew.J6Endpoint

/-!
# `section_4_lean_4.md` · Module 2.2 / Lemma 1(b)(c)：离散插值不等式（加权平均步）

论文 `lm:Sobolev`(c)：`‖v‖_∞² ≤ ε‖δ_xv‖² + (1/ε + 1/L)‖v‖²`。

标准离散证明分两步：

1. **任意两点**：`v_j² ≤ 2v_k² + 2L·‖δ_xv‖²`（由 `|v_j − v_k| ≤ √L·‖δ_xv‖`）；
2. **加权平均**：用 `Σ_k ω_k = L` 平均掉 `k`，得 `v_j² ≤ (2/L)‖v‖² + 2L‖δ_xv‖²`。

本文件把第 2 步（纯代数）写成定理。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **插值的加权平均步**：若 `∀k≤M, V ≤ 2v_k² + 2LG`，则 `V ≤ (2/L)‖v‖² + 2LG`。 -/
theorem interp_average {M : ℕ} {dx L G V : ℝ} {v : Grid}
    (hdx : 0 < dx) (hLpos : 0 < L)
    (hL : L = ∑ i ∈ Finset.range (M + 1), wMac M dx i)
    (hV : ∀ k, k ≤ M → V ≤ 2 * v k ^ 2 + 2 * L * G) :
    V ≤ 2 / L * l2sq M dx v + 2 * L * G := by
  have hw : ∀ k ∈ Finset.range (M + 1), 0 ≤ wMac M dx k := by
    intro k _
    exact le_trans (by linarith [hdx] : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx k)
  have hstep : ∀ k ∈ Finset.range (M + 1),
      wMac M dx k * V ≤ wMac M dx k * (2 * v k ^ 2 + 2 * L * G) := by
    intro k hk
    exact mul_le_mul_of_nonneg_left (hV k (by simpa using Finset.mem_range.mp hk)) (hw k hk)
  have hsum := Finset.sum_le_sum hstep
  have hleft : (∑ k ∈ Finset.range (M + 1), wMac M dx k * V) = L * V := by
    rw [← Finset.sum_mul, ← hL]
  have hright : (∑ k ∈ Finset.range (M + 1), wMac M dx k * (2 * v k ^ 2 + 2 * L * G))
      = 2 * l2sq M dx v + 2 * L * G * L := by
    unfold l2sq
    have h1 : ∀ k ∈ Finset.range (M + 1), wMac M dx k * (2 * v k ^ 2 + 2 * L * G)
        = 2 * (wMac M dx k * v k ^ 2) + (2 * L * G) * wMac M dx k := by
      intro k _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hL]
  rw [hleft, hright] at hsum
  have h2 : V * L ≤ 2 * l2sq M dx v + 2 * L * G * L := by linarith [hsum]
  have h3 : V * L / L ≤ (2 * l2sq M dx v + 2 * L * G * L) / L :=
    div_le_div_of_nonneg_right h2 (le_of_lt hLpos)
  have h4 : V * L / L = V := by
    field_simp
  have hrhs : (2 * l2sq M dx v + 2 * L * G * L) / L
      = 2 / L * l2sq M dx v + 2 * L * G := by
    field_simp
  linarith [h3, h4.le, h4.ge, hrhs.le, hrhs.ge]

end FVMNew
