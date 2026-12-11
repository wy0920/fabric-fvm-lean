import FVMNew.CouplingV2

/-!
# 方案 2 的三处补齐：B4（两节点 bundle）与 B3（`C_sol` 的显式常数）

## B4（论文 836–839 行）

权函数时间差商必须由**两节点** bundle 控制：

`|δ_t(μ_T K_e)_{j+1/2}| ≤ E_c + E_c Σ_{s∈{j,j+1}}(|δ_te_s| + |δ_tξ_s| + |δ_tζ_s| + (1/R_f)‖δ_tη_s‖_r)`。

本文件给出其原因的形式化内核：**Lipschitz 函数的界面平均被两节点差之和控制**。

## B3（论文 677 行）

唯一可解性里的齐次相变项为 `Γ̂_ce = ∂_TΓ_ce T̂ + H Ĉ_a`，
故阈值常数 `C_sol` 必须含 `C_Γ`（`C_Γ = (5/2)W_ΓM_Γ`）与 `max{|∂_TΓ_ce|, H}`。
-/

noncomputable section

namespace FVMNew

/-- **B4 内核**：Lipschitz 函数的界面平均被**两节点**差之和控制。

`|½(μ x_j + μ x_{j+1}) − ½(μ y_j + μ y_{j+1})| ≤ (L/2)(|x_j − y_j| + |x_{j+1} − y_{j+1}|)`。 -/
theorem weight_diff_bundle {mu : ℝ → ℝ} {L xj xj1 yj yj1 : ℝ}
    (hL : 0 ≤ L)
    (hmu : ∀ u v : ℝ, |mu u - mu v| ≤ L * |u - v|) :
    |(mu xj + mu xj1) / 2 - (mu yj + mu yj1) / 2|
      ≤ L / 2 * (|xj - yj| + |xj1 - yj1|) := by
  have h1 : |mu xj - mu yj| ≤ L * |xj - yj| := hmu xj yj
  have h2 : |mu xj1 - mu yj1| ≤ L * |xj1 - yj1| := hmu xj1 yj1
  have htri : |(mu xj + mu xj1) / 2 - (mu yj + mu yj1) / 2|
      ≤ (|mu xj - mu yj| + |mu xj1 - mu yj1|) / 2 := by
    have heq : (mu xj + mu xj1) / 2 - (mu yj + mu yj1) / 2
        = ((mu xj - mu yj) + (mu xj1 - mu yj1)) / 2 := by ring
    rw [heq, abs_div]
    norm_num
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  nlinarith [htri, h1, h2, hL, abs_nonneg (xj - yj), abs_nonneg (xj1 - yj1)]

/-- **B4（`R_f` 加权版）**：把 `η` 项的 `(1/R_f)‖δ_tη_s‖_r` 也并入 bundle。 -/
theorem weight_diff_bundle_eta {mu : ℝ → ℝ} {L Rf xj xj1 yj yj1 dj dj1 : ℝ}
    (hL : 0 ≤ L) (hRf : 0 < Rf)
    (hmu : ∀ u v : ℝ, |mu u - mu v| ≤ L * |u - v|) :
    |(mu xj + mu xj1) / 2 - (mu yj + mu yj1) / 2| + 1 / Rf * (dj + dj1)
      ≤ (L / 2) * (|xj - yj| + |xj1 - yj1|) + 1 / Rf * (dj + dj1) := by
  have h := weight_diff_bundle (mu := mu) (L := L) (xj := xj) (xj1 := xj1) (yj := yj) (yj1 := yj1) hL hmu
  linarith [h]

/-- **B3**：`C_sol` 的显式定义（方案 2：含 `C_Γ` 与 `C_{\Gamma,T}`）。 -/
def CsolV2 (Amax muTmax Kmax SmuT betaT CGT CGamma CsolC : ℝ) : ℝ :=
  max (((Amax * muTmax) ^ 2 + (Kmax * SmuT) ^ 2) / (2 * betaT) + CGT + CGamma) CsolC

/-- `C_sol` 的正性（`β_T > 0` 且 `C_solC > 0`）。 -/
theorem CsolV2_pos {Amax muTmax Kmax SmuT betaT CGT CGamma CsolC : ℝ}
    (hbeta : 0 < betaT) (hC : 0 < CsolC) :
    0 < CsolV2 Amax muTmax Kmax SmuT betaT CGT CGamma CsolC := by
  unfold CsolV2
  rcases le_total CsolC (((Amax * muTmax) ^ 2 + (Kmax * SmuT) ^ 2) / (2 * betaT) + CGT + CGamma) with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; exact hC

/-- **B3（与唯一可解性内核对接）**：`Δt·C_sol < c_min` 时齐次能量必为零。 -/
theorem unique_cond_v2 {cmin Csol dt E : ℝ} (hdt : 0 < dt) (hE : 0 ≤ E) (hc : 0 < cmin)
    (hineq : cmin / dt ^ 2 * E ≤ Csol / dt * E) (hthr : dt * Csol < cmin) : E = 0 :=
  unique_core hdt hE hineq hthr

end FVMNew
