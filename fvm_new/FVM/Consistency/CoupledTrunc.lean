import FVM.Coupled.ErrorEq
import FVM.Consistency.RadialTruncCenter

/-!
# 宏观截断误差 `R̂₁,R̂₂,R̂₃`（方案 a）

旧稿 L314–338：精确解在内部节点满足 `eq:Fully_discrete_T/Ca/W`（同一差分模板，
但系数与界面值全部取精确值），残差即 `R̂₁,R̂₂,R̂₃`。本文件把它写成结构
`ExactCellRelation`（**显式假设**，对应论文"精确解满足该关系"这一步），
并把 `eq:wucha_R1` 的界单独写成 `CoupledTruncBound`。

**审计注记（待核 G12）**：把 `ExactCellRelation` 与 `CoupledScheme` 逐项作差，
与旧稿 L886–917 的 `eq:ErrorEquations_*` 对照：
* 对流项：精确侧 `−T_ex δ_x̄ a_ex`、格式侧 `−T_num δ_x̄ a_num`，作差得
  `−T_ex δ_x̄(a_ex−a_num) − e δ_x̄ a_ex`；而旧稿 L888 的 `e δ_x̄(εuC_va)^k` 用的是
  **数值** `a_num`，两者相差 `e δ_x̄(a_num−a_ex)`（`O(Δx²)` 量级），需并入 `R̂₁`
  或作为附加小项——旧稿未说明。
* Ca 的 `Γ_ce` 项：精确侧在 `(T_ex^k, C_a_ex^{k+1})`（`GamNext`），格式侧
  `Γ₀+H C_a^{k+1}`，作差后才出现 `−H ξ` 与 `[Γ_0(ex)−Γ_0(num)]` 的分解。
这些差异说明：**逐项作差得到的误差方程与论文显示的并非逐字相同**，
相差项均需并入截断误差（`O(Δx²+Δt)`），否则误差方程不严格成立。
-/

noncomputable section

namespace FVM

/-- **精确解的单元关系**（`eq:Fully_discrete_T/Ca/W`，旧稿 L316–333）。

残差 `R1/R2/R3` 即截断误差；界面值用 `ex.Thalf/Cahalf/Whalf`。 -/
structure ExactCellRelation (p : Params) (M N : ℕ) (dx dt : ℝ)
    (ex : ExactCoeffs M N) (R1 R2 R3 : ℕ → ℕ → ℝ) : Prop where
  T_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    ex.Cv k j * dtDiff dt ex.T k j
      = divX dx (fun i => ex.a k i * ex.Thalf (k + 1) i) j
        + ex.T (k + 1) j * divX dx (fun i => -(ex.a k i)) j
        + diffDiv dx (fun i => ex.Ke k i) (fun i => ex.T (k + 1) i) j
        + ex.lam k j * ex.dTGam k j * (ex.T (k + 1) j - ex.T k j)
        + ex.lam k j * ex.Gam k j
        + ex.lam k j * ex.GamS k j
        + R1 k j
  Ca_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    ex.eps k j * dtDiff dt ex.Ca k j
      = divX dx (fun i => ex.au k i * ex.Cahalf (k + 1) i) j
        + ex.Ca (k + 1) j * divX dx (fun i => -(ex.au k i)) j
        + diffDiv dx (fun i => ex.D k i) (fun i => ex.Ca (k + 1) i) j
        - divX dx (fun i => ex.D k i) j * DeltaX dx (fun i => ex.Ca (k + 1) i) j
        - ex.GamNext k j
        - ex.GamS k j
        + R2 k j
  W_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - ex.eps k j) * dtDiff dt ex.W k j
      = diffDiv dx (fun i => ex.Dw k i) (fun i => ex.W (k + 1) i) j
        - divX dx (fun i => ex.Dw k i) j * DeltaX dx (fun i => ex.W (k + 1) i) j
        + ex.Gam k j
        + R3 k j

/-- **截断误差的界**（`eq:wucha_R1`，旧稿 L335–338）。 -/
structure CoupledTruncBound (R1 R2 R3 : ℕ → ℕ → ℝ) (M N : ℕ)
    (c1 c2 c3 S : ℝ) : Prop where
  h1 : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 → |R1 k j| ≤ c1 * S
  h2 : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 → |R2 k j| ≤ c2 * S
  h3 : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 → |R3 k j| ≤ c3 * S

end FVM
