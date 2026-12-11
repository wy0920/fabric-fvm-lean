import FVM.Model.Params

/-!
# 假设 (H1)–(H3) 的结构化陈述

对应论文 261008 §3（(H1) L440–470、(H2) L472–493、(H3) L494–521）与 261125 §3.1。

**本文件只陈述假设，不证明存在性**。两条已知缺口**不**混进 (H1)–(H3)：

* **G1**：宏观三格式数值解的存在唯一性（T 方程需要 `∂_TΓ_ce ≤ 0` 或 `Δt` 条件），见 `Audit/Gaps.lean`；
* **G2**：数值系数 `C_v^k = Cv(Wtot^k)`、`ε^k = eps(W̃^k)` 的**单步时间差界**
  （如 `|C_v^{k+1}-C_v^k| ≤ L_CΔt`）。(H2) 只给**精确**系数的 Lipschitz；数值版不能由它推出，
  见 `Audit/Gaps.lean`；A0-8 已把它的使用范围缩到 `k<l`，但未消除。

**关于下界的作用域**（重要）：`C_v, K_e` 的下界只在覆盖数值解的紧区间 `[0, WtotTop]` 上断言，
`D_w, ε` 的下界在 `Ω_W̃` 上断言。不能写成"对任意 `w≥0`"：由 `eq:Cv`，`w→∞` 时
`C_v ∼ (ρ/ρ_w)w(C_{va}−C_{vw})`，物理上 `C_{va} < C_{vw}`，会趋于 `−∞`。
-/

noncomputable section

namespace FVM

/-- **(H1) 精确解落在物理区间**（261008 (H1)）。 -/
structure H1 (p : Params) (R : PhysRange) (T Ca Wtilde : ℝ → ℝ → ℝ) where
  T_mem : ∀ x t, 0 ≤ x → x ≤ p.L → 0 ≤ t → t ≤ p.Te → R.T_min ≤ T x t ∧ T x t ≤ R.T_max
  Ca_mem : ∀ x t, 0 ≤ x → x ≤ p.L → 0 ≤ t → t ≤ p.Te →
    R.Ca_min ≤ Ca x t ∧ Ca x t ≤ R.Ca_max
  Wtilde_mem : ∀ x t, 0 ≤ x → x ≤ p.L → 0 ≤ t → t ≤ p.Te →
    R.W_min ≤ Wtilde x t ∧ Wtilde x t ≤ R.W_max

/-- **(H2) 系数的下界、Lipschitz 常数、`u`/`λ` 界**（261008 (H2)）。

`C_v, K_e` 在总含湿量上取值（区间 `[0, WtotTop]`）；`D_w` 在 `Ω_W̃` 上取值。 -/
structure H2 (p : Params) (R : PhysRange) (Wtot Wtilde : ℝ → ℝ → ℝ) where
  /-- `C_v ≥ C_min > 0`。 -/
  Cmin : ℝ
  Cmin_pos : 0 < Cmin
  /-- `K_e ≥ K_min > 0`。 -/
  Kmin : ℝ
  Kmin_pos : 0 < Kmin
  /-- `D_w ≥ D_{w,min} > 0`。 -/
  Dwmin : ℝ
  Dwmin_pos : 0 < Dwmin
  /-- 覆盖精确与数值总含湿量的上界 `WtotTop`。 -/
  WtotTop : ℝ
  WtotTop_nonneg : 0 ≤ WtotTop
  /-- `ε_min := ε(W̃_max+δ) > 0`（论文 (H2) 的 `ε ≥ ε_min`，在 `Ω_W̃` 上）。 -/
  epsmin_pos : 0 < epsMin p R
  Cv_ge : ∀ w, 0 ≤ w → w ≤ WtotTop → Cmin ≤ p.Cv w
  Ke_ge : ∀ w, 0 ≤ w → w ≤ WtotTop → Kmin ≤ p.Ke w
  Dw_ge : ∀ w, w ∈ OmegaW R → Dwmin ≤ p.Dw w
  /-- `|C_v(t_1)-C_v(t_2)| ≤ L_C|t_1-t_2|`（**精确**系数）。 -/
  LC : ℝ
  LC_nonneg : 0 ≤ LC
  Cv_time_lip : ∀ x t1 t2, 0 ≤ x → x ≤ p.L → 0 ≤ t1 → t1 ≤ p.Te → 0 ≤ t2 → t2 ≤ p.Te →
    |p.Cv (Wtot x t1) - p.Cv (Wtot x t2)| ≤ LC * |t1 - t2|
  /-- 自由液态水的时间 Lipschitz（由此得 `ε` 的 `L_ε`）。 -/
  LW : ℝ
  LW_nonneg : 0 ≤ LW
  Wtilde_time_lip : ∀ x t1 t2, 0 ≤ x → x ≤ p.L → 0 ≤ t1 → t1 ≤ p.Te → 0 ≤ t2 → t2 ≤ p.Te →
    |Wtilde x t1 - Wtilde x t2| ≤ LW * |t1 - t2|
  /-- `|u| ≤ u_max`。 -/
  u_max : ℝ
  u_max_nonneg : 0 ≤ u_max
  u_bound : ∀ x t, 0 ≤ x → x ≤ p.L → 0 ≤ t → t ≤ p.Te → |p.u x t| ≤ u_max
  /-- `|λ| ≤ λ_max`。 -/
  lam_max : ℝ
  lam_max_nonneg : 0 ≤ lam_max
  lam_bound : ∀ x t, 0 ≤ x → x ≤ p.L → 0 ≤ t → t ≤ p.Te → |p.lam x t| ≤ lam_max
  /-- `C_v` 的 Lipschitz 常数（区间 `[0,WtotTop]`）。 -/
  LCv : ℝ
  LCv_nonneg : 0 ≤ LCv
  Cv_lip : ∀ w1 w2, 0 ≤ w1 → w1 ≤ WtotTop → 0 ≤ w2 → w2 ≤ WtotTop →
    |p.Cv w1 - p.Cv w2| ≤ LCv * |w1 - w2|
  /-- `K_e` 的 Lipschitz 常数。 -/
  LK : ℝ
  LK_nonneg : 0 ≤ LK
  Ke_lip : ∀ w1 w2, 0 ≤ w1 → w1 ≤ WtotTop → 0 ≤ w2 → w2 ≤ WtotTop →
    |p.Ke w1 - p.Ke w2| ≤ LK * |w1 - w2|
  /-- `D_w` 的 Lipschitz 常数（`Ω_W̃` 上）。 -/
  LDw : ℝ
  LDw_nonneg : 0 ≤ LDw
  Dw_lip : ∀ w1 w2, w1 ∈ OmegaW R → w2 ∈ OmegaW R →
    |p.Dw w1 - p.Dw w2| ≤ LDw * |w1 - w2|

/-- **(H3) `Γ_ce`、`W_eq` 在局部紧集上的光滑性**（261008 (H3)，L494–521）。 -/
structure H3 (p : Params) (R : PhysRange) where
  /-- `|W_eq| ≤ W_eq,max < 1`。 -/
  Weq_max : ℝ
  Weq_max_nonneg : 0 ≤ Weq_max
  Weq_max_lt_one : Weq_max < 1
  Weq_bound : ∀ T Ca, (T, Ca) ∈ OmegaTCa R → |p.Weq T Ca| ≤ Weq_max
  /-- `W_eq` 的 Lipschitz 常数。 -/
  LWeqT : ℝ
  LWeqT_nonneg : 0 ≤ LWeqT
  LWeqCa : ℝ
  LWeqCa_nonneg : 0 ≤ LWeqCa
  Weq_lip : ∀ T1 Ca1 T2 Ca2, (T1, Ca1) ∈ OmegaTCa R → (T2, Ca2) ∈ OmegaTCa R →
    |p.Weq T1 Ca1 - p.Weq T2 Ca2| ≤ LWeqT * |T1 - T2| + LWeqCa * |Ca1 - Ca2|
  /-- `H(T) = ∂_{C_a}Γ_ce ≥ H_min > 0`。 -/
  Hmin : ℝ
  Hmin_pos : 0 < Hmin
  H_ge : ∀ T, R.T_min - delta R ≤ T → T ≤ R.T_max + delta R → Hmin ≤ p.H T
  /-- 仿射分解：`Γ_ce(T,C_a) = Γ₀(T) + H(T)·C_a`。 -/
  Gamma_affine : ∀ T Ca, p.Gamma_ce T Ca = p.Gamma0 T + p.H T * Ca
  /-- `Γ_ce` 在 `Ω` 上的 Lipschitz 常数。 -/
  LceT : ℝ
  LceT_nonneg : 0 ≤ LceT
  LceCa : ℝ
  LceCa_nonneg : 0 ≤ LceCa
  Gamma_lip : ∀ T1 Ca1 T2 Ca2, (T1, Ca1) ∈ OmegaTCa R → (T2, Ca2) ∈ OmegaTCa R →
    |p.Gamma_ce T1 Ca1 - p.Gamma_ce T2 Ca2| ≤ LceT * |T1 - T2| + LceCa * |Ca1 - Ca2|
  /-- `∂_TΓ_ce` 在 `Ω` 上的 Lipschitz 常数（来自 (H3) 的 `Γ_ce ∈ C²(Ω)`）。 -/
  LceTT : ℝ
  LceTT_nonneg : 0 ≤ LceTT
  LceTCa : ℝ
  LceTCa_nonneg : 0 ≤ LceTCa
  dT_lip : ∀ T1 Ca1 T2 Ca2, (T1, Ca1) ∈ OmegaTCa R → (T2, Ca2) ∈ OmegaTCa R →
    |p.dT_Gamma_ce T1 Ca1 - p.dT_Gamma_ce T2 Ca2|
      ≤ LceTT * |T1 - T2| + LceTCa * |Ca1 - Ca2|

/-- (H2) 的 `ε` 下界：`W̃ ≤ W̃_max+δ` 时 `ε_min ≤ ε(W̃)`（覆盖整个 `Ω_W̃`）。 -/
theorem H2.eps_ge {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (_h2 : H2 p R Wtot Wtilde) {w : ℝ} (hw : w ≤ R.W_max + delta R) :
    epsMin p R ≤ eps p w :=
  eps_ge_epsMin p R hw

/-- (H1)+(H2)+(H3) 的联合包。`Wtilde` 是自由液态水（H1 约束、D_w/ε 取值）。 -/
structure Assumptions (p : Params) (R : PhysRange)
    (T Ca Wtilde Wtot : ℝ → ℝ → ℝ) where
  h1 : H1 p R T Ca Wtilde
  h2 : H2 p R Wtot Wtilde
  h3 : H3 p R

end FVM
