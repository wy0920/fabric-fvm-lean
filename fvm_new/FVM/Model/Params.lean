import Mathlib

/-!
# 模型参数与局部紧集

论文（261008 §2–3）把材料与网格数据作为给定，把 (H1)–(H3) 作为假设。
本文件只放**数据**与**由 (H1) 导出的几何对象**，不放任何数值假设：

* `Params`：`L, T_e, R_f, d_f, ε_0, C_{va}`、系数函数 `C_v(W), K_e(W), D_w(W̃)`、
  `Γ_ce, W_eq, H, ∂_TΓ_ce`、边界 Robin 数据；
* `PhysRange`：(H1) 给出的物理区间（**不含** `W_eq,max<1`，后者属于 (H3)）；
* `delta`：容差 `δ = min{1, T_min/2, C_{a,min}/2, W̃_min/2}`（261125 L497）；
* `OmegaTCa`、`OmegaW`：局部紧集 `Ω_{T,C_a}`、`Ω_{W̃}`（261008 L502–505）。

**约定**：`C_v`、`K_e` 的自变量是**总含湿量** `W = W̃ + C_f`（`C_f` 为纤维平均结合水），
不是自由液态水 `W̃`；`ε` 由 `ε(W̃) = ε_0 − (ρ/ρ_w)W̃(1−ε_0)` 显式给出（见 `eps`）。
-/

noncomputable section

namespace FVM

/-- 模型与材料数据（无数值假设）。 -/
structure Params where
  /-- 织物厚度（一维计算域 `[0,L]`）。 -/
  L : ℝ
  /-- 终止时刻。 -/
  Te : ℝ
  /-- 纤维半径（径向计算域 `[0,R_f]`）。 -/
  Rf : ℝ
  hL : 0 < L
  hTe : 0 < Te
  hRf : 0 < Rf
  /-- 径向（纤维内）扩散系数 `d_f`。 -/
  df : ℝ
  hdf : 0 < df
  /-- 干织物孔隙率 `ε_0`。 -/
  eps0 : ℝ
  heps0 : 0 < eps0
  heps0_lt_one : eps0 < 1
  /-- 湿空气体积热容 `C_{va}`（对流项 `−εuC_{va}`）。 -/
  Cva : ℝ
  hCva : 0 < Cva
  /-- 体积热容 `C_v(W)`，`W = W̃ + C_f` 为总含湿量（eq:Cv）。 -/
  Cv : ℝ → ℝ
  /-- 有效导热系数 `K_e(W)`，`W = W̃ + C_f` 为总含湿量。 -/
  Ke : ℝ → ℝ
  /-- 毛细扩散系数 `D_w(W̃)`（自由液态水）。 -/
  Dw : ℝ → ℝ
  /-- 水蒸气扩散系数 `D_a`、曲折因子 `τ`。 -/
  Da : ℝ
  hDa : 0 < Da
  tau : ℝ
  htau : 0 < tau
  /-- 干纤维密度 `ρ`、液态水密度 `ρ_w`。 -/
  rho : ℝ
  hrho : 0 < rho
  rho_w : ℝ
  hrho_w : 0 < rho_w
  /-- 空气速度场 `u(x,t)`。 -/
  u : ℝ → ℝ → ℝ
  /-- 相变潜热系数 `λ(x,t)`。 -/
  lam : ℝ → ℝ → ℝ
  /-- 凝结/蒸发速率 `Γ_ce(T,C_a)`。 -/
  Gamma_ce : ℝ → ℝ → ℝ
  /-- `Γ_ce` 对 `C_a` 的仿射分解：`Γ_ce(T,C_a) = Γ₀(T) + H(T)·C_a`。 -/
  Gamma0 : ℝ → ℝ
  H : ℝ → ℝ
  /-- `∂_T Γ_ce(T,C_a)`（温度方程 Taylor 线性化用）。 -/
  dT_Gamma_ce : ℝ → ℝ → ℝ
  /-- 平衡含湿量 `W_eq(T,C_a)`。 -/
  Weq : ℝ → ℝ → ℝ
  /-- 左/右 Robin 热阻 `R_{t0}, R_{t1}` 与换热系数 `h_t`。 -/
  Rt0 : ℝ
  Rt1 : ℝ
  ht : ℝ
  hRt0 : 0 < Rt0
  hRt1 : 0 < Rt1
  hht : 0 < ht
  /-- 左/右 Robin 湿阻 `R_{d0}, R_{d1}` 与传质系数 `h_c`。 -/
  Rd0 : ℝ
  Rd1 : ℝ
  hc : ℝ
  hRd0 : 0 < Rd0
  hRd1 : 0 < Rd1
  hhc : 0 < hc

/-- 孔隙率 `ε(W̃) = ε_0 − (ρ/ρ_w)W̃(1−ε_0)`（261125 L148；自变量是自由液态水 `W̃`）。 -/
def eps (p : Params) (Wtilde : ℝ) : ℝ :=
  p.eps0 - (p.rho / p.rho_w) * Wtilde * (1 - p.eps0)

/-- `ε` 的差：`ε(w₁) − ε(w₂) = −(ρ/ρ_w)(1−ε_0)(w₁ − w₂)`（WaterEstimates 直接用）。 -/
theorem eps_sub (p : Params) (w1 w2 : ℝ) :
    eps p w1 - eps p w2 = -(p.rho / p.rho_w) * (1 - p.eps0) * (w1 - w2) := by
  unfold eps
  ring

theorem eps_c_nonneg (p : Params) : 0 ≤ (p.rho / p.rho_w) * (1 - p.eps0) := by
  have h1 : 0 ≤ p.rho / p.rho_w := div_nonneg p.hrho.le p.hrho_w.le
  have h2 : 0 ≤ 1 - p.eps0 := by linarith [p.heps0_lt_one]
  exact mul_nonneg h1 h2

/-- `ε` 关于 `W̃` 单调不增。 -/
theorem eps_antitone (p : Params) : Antitone (eps p) := by
  intro a b hab
  have hc := eps_c_nonneg p
  unfold eps
  nlinarith

theorem eps_le_eps0 (p : Params) {w : ℝ} (hw : 0 ≤ w) : eps p w ≤ p.eps0 := by
  have hc := eps_c_nonneg p
  unfold eps
  nlinarith

/-- 右端等效热阻 `R_{t1}+1/h_t`（`M_8^*` 用）。 -/
def RtM (p : Params) : ℝ := p.Rt1 + 1 / p.ht

/-- 右端等效湿阻 `R_{d1}+1/h_c`（`M_8^*` 用）。 -/
def RdM (p : Params) : ℝ := p.Rd1 + 1 / p.hc

theorem RtM_pos (p : Params) : 0 < RtM p := by
  unfold RtM
  exact add_pos p.hRt1 (one_div_pos.mpr p.hht)

theorem RdM_pos (p : Params) : 0 < RdM p := by
  unfold RdM
  exact add_pos p.hRd1 (one_div_pos.mpr p.hhc)

/-- (H1) 给出的物理区间（自由液态水与温度/浓度的范围；`W_eq,max<1` 在 (H3)）。 -/
structure PhysRange where
  T_min : ℝ
  T_max : ℝ
  Ca_min : ℝ
  Ca_max : ℝ
  W_min : ℝ
  W_max : ℝ
  T_min_pos : 0 < T_min
  Ca_min_pos : 0 < Ca_min
  W_min_pos : 0 < W_min
  T_min_le_max : T_min ≤ T_max
  Ca_min_le_max : Ca_min ≤ Ca_max
  W_min_le_max : W_min ≤ W_max

/-- 容差 `δ = min{1, T_min/2, C_{a,min}/2, W̃_min/2}`（261125 L497）。 -/
def delta (R : PhysRange) : ℝ :=
  min (1 : ℝ) (min (R.T_min / 2) (min (R.Ca_min / 2) (R.W_min / 2)))

theorem delta_pos (R : PhysRange) : 0 < delta R := by
  unfold delta
  have h1 : 0 < R.T_min / 2 := by linarith [R.T_min_pos]
  have h2 : 0 < R.Ca_min / 2 := by linarith [R.Ca_min_pos]
  have h3 : 0 < R.W_min / 2 := by linarith [R.W_min_pos]
  exact lt_min (by norm_num) (lt_min h1 (lt_min h2 h3))

theorem delta_le_one (R : PhysRange) : delta R ≤ 1 := by
  unfold delta
  exact min_le_left _ _

theorem delta_le_Tmin_half (R : PhysRange) : delta R ≤ R.T_min / 2 := by
  unfold delta
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem delta_le_Camin_half (R : PhysRange) : delta R ≤ R.Ca_min / 2 := by
  unfold delta
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem delta_le_Wmin_half (R : PhysRange) : delta R ≤ R.W_min / 2 := by
  unfold delta
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- `ε_min := ε(W̃_max+δ)`：`Ω_W̃` 上的下确界（`ε` 关于 `W̃` 递减；261008 L474 加 δ 余量）。 -/
def epsMin (p : Params) (R : PhysRange) : ℝ := eps p (R.W_max + delta R)

theorem eps_ge_epsMin (p : Params) (R : PhysRange) {w : ℝ} (hw : w ≤ R.W_max + delta R) :
    epsMin p R ≤ eps p w :=
  eps_antitone p hw

/-- 局部紧集 `Ω_{T,C_a} = [T_min−δ,T_max+δ] × [C_{a,min}−δ,C_{a,max}+δ]`（261008 L502）。 -/
def OmegaTCa (R : PhysRange) : Set (ℝ × ℝ) :=
  {p | R.T_min - delta R ≤ p.1 ∧ p.1 ≤ R.T_max + delta R ∧
       R.Ca_min - delta R ≤ p.2 ∧ p.2 ≤ R.Ca_max + delta R}

/-- 局部紧集 `Ω_{W̃} = [W̃_min−δ, W̃_max+δ]`（261008 L504）。 -/
def OmegaW (R : PhysRange) : Set ℝ :=
  {w | R.W_min - delta R ≤ w ∧ w ≤ R.W_max + delta R}

theorem OmegaTCa_T_lower_pos (R : PhysRange) : 0 < R.T_min - delta R := by
  have h := delta_le_Tmin_half R
  linarith [R.T_min_pos]

theorem OmegaTCa_Ca_lower_pos (R : PhysRange) : 0 < R.Ca_min - delta R := by
  have h := delta_le_Camin_half R
  linarith [R.Ca_min_pos]

theorem OmegaW_lower_pos (R : PhysRange) : 0 < R.W_min - delta R := by
  have h := delta_le_Wmin_half R
  linarith [R.W_min_pos]

end FVM
