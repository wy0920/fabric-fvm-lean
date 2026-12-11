import FVMNew.C2Diff

/-!
# `section_4_lean_4.md` · Module 1：先验假设 (H1)--(H3)、误差与能量定义

按 md §5 的 `ModelAndScheme` 节点：把假设写成 Lean 结构体（纯定义，无证明义务），
并给出误差函数与三个能量量 `𝓔₀`、`𝓣`、`𝓗` 的离散定义。

这样做的好处：后续 Lemma 2/3、§4.3、§4.4 的每条定理都可以用
`(h1 : HypothesisH1 …) (h2 : HypothesisH2 …) (h3 : HypothesisH3 …)` 的形式陈述，
与论文的 "(H1)--(H3)" 逐字对应。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **(H1)** 精确解的正则性与物理界（md §1.1）。 -/
structure HypothesisH1 where
  /-- 宏观解的正则性指标（`C^{4,3}`）。 -/
  regMac : ℝ
  /-- 径向解的正则性指标（`∂_r⁴, ∂_t², ∂_trr` 连续）。 -/
  regRad : ℝ
  /-- `T` 的上下界。 -/
  Tmin : ℝ
  Tmax : ℝ
  Camin : ℝ
  Camax : ℝ
  Wmin : ℝ
  Wmax : ℝ
  Cfmin : ℝ
  Cfmax : ℝ
  Tmin_pos : 0 < Tmin
  Cam_pos : 0 < Camin
  Wmin_pos : 0 < Wmin
  Cfmin_pos : 0 < Cfmin
  order : Tmin ≤ Tmax
  order2 : Camin ≤ Camax
  order3 : Wmin ≤ Wmax
  order4 : Cfmin ≤ Cfmax
  /-- 精确解导数的一致上界 `M_ex`。 -/
  Mex : ℝ
  Mex_pos : 0 < Mex

/-- **(H2)** 紧致摄动域与宏观系数界（md §1.1）。 -/
structure HypothesisH2 where
  delta : ℝ
  delta_pos : 0 < delta
  deltaf : ℝ
  deltaf_pos : 0 < deltaf
  lam_min : ℝ
  lam_max : ℝ
  lam_pos : 0 < lam_min
  lam_le : lam_min ≤ lam_max
  eps_min : ℝ
  eps_0 : ℝ
  eps_pos : 0 < eps_min
  eps_lt : eps_min ≤ eps_0
  eps_lt_one : eps_0 < 1
  Cmin : ℝ
  Cmax : ℝ
  Kmin : ℝ
  Kmax : ℝ
  Dmin : ℝ
  Dmax : ℝ
  Dwmin : ℝ
  Dwmax : ℝ
  Cmin_pos : 0 < Cmin
  Kmin_pos : 0 < Kmin
  Dmin_pos : 0 < Dmin
  Dwmin_pos : 0 < Dwmin
  slopeBound : ℝ
  slopeBound_pos : 0 < slopeBound

/-- **(H3)** 相变与热力学权正定性（md §1.1）。 -/
structure HypothesisH3 where
  H : ℝ
  H_pos : 0 < H
  aCamin : ℝ
  aCamax : ℝ
  aTmin : ℝ
  aTmax : ℝ
  aCamin_pos : 0 < aCamin
  aTmin_pos : 0 < aTmin
  aCa_le : aCamin ≤ aCamax
  aT_le : aTmin ≤ aTmax
  muTmin : ℝ
  muTmax : ℝ
  muCmin : ℝ
  muCmax : ℝ
  muTmin_pos : 0 < muTmin
  muCmin_pos : 0 < muCmin
  muT_le : muTmin ≤ muTmax
  muC_le : muCmin ≤ muCmax

/-- 误差函数 `e`（温度误差）。 -/
def errT (Tex : Grid) (T : Grid) : Grid := fun j => Tex j - T j

/-- 误差函数 `ξ`（水蒸气误差）。 -/
def errCa (Caex : Grid) (Ca : Grid) : Grid := fun j => Caex j - Ca j

/-- 误差函数 `ζ`（自由液态水误差）。 -/
def errW (Wex : Grid) (W : Grid) : Grid := fun j => Wex j - W j

/-- 误差函数 `η`（束缚水径向剖面误差）。 -/
def errCf (Cfex : Grid) (Cf : Grid) : Grid := fun i => Cfex i - Cf i

/-- md `eq:E0_def`：`𝓔₀^k = ‖e‖² + ‖ξ‖² + ‖ζ‖² + ‖η‖²_{x,r}`（宏观部分用 `l2sq`）。 -/
def E0 (M : ℕ) (dx : ℝ) (e xi ze : Grid) (etaSq : ℝ) : ℝ :=
  l2sq M dx e + l2sq M dx xi + l2sq M dx ze + etaSq

/-- md `eq:T_diss_def`：`𝓣^{k+1/2}` 的离散定义（宏观三项 + 径向一项）。 -/
def Tdiss (M : ℕ) (dx : ℝ) (dte dtxi dtze : Grid) (dtEtaSq Rf : ℝ) : ℝ :=
  l2sq M dx dte + l2sq M dx dtxi + l2sq M dx dtze + 2 / Rf ^ 2 * dtEtaSq

end FVMNew
