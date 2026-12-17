import FVM.Model.Assumptions
import FVM.Model.RadialScheme
import FVM.Discrete.Operators

/-!
# 宏观耦合格式（`eq:FVM_1d_T/Ca/W` 及边界方程）

**索引约定**（与全库一致）：`T, Ca, Wtilde : ℕ → Grid = ℕ → ℕ → ℝ`，
第一个下标是时间 `k`、第二个是空间 `j`；`δ_t` 用 `dtDiff dt T k j`。

**系数分节点/半节点两组**（`DiscCoeffs`）：
* 节点量（下标 `j`）：`Cv, eps, D_node, lam, Gam, GamS, dTGam, H, Gam0`；
* 半节点量（下标 `i` 表示 `x_{i+1/2}`）：`epsH, Ke, D_half, Dw, u`。

扩散项用 `diffDiv dx (fun i => K k i) (T (k+1)) j = δ_x̄(K δ_x T)`；
对流项用 `fluxDiv` + `divX` 的非保守修正。`Γ_s` 用三点单侧差商（`surfaceDiff`）。
-/

noncomputable section

namespace FVM

/-- 格式用到的离散系数（**时间在前**：`k` 是时间层，`j`/`i` 是空间下标）。 -/
structure DiscCoeffs (M N : ℕ) where
  /-- 节点量 `C_{v,j}^k`。 -/
  Cv : ℕ → ℕ → ℝ
  /-- 节点量 `ε_j^k`。 -/
  eps : ℕ → ℕ → ℝ
  /-- 节点量 `D_j^k := (D_aε/τ)_j^k`（论文边界节点扩散系数 `D_0^k, D_M^k`，
  用于 `FVMNew` 的 `Ca_b0/Ca_bM` 边界半胞）。 -/
  D_node : ℕ → ℕ → ℝ
  /-- 节点量 `λ_j^k`。 -/
  lam : ℕ → ℕ → ℝ
  /-- 节点量 `Γ_{ce,j}^k`。 -/
  Gam : ℕ → ℕ → ℝ
  /-- 节点量 `Γ_{s,j}^k`。 -/
  GamS : ℕ → ℕ → ℝ
  /-- 节点量 `∂_TΓ_ce|_{(T_j^k,C_{a,j}^k)}`。 -/
  dTGam : ℕ → ℕ → ℝ
  /-- 节点量 `H(T_j^k)`。 -/
  H : ℕ → ℕ → ℝ
  /-- 节点量 `Γ_0(T_j^k)`。 -/
  Gam0 : ℕ → ℕ → ℝ
  /-- 半节点量 `ε_{i+1/2}^k`。 -/
  epsH : ℕ → ℕ → ℝ
  /-- 半节点量 `K_{e,i+1/2}^k`。 -/
  Ke : ℕ → ℕ → ℝ
  /-- 半节点量 `(D_aε/τ)_{i+1/2}^k`。 -/
  D_half : ℕ → ℕ → ℝ
  /-- 半节点量 `(ρ(1−ε)d_l(W̃))_{i+1/2}^k`。 -/
  Dw : ℕ → ℕ → ℝ
  /-- 半节点量 `u_{i+1/2}^k`。 -/
  u : ℕ → ℕ → ℝ
  /-- 边界数据 `T_in^{k+1}`（x=0）。 -/
  Tin : ℕ → ℝ
  /-- 边界数据 `T_env^{k+1}`（x=L）。 -/
  Tenv : ℕ → ℝ
  /-- 边界数据 `C_{a,in}^{k+1}`（x=0）。 -/
  Cain : ℕ → ℝ
  /-- 边界数据 `C_{a,env}^{k+1}`（x=L）。 -/
  Caenv : ℕ → ℝ

/-- 纤维表面吸附源项（论文 L429 的三点单侧差商）。 -/
def GammaS (p : Params) (Mr : ℕ) (dr : ℝ) (C : ℕ → ℕ → ℝ)
    (epsD : ℕ → ℕ → ℝ) (T Ca : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  p.rho * (1 - epsD k j) * (2 * p.df * p.Weq (T k j) (Ca k j) / p.Rf)
    * surfaceDiff dr (C k) Mr

/-- **宏观耦合格式**（9 个方程）。 -/
structure CoupledScheme (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (T Ca W : ℕ → ℕ → ℝ) : Prop where
  -- 内部：温度
  T_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    co.Cv k j * dtDiff dt T k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j
        + T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j
        + co.lam k j * co.dTGam k j * (T (k + 1) j - T k j)
        + co.lam k j * co.Gam k j
        + co.lam k j * co.GamS k j
  -- 内部：水蒸气
  Ca_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    co.eps k j * dtDiff dt Ca k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (Ca (k + 1)) j
        + Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (Ca (k + 1)) j
        - (co.Gam0 k j + co.H k j * Ca (k + 1) j)
        - co.GamS k j
  -- 内部：自由液态水
  W_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - co.eps k j) * dtDiff dt W k j
      = diffDiv dx (fun i => co.Dw k i) (W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (W (k + 1)) j
        + co.Gam k j
  -- 左边界：温度（Robin R_{t0}）
  T_b0 : ∀ k, k < N →
    co.Cv k 0 * dtDiff dt T k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (T (k + 1)) 0
            - (T (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * co.dTGam k 0 * (T (k + 1) 0 - T k 0)
        + co.lam k 0 * co.Gam k 0
        + co.lam k 0 * co.GamS k 0
  -- 右边界：温度（Robin R_{t1}+1/h_t）
  T_bM : ∀ k, k < N →
    co.Cv k M * dtDiff dt T k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (T (k + 1)) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (T (k + 1)) (M - 1))
        + co.lam k M * co.dTGam k M * (T (k + 1) M - T k M)
        + co.lam k M * co.Gam k M
        + co.lam k M * co.GamS k M
  -- 左边界：水蒸气
  Ca_b0 : ∀ k, k < N →
    co.eps k 0 * dtDiff dt Ca k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (Ca (k + 1)) 0
        - (co.Gam0 k 0 + co.H k 0 * Ca (k + 1) 0)
        - co.GamS k 0
        + (2 * co.D_half k 0 / dx) * (dxDiff dx (Ca (k + 1)) 0
            - (1 / co.D_node k 0) * ((Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0))
  -- 右边界：水蒸气
  Ca_bM : ∀ k, k < N →
    co.eps k M * dtDiff dt Ca k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (Ca (k + 1)) (M - 1)
        - (co.Gam0 k M + co.H k M * Ca (k + 1) M)
        - co.GamS k M
        + (2 * co.D_half k (M - 1) / dx)
            * ((1 / co.D_node k M) * ((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p)
              - dxDiff dx (Ca (k + 1)) (M - 1))
  -- 左边界：自由液态水
  W_b0 : ∀ k, k < N →
    p.rho * (1 - co.eps k 0) * dtDiff dt W k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (W (k + 1)) 0 + co.Gam k 0
  -- 右边界：自由液态水
  W_bM : ∀ k, k < N →
    p.rho * (1 - co.eps k M) * dtDiff dt W k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (W (k + 1)) (M - 1)
        + co.Gam k M

/-- 初值。 -/
structure CoupledInitial (M : ℕ) (T Ca W : ℕ → ℕ → ℝ) (T0 Ca0 W0 : ℕ → ℝ) : Prop where
  T0_eq : ∀ j, j ≤ M → T 0 j = T0 j
  Ca0_eq : ∀ j, j ≤ M → Ca 0 j = Ca0 j
  W0_eq : ∀ j, j ≤ M → W 0 j = W0 j

end FVM
