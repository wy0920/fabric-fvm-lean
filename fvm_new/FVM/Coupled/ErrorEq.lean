import FVM.Model.CoupledScheme
import FVM.Model.Solvability

/-!
# 宏观误差方程（旧稿 JSC261008_EN.tex L883–917 的 `eq:ErrorEquations_T/Ca/W`）

三条内部方程逐项照抄旧稿（**不是**按 261125 的 "analogously" 重建）：

* T：`eq:ErrorEquations_T`（L886–897）；
* Ca：`eq:ErrorEquations_Ca`（L898–908），注意 `Γ_ce` 精确项在 `(T(x,t_k), C_a(x,t_{k+1}))`，
  且 `D` 系数差有保守 + 非保守两项；
* W：`eq:ErrorEquations_W`（L909–917），系数差为 `ρ(1−ε^k) − ρ(1−ε)(ex)`。

边界版（`eq:ErrorEquations_*_b0/_bM`，L920–975）在 `Coupled/ErrorEqB.lean`。
-/

noncomputable section

namespace FVM

/-- 精确解的系数场与节点/界面值（`k` 时间层，`j`/`i` 空间/界面）。 -/
structure ExactCoeffs (M N : ℕ) where
  Cv : ℕ → ℕ → ℝ
  eps : ℕ → ℕ → ℝ
  Ke : ℕ → ℕ → ℝ
  /-- `(−εuC_{va})(x_{j+1/2},t_k)`。 -/
  a : ℕ → ℕ → ℝ
  /-- `(−εu)(x_{j+1/2},t_k)`。 -/
  au : ℕ → ℕ → ℝ
  /-- `(D_aε/τ)(x_{j+1/2},t_k)`。 -/
  D : ℕ → ℕ → ℝ
  /-- `(D_aε/τ)(x_j,t_k)`（节点值，Ca 边界比值项用）。 -/
  Dnode : ℕ → ℕ → ℝ
  /-- `(ρ(1−ε)d_l(W̃))(x_{j+1/2},t_k)`。 -/
  Dw : ℕ → ℕ → ℝ
  lam : ℕ → ℕ → ℝ
  dTGam : ℕ → ℕ → ℝ
  /-- `Γ_ce(T(x,t_k),C_a(x,t_k))`（精确）。 -/
  Gam : ℕ → ℕ → ℝ
  /-- `Γ_ce(T(x,t_k),C_a(x,t_{k+1}))`（精确，Ca 方程用）。 -/
  GamNext : ℕ → ℕ → ℝ
  GamS : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  Ca : ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  Thalf : ℕ → ℕ → ℝ
  Cahalf : ℕ → ℕ → ℝ
  Whalf : ℕ → ℕ → ℝ
  dxT : ℕ → ℕ → ℝ
  dxCa : ℕ → ℕ → ℝ
  dxW : ℕ → ℕ → ℝ

/-- **温度误差方程**（`eq:ErrorEquations_T`）。 -/
structure TErrorEq (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (ex : ExactCoeffs M N)
    (e : ℕ → ℕ → ℝ) (R1 : ℕ → ℕ → ℝ) : Prop where
  T_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    co.Cv k j * dtDiff dt e k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (fun i => e (k + 1) i) j
        + e (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (fun i => e (k + 1) i) j
        + co.lam k j * co.dTGam k j * (e (k + 1) j - e k j)
        + co.lam k j * (ex.Gam k j - co.Gam k j)
        + co.lam k j * (ex.GamS k j - co.GamS k j)
        + (co.Cv k j - ex.Cv k j) * dtDiff dt ex.T k j
        + divX dx (fun i => (ex.a k i - (-(co.epsH k i * co.u k i * p.Cva)))
            * ex.Thalf (k + 1) i) j
        - ex.T (k + 1) j
            * divX dx (fun i => ex.a k i - (-(co.epsH k i * co.u k i * p.Cva))) j
        + divX dx (fun i => (ex.Ke k i - co.Ke k i) * ex.dxT (k + 1) i) j
        + co.lam k j * (ex.dTGam k j - co.dTGam k j) * (ex.T (k + 1) j - ex.T k j)
        + R1 k j
  T_init : ∀ j, j ≤ M → e 0 j = 0

/-- **水蒸气误差方程**（`eq:ErrorEquations_Ca`）。`Ca` 是数值解（供 `Γ_ce(T^k,C_a^{k+1})`）。 -/
structure CaErrorEq (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (ex : ExactCoeffs M N)
    (ξ Ca : ℕ → ℕ → ℝ) (R2 : ℕ → ℕ → ℝ) : Prop where
  Ca_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    co.eps k j * dtDiff dt ξ k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (fun i => ξ (k + 1) i) j
        + ξ (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (fun i => ξ (k + 1) i) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (fun i => ξ (k + 1) i) j
        - (ex.GamNext k j - (co.Gam0 k j + co.H k j * Ca (k + 1) j))
        - (ex.GamS k j - co.GamS k j)
        + (co.eps k j - ex.eps k j) * dtDiff dt ex.Ca k j
        + divX dx (fun i => (ex.au k i - (-(co.epsH k i * co.u k i))) * ex.Cahalf (k + 1) i) j
        - ex.Ca (k + 1) j * divX dx (fun i => ex.au k i - (-(co.epsH k i * co.u k i))) j
        + divX dx (fun i => (ex.D k i - co.D_half k i) * ex.dxCa (k + 1) i) j
        - divX dx (fun i => ex.D k i - co.D_half k i) j * DeltaX dx (fun i => ex.Ca (k + 1) i) j
        + R2 k j
  Ca_init : ∀ j, j ≤ M → ξ 0 j = 0

/-- **自由液态水误差方程**（`eq:ErrorEquations_W`）。 -/
structure WErrorEq (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (ex : ExactCoeffs M N)
    (ζ : ℕ → ℕ → ℝ) (R3 : ℕ → ℕ → ℝ) : Prop where
  W_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - co.eps k j) * dtDiff dt ζ k j
      = diffDiv dx (fun i => co.Dw k i) (fun i => ζ (k + 1) i) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (fun i => ζ (k + 1) i) j
        + (ex.Gam k j - co.Gam k j)
        + (p.rho * (1 - co.eps k j) - p.rho * (1 - ex.eps k j)) * dtDiff dt ex.W k j
        + divX dx (fun i => (ex.Dw k i - co.Dw k i) * ex.dxW (k + 1) i) j
        - divX dx (fun i => ex.Dw k i - co.Dw k i) j * DeltaX dx (fun i => ex.W (k + 1) i) j
        + R3 k j
  W_init : ∀ j, j ≤ M → ζ 0 j = 0

/-- 三条误差方程的联合包。 -/
structure CoupledErrorEq (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (ex : ExactCoeffs M N)
    (e ξ ζ : ℕ → ℕ → ℝ) (T2 Ca W : ℕ → ℕ → ℝ)
    (R1 R2 R3 : ℕ → ℕ → ℝ) : Prop where
  tErr : TErrorEq p M N dx dt co ex e R1
  caErr : CaErrorEq p M N dx dt co ex ξ Ca R2
  wErr : WErrorEq p M N dx dt co ex ζ R3

end FVM
