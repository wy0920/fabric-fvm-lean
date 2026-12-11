import FVM.Coupled.ErrorEq
import FVM.Consistency.CoupledTrunc

/-!
# `R̂₁` 的显式残差

把温度方程的"精确关系残差"与"格式残差"定义为显式函数：
* `TresExact`：`eq:Fully_discrete_T` 左端减右端（含 `R̂₁` 的方程左边 = `TresExact = R̂₁`）；
* `TresScheme`：格式方程左端减右端（`CoupledScheme.T_int` ⟹ `TresScheme = 0`）。

于是 `R̂₁ = TresExact`，而它的界分解为五组：
时间 / 通量 / 对流 / 扩散 / `Γ`。
-/

noncomputable section

namespace FVM

/-- 温度方程"精确关系"的残差（`= R̂₁`）。 -/
def TresExact {M N : ℕ} (ex : ExactCoeffs M N) (dx dt : ℝ) (k j : ℕ) : ℝ :=
  ex.Cv k j * dtDiff dt ex.T k j
    - divX dx (fun i => ex.a k i * ex.Thalf (k + 1) i) j
    - ex.T (k + 1) j * divX dx (fun i => -(ex.a k i)) j
    - diffDiv dx (fun i => ex.Ke k i) (fun i => ex.T (k + 1) i) j
    - ex.lam k j * ex.dTGam k j * (ex.T (k + 1) j - ex.T k j)
    - ex.lam k j * ex.Gam k j
    - ex.lam k j * ex.GamS k j

/-- 温度方程的格式残差（`= 0`）。 -/
def TresScheme {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (T : ℕ → ℕ → ℝ)
    (dx dt : ℝ) (k j : ℕ) : ℝ :=
  co.Cv k j * dtDiff dt T k j
    - fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j
    - T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
    - diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j
    - co.lam k j * co.dTGam k j * (T (k + 1) j - T k j)
    - co.lam k j * co.Gam k j
    - co.lam k j * co.GamS k j

/-- 由 `ExactCellRelation` 得 `R̂₁ = TresExact`。 -/
theorem trunc1_eq_tres {p : Params} {M N : ℕ} {dx dt : ℝ}
    {ex : ExactCoeffs M N} {R1 R2 R3 : ℕ → ℕ → ℝ}
    (h : ExactCellRelation p M N dx dt ex R1 R2 R3)
    {k j : ℕ} (hk : k < N) (hj1 : 1 ≤ j) (hjM : j ≤ M - 1) :
    TresExact ex dx dt k j = R1 k j := by
  have hT := h.T_int k j hk hj1 hjM
  unfold TresExact
  linarith [hT]

/-- 由 `CoupledScheme` 得 `TresScheme = 0`。 -/
theorem tres_scheme_eq_zero {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {T Ca W : ℕ → ℕ → ℝ}
    (hs : CoupledScheme p M N dx dt co T Ca W)
    {k j : ℕ} (hk : k < N) (hj1 : 1 ≤ j) (hjM : j ≤ M - 1) :
    TresScheme p co T dx dt k j = 0 := by
  have hT := hs.T_int k j hk hj1 hjM
  unfold TresScheme
  linarith [hT]

end FVM
