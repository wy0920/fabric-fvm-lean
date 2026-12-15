import FVMNew.MainTheoremScheme

/-!
# Stage C1：误差方程（温度内部行）

把离散格式的 `T_int` 行与精确解的同一行相减，得到误差 `e^k_j = T(x_j,t_k) − T_j^k` 的方程：

* 线性性：`dtDiff`、`fluxDiv`、`diffDiv` 对场变量线性；`gamCE`、`gamS` 对 `(T,C_a)` 仿射；
* 结论（`error_eq_T_int`）：误差满足**同一个**离散算子作用在误差上，加截断余项 `RT`。

记 `sub2 v w k j := v k j − w k j`。
-/

noncomputable section

open FVM

namespace FVMNew

/-! ## 1. 线性性 -/

/-- 时间—空间序列的差。 -/
def sub2 (v w : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun k j => v k j - w k j

theorem dtDiff_sub2 (dt : ℝ) (v w : ℕ → ℕ → ℝ) (k j : ℕ) :
    dtDiff dt (sub2 v w) k j = dtDiff dt v k j - dtDiff dt w k j := by
  unfold dtDiff sub2
  ring

theorem fluxDiv_sub (dx : ℝ) (a : ℕ → ℝ) (v w : Grid) (j : ℕ) :
    fluxDiv dx a (fun i => v i - w i) j = fluxDiv dx a v j - fluxDiv dx a w j := by
  unfold fluxDiv avg
  ring

theorem diffDiv_sub (dx : ℝ) (K : ℕ → ℝ) (v w : Grid) (j : ℕ) :
    diffDiv dx K (fun i => v i - w i) j = diffDiv dx K v j - diffDiv dx K w j := by
  unfold diffDiv divX dxDiff
  ring

/-- `gamCE` 对 `(T, C_a)` 的仿射差。 -/
theorem gamCE_sub {M N : ℕ} (co : DiscCoeffs M N) (k j : ℕ)
    (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    gamCE co k j Tex Caex - gamCE co k j T Ca
      = co.dTGam k j * ((Tex (k + 1) j - T (k + 1) j) - (Tex k j - T k j))
        + co.H k j * ((Caex (k + 1) j - Ca (k + 1) j) - (Caex k j - Ca k j)) := by
  unfold gamCE
  ring

/-- `gamS` 对 `(T, C_a)` 的仿射差。 -/
theorem gamS_sub (p : Params) (nc : NewCoeffs M N) (co : DiscCoeffs M N) (k j : ℕ)
    (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    gamS p nc co k j Tex Caex - gamS p nc co k j T Ca
      = sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * (Caex (k + 1) j - Ca (k + 1) j)
        - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * (Tex (k + 1) j - T (k + 1) j)
        + (1 - co.eps k j) * nc.kappa k j
            * (-(nc.aCa k j) * (Caex k j - Ca k j) + nc.aT k j * (Tex k j - T k j)) := by
  unfold gamS sC sT s0
  ring

/-! ## 2. 温度内部行的误差方程 -/

/-- 离散温度内部行 `T_int` 的右端（`k, j` 处的表达式）。 -/
def rhsT (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k j : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j
    + T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
    + diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j
    + co.lam k j * gamCE co k j T Ca
    + co.lam k j * gamS p nc co k j T Ca

/-- `rhsT` 的差等于"作用在误差上的同一算子"。 -/
theorem rhsT_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k j : ℕ) (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    rhsT p M N co nc dx k j Tex Caex - rhsT p M N co nc dx k j T Ca
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
        + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
        + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
            + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
        + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
            - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
            + (1 - co.eps k j) * nc.kappa k j
                * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j)) := by
  unfold rhsT sub2 gamCE gamS sC sT s0
  simp only [fluxDiv, diffDiv, divX, avg, dxDiff]
  ring
/-- **Stage C1：温度内部行的误差方程**。

若离散解 `T` 满足 `T_int` 行、精确解 `Tex` 满足同一行加余项 `RT`，则误差
`e^k_j = Tex^k_j − T^k_j` 满足相同算子作用下的方程（外加 `RT`）。 -/
theorem error_eq_T_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k j : ℕ} {RT : ℝ}
    (hsch : co.Cv k j * dtDiff dt T k j = rhsT p M N co nc dx k j T Ca)
    (hres : co.Cv k j * dtDiff dt Tex k j = rhsT p M N co nc dx k j Tex Caex + RT) :
    co.Cv k j * dtDiff dt (sub2 Tex T) k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
        + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
        + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
            + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
        + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
            - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
            + (1 - co.eps k j) * nc.kappa k j
                * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j))
        + RT := by
  have hsub : co.Cv k j * (dtDiff dt Tex k j - dtDiff dt T k j)
      = rhsT p M N co nc dx k j Tex Caex - rhsT p M N co nc dx k j T Ca + RT := by
    linarith [hsch, hres]
  have hleft : co.Cv k j * (dtDiff dt Tex k j - dtDiff dt T k j)
      = co.Cv k j * dtDiff dt (sub2 Tex T) k j := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsT_sub]

end FVMNew
