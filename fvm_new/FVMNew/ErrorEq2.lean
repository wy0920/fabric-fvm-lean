import FVMNew.ErrorEq

/-!
# Stage C2：误差方程（水蒸气 / 自由液态水内部行）

沿用 `ErrorEq.lean` 的模板：

* `gamCEerr`、`gamSerr`：相变 / 吸湿项的误差形式（定义，展开后即 `gamCE_sub` / `gamS_sub` 的右端）；
* `rhsCa`、`rhsW`：`Ca_int`、`W_int` 行的右端；
* `rhsCa_sub`、`rhsW_sub`：差 = 同一算子作用在误差上；
* `error_eq_Ca_int`、`error_eq_W_int`：误差方程本身。
-/

noncomputable section

open FVM

namespace FVMNew

/-! ## 相变 / 吸湿项的误差形式 -/

/-- 全切线相变项的误差：`dTGam·(e^{k+1}−e^k) + H·(ξ^{k+1}−ξ^k)`。 -/
def gamCEerr {M N : ℕ} (co : DiscCoeffs M N) (k j : ℕ)
    (Tex T Caex Ca : ℕ → ℕ → ℝ) : ℝ :=
  co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
    + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j)

/-- 吸湿 / 解吸项的误差。 -/
def gamSerr (_p : Params) (nc : NewCoeffs M N) (co : DiscCoeffs M N) (k j : ℕ)
    (Tex T Caex Ca : ℕ → ℕ → ℝ) : ℝ :=
  sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
    - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
    + (1 - co.eps k j) * nc.kappa k j
        * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j)

/-! ## 水蒸气内部行 `Ca_int` -/

/-- `Ca_int` 行的右端。 -/
def rhsCa (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (dx : ℝ)
    (k j : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (Ca (k + 1)) j
    + Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
    + diffDiv dx (fun i => co.D_half k i) (Ca (k + 1)) j
    - divX dx (fun i => co.D_half k i) j * DeltaX dx (Ca (k + 1)) j
    - gamCE co k j T Ca
    - gamS p nc co k j T Ca

theorem rhsCa_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k j : ℕ) (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    rhsCa p M N co nc dx k j Tex Caex - rhsCa p M N co nc dx k j T Ca
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
        + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
        - gamCEerr co k j Tex T Caex Ca
        - gamSerr p nc co k j Tex T Caex Ca := by
  unfold rhsCa gamCEerr gamSerr sub2
  simp only [fluxDiv, diffDiv, divX, avg, dxDiff, DeltaX]
  simp only [gamCE, gamS, sC, sT, s0]
  ring

/-- **Stage C2：`Ca_int` 行的误差方程**。 -/
theorem error_eq_Ca_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k j : ℕ} {RT : ℝ}
    (hsch : co.eps k j * dtDiff dt Ca k j = rhsCa p M N co nc dx k j T Ca)
    (hres : co.eps k j * dtDiff dt Caex k j = rhsCa p M N co nc dx k j Tex Caex + RT) :
    co.eps k j * dtDiff dt (sub2 Caex Ca) k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
        + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
        - gamCEerr co k j Tex T Caex Ca
        - gamSerr p nc co k j Tex T Caex Ca
        + RT := by
  have hsub : co.eps k j * (dtDiff dt Caex k j - dtDiff dt Ca k j)
      = rhsCa p M N co nc dx k j Tex Caex - rhsCa p M N co nc dx k j T Ca + RT := by
    linarith [hsch, hres]
  have hleft : co.eps k j * (dtDiff dt Caex k j - dtDiff dt Ca k j)
      = co.eps k j * dtDiff dt (sub2 Caex Ca) k j := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsCa_sub]

/-! ## 自由液态水内部行 `W_int` -/

/-- `W_int` 行的右端。 -/
def rhsW (_p : Params) (M N : ℕ) (co : DiscCoeffs M N) (_nc : NewCoeffs M N) (dx : ℝ)
    (k j : ℕ) (T Ca W : ℕ → ℕ → ℝ) : ℝ :=
  diffDiv dx (fun i => co.Dw k i) (W (k + 1)) j
    - divX dx (fun i => co.Dw k i) j * DeltaX dx (W (k + 1)) j
    + gamCE co k j T Ca

theorem rhsW_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k j : ℕ) (T Ca W Tex Caex Wex : ℕ → ℕ → ℝ) :
    rhsW p M N co nc dx k j Tex Caex Wex - rhsW p M N co nc dx k j T Ca W
      = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
        + gamCEerr co k j Tex T Caex Ca := by
  unfold rhsW gamCEerr sub2
  simp only [fluxDiv, diffDiv, divX, avg, dxDiff, DeltaX]
  simp only [gamCE, gamS, sC, sT, s0]
  ring

/-- **Stage C2：`W_int` 行的误差方程**。 -/
theorem error_eq_W_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k j : ℕ} {RT : ℝ}
    (hsch : p.rho * (1 - co.eps k j) * dtDiff dt W k j = rhsW p M N co nc dx k j T Ca W)
    (hres : p.rho * (1 - co.eps k j) * dtDiff dt Wex k j
      = rhsW p M N co nc dx k j Tex Caex Wex + RT) :
    p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
      = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
        + gamCEerr co k j Tex T Caex Ca
        + RT := by
  have hsub : p.rho * (1 - co.eps k j) * (dtDiff dt Wex k j - dtDiff dt W k j)
      = rhsW p M N co nc dx k j Tex Caex Wex - rhsW p M N co nc dx k j T Ca W + RT := by
    linarith [hsch, hres]
  have hleft : p.rho * (1 - co.eps k j) * (dtDiff dt Wex k j - dtDiff dt W k j)
      = p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsW_sub]

end FVMNew
