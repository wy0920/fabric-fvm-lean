import FVMNew.ErrorEq2

/-!
# Stage C3：误差方程（六个边界行）

与 `Ca_int` / `W_int` 同模板：边界行只多出 `dxDiff` 与边界常数
（`Tin`、`Tenv`、`Cain`、`Caenv`）；常数在相减时**抵消**，只留下误差 `e`、`ξ`、`ζ`。
-/

noncomputable section

open FVM

namespace FVMNew

/-! ### 左边界温度 `T_b0` -/

/-- `T_b0` 行的右端。 -/
def rhsTb0 (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (dx : ℝ)
    (k : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (T (k + 1)) 0
    + (2 / dx) * (co.Ke k 0 * dxDiff dx (T (k + 1)) 0
        - (T (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
    + co.lam k 0 * gamCE co k 0 T Ca
    + co.lam k 0 * gamS p nc co k 0 T Ca

theorem rhsTb0_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k : ℕ) (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    rhsTb0 p M N co nc dx k Tex Caex - rhsTb0 p M N co nc dx k T Ca
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            - sub2 Tex T (k + 1) 0 / p.Rt0)
        + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
        + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca := by
  unfold rhsTb0 gamCEerr gamSerr sub2
  simp only [dxDiff, gamCE, gamS, sC, sT, s0]
  ring

/-- **Stage C3：`T_b0` 的误差方程**。 -/
theorem error_eq_T_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : co.Cv k 0 * dtDiff dt T k 0 = rhsTb0 p M N co nc dx k T Ca)
    (hres : co.Cv k 0 * dtDiff dt Tex k 0 = rhsTb0 p M N co nc dx k Tex Caex + RT) :
    co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            - sub2 Tex T (k + 1) 0 / p.Rt0)
        + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
        + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
        + RT := by
  have hsub : co.Cv k 0 * (dtDiff dt Tex k 0 - dtDiff dt T k 0)
      = rhsTb0 p M N co nc dx k Tex Caex - rhsTb0 p M N co nc dx k T Ca + RT := by
    linarith [hsch, hres]
  have hleft : co.Cv k 0 * (dtDiff dt Tex k 0 - dtDiff dt T k 0)
      = co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0 := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsTb0_sub]

/-! ### 右边界温度 `T_bM` -/

/-- `T_bM` 行的右端。 -/
def rhsTbM (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (dx : ℝ)
    (k : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
      * dxDiff dx (T (k + 1)) (M - 1)
    + (2 / dx) * ((co.Tenv (k + 1) - T (k + 1) M) / RtM p
        - co.Ke k (M - 1) * dxDiff dx (T (k + 1)) (M - 1))
    + co.lam k M * gamCE co k M T Ca
    + co.lam k M * gamS p nc co k M T Ca

theorem rhsTbM_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k : ℕ) (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    rhsTbM p M N co nc dx k Tex Caex - rhsTbM p M N co nc dx k T Ca
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
        + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
        + co.lam k M * gamCEerr co k M Tex T Caex Ca
        + co.lam k M * gamSerr p nc co k M Tex T Caex Ca := by
  unfold rhsTbM gamCEerr gamSerr sub2
  simp only [dxDiff, gamCE, gamS, sC, sT, s0]
  ring

/-- **Stage C3：`T_bM` 的误差方程**。 -/
theorem error_eq_T_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : co.Cv k M * dtDiff dt T k M = rhsTbM p M N co nc dx k T Ca)
    (hres : co.Cv k M * dtDiff dt Tex k M = rhsTbM p M N co nc dx k Tex Caex + RT) :
    co.Cv k M * dtDiff dt (sub2 Tex T) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
        + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
        + co.lam k M * gamCEerr co k M Tex T Caex Ca
        + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
        + RT := by
  have hsub : co.Cv k M * (dtDiff dt Tex k M - dtDiff dt T k M)
      = rhsTbM p M N co nc dx k Tex Caex - rhsTbM p M N co nc dx k T Ca + RT := by
    linarith [hsch, hres]
  have hleft : co.Cv k M * (dtDiff dt Tex k M - dtDiff dt T k M)
      = co.Cv k M * dtDiff dt (sub2 Tex T) k M := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsTbM_sub]

/-! ### 左边界水蒸气 `Ca_b0` -/

/-- `Ca_b0` 行的右端。 -/
def rhsCab0 (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (dx : ℝ)
    (k : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (Ca (k + 1)) 0
    - gamCE co k 0 T Ca
    - gamS p nc co k 0 T Ca
    + (2 / dx) * (co.D_half k 0 * dxDiff dx (Ca (k + 1)) 0
        - (Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0)

theorem rhsCab0_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k : ℕ) (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    rhsCab0 p M N co nc dx k Tex Caex - rhsCab0 p M N co nc dx k T Ca
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        - gamCEerr co k 0 Tex T Caex Ca
        - gamSerr p nc co k 0 Tex T Caex Ca
        + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - sub2 Caex Ca (k + 1) 0 / p.Rd0) := by
  unfold rhsCab0 gamCEerr gamSerr sub2
  simp only [dxDiff, gamCE, gamS, sC, sT, s0]
  ring

/-- **Stage C3：`Ca_b0` 的误差方程**。 -/
theorem error_eq_Ca_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : co.eps k 0 * dtDiff dt Ca k 0 = rhsCab0 p M N co nc dx k T Ca)
    (hres : co.eps k 0 * dtDiff dt Caex k 0 = rhsCab0 p M N co nc dx k Tex Caex + RT) :
    co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        - gamCEerr co k 0 Tex T Caex Ca
        - gamSerr p nc co k 0 Tex T Caex Ca
        + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - sub2 Caex Ca (k + 1) 0 / p.Rd0)
        + RT := by
  have hsub : co.eps k 0 * (dtDiff dt Caex k 0 - dtDiff dt Ca k 0)
      = rhsCab0 p M N co nc dx k Tex Caex - rhsCab0 p M N co nc dx k T Ca + RT := by
    linarith [hsch, hres]
  have hleft : co.eps k 0 * (dtDiff dt Caex k 0 - dtDiff dt Ca k 0)
      = co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0 := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsCab0_sub]

/-! ### 右边界水蒸气 `Ca_bM` -/

/-- `Ca_bM` 行的右端。 -/
def rhsCabM (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (dx : ℝ)
    (k : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  (-(co.epsH k (M - 1) * co.u k (M - 1)))
      * dxDiff dx (Ca (k + 1)) (M - 1)
    - gamCE co k M T Ca
    - gamS p nc co k M T Ca
    + (2 / dx) * ((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p
        - co.D_half k (M - 1) * dxDiff dx (Ca (k + 1)) (M - 1))

theorem rhsCabM_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k : ℕ) (T Ca Tex Caex : ℕ → ℕ → ℝ) :
    rhsCabM p M N co nc dx k Tex Caex - rhsCabM p M N co nc dx k T Ca
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        - gamCEerr co k M Tex T Caex Ca
        - gamSerr p nc co k M Tex T Caex Ca
        + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
            - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) := by
  unfold rhsCabM gamCEerr gamSerr sub2
  simp only [dxDiff, gamCE, gamS, sC, sT, s0]
  ring

/-- **Stage C3：`Ca_bM` 的误差方程**。 -/
theorem error_eq_Ca_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : co.eps k M * dtDiff dt Ca k M = rhsCabM p M N co nc dx k T Ca)
    (hres : co.eps k M * dtDiff dt Caex k M = rhsCabM p M N co nc dx k Tex Caex + RT) :
    co.eps k M * dtDiff dt (sub2 Caex Ca) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        - gamCEerr co k M Tex T Caex Ca
        - gamSerr p nc co k M Tex T Caex Ca
        + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
            - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
        + RT := by
  have hsub : co.eps k M * (dtDiff dt Caex k M - dtDiff dt Ca k M)
      = rhsCabM p M N co nc dx k Tex Caex - rhsCabM p M N co nc dx k T Ca + RT := by
    linarith [hsch, hres]
  have hleft : co.eps k M * (dtDiff dt Caex k M - dtDiff dt Ca k M)
      = co.eps k M * dtDiff dt (sub2 Caex Ca) k M := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsCabM_sub]

/-! ### 左边界自由液态水 `W_b0` -/

/-- `W_b0` 行的右端。 -/
def rhsWb0 (_p : Params) (M N : ℕ) (co : DiscCoeffs M N) (_nc : NewCoeffs M N) (dx : ℝ)
    (k : ℕ) (T Ca W : ℕ → ℕ → ℝ) : ℝ :=
  (2 / dx) * co.Dw k 0 * dxDiff dx (W (k + 1)) 0 + gamCE co k 0 T Ca

theorem rhsWb0_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k : ℕ) (T Ca W Tex Caex Wex : ℕ → ℕ → ℝ) :
    rhsWb0 p M N co nc dx k Tex Caex Wex - rhsWb0 p M N co nc dx k T Ca W
      = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
        + gamCEerr co k 0 Tex T Caex Ca := by
  unfold rhsWb0 gamCEerr sub2
  simp only [dxDiff, gamCE]
  ring

/-- **Stage C3：`W_b0` 的误差方程**。 -/
theorem error_eq_W_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : p.rho * (1 - co.eps k 0) * dtDiff dt W k 0 = rhsWb0 p M N co nc dx k T Ca W)
    (hres : p.rho * (1 - co.eps k 0) * dtDiff dt Wex k 0
      = rhsWb0 p M N co nc dx k Tex Caex Wex + RT) :
    p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
        + gamCEerr co k 0 Tex T Caex Ca
        + RT := by
  have hsub : p.rho * (1 - co.eps k 0) * (dtDiff dt Wex k 0 - dtDiff dt W k 0)
      = rhsWb0 p M N co nc dx k Tex Caex Wex - rhsWb0 p M N co nc dx k T Ca W + RT := by
    linarith [hsch, hres]
  have hleft : p.rho * (1 - co.eps k 0) * (dtDiff dt Wex k 0 - dtDiff dt W k 0)
      = p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0 := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsWb0_sub]

/-! ### 右边界自由液态水 `W_bM` -/

/-- `W_bM` 行的右端。 -/
def rhsWbM (_p : Params) (M N : ℕ) (co : DiscCoeffs M N) (_nc : NewCoeffs M N) (dx : ℝ)
    (k : ℕ) (T Ca W : ℕ → ℕ → ℝ) : ℝ :=
  -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (W (k + 1)) (M - 1) + gamCE co k M T Ca

theorem rhsWbM_sub (p : Params) (M N : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (dx : ℝ) (k : ℕ) (T Ca W Tex Caex Wex : ℕ → ℕ → ℝ) :
    rhsWbM p M N co nc dx k Tex Caex Wex - rhsWbM p M N co nc dx k T Ca W
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
        + gamCEerr co k M Tex T Caex Ca := by
  unfold rhsWbM gamCEerr sub2
  simp only [dxDiff, gamCE]
  ring

/-- **Stage C3：`W_bM` 的误差方程**。 -/
theorem error_eq_W_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : p.rho * (1 - co.eps k M) * dtDiff dt W k M = rhsWbM p M N co nc dx k T Ca W)
    (hres : p.rho * (1 - co.eps k M) * dtDiff dt Wex k M
      = rhsWbM p M N co nc dx k Tex Caex Wex + RT) :
    p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
        + gamCEerr co k M Tex T Caex Ca
        + RT := by
  have hsub : p.rho * (1 - co.eps k M) * (dtDiff dt Wex k M - dtDiff dt W k M)
      = rhsWbM p M N co nc dx k Tex Caex Wex - rhsWbM p M N co nc dx k T Ca W + RT := by
    linarith [hsch, hres]
  have hleft : p.rho * (1 - co.eps k M) * (dtDiff dt Wex k M - dtDiff dt W k M)
      = p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M := by
    rw [← dtDiff_sub2]
  rw [hleft] at hsub
  rw [hsub, rhsWbM_sub]

end FVMNew
