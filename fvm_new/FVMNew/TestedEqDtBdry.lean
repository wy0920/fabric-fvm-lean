import FVMNew.TestedEqDt

/-!
# Stage D2e′：6 个边界行的 `δ_t` 测试方程（论文 748–757 的 "including j=M"）

边界节点 `j = 0` 或 `j = M`（权 `wMac = Δx/2`）；测试函数同内点：
`μ_T^k δ_t e`、`μ_C^k δ_t ξ`、`δ_t ζ`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`T_b0` 行的 `δ_t` 测试方程**。 -/
theorem tested_T_b0_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (h : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
        = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
          + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
              - sub2 Tex T (k + 1) 0 / p.Rt0)
          + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
          + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
          + RT) :
    wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
        * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
      = wMac M dx 0
          * ((-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
            + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
                - sub2 Tex T (k + 1) 0 / p.Rt0)
            + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
            + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
            + RT)
          * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0) := by
  rw [h]

/-- **`T_bM` 行的 `δ_t` 测试方程**。 -/
theorem tested_T_bM_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (h : co.Cv k M * dtDiff dt (sub2 Tex T) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
            * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
          + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
              - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
          + co.lam k M * gamCEerr co k M Tex T Caex Ca
          + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
          + RT) :
    wMac M dx M * (co.Cv k M * dtDiff dt (sub2 Tex T) k M)
        * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
      = wMac M dx M
          * ((-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
              * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
            + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
                - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
            + co.lam k M * gamCEerr co k M Tex T Caex Ca
            + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
            + RT)
          * (muT co nc k M * dtDiff dt (sub2 Tex T) k M) := by
  rw [h]

/-- **`Ca_b0` 行的 `δ_t` 测试方程**。 -/
theorem tested_Ca_b0_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (h : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
        = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          - gamCEerr co k 0 Tex T Caex Ca
          - gamSerr p nc co k 0 Tex T Caex Ca
          + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - sub2 Caex Ca (k + 1) 0 / p.Rd0)
          + RT) :
    wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
      = wMac M dx 0
          * ((-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - gamCEerr co k 0 Tex T Caex Ca
            - gamSerr p nc co k 0 Tex T Caex Ca
            + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
                - sub2 Caex Ca (k + 1) 0 / p.Rd0)
            + RT)
          * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0) := by
  rw [h]

/-- **`Ca_bM` 行的 `δ_t` 测试方程**。 -/
theorem tested_Ca_bM_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (h : co.eps k M * dtDiff dt (sub2 Caex Ca) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1)))
            * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
          - gamCEerr co k M Tex T Caex Ca
          - gamSerr p nc co k M Tex T Caex Ca
          + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
              - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
          + RT) :
    wMac M dx M * (co.eps k M * dtDiff dt (sub2 Caex Ca) k M)
        * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
      = wMac M dx M
          * ((-(co.epsH k (M - 1) * co.u k (M - 1)))
              * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            - gamCEerr co k M Tex T Caex Ca
            - gamSerr p nc co k M Tex T Caex Ca
            + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
                - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
            + RT)
          * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M) := by
  rw [h]

/-- **`W_b0` 行的 `δ_t` 测试方程**。 -/
theorem tested_W_b0_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (h : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
        = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
          + gamCEerr co k 0 Tex T Caex Ca
          + RT) :
    wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
        * dtDiff dt (sub2 Wex W) k 0
      = wMac M dx 0
          * ((2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
            + gamCEerr co k 0 Tex T Caex Ca
            + RT)
          * dtDiff dt (sub2 Wex W) k 0 := by
  rw [h]

/-- **`W_bM` 行的 `δ_t` 测试方程**。 -/
theorem tested_W_bM_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (h : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
        = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
          + gamCEerr co k M Tex T Caex Ca
          + RT) :
    wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
        * dtDiff dt (sub2 Wex W) k M
      = wMac M dx M
          * (-(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
            + gamCEerr co k M Tex T Caex Ca
            + RT)
          * dtDiff dt (sub2 Wex W) k M := by
  rw [h]

end FVMNew
