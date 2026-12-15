import FVMNew.GradTime

/-!
# Stage D2e′ 步 2e：边界行的能量步（与内点 `sbp_diff2` 的边界面项合并）

`wMac M dx 0 = wMac M dx M = Δx/2`，故边界行的 `(2/Δx)` 系数与权相乘为 1：

* 温度/水蒸气边界行含 `(2/Δx)(K δ_x z − z/R) v`（或右端 `(2/Δx)(−z/R − K δ_x z) v`），
  与内点 `sbp_diff2` 的边界面项 `∓K δ_x z·v` 相加，**K δ_x z 项抵消**，只剩 Robin 项
  `−(1/R) z v`（即 `J_2` 里的 `−(μ_{T,0}/R_{t0}) e_0^{k+1} δ_t e_0^{k+1/2}` 型项，因 `v = μ_T δ_t e`）。
* 自由液态水边界行只有 `±(2/Δx) D_w δ_x ζ·v`，与面项相加后**完全抵消**（Neumann 型边界）。

本文件给出这些组合恒等式。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 左端点权：`wMac M dx 0 = Δx/2`。 -/
theorem wMac_zero (M : ℕ) (dx : ℝ) : wMac M dx 0 = dx / 2 := by
  unfold wMac
  simp

/-- 右端点权：`wMac M dx M = Δx/2`。 -/
theorem wMac_last (M : ℕ) (dx : ℝ) : wMac M dx M = dx / 2 := by
  unfold wMac
  simp

/-- **左边界合并（有 Robin 项）**：`w_0 (2/Δx)(K x − x/R) v − K x v = −(1/R) x v`。 -/
theorem b0_combine {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K x z v R : ℝ) :
    wMac M dx 0 * (2 / dx) * (K * x - z / R) * v - K * x * v = - (1 / R) * z * v := by
  rw [wMac_zero]
  field_simp
  ring

/-- **右边界合并（有 Robin 项）**：`w_M (2/Δx)(−x/R − K y) v + K y v = −(1/R) x v`。 -/
theorem bM_combine {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K z y v R : ℝ) :
    wMac M dx M * (2 / dx) * (-(z / R) - K * y) * v + K * y * v = - (1 / R) * z * v := by
  rw [wMac_last]
  field_simp
  ring

/-- **左边界合并（Neumann 型，`W` 行）**：`w_0 (2/Δx)(K x) v − K x v = 0`。 -/
theorem b0_combine_N {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K x v : ℝ) :
    wMac M dx 0 * (2 / dx) * (K * x) * v - K * x * v = 0 := by
  rw [wMac_zero]
  field_simp
  ring

/-- **右边界合并（Neumann 型，`W` 行）**：`w_M (2/Δx)(−K y) v + K y v = 0`。 -/
theorem bM_combine_N {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (K y v : ℝ) :
    wMac M dx M * (2 / dx) * (-(K * y)) * v + K * y * v = 0 := by
  rw [wMac_last]
  field_simp
  ring

/-- **`T_b0` 行的边界能量步**：把 `tested_T_b0_dt` 与 `b0_combine` 合并：

右端的 `(2/Δx)K_e δ_x e` 与内点面项 `−K_e δ_x e` 抵消，只剩 Robin 项
`−(1/R_{t0}) e_0^{k+1} (μ_T δ_t e)_0`。 -/
theorem T_b0_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hdx : 0 < dx)
    (h : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
        = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
          + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
              - sub2 Tex T (k + 1) 0 / p.Rt0)
          + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
          + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
          + RT) :
    wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
        * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
      - co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
          * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
      = wMac M dx 0
          * ((-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
            + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
            + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
            + RT)
          * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        - (1 / p.Rt0) * sub2 Tex T (k + 1) 0
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0) := by
  have ht := tested_T_b0_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  have hc := b0_combine (M := M) (dx := dx) hdx.ne' (co.Ke k 0)
    (dxDiff dx (sub2 Tex T (k + 1)) 0) (sub2 Tex T (k + 1) 0)
    (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0) p.Rt0
  rw [ht]
  linear_combination hc

/-- **`T_bM` 行的边界能量步**。 -/
theorem T_bM_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hdx : 0 < dx)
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
      + co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
          * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
      = wMac M dx M
          * ((-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
              * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
            + co.lam k M * gamCEerr co k M Tex T Caex Ca
            + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
            + RT)
          * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
        - (1 / RtM p) * sub2 Tex T (k + 1) M
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M) := by
  have ht := tested_T_bM_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  have hc := bM_combine (M := M) (dx := dx) hdx.ne' (co.Ke k (M - 1))
    (sub2 Tex T (k + 1) M) (dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
    (muT co nc k M * dtDiff dt (sub2 Tex T) k M) (RtM p)
  rw [ht]
  linear_combination hc

/-- **`Ca_b0` 行的边界能量步**。 -/
theorem Ca_b0_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hdx : 0 < dx)
    (h : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
        = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          - gamCEerr co k 0 Tex T Caex Ca
          - gamSerr p nc co k 0 Tex T Caex Ca
          + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - sub2 Caex Ca (k + 1) 0 / p.Rd0)
          + RT) :
    wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
      - co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
      = wMac M dx 0
          * ((-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - gamCEerr co k 0 Tex T Caex Ca
            - gamSerr p nc co k 0 Tex T Caex Ca
            + RT)
          * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        - (1 / p.Rd0) * sub2 Caex Ca (k + 1) 0
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0) := by
  have ht := tested_Ca_b0_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  have hc := b0_combine (M := M) (dx := dx) hdx.ne' (co.D_half k 0)
    (dxDiff dx (sub2 Caex Ca (k + 1)) 0) (sub2 Caex Ca (k + 1) 0)
    (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0) p.Rd0
  rw [ht]
  linear_combination hc

/-- **`Ca_bM` 行的边界能量步**。 -/
theorem Ca_bM_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hdx : 0 < dx)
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
      + co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
          * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
      = wMac M dx M
          * ((-(co.epsH k (M - 1) * co.u k (M - 1)))
              * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            - gamCEerr co k M Tex T Caex Ca
            - gamSerr p nc co k M Tex T Caex Ca
            + RT)
          * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
        - (1 / RdM p) * sub2 Caex Ca (k + 1) M
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M) := by
  have ht := tested_Ca_bM_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  have hc := bM_combine (M := M) (dx := dx) hdx.ne' (co.D_half k (M - 1))
    (sub2 Caex Ca (k + 1) M) (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
    (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M) (RdM p)
  rw [ht]
  linear_combination hc

/-- **`W_b0` 行的边界能量步**（Neumann 型：`(2/Δx)D_w δ_x ζ` 与面项完全抵消）。 -/
theorem W_b0_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hdx : 0 < dx)
    (h : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
        = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
          + gamCEerr co k 0 Tex T Caex Ca
          + RT) :
    wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
        * dtDiff dt (sub2 Wex W) k 0
      - co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0 * dtDiff dt (sub2 Wex W) k 0
      = wMac M dx 0 * (gamCEerr co k 0 Tex T Caex Ca + RT)
          * dtDiff dt (sub2 Wex W) k 0 := by
  have ht := tested_W_b0_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  have hc := b0_combine_N (M := M) (dx := dx) hdx.ne' (co.Dw k 0)
    (dxDiff dx (sub2 Wex W (k + 1)) 0) (dtDiff dt (sub2 Wex W) k 0)
  rw [ht]
  linear_combination hc

/-- **`W_bM` 行的边界能量步**（Neumann 型）。 -/
theorem W_bM_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hdx : 0 < dx)
    (h : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
        = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
          + gamCEerr co k M Tex T Caex Ca
          + RT) :
    wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
        * dtDiff dt (sub2 Wex W) k M
      + co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
          * dtDiff dt (sub2 Wex W) k M
      = wMac M dx M * (gamCEerr co k M Tex T Caex Ca + RT)
          * dtDiff dt (sub2 Wex W) k M := by
  have ht := tested_W_bM_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  have hc := bM_combine_N (M := M) (dx := dx) hdx.ne' (co.Dw k (M - 1))
    (dxDiff dx (sub2 Wex W (k + 1)) (M - 1)) (dtDiff dt (sub2 Wex W) k M)
  rw [ht]
  linear_combination hc

end FVMNew