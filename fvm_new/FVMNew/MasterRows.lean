import FVMNew.GradTime
import FVMNew.BdryStepDt
import FVMNew.MasterLHS
import FVMNew.ErrorEq2
import FVMNew.EnergyStepW

/-!
# Master tested inequality：逐行组装（先做 `W` 行）

把内点 `δ_t` 测试的能量步（`tested_*_int_dt_step*`）与两个边界步
（`*_b0_step`, `*_bM_step`）相加，边界上的扩散通量项相互抵消，得到
`storageMac` 的内点+边界储存项 = 负梯度时间项 + 反应/截断项。

本文件先完成最简单的 `W` 行；`T`,`Ca` 行同构。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`W` 行的 master 储存项恒等式**（`δ_t` 测试）：把
`tested_W_int_dt_step` 与 `W_b0_step`、`W_bM_step` 相加，消去边界扩散通量。 -/
theorem master_W_row {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT : ℕ → ℝ} {RT0 RTM : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hInt : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j)
    (hB0 : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
        = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
          + gamCEerr co k 0 Tex T Caex Ca + RT0)
    (hBM : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
        = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
          + gamCEerr co k M Tex T Caex Ca + RTM) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
        * dtDiff dt (sub2 Wex W) k j)
      + wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
          * dtDiff dt (sub2 Wex W) k 0
      + wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
          * dtDiff dt (sub2 Wex W) k M
      =
      - (((∑ j ∈ Finset.range M, co.Dw k j
                * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.Dw k j
                * (dxDiff dx (sub2 Wex W k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M,
                co.Dw k j * (dxDiff dx (fun i => (sub2 Wex W (k + 1) i - sub2 Wex W k i) / dt) j) ^ 2 * dx))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
            * dtDiff dt (sub2 Wex W) k j)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
            * dtDiff dt (sub2 Wex W) k j)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j * dtDiff dt (sub2 Wex W) k j)
        + wMac M dx 0 * (gamCEerr co k 0 Tex T Caex Ca + RT0)
            * dtDiff dt (sub2 Wex W) k 0
        + wMac M dx M * (gamCEerr co k M Tex T Caex Ca + RTM)
            * dtDiff dt (sub2 Wex W) k M := by
  have hI := tested_W_int_dt_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (k := k) (RT := RT) hdx hdt hM hInt
  have hb0 := W_b0_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (k := k) (RT := RT0) hdx hB0
  have hbM := W_bM_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (k := k) (RT := RTM) hdx hBM
  have hb0' : wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
        * dtDiff dt (sub2 Wex W) k 0
      = co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0 * dtDiff dt (sub2 Wex W) k 0
        + wMac M dx 0 * (gamCEerr co k 0 Tex T Caex Ca + RT0)
            * dtDiff dt (sub2 Wex W) k 0 := by linarith [hb0]
  have hbM' : wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
        * dtDiff dt (sub2 Wex W) k M
      = - (co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
            * dtDiff dt (sub2 Wex W) k M)
        + wMac M dx M * (gamCEerr co k M Tex T Caex Ca + RTM)
            * dtDiff dt (sub2 Wex W) k M := by linarith [hbM]
  rw [hI, hb0', hbM']
  ring

/-- **`T` 行的 master 储存项恒等式**（`δ_t` 测试）。 -/
theorem master_T_row {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT : ℕ → ℝ} {RT0 RTM : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hInt : ∀ j, 1 ≤ j → j ≤ M - 1 →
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
          + RT j)
    (hB0 : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
        = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
          + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
              - sub2 Tex T (k + 1) 0 / p.Rt0)
          + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
          + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
          + RT0)
    (hBM : co.Cv k M * dtDiff dt (sub2 Tex T) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
            * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
          + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
              - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
          + co.lam k M * gamCEerr co k M Tex T Caex Ca
          + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
          + RTM) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
      + wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
          * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
      + wMac M dx M * (co.Cv k M * dtDiff dt (sub2 Tex T) k M)
          * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
      =
      - (((∑ j ∈ Finset.range M, co.Ke k j
                * ((muT co nc k j + muT co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.Ke k j
                * ((muT co nc k j + muT co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Tex T k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M, co.Ke k j
                * ((muT co nc k j + muT co nc k (j + 1)) / 2)
                * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
            + (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
                * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
                * dxDiff dx (muT co nc k) j * dx))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
              + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j)
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
                + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
              + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
                  - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
                  + (1 - co.eps k j) * nc.kappa k j
                      * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j)))
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + wMac M dx 0
            * ((-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
              + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
              + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca + RT0)
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        - (1 / p.Rt0) * sub2 Tex T (k + 1) 0
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        + wMac M dx M
            * ((-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
                * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
              + co.lam k M * gamCEerr co k M Tex T Caex Ca
              + co.lam k M * gamSerr p nc co k M Tex T Caex Ca + RTM)
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
        - (1 / RtM p) * sub2 Tex T (k + 1) M
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M) := by
  have hI := tested_T_int_dt_step2 (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) (RT := RT)
    hdx hdt hM hInt
  have hb0 := T_b0_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) (RT := RT0) hdx hB0
  have hbM := T_bM_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) (RT := RTM) hdx hBM
  have hb0' : wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
        * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
      = co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
          * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        + wMac M dx 0
            * ((-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
              + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
              + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca + RT0)
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        - (1 / p.Rt0) * sub2 Tex T (k + 1) 0
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0) := by linarith [hb0]
  have hbM' : wMac M dx M * (co.Cv k M * dtDiff dt (sub2 Tex T) k M)
        * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
      = - (co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M))
        + wMac M dx M
            * ((-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
                * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
              + co.lam k M * gamCEerr co k M Tex T Caex Ca
              + co.lam k M * gamSerr p nc co k M Tex T Caex Ca + RTM)
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
        - (1 / RtM p) * sub2 Tex T (k + 1) M
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M) := by linarith [hbM]
  rw [hI, hb0', hbM']
  ring

/-- **`Ca` 行的 master 储存项恒等式**（`δ_t` 测试）。 -/
theorem master_Ca_row {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT : ℕ → ℝ} {RT0 RTM : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hInt : ∀ j, 1 ≤ j → j ≤ M - 1 →
      co.eps k j * dtDiff dt (sub2 Caex Ca) k j
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
          + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
          - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          - gamCEerr co k j Tex T Caex Ca
          - gamSerr p nc co k j Tex T Caex Ca
          + RT j)
    (hB0 : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
        = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          - gamCEerr co k 0 Tex T Caex Ca
          - gamSerr p nc co k 0 Tex T Caex Ca
          + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - sub2 Caex Ca (k + 1) 0 / p.Rd0)
          + RT0)
    (hBM : co.eps k M * dtDiff dt (sub2 Caex Ca) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1)))
            * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
          - gamCEerr co k M Tex T Caex Ca
          - gamSerr p nc co k M Tex T Caex Ca
          + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
              - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
          + RTM) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      + wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
          * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
      + wMac M dx M * (co.eps k M * dtDiff dt (sub2 Caex Ca) k M)
          * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
      =
      - (((∑ j ∈ Finset.range M, co.D_half k j
                * ((muC co nc k j + muC co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.D_half k j
                * ((muC co nc k j + muC co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Caex Ca k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M, co.D_half k j
                * ((muC co nc k j + muC co nc k (j + 1)) / 2)
                * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
            + (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
                * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
                * dxDiff dx (muC co nc k) j * dx))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
              + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamSerr p nc co k j Tex T Caex Ca
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + wMac M dx 0
            * ((-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - gamCEerr co k 0 Tex T Caex Ca
              - gamSerr p nc co k 0 Tex T Caex Ca + RT0)
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        - (1 / p.Rd0) * sub2 Caex Ca (k + 1) 0
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        + wMac M dx M
            * ((-(co.epsH k (M - 1) * co.u k (M - 1)))
                * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
              - gamCEerr co k M Tex T Caex Ca
              - gamSerr p nc co k M Tex T Caex Ca + RTM)
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
        - (1 / RdM p) * sub2 Caex Ca (k + 1) M
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M) := by
  have hI := tested_Ca_int_dt_step2 (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) (RT := RT)
    hdx hdt hM hInt
  have hb0 := Ca_b0_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) (RT := RT0) hdx hB0
  have hbM := Ca_bM_step (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) (RT := RTM) hdx hBM
  have hb0' : wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
      = co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        + wMac M dx 0
            * ((-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - gamCEerr co k 0 Tex T Caex Ca
              - gamSerr p nc co k 0 Tex T Caex Ca + RT0)
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        - (1 / p.Rd0) * sub2 Caex Ca (k + 1) 0
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0) := by linarith [hb0]
  have hbM' : wMac M dx M * (co.eps k M * dtDiff dt (sub2 Caex Ca) k M)
        * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
      = - (co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M))
        + wMac M dx M
            * ((-(co.epsH k (M - 1) * co.u k (M - 1)))
                * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
              - gamCEerr co k M Tex T Caex Ca
              - gamSerr p nc co k M Tex T Caex Ca + RTM)
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
        - (1 / RdM p) * sub2 Caex Ca (k + 1) M
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M) := by linarith [hbM]
  rw [hI, hb0', hbM']
  ring

/-- **三行合并**：若 `T`,`Ca`,`W` 三行的储存项恒等式右端分别为 `rT,rCa,rW`
（内点 + 两个边界），则 `storageMac = rT + rCa + rW`。 -/
theorem storageMac_eq_of_rows {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M)
    {rT rCa rW : ℝ}
    (hT : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
              * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
              * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
          + wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
              * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
          + wMac M dx M * (co.Cv k M * dtDiff dt (sub2 Tex T) k M)
              * (muT co nc k M * dtDiff dt (sub2 Tex T) k M) = rT)
    (hCa : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
              * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
              * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
          + wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
              * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
          + wMac M dx M * (co.eps k M * dtDiff dt (sub2 Caex Ca) k M)
              * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M) = rCa)
    (hW : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
              * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
              * dtDiff dt (sub2 Wex W) k j)
          + wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
              * dtDiff dt (sub2 Wex W) k 0
          + wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
              * dtDiff dt (sub2 Wex W) k M = rW) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = rT + rCa + rW := by
  have hsplit := storageMac_split (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) hM
  linarith [hsplit, hT, hCa, hW]

/-! ### `W` 行右端的结构化分量 -/

def WgradComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N)
    {W Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (((∑ j ∈ Finset.range M, co.Dw k j
            * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
        - (∑ j ∈ Finset.range M, co.Dw k j
            * (dxDiff dx (sub2 Wex W k) j) ^ 2 * dx)) / (2 * dt)
      + dt / 2 * (∑ j ∈ Finset.range M,
          co.Dw k j * (dxDiff dx (fun i => (sub2 Wex W (k + 1) i - sub2 Wex W k i) / dt) j) ^ 2 * dx))

def WconvComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N)
    {W Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
      * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
      * dtDiff dt (sub2 Wex W) k j)

def WgamCEComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
      * dtDiff dt (sub2 Wex W) k j)
    + wMac M dx 0 * gamCEerr co k 0 Tex T Caex Ca * dtDiff dt (sub2 Wex W) k 0
    + wMac M dx M * gamCEerr co k M Tex T Caex Ca * dtDiff dt (sub2 Wex W) k M

def WrtComp {M : ℕ} (dx dt : ℝ) (RT : ℕ → ℝ) (RT0 RTM : ℝ)
    {W Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j * dtDiff dt (sub2 Wex W) k j)
    + wMac M dx 0 * RT0 * dtDiff dt (sub2 Wex W) k 0
    + wMac M dx M * RTM * dtDiff dt (sub2 Wex W) k M

/-- **`W` 行右端分解**：梯度时间项 + 非保守扩散项 + `Γ_ce` 项 + `RT` 项。 -/
theorem master_W_row_decomp {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT : ℕ → ℝ} {RT0 RTM : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hInt : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j)
    (hB0 : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
        = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
          + gamCEerr co k 0 Tex T Caex Ca + RT0)
    (hBM : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
        = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
          + gamCEerr co k M Tex T Caex Ca + RTM) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
        * dtDiff dt (sub2 Wex W) k j)
      + wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
          * dtDiff dt (sub2 Wex W) k 0
      + wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
          * dtDiff dt (sub2 Wex W) k M
      = WgradComp (dx := dx) (dt := dt) (co := co) (W := W) (Wex := Wex) k
        + WconvComp (dx := dx) (dt := dt) (co := co) (W := W) (Wex := Wex) k
        + WgamCEComp (dx := dx) (dt := dt) (co := co) (T := T) (Ca := Ca)
            (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        + WrtComp (M := M) (dx := dx) (dt := dt) (RT := RT) RT0 RTM
            (W := W) (Wex := Wex) k := by
  rw [master_W_row (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (RT := RT) (RT0 := RT0) (RTM := RTM) hdx hdt hM hInt hB0 hBM]
  unfold WgradComp WconvComp WgamCEComp WrtComp
  ring

/-! ### `T` 行右端的结构化分量 -/

def TgradComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Tex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (((∑ j ∈ Finset.range M, co.Ke k j
            * ((muT co nc k j + muT co nc k (j + 1)) / 2)
            * (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2 * dx)
        - (∑ j ∈ Finset.range M, co.Ke k j
            * ((muT co nc k j + muT co nc k (j + 1)) / 2)
            * (dxDiff dx (sub2 Tex T k) j) ^ 2 * dx)) / (2 * dt)
      + dt / 2 * (∑ j ∈ Finset.range M, co.Ke k j
          * ((muT co nc k j + muT co nc k (j + 1)) / 2)
          * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
      + (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
          * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
          * dxDiff dx (muT co nc k) j * dx))

def TconvComp {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {T Tex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j
      * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
        + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j)
      * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
    + wMac M dx 0
        * ((-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0)
        * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
    + wMac M dx M
        * ((-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
            * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
        * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)

def TgamCEComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca Tex Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j
      * (co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
          + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j)))
      * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
    + wMac M dx 0 * (co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca)
        * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
    + wMac M dx M * (co.lam k M * gamCEerr co k M Tex T Caex Ca)
        * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)

def TgamSComp {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {T Ca Tex Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j
      * (co.lam k j * gamSerr p nc co k j Tex T Caex Ca)
      * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
    + wMac M dx 0 * (co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca)
        * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
    + wMac M dx M * (co.lam k M * gamSerr p nc co k M Tex T Caex Ca)
        * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)

def TrobComp {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {T Tex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (1 / p.Rt0) * sub2 Tex T (k + 1) 0
      * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
    - (1 / RtM p) * sub2 Tex T (k + 1) M
      * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)

def TrtComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (RT : ℕ → ℝ) (RT0 RTM : ℝ) {T Tex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
      * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
    + wMac M dx 0 * RT0 * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
    + wMac M dx M * RTM * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)

/-- **`T` 行右端分解**：梯度时间项 + 对流项 + `Γ_ce` 项 + `Γ_s` 项 + Robin 项 + `RT` 项。 -/
theorem master_T_row_decomp {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT : ℕ → ℝ} {RT0 RTM : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hInt : ∀ j, 1 ≤ j → j ≤ M - 1 →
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
          + RT j)
    (hB0 : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
        = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
          + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
              - sub2 Tex T (k + 1) 0 / p.Rt0)
          + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
          + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
          + RT0)
    (hBM : co.Cv k M * dtDiff dt (sub2 Tex T) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
            * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
          + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
              - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
          + co.lam k M * gamCEerr co k M Tex T Caex Ca
          + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
          + RTM) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
      + wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
          * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
      + wMac M dx M * (co.Cv k M * dtDiff dt (sub2 Tex T) k M)
          * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
      = TgradComp (dx := dx) (dt := dt) (co := co) (nc := nc) (T := T) (Tex := Tex) k
        + TconvComp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Tex := Tex) k
        + TgamCEComp (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        + TgamSComp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        + TrobComp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Tex := Tex) k
        + TrtComp (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (RT := RT) RT0 RTM (T := T) (Tex := Tex) k := by
  rw [master_T_row (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k)
    (RT := RT) (RT0 := RT0) (RTM := RTM) hdx hdt hM hInt hB0 hBM]
  unfold TgradComp TconvComp TgamCEComp TgamSComp TrobComp TrtComp gamSerr
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-! ### `Ca` 行右端的结构化分量 -/

def CagradComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {Ca Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (((∑ j ∈ Finset.range M, co.D_half k j
            * ((muC co nc k j + muC co nc k (j + 1)) / 2)
            * (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2 * dx)
        - (∑ j ∈ Finset.range M, co.D_half k j
            * ((muC co nc k j + muC co nc k (j + 1)) / 2)
            * (dxDiff dx (sub2 Caex Ca k) j) ^ 2 * dx)) / (2 * dt)
      + dt / 2 * (∑ j ∈ Finset.range M, co.D_half k j
          * ((muC co nc k j + muC co nc k (j + 1)) / 2)
          * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
      + (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
          * dxDiff dx (muC co nc k) j * dx))

def CaconvComp {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {Ca Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j
      * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
        + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j)
      * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j)
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    + wMac M dx 0 * ((-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0)
        * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
    + wMac M dx M
        * ((-(co.epsH k (M - 1) * co.u k (M - 1)))
            * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
        * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)

def CagamCEComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca Tex Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
      * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    - wMac M dx 0 * gamCEerr co k 0 Tex T Caex Ca
        * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
    - wMac M dx M * gamCEerr co k M Tex T Caex Ca
        * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)

def CagamSComp {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {T Ca Tex Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamSerr p nc co k j Tex T Caex Ca
      * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    - wMac M dx 0 * gamSerr p nc co k 0 Tex T Caex Ca
        * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
    - wMac M dx M * gamSerr p nc co k M Tex T Caex Ca
        * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)

def CarobComp {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {Ca Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  - (1 / p.Rd0) * sub2 Caex Ca (k + 1) 0
      * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
    - (1 / RdM p) * sub2 Caex Ca (k + 1) M
      * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)

def CartComp {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (RT : ℕ → ℝ) (RT0 RTM : ℝ) {Ca Caex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
      * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    + wMac M dx 0 * RT0 * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
    + wMac M dx M * RTM * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)

/-- **`Ca` 行右端分解**：梯度时间项 + 对流/非保守扩散项 + `Γ_ce` 项 + `Γ_s` 项 + Robin 项 + `RT` 项。 -/
theorem master_Ca_row_decomp {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT : ℕ → ℝ} {RT0 RTM : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hInt : ∀ j, 1 ≤ j → j ≤ M - 1 →
      co.eps k j * dtDiff dt (sub2 Caex Ca) k j
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
          + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
          - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          - gamCEerr co k j Tex T Caex Ca
          - gamSerr p nc co k j Tex T Caex Ca
          + RT j)
    (hB0 : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
        = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
          - gamCEerr co k 0 Tex T Caex Ca
          - gamSerr p nc co k 0 Tex T Caex Ca
          + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              - sub2 Caex Ca (k + 1) 0 / p.Rd0)
          + RT0)
    (hBM : co.eps k M * dtDiff dt (sub2 Caex Ca) k M
        = (-(co.epsH k (M - 1) * co.u k (M - 1)))
            * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
          - gamCEerr co k M Tex T Caex Ca
          - gamSerr p nc co k M Tex T Caex Ca
          + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
              - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
          + RTM) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      + wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
          * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
      + wMac M dx M * (co.eps k M * dtDiff dt (sub2 Caex Ca) k M)
          * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
      = CagradComp (dx := dx) (dt := dt) (co := co) (nc := nc) (Ca := Ca) (Caex := Caex) k
        + CaconvComp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (Ca := Ca) (Caex := Caex) k
        + CagamCEComp (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        + CagamSComp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        + CarobComp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (Ca := Ca) (Caex := Caex) k
        + CartComp (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (RT := RT) RT0 RTM (Ca := Ca) (Caex := Caex) k := by
  rw [master_Ca_row (p := p) (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k)
    (RT := RT) (RT0 := RT0) (RTM := RTM) hdx hdt hM hInt hB0 hBM]
  unfold CagradComp CaconvComp CagamCEComp CagamSComp CarobComp CartComp
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-! ### `ip` 的线性性与 `Γ_s` / `Γ_ce` 分量的 `ip` 形式 -/

theorem ip_add_right {M : ℕ} {dx : ℝ} (f g h : Grid) :
    ip M dx f (fun j => g j + h j) = ip M dx f g + ip M dx f h := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ip_sub_right {M : ℕ} {dx : ℝ} (f g h : Grid) :
    ip M dx f (fun j => g j - h j) = ip M dx f g - ip M dx f h := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ip_mul_left_eq_mul_right {M : ℕ} {dx : ℝ} (c f g : Grid) :
    ip M dx (fun j => c j * f j) g = ip M dx f (fun j => c j * g j) := by
  unfold ip
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ip_mul_left_eq_mul_right_assoc {M : ℕ} {dx : ℝ} (c h f v : Grid) :
    ip M dx (fun j => c j * f j) (fun j => h j * v j)
      = ip M dx f (fun j => c j * h j * v j) := by
  unfold ip
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `T` 行 `Γ_s` 分量 = `ip (λ·Γ_s 误差) (μ_Tδ_te)`。 -/
theorem TgamSComp_eq_ip {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    TgamSComp p dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      = ip M dx (fun j => co.lam k j * gamSerr p nc co k j Tex T Caex Ca)
          (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
  unfold TgamSComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
        * (co.lam k j * gamSerr p nc co k j Tex T Caex Ca)
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))]
  ring

/-- `Ca` 行 `Γ_s` 分量 = `−ip (Γ_s 误差) (μ_Cδ_tξ)`。 -/
theorem CagamSComp_eq_ip {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    CagamSComp p dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      = - ip M dx (fun j => gamSerr p nc co k j Tex T Caex Ca)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  unfold CagamSComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
        * gamSerr p nc co k j Tex T Caex Ca
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))]
  ring

/-- `T` 行 + `Ca` 行的 `Γ_s` 分量合并成 `J₁` 的网格 `ip` 部分。 -/
theorem TgamS_add_CagamS_eq_ip {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    TgamSComp p dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      + CagamSComp p dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      = ip M dx (fun j => gamSerr p nc co k j Tex T Caex Ca)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  rw [TgamSComp_eq_ip (M := M) hM, CagamSComp_eq_ip (M := M) hM]
  rw [ip_mul_left_eq_mul_right_assoc (M := M) (dx := dx)
    (c := fun j => co.lam k j) (h := fun j => muT co nc k j)
    (f := fun j => gamSerr p nc co k j Tex T Caex Ca)
    (v := fun j => dtDiff dt (sub2 Tex T) k j)]
  rw [ip_sub_right (M := M) (dx := dx)
    (f := fun j => gamSerr p nc co k j Tex T Caex Ca)
    (g := fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    (h := fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)]
  ring

/-- `T` 行 + `Ca` 行 `Γ_s` 分量 = `J₁`（取 `tq=tR=0`、`GamSEx=gamSerr`、`GamS=0`）。 -/
theorem TgamS_add_CagamS_eq_J1 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    TgamSComp p dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      + CagamSComp p dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      = J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k 0 0
          (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0) := by
  rw [TgamS_add_CagamS_eq_ip (M := M) hM]
  rw [ip_sub_right (M := M) (dx := dx)
    (f := fun j => gamSerr p nc co k j Tex T Caex Ca)
    (g := fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    (h := fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)]
  rw [← ip_mul_left_eq_mul_right_assoc (M := M) (dx := dx)
    (c := fun j => co.lam k j) (h := fun j => muT co nc k j)
    (f := fun j => gamSerr p nc co k j Tex T Caex Ca)
    (v := fun j => dtDiff dt (sub2 Tex T) k j)]
  unfold J1
  simp

/-- `T` 行 `Γ_ce` 分量 = `ip (λ·Γ_ce 误差) (μ_Tδ_te)`。 -/
theorem TgamCEComp_eq_ip {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    TgamCEComp dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      = ip M dx (fun j => co.lam k j * gamCEerr co k j Tex T Caex Ca)
          (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
  unfold TgamCEComp gamCEerr ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
        * (co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
          + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j)))
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))]
  ring

/-- `Ca` 行 `Γ_ce` 分量 = `−ip (Γ_ce 误差) (μ_Cδ_tξ)`。 -/
theorem CagamCEComp_eq_ip {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    CagamCEComp dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      = - ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  unfold CagamCEComp gamCEerr ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
        * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
          + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))]
  ring

/-- `W` 行 `Γ_ce` 分量 = `ip (Γ_ce 误差) (δ_tζ)`。 -/
theorem WgamCEComp_eq_ip {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    WgamCEComp dx dt co (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k
      = ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => dtDiff dt (sub2 Wex W) k j) := by
  unfold WgamCEComp gamCEerr ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
        * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
          + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
        * dtDiff dt (sub2 Wex W) k j)]
  ring

/-- 三行 `Γ_ce` 分量合并 = `ip (Γ_ce 误差) (λμ_Tδ_te − μ_Cδ_tξ + δ_tζ)`。 -/
theorem gamCE_components_eq_ip {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    TgamCEComp dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      + CagamCEComp dx dt co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
      + WgamCEComp dx dt co (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
      = ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
            - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
            + dtDiff dt (sub2 Wex W) k j) := by
  rw [TgamCEComp_eq_ip (M := M) hM, CagamCEComp_eq_ip (M := M) hM,
    WgamCEComp_eq_ip (M := M) (nc := nc) hM]
  rw [ip_mul_left_eq_mul_right_assoc (M := M) (dx := dx)
    (c := fun j => co.lam k j) (h := fun j => muT co nc k j)
    (f := fun j => gamCEerr co k j Tex T Caex Ca)
    (v := fun j => dtDiff dt (sub2 Tex T) k j)]
  rw [ip_add_right (M := M) (dx := dx)
    (f := fun j => gamCEerr co k j Tex T Caex Ca)
    (g := fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
      - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    (h := fun j => dtDiff dt (sub2 Wex W) k j)]
  rw [ip_sub_right (M := M) (dx := dx)
    (f := fun j => gamCEerr co k j Tex T Caex Ca)
    (g := fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    (h := fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)]
  ring

/-! ### 梯度时间项与 `J₂` 的对应 -/

/-- 单个节点的离散时间差 + 乘积差商恒等式，求和后给出 `J₂` 的梯度项。 -/
theorem grad_comp_eq {M : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (w mu u v d : Grid) (hd : ∀ j, d j = (u j - v j) / dt) :
    - (((∑ j ∈ Finset.range M, w j * ((mu j + mu (j + 1)) / 2) * (dxDiff dx u j) ^ 2 * dx)
          - (∑ j ∈ Finset.range M, w j * ((mu j + mu (j + 1)) / 2) * (dxDiff dx v j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M,
            w j * ((mu j + mu (j + 1)) / 2) * (dxDiff dx d j) ^ 2 * dx)
        + (∑ j ∈ Finset.range M,
            w j * dxDiff dx u j * ((d j + d (j + 1)) / 2) * dxDiff dx mu j * dx))
      = - (∑ j ∈ Finset.range M,
          w j * dxDiff dx u j * dxDiff dx (fun i => mu i * d i) j * dx) := by
  have hdxD : ∀ j, dxDiff dx d j = (dxDiff dx u j - dxDiff dx v j) / dt := by
    intro j
    unfold dxDiff
    rw [hd (j + 1), hd j]
    field_simp
    ring
  have hprod : ∀ j, dxDiff dx (fun i => mu i * d i) j
      = ((mu j + mu (j + 1)) / 2) * dxDiff dx d j
        + ((d j + d (j + 1)) / 2) * dxDiff dx mu j := by
    intro j
    unfold dxDiff
    field_simp
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hprod j, hdxD j]
  field_simp
  ring

/-- `T` 行梯度时间分量 = `J₂` 的 `T` 梯度项。 -/
theorem TgradComp_eq {M N : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N) {T Tex : ℕ → ℕ → ℝ} {k : ℕ} :
    TgradComp dx dt co nc (T := T) (Tex := Tex) k
      = - (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
            * dxDiff dx (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j * dx) := by
  unfold TgradComp
  have hd : ∀ j, dtDiff dt (sub2 Tex T) k j
      = (sub2 Tex T (k + 1) j - sub2 Tex T k j) / dt := by
    intro j
    unfold dtDiff sub2
    ring
  exact grad_comp_eq (M := M) hdx hdt (fun j => co.Ke k j) (fun j => muT co nc k j)
    (sub2 Tex T (k + 1)) (sub2 Tex T k) (dtDiff dt (sub2 Tex T) k) hd

/-- `Ca` 行梯度时间分量 = `J₂` 的 `Ca` 梯度项。 -/
theorem CagradComp_eq {M N : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N) {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} :
    CagradComp dx dt co nc (Ca := Ca) (Caex := Caex) k
      = - (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * dxDiff dx (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j * dx) := by
  unfold CagradComp
  have hd : ∀ j, dtDiff dt (sub2 Caex Ca) k j
      = (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j) / dt := by
    intro j
    unfold dtDiff sub2
    ring
  exact grad_comp_eq (M := M) hdx hdt (fun j => co.D_half k j) (fun j => muC co nc k j)
    (sub2 Caex Ca (k + 1)) (sub2 Caex Ca k) (dtDiff dt (sub2 Caex Ca) k) hd

/-- `W` 行梯度时间分量 = `J₂` 的 `W` 梯度项。 -/
theorem WgradComp_eq {M N : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (co : DiscCoeffs M N) {W Wex : ℕ → ℕ → ℝ} {k : ℕ} :
    WgradComp dx dt co (W := W) (Wex := Wex) k
      = - (∑ j ∈ Finset.range M, co.Dw k j * dxDiff dx (sub2 Wex W (k + 1)) j
            * dxDiff dx (dtDiff dt (sub2 Wex W) k) j * dx) := by
  unfold WgradComp
  have h := grad_comp_eq (M := M) hdx hdt (fun j => co.Dw k j) (fun _ => (1 : ℝ))
    (sub2 Wex W (k + 1)) (sub2 Wex W k)
    (fun i => (sub2 Wex W (k + 1) i - sub2 Wex W k i) / dt) (fun _ => rfl)
  simpa [dxDiff, dtDiff] using h

/-- `T` 行 Robin 项 = `J₂` 的 `T` Robin 项。 -/
theorem TrobComp_eq {M N : ℕ} {p : Params} (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {T Tex : ℕ → ℕ → ℝ} {k : ℕ} :
    TrobComp p dx dt co nc (T := T) (Tex := Tex) k
      = - (muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0
        - (muT co nc k M / RtM p) * sub2 Tex T (k + 1) M
            * dtDiff dt (sub2 Tex T) k M := by
  unfold TrobComp
  field_simp

/-- `Ca` 行 Robin 项 = `J₂` 的 `Ca` Robin 项。 -/
theorem CarobComp_eq {M N : ℕ} {p : Params} (dx dt : ℝ) (co : DiscCoeffs M N)
    (nc : NewCoeffs M N) {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} :
    CarobComp p dx dt co nc (Ca := Ca) (Caex := Caex) k
      = - (muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0
            * dtDiff dt (sub2 Caex Ca) k 0
        - (muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M
            * dtDiff dt (sub2 Caex Ca) k M := by
  unfold CarobComp
  field_simp

/-- **梯度时间分量 + Robin 分量 = `J₂` 减去 `D_node − D_half` 修正项**。 -/
theorem grad_robin_components_eq_J2 {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hM : 1 ≤ M) :
    TgradComp dx dt co nc (T := T) (Tex := Tex) k
      + CagradComp dx dt co nc (Ca := Ca) (Caex := Caex) k
      + WgradComp dx dt co (W := W) (Wex := Wex) k
      + TrobComp p dx dt co nc (T := T) (Tex := Tex) k
      + CarobComp p dx dt co nc (Ca := Ca) (Caex := Caex) k
      = J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        - (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
        + (co.D_node k M - co.D_half k (M - 1))
            * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M := by
  rw [TgradComp_eq (M := M) hdx hdt, CagradComp_eq (M := M) hdx hdt,
    WgradComp_eq (M := M) hdx hdt,
    TrobComp_eq (M := M) (p := p) dx dt co nc (T := T) (Tex := Tex) (k := k),
    CarobComp_eq (M := M) (p := p) dx dt co nc (Ca := Ca) (Caex := Caex) (k := k)]
  rw [J2_eq (M := M) (dx := dx) (dt := dt) (p := p) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k) hdx hM]
  ring

/-! ### 对流项与 `J₃` 的对应 -/

/-- 对流组合恒等式：`fluxDiv(−A)e + e·divX(A) = −½(A_j δ_x e_j + A_{j−1} δ_x e_{j−1})`。 -/
theorem conv_factor {dx : ℝ} (hdx : dx ≠ 0) (A : ℕ → ℝ) (e : Grid) {j : ℕ} (hj : 1 ≤ j) :
    fluxDiv dx (fun i => -A i) e j + e j * divX dx A j
      = -(1 / 2) * (A j * dxDiff dx e j + A (j - 1) * dxDiff dx e (j - 1)) := by
  have h1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  unfold fluxDiv divX avg dxDiff
  simp only [h1]
  field_simp
  ring

/-- 对流项指标恒等式（边界 + 内点 → `j<M` 的平均测试）。 -/
theorem sum_Ico_conv_identity {M : ℕ} (hM : 1 ≤ M) (C v : ℕ → ℝ) :
    C 0 * v 0 + C (M - 1) * v M
      + (∑ j ∈ Finset.Ico 1 M, (C j + C (j - 1)) * v j)
      = ∑ j ∈ Finset.range M, C j * (v j + v (j + 1)) := by
  rw [sum_Ico_eq_range_succ hM (fun j => (C j + C (j - 1)) * v j)]
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hsum : (∑ i ∈ Finset.range (M - 1), (C (i + 1) + C (i + 1 - 1)) * v (i + 1))
      = (∑ i ∈ Finset.range (M - 1), C (i + 1) * v (i + 1))
        + (∑ i ∈ Finset.range (M - 1), C i * v (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : i + 1 - 1 = i := by omega
    rw [h]
    ring
  rw [hsum]
  have hR : (∑ j ∈ Finset.range M, C j * (v j + v (j + 1)))
      = (∑ j ∈ Finset.range M, C j * v j) + (∑ j ∈ Finset.range M, C j * v (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hR]
  have hL1 : (C 0 * v 0 + ∑ i ∈ Finset.range (M - 1), C (i + 1) * v (i + 1))
      = ∑ j ∈ Finset.range M, C j * v j := by
    have h := Finset.sum_range_succ' (fun j => C j * v j) (M - 1)
    rw [hM1] at h
    linarith [h]
  have hL2 : ((∑ i ∈ Finset.range (M - 1), C i * v (i + 1)) + C (M - 1) * v M)
      = ∑ j ∈ Finset.range M, C j * v (j + 1) := by
    have h := Finset.sum_range_succ (fun j => C j * v (j + 1)) (M - 1)
    rw [hM1] at h
    linarith [h]
  linarith [hL1, hL2]

/-- **一般对流分量**：内点 `fluxDiv(−A)+e·divX(A)`、两边界通量与 `dx·Σ A δ_x e·avg v` 的对应。 -/
theorem conv_comp_eq {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (hM : 1 ≤ M)
    (A : ℕ → ℝ) (e v : Grid) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (fluxDiv dx (fun i => -A i) e j + e j * divX dx A j) * v j)
      + wMac M dx 0 * ((-(A 0)) * dxDiff dx e 0) * v 0
      + wMac M dx M * ((-(A (M - 1))) * dxDiff dx e (M - 1)) * v M
      = dx * (∑ j ∈ Finset.range M, (-(A j)) * dxDiff dx e j * avg v j) := by
  set C : ℕ → ℝ := fun j => A j * dxDiff dx e j with hC
  have hInt : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (fluxDiv dx (fun i => -A i) e j + e j * divX dx A j) * v j)
      = ∑ j ∈ Finset.Ico 1 M, - (dx / 2) * ((C j + C (j - 1)) * v j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjM : j ≠ M := by have := hj.2; omega
    rw [wMac_eq (M := M) (dx := dx) hj1 hjM]
    rw [conv_factor (dx := dx) hdx A e hj1]
    rw [hC]
    ring
  have hB : wMac M dx 0 * ((-(A 0)) * dxDiff dx e 0) * v 0
        + wMac M dx M * ((-(A (M - 1))) * dxDiff dx e (M - 1)) * v M
      = - (dx / 2) * (C 0 * v 0 + C (M - 1) * v M) := by
    rw [wMac_zero M dx, wMac_last M dx, hC]
    ring
  have hsumneg : (∑ j ∈ Finset.Ico 1 M, - (dx / 2) * ((C j + C (j - 1)) * v j))
      = - (dx / 2) * (∑ j ∈ Finset.Ico 1 M, (C j + C (j - 1)) * v j) := by
    rw [Finset.mul_sum]
  have hid := sum_Ico_conv_identity (M := M) hM C v
  calc (∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (fluxDiv dx (fun i => -A i) e j + e j * divX dx A j) * v j)
        + wMac M dx 0 * ((-(A 0)) * dxDiff dx e 0) * v 0
        + wMac M dx M * ((-(A (M - 1))) * dxDiff dx e (M - 1)) * v M
      = ∑ j ∈ Finset.Ico 1 M, - (dx / 2) * ((C j + C (j - 1)) * v j)
          - (dx / 2) * (C 0 * v 0 + C (M - 1) * v M) := by
        linarith [hInt, hB]
    _ = - (dx / 2) * (C 0 * v 0 + C (M - 1) * v M
          + (∑ j ∈ Finset.Ico 1 M, (C j + C (j - 1)) * v j)) := by
        rw [hsumneg]
        ring
    _ = - (dx / 2) * (∑ j ∈ Finset.range M, C j * (v j + v (j + 1))) := by
        rw [hid]
    _ = dx * (∑ j ∈ Finset.range M, (-(A j)) * dxDiff dx e j * avg v j) := by
        conv_lhs => rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hC]
        unfold avg
        ring

theorem TconvComp_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    TconvComp p dx dt co nc (T := T) (Tex := Tex) k
      = dx * (∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) := by
  unfold TconvComp
  exact conv_comp_eq (M := M) hdx hM
    (fun j => co.epsH k j * co.u k j * p.Cva)
    (sub2 Tex T (k + 1)) (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)

theorem CaconvComp_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    CaconvComp p dx dt co nc (Ca := Ca) (Caex := Caex) k
      = dx * (∑ j ∈ Finset.range M,
            (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
              * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
        - dx * (∑ j ∈ Finset.Ico 1 M,
            divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
              * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  unfold CaconvComp
  have hconv := conv_comp_eq (M := M) hdx hM
    (fun j => co.epsH k j * co.u k j)
    (sub2 Caex Ca (k + 1)) (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
  have hdiff : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j)
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      = dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    rw [wMac_eq (M := M) (dx := dx) hj.1 (by omega)]
    ring
  linarith [hconv, hdiff]

theorem WconvComp_eq {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {W Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    WconvComp dx dt co (W := W) (Wex := Wex) k
      = - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j) := by
  unfold WconvComp
  have h : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
        * dtDiff dt (sub2 Wex W) k j)
      = dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    rw [wMac_eq (M := M) (dx := dx) hj.1 (by omega)]
    ring
  rw [h]
  ring

/-- **三行对流分量合并 = `J₃`**。 -/
theorem conv_components_eq_J3 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    TconvComp p dx dt co nc (T := T) (Tex := Tex) k
      + CaconvComp p dx dt co nc (Ca := Ca) (Caex := Caex) k
      + WconvComp dx dt co (W := W) (Wex := Wex) k
      = J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k := by
  rw [TconvComp_eq (M := M) (p := p) (T := T) (Tex := Tex) hdx hM,
    CaconvComp_eq (M := M) (p := p) (Ca := Ca) (Caex := Caex) hdx hM,
    WconvComp_eq (M := M) (W := W) (Wex := Wex) hdx hM]
  unfold J3
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-! ### Master tested inequality 的行误差方程包 -/

/-- 九条 `δ_t` 误差方程（`T`、`Ca`、`W` 的内点与两边界）。 -/
structure MasterErrorEqs (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (T Ca W Tex Caex Wex : ℕ → ℕ → ℝ) (k : ℕ)
    (RT_T RT_C RT_W : ℕ → ℝ)
    (RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ) : Prop where
  T_int : ∀ j, 1 ≤ j → j ≤ M - 1 →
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
        + RT_T j
  T_b0 : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            - sub2 Tex T (k + 1) 0 / p.Rt0)
        + co.lam k 0 * gamCEerr co k 0 Tex T Caex Ca
        + co.lam k 0 * gamSerr p nc co k 0 Tex T Caex Ca
        + RT0_T
  T_bM : co.Cv k M * dtDiff dt (sub2 Tex T) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
        + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
        + co.lam k M * gamCEerr co k M Tex T Caex Ca
        + co.lam k M * gamSerr p nc co k M Tex T Caex Ca
        + RTM_T
  Ca_int : ∀ j, 1 ≤ j → j ≤ M - 1 →
    co.eps k j * dtDiff dt (sub2 Caex Ca) k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
        + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
        - gamCEerr co k j Tex T Caex Ca
        - gamSerr p nc co k j Tex T Caex Ca
        + RT_C j
  Ca_b0 : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        - gamCEerr co k 0 Tex T Caex Ca
        - gamSerr p nc co k 0 Tex T Caex Ca
        + (2 / dx) * (co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - sub2 Caex Ca (k + 1) 0 / p.Rd0)
        + RT0_C
  Ca_bM : co.eps k M * dtDiff dt (sub2 Caex Ca) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        - gamCEerr co k M Tex T Caex Ca
        - gamSerr p nc co k M Tex T Caex Ca
        + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
            - co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
        + RTM_C
  W_int : ∀ j, 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
      = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
        + gamCEerr co k j Tex T Caex Ca + RT_W j
  W_b0 : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
        + gamCEerr co k 0 Tex T Caex Ca + RT0_W
  W_bM : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
        + gamCEerr co k M Tex T Caex Ca + RTM_W

/-- **Master tested inequality 的宏观恒等式**（`J₂` 带 `D_node−D_half` 修正、`J₁` 取网格部分）：
`storageMac = (J₂ − Dcorr) + J₃ + ip(Γ_ce err) + J₁网格 + 三行 RT 分量`。 -/
theorem master_macro_identity {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = (J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
          - (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
              * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
          + (co.D_node k M - co.D_half k (M - 1))
              * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
              * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
        + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j)
        + J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k 0 0
            (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
        + (TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
              (T := T) (Tex := Tex) k
          + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
              (Ca := Ca) (Caex := Caex) k
          + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
              (W := W) (Wex := Wex) k) := by
  have hT := master_T_row_decomp (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex)
    (k := k) (RT := RT_T) (RT0 := RT0_T) (RTM := RTM_T)
    hdx hdt hM hE.T_int hE.T_b0 hE.T_bM
  have hCa := master_Ca_row_decomp (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k)
    (RT := RT_C) (RT0 := RT0_C) (RTM := RTM_C)
    hdx hdt hM hE.Ca_int hE.Ca_b0 hE.Ca_bM
  have hW := master_W_row_decomp (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (k := k) (RT := RT_W) (RT0 := RT0_W) (RTM := RTM_W)
    hdx hdt hM hE.W_int hE.W_b0 hE.W_bM
  have hrow := storageMac_eq_of_rows (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) hM hT hCa hW
  rw [hrow]
  rw [← grad_robin_components_eq_J2 (M := M) (p := p) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
        (k := k) hdx.ne' hdt.ne' hM,
      ← conv_components_eq_J3 (M := M) (p := p) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
        (k := k) hdx.ne' hM,
      ← gamCE_components_eq_ip (M := M) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
        (k := k) hM,
      ← TgamS_add_CagamS_eq_J1 (M := M) (p := p) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) hM]
  ring

/-- **Master tested inequality（带预算假设的总装）**：
若 `RT` 与 `Γ_ce` 项及径向 LHS 满足论文的 `J₄`–`J₇` 预算，则
`storageMac + radLHS ≤ J₁+⋯+J₇`。 -/
theorem master_tested_of_budget {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
    {radLHS tq tR J4 J5 J6 J7 : ℝ}
    (hbudget : TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
          (W := W) (Wex := Wex) k
        + ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j)
        + radLHS
        ≤ (tq + tR) + J4 + J5 + J6 + J7
          + ((co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
                * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
            - (co.D_node k M - co.D_half k (M - 1))
                * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
                * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      + radLHS
      ≤ J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
            (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
        + J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J4 + J5 + J6 + J7 := by
  have hid := master_macro_identity (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) (RT_T := RT_T) (RT_C := RT_C) (RT_W := RT_W)
    (RT0_T := RT0_T) (RTM_T := RTM_T) (RT0_C := RT0_C) (RTM_C := RTM_C)
    (RT0_W := RT0_W) (RTM_W := RTM_W) hdx hdt hM hE
  have hJ1 : J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
        (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
      = (tq + tR)
        + J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k 0 0
            (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0) := by
    unfold J1
    ring
  linarith [hid, hbudget, hJ1]

/-! ### `D_node − D_half` 修正项与 `J₅` 分解 -/

/-- `J₂` 与宏观行方程之间的 `D_node − D_half` 边界修正项。 -/
def Dcorr {M N : ℕ} (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {Ca Caex : ℕ → ℕ → ℝ} (dx dt : ℝ) (k : ℕ) : ℝ :=
  (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
      * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
    - (co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
      * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M

/-- 若 `D_node = D_half`（两端点），则梯度+Robin 分量恰等于 `J₂`。 -/
theorem grad_robin_components_eq_J2_of_dnode {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hM : 1 ≤ M)
    (hD0 : co.D_node k 0 = co.D_half k 0)
    (hDM : co.D_node k M = co.D_half k (M - 1)) :
    TgradComp dx dt co nc (T := T) (Tex := Tex) k
      + CagradComp dx dt co nc (Ca := Ca) (Caex := Caex) k
      + WgradComp dx dt co (W := W) (Wex := Wex) k
      + TrobComp p dx dt co nc (T := T) (Tex := Tex) k
      + CarobComp p dx dt co nc (Ca := Ca) (Caex := Caex) k
      = J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k := by
  rw [grad_robin_components_eq_J2 (M := M) (p := p) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    hdx hdt hM]
  rw [hD0, hDM]
  ring

/-- `J₅` 中除切线项 `ip dGam v` 之外的其余项。 -/
def J5rest (p : Params) (dx dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ)
    (CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ) : ℝ :=
  ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        (fun j => dtDiff dt (sub2 Wex W) k j)
    + dx * (∑ j ∈ Finset.Ico 1 M,
        (R1 j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
          + R2 j * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
          + R3 j * dtDiff dt (sub2 Wex W) k j))

/-- `J₅ =` 切线项 `+` 其余项。 -/
theorem J5_eq_tangent_add_rest {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      = ip M dx dGam
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
            - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
            + dtDiff dt (sub2 Wex W) k j)
        + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 := by
  unfold J5 J5rest
  ring

/-- 取 `dGam = Γ_ce` 误差、其余系数误差与 `R` 项为零时，`J₅` 恰为切线 `ip`。 -/
theorem J5_tangent_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k (fun j => gamCEerr co k j Tex T Caex Ca)
        (fun j => co.Cv k j) (fun _ => 0) (fun j => co.eps k j) (fun _ => 0)
        (fun j => p.rho * (1 - co.eps k j)) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0)
      = ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
            - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
            + dtDiff dt (sub2 Wex W) k j) := by
  unfold J5
  simp [ip]

/-- **Master tested inequality 的时间求和**：若逐层误差方程与预算对 `k ≤ m`
成立，则逐层 master 不等式对 `k = 0,…,m` 求和。 -/
theorem master_tested_summed_of_budget {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : ∀ k ≤ m, MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      (RT_T k) (RT_C k) (RT_W k) (RT0_T k) (RTM_T k) (RT0_C k) (RTM_C k)
      (RT0_W k) (RTM_W k))
    {radLHS tq tR J4 J5 J6 J7 : ℕ → ℝ}
    (hbudget : ∀ k ≤ m,
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T k) (RT0_T k) (RTM_T k)
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C k) (RT0_C k) (RTM_C k)
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W k) (RT0_W k) (RTM_W k)
          (W := W) (Wex := Wex) k
        + ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j)
        + radLHS k
        ≤ (tq k + tR k) + J4 k + J5 k + J6 k + J7 k
          + ((co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
                * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
            - (co.D_node k M - co.D_half k (M - 1))
                * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
                * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)) :
    (∑ k ∈ Finset.range (m + 1), (storageMac (p := p) (dx := dx) (dt := dt)
          (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k + radLHS k))
      ≤ ∑ k ∈ Finset.range (m + 1),
          (J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k (tq k) (tR k)
              (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
            + J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
                (Wex := Wex) k
            + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
                (Wex := Wex) k
            + J4 k + J5 k + J6 k + J7 k) := by
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  exact master_tested_of_budget (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) (RT_T := RT_T k) (RT_C := RT_C k) (RT_W := RT_W k)
    (RT0_T := RT0_T k) (RTM_T := RTM_T k) (RT0_C := RT0_C k) (RTM_C := RTM_C k)
    (RT0_W := RT0_W k) (RTM_W := RTM_W k)
    hdx hdt hM (hE k hk') (radLHS := radLHS k) (tq := tq k) (tR := tR k)
    (J4 := J4 k) (J5 := J5 k) (J6 := J6 k) (J7 := J7 k) (hbudget k hk')

end FVMNew
