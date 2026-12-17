import FVMNew.GammaSLag

/-!
# Exact-coefficient 内部关系与 RT 分解（T 内点）

本文件开始 hbudget 的 exact-coefficient / RT 分解建模。对固定层 `k`，
`ExactInteriorData` 假设精确解 `Tex,Caex,Wex` 满足带精确系数
`CvE, epsE, epsHE, uE, KeE, DHalfE, DwE, GamE, dTGamE, HE, GamSExact`
的精确单元关系（残差 `R1,R2,R3`）。由“精确关系 − 数值格式”作差，
得到内点误差方程，其中 RT 由系数误差与截断余项显式给出。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 精确对流系数 `A = −ε_{1/2} u C_{v,a}`（半节点）。 -/
def exactA (p : Params) (epsHE uE : ℕ → ℝ) : ℕ → ℝ :=
  fun i => -(epsHE i * uE i * p.Cva)

/-- 精确水蒸气对流系数 `B = −ε_{1/2} u`（半节点）。 -/
def exactB (epsHE uE : ℕ → ℝ) : ℕ → ℝ :=
  fun i => -(epsHE i * uE i)

/-- 精确 `Γ_ce^{k+1}` 的全切线线性化值（`GamEx,dTGamEx,HEx` 取 `t_k` 值）。 -/
def exactGamCE (GamE dTGamE HE : ℕ → ℝ) (Tex Caex : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℝ :=
  fun j => GamE j + dTGamE j * (Tex (k + 1) j - Tex k j)
    + HE j * (Caex (k + 1) j - Caex k j)

/-- 固定层 `k` 的精确内部系数与精确单元关系（内点 `1 ≤ j ≤ M−1`）。 -/
structure ExactInteriorData (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (k : ℕ) where
  Tex : ℕ → ℕ → ℝ
  Caex : ℕ → ℕ → ℝ
  Wex : ℕ → ℕ → ℝ
  CvE : ℕ → ℝ
  epsE : ℕ → ℝ
  epsHE : ℕ → ℝ
  uE : ℕ → ℝ
  KeE : ℕ → ℝ
  DHalfE : ℕ → ℝ
  DwE : ℕ → ℝ
  GamE : ℕ → ℝ
  dTGamE : ℕ → ℝ
  HE : ℕ → ℝ
  GamSExact : ℕ → ℝ
  DnodeE : ℕ → ℝ
  R1 : ℕ → ℝ
  R2 : ℕ → ℝ
  R3 : ℕ → ℝ
  hT : ∀ j, 1 ≤ j → j ≤ M - 1 →
    CvE j * dtDiff dt Tex k j
      = fluxDiv dx (exactA p epsHE uE) (Tex (k + 1)) j
        + Tex (k + 1) j * divX dx (fun i => epsHE i * uE i * p.Cva) j
        + diffDiv dx KeE (Tex (k + 1)) j
        + co.lam k j * exactGamCE GamE dTGamE HE Tex Caex k j
        + co.lam k j * GamSExact j
        + R1 j
  hC : ∀ j, 1 ≤ j → j ≤ M - 1 →
    epsE j * dtDiff dt Caex k j
      = fluxDiv dx (exactB epsHE uE) (Caex (k + 1)) j
        + Caex (k + 1) j * divX dx (fun i => epsHE i * uE i) j
        + diffDiv dx DHalfE (Caex (k + 1)) j
        - divX dx DHalfE j * DeltaX dx (Caex (k + 1)) j
        - exactGamCE GamE dTGamE HE Tex Caex k j
        - GamSExact j
        + R2 j
  hW : ∀ j, 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - epsE j) * dtDiff dt Wex k j
      = diffDiv dx DwE (Wex (k + 1)) j
        - divX dx DwE j * DeltaX dx (Wex (k + 1)) j
        + exactGamCE GamE dTGamE HE Tex Caex k j
        + R3 j
  hTb0 : CvE 0 * dtDiff dt Tex k 0
    = exactA p epsHE uE 0 * dxDiff dx (Tex (k + 1)) 0
      + (2 / dx) * (KeE 0 * dxDiff dx (Tex (k + 1)) 0
          - (Tex (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
      + co.lam k 0 * exactGamCE GamE dTGamE HE Tex Caex k 0
      + co.lam k 0 * GamSExact 0
      + R1 0
  hTbM : CvE M * dtDiff dt Tex k M
    = exactA p epsHE uE (M - 1) * dxDiff dx (Tex (k + 1)) (M - 1)
      + (2 / dx) * ((co.Tenv (k + 1) - Tex (k + 1) M) / RtM p
          - KeE (M - 1) * dxDiff dx (Tex (k + 1)) (M - 1))
      + co.lam k M * exactGamCE GamE dTGamE HE Tex Caex k M
      + co.lam k M * GamSExact M
      + R1 M
  hCab0 : epsE 0 * dtDiff dt Caex k 0
    = exactB epsHE uE 0 * dxDiff dx (Caex (k + 1)) 0
      - exactGamCE GamE dTGamE HE Tex Caex k 0
      - GamSExact 0
      + (2 / dx) * (DnodeE 0 * dxDiff dx (Caex (k + 1)) 0
          - (Caex (k + 1) 0 - co.Cain (k + 1)) / p.Rd0)
      + R2 0
  hCabM : epsE M * dtDiff dt Caex k M
    = exactB epsHE uE (M - 1) * dxDiff dx (Caex (k + 1)) (M - 1)
      - exactGamCE GamE dTGamE HE Tex Caex k M
      - GamSExact M
      + (2 / dx) * ((co.Caenv (k + 1) - Caex (k + 1) M) / RdM p
          - DnodeE M * dxDiff dx (Caex (k + 1)) (M - 1))
      + R2 M
  hWb0 : p.rho * (1 - epsE 0) * dtDiff dt Wex k 0
    = (2 / dx) * DwE 0 * dxDiff dx (Wex (k + 1)) 0
      + exactGamCE GamE dTGamE HE Tex Caex k 0
      + R3 0
  hWbM : p.rho * (1 - epsE M) * dtDiff dt Wex k M
    = -(2 / dx) * DwE (M - 1) * dxDiff dx (Wex (k + 1)) (M - 1)
      + exactGamCE GamE dTGamE HE Tex Caex k M
      + R3 M

theorem fluxDiv_sub_left (dx : ℝ) (a b : ℕ → ℝ) (v : Grid) (j : ℕ) :
    fluxDiv dx (fun i => a i - b i) v j = fluxDiv dx a v j - fluxDiv dx b v j := by
  unfold fluxDiv
  ring

theorem divX_sub (dx : ℝ) (v w : ℕ → ℝ) (j : ℕ) :
    divX dx (fun i => v i - w i) j = divX dx v j - divX dx w j := by
  unfold divX
  ring

theorem diffDiv_sub_left (dx : ℝ) (K L : ℕ → ℝ) (v : Grid) (j : ℕ) :
    diffDiv dx (fun i => K i - L i) v j = diffDiv dx K v j - diffDiv dx L v j := by
  unfold diffDiv divX dxDiff
  ring

theorem DeltaX_sub (dx : ℝ) (v w : ℕ → ℝ) (j : ℕ) :
    DeltaX dx (fun i => v i - w i) j = DeltaX dx v j - DeltaX dx w j := by
  unfold DeltaX
  ring

theorem dxDiff_sub (dx : ℝ) (v w : ℕ → ℝ) (j : ℕ) :
    dxDiff dx (fun i => v i - w i) j = dxDiff dx v j - dxDiff dx w j := by
  unfold dxDiff
  ring

/-- T 内点误差方程与显式 `RT_T` 分解。 -/
theorem ExactInteriorData.error_T_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ} {j : ℕ} (hj0 : 1 ≤ j) (hjM : j ≤ M - 1)
    (hS : co.Cv k j * dtDiff dt T k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j
        + T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j
        + co.lam k j * gamCE co k j T Ca
        + co.lam k j * gamS p nc co k j T Ca) :
    co.Cv k j * dtDiff dt (sub2 h.Tex T) k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 h.Tex T (k + 1)) j
        + sub2 h.Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (sub2 h.Tex T (k + 1)) j
        + co.lam k j * dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca j
        + co.lam k j * dGamS p co nc k h.GamSExact h.Tex T h.Caex Ca j
        + (fluxDiv dx (exactA p h.epsHE h.uE) (h.Tex (k + 1)) j
            - fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (h.Tex (k + 1)) j
          + h.Tex (k + 1) j * divX dx (fun i => h.epsHE i * h.uE i * p.Cva) j
            - h.Tex (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
          + diffDiv dx h.KeE (h.Tex (k + 1)) j
            - diffDiv dx (fun i => co.Ke k i) (h.Tex (k + 1)) j
          + (co.Cv k j - h.CvE j) * dtDiff dt h.Tex k j
          + h.R1 j) := by
  have hEx := h.hT j hj0 hjM
  have hEx' : h.CvE j * dtDiff dt h.Tex k j
      = fluxDiv dx (exactA p h.epsHE h.uE) (h.Tex (k + 1)) j
        + h.Tex (k + 1) j * divX dx (fun i => h.epsHE i * h.uE i * p.Cva) j
        + diffDiv dx h.KeE (h.Tex (k + 1)) j
        + co.lam k j * exactGamCE h.GamE h.dTGamE h.HE h.Tex h.Caex k j
        + co.lam k j * h.GamSExact j + h.R1 j := by
    simpa [exactA] using hEx
  have hS' : co.Cv k j * dtDiff dt T k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j
        + T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j
        + co.lam k j * gamCE co k j T Ca
        + co.lam k j * gamS p nc co k j T Ca := by
    simpa using hS
  rw [dtDiff_sub2]
  have hflux := fluxDiv_sub dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
    (h.Tex (k + 1)) (T (k + 1)) j
  have hdiff := diffDiv_sub dx (fun i => co.Ke k i) (h.Tex (k + 1)) (T (k + 1)) j
  have hsub_e : sub2 h.Tex T (k + 1) = fun i => h.Tex (k + 1) i - T (k + 1) i := rfl
  have hflux' : fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
        (sub2 h.Tex T (k + 1)) j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (h.Tex (k + 1)) j
        - fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j := by
    rw [hsub_e]
    exact hflux
  have hdiff' : diffDiv dx (fun i => co.Ke k i) (sub2 h.Tex T (k + 1)) j
      = diffDiv dx (fun i => co.Ke k i) (h.Tex (k + 1)) j
        - diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j := by
    rw [hsub_e]
    exact hdiff
  rw [hflux', hdiff']
  simp only [dGamCE, dGamS, gamCE, gamSerr, gamSlag, gamS, exactGamCE, sub2,
    sC, sT, s0] at hEx' hS' ⊢
  linear_combination hEx' - hS'

/-- W 内点误差方程与显式 `RT_W` 分解。 -/
theorem ExactInteriorData.error_W_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ} {j : ℕ} (hj0 : 1 ≤ j) (hjM : j ≤ M - 1)
    (hS : p.rho * (1 - co.eps k j) * dtDiff dt W k j
      = diffDiv dx (fun i => co.Dw k i) (W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (W (k + 1)) j
        + gamCE co k j T Ca) :
    p.rho * (1 - co.eps k j) * dtDiff dt (sub2 h.Wex W) k j
      = diffDiv dx (fun i => co.Dw k i) (sub2 h.Wex W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 h.Wex W (k + 1)) j
        + dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca j
        + (diffDiv dx h.DwE (h.Wex (k + 1)) j
            - diffDiv dx (fun i => co.Dw k i) (h.Wex (k + 1)) j
          - divX dx h.DwE j * DeltaX dx (h.Wex (k + 1)) j
            + divX dx (fun i => co.Dw k i) j * DeltaX dx (h.Wex (k + 1)) j
          + p.rho * (h.epsE j - co.eps k j) * dtDiff dt h.Wex k j
          + h.R3 j) := by
  have hEx := h.hW j hj0 hjM
  have hS' : p.rho * (1 - co.eps k j) * dtDiff dt W k j
      = diffDiv dx (fun i => co.Dw k i) (W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (W (k + 1)) j
        + gamCE co k j T Ca := by
    simpa using hS
  rw [dtDiff_sub2]
  have hdiff := diffDiv_sub dx (fun i => co.Dw k i) (h.Wex (k + 1)) (W (k + 1)) j
  have hD := DeltaX_sub dx (h.Wex (k + 1)) (W (k + 1)) j
  have hsub_e : sub2 h.Wex W (k + 1) = fun i => h.Wex (k + 1) i - W (k + 1) i := rfl
  have hdiff' : diffDiv dx (fun i => co.Dw k i) (sub2 h.Wex W (k + 1)) j
      = diffDiv dx (fun i => co.Dw k i) (h.Wex (k + 1)) j
        - diffDiv dx (fun i => co.Dw k i) (W (k + 1)) j := by
    rw [hsub_e]
    exact hdiff
  have hD' : DeltaX dx (sub2 h.Wex W (k + 1)) j
      = DeltaX dx (h.Wex (k + 1)) j - DeltaX dx (W (k + 1)) j := by
    rw [hsub_e]
    exact hD
  rw [hdiff', hD']
  simp only [dGamCE, gamCE, exactGamCE, sub2] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- Ca 内点误差方程与显式 `RT_C` 分解。 -/
theorem ExactInteriorData.error_Ca_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ} {j : ℕ} (hj0 : 1 ≤ j) (hjM : j ≤ M - 1)
    (hS : co.eps k j * dtDiff dt Ca k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (Ca (k + 1)) j
        + Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (Ca (k + 1)) j
        - gamCE co k j T Ca
        - gamS p nc co k j T Ca) :
    co.eps k j * dtDiff dt (sub2 h.Caex Ca) k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 h.Caex Ca (k + 1)) j
        + sub2 h.Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (sub2 h.Caex Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 h.Caex Ca (k + 1)) j
        - dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca j
        - dGamS p co nc k h.GamSExact h.Tex T h.Caex Ca j
        + (fluxDiv dx (exactB h.epsHE h.uE) (h.Caex (k + 1)) j
            - fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (h.Caex (k + 1)) j
          + h.Caex (k + 1) j * divX dx (fun i => h.epsHE i * h.uE i) j
            - h.Caex (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx h.DHalfE (h.Caex (k + 1)) j
            - diffDiv dx (fun i => co.D_half k i) (h.Caex (k + 1)) j
          - divX dx h.DHalfE j * DeltaX dx (h.Caex (k + 1)) j
            + divX dx (fun i => co.D_half k i) j * DeltaX dx (h.Caex (k + 1)) j
          + (co.eps k j - h.epsE j) * dtDiff dt h.Caex k j
          + h.R2 j) := by
  have hEx := h.hC j hj0 hjM
  have hS' : co.eps k j * dtDiff dt Ca k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (Ca (k + 1)) j
        + Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (Ca (k + 1)) j
        - gamCE co k j T Ca
        - gamS p nc co k j T Ca := by
    simpa using hS
  rw [dtDiff_sub2]
  have hflux := fluxDiv_sub dx (fun i => -(co.epsH k i * co.u k i))
    (h.Caex (k + 1)) (Ca (k + 1)) j
  have hdiff := diffDiv_sub dx (fun i => co.D_half k i) (h.Caex (k + 1)) (Ca (k + 1)) j
  have hD := DeltaX_sub dx (h.Caex (k + 1)) (Ca (k + 1)) j
  have hsub_e : sub2 h.Caex Ca (k + 1) = fun i => h.Caex (k + 1) i - Ca (k + 1) i := rfl
  have hflux' : fluxDiv dx (fun i => -(co.epsH k i * co.u k i))
        (sub2 h.Caex Ca (k + 1)) j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (h.Caex (k + 1)) j
        - fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (Ca (k + 1)) j := by
    rw [hsub_e]
    exact hflux
  have hdiff' : diffDiv dx (fun i => co.D_half k i) (sub2 h.Caex Ca (k + 1)) j
      = diffDiv dx (fun i => co.D_half k i) (h.Caex (k + 1)) j
        - diffDiv dx (fun i => co.D_half k i) (Ca (k + 1)) j := by
    rw [hsub_e]
    exact hdiff
  have hD' : DeltaX dx (sub2 h.Caex Ca (k + 1)) j
      = DeltaX dx (h.Caex (k + 1)) j - DeltaX dx (Ca (k + 1)) j := by
    rw [hsub_e]
    exact hD
  rw [hflux', hdiff', hD']
  simp only [dGamCE, dGamS, gamCE, gamSerr, gamSlag, gamS, exactGamCE, sub2,
    sC, sT, s0] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- T 左边界 `T_b0` 误差方程与显式 `RT0_T` 分解。 -/
theorem ExactInteriorData.error_T_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ}
    (hS : co.Cv k 0 * dtDiff dt T k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (T (k + 1)) 0
            - (T (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * gamCE co k 0 T Ca
        + co.lam k 0 * gamS p nc co k 0 T Ca) :
    co.Cv k 0 * dtDiff dt (sub2 h.Tex T) k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 h.Tex T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 h.Tex T (k + 1)) 0
            - sub2 h.Tex T (k + 1) 0 / p.Rt0)
        + co.lam k 0 * dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca 0
        + co.lam k 0 * dGamS p co nc k h.GamSExact h.Tex T h.Caex Ca 0
        + ((exactA p h.epsHE h.uE 0
              - (-(co.epsH k 0 * co.u k 0 * p.Cva))) * dxDiff dx (h.Tex (k + 1)) 0
          + (2 / dx) * (h.KeE 0 - co.Ke k 0) * dxDiff dx (h.Tex (k + 1)) 0
          + (co.Cv k 0 - h.CvE 0) * dtDiff dt h.Tex k 0
          + h.R1 0) := by
  have hEx := h.hTb0
  have hS' : co.Cv k 0 * dtDiff dt T k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (T (k + 1)) 0
            - (T (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * gamCE co k 0 T Ca
        + co.lam k 0 * gamS p nc co k 0 T Ca := by
    simpa using hS
  have hdx : dxDiff dx (sub2 h.Tex T (k + 1)) 0
      = dxDiff dx (h.Tex (k + 1)) 0 - dxDiff dx (T (k + 1)) 0 := by
    have hsub : sub2 h.Tex T (k + 1) = fun i => h.Tex (k + 1) i - T (k + 1) i := rfl
    rw [hsub]
    exact dxDiff_sub dx (h.Tex (k + 1)) (T (k + 1)) 0
  rw [dtDiff_sub2, hdx]
  simp only [dGamCE, dGamS, gamCE, gamSerr, gamSlag, gamS, exactGamCE, sub2,
    sC, sT, s0] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- T 右边界 `T_bM` 误差方程与显式 `RTM_T` 分解。 -/
theorem ExactInteriorData.error_T_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ}
    (hS : co.Cv k M * dtDiff dt T k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (T (k + 1)) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (T (k + 1)) (M - 1))
        + co.lam k M * gamCE co k M T Ca
        + co.lam k M * gamS p nc co k M T Ca) :
    co.Cv k M * dtDiff dt (sub2 h.Tex T) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (sub2 h.Tex T (k + 1)) (M - 1)
        + (2 / dx) * ((-sub2 h.Tex T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (sub2 h.Tex T (k + 1)) (M - 1))
        + co.lam k M * dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca M
        + co.lam k M * dGamS p co nc k h.GamSExact h.Tex T h.Caex Ca M
        + ((exactA p h.epsHE h.uE (M - 1)
              - (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva)))
              * dxDiff dx (h.Tex (k + 1)) (M - 1)
          - (2 / dx) * (h.KeE (M - 1) - co.Ke k (M - 1))
              * dxDiff dx (h.Tex (k + 1)) (M - 1)
          + (co.Cv k M - h.CvE M) * dtDiff dt h.Tex k M
          + h.R1 M) := by
  have hEx := h.hTbM
  have hS' : co.Cv k M * dtDiff dt T k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (T (k + 1)) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (T (k + 1)) (M - 1))
        + co.lam k M * gamCE co k M T Ca
        + co.lam k M * gamS p nc co k M T Ca := by
    simpa using hS
  have hdx : dxDiff dx (sub2 h.Tex T (k + 1)) (M - 1)
      = dxDiff dx (h.Tex (k + 1)) (M - 1) - dxDiff dx (T (k + 1)) (M - 1) := by
    have hsub : sub2 h.Tex T (k + 1) = fun i => h.Tex (k + 1) i - T (k + 1) i := rfl
    rw [hsub]
    exact dxDiff_sub dx (h.Tex (k + 1)) (T (k + 1)) (M - 1)
  rw [dtDiff_sub2, hdx]
  simp only [dGamCE, dGamS, gamCE, gamSerr, gamSlag, gamS, exactGamCE, sub2,
    sC, sT, s0] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- Ca 左边界 `Ca_b0` 误差方程与显式 `RT0_C` 分解。 -/
theorem ExactInteriorData.error_Ca_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ}
    (hS : co.eps k 0 * dtDiff dt Ca k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (Ca (k + 1)) 0
        - gamCE co k 0 T Ca
        - gamS p nc co k 0 T Ca
        + (2 / dx) * (co.D_node k 0 * dxDiff dx (Ca (k + 1)) 0
            - (Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0)) :
    co.eps k 0 * dtDiff dt (sub2 h.Caex Ca) k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 h.Caex Ca (k + 1)) 0
        - dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca 0
        - dGamS p co nc k h.GamSExact h.Tex T h.Caex Ca 0
        + (2 / dx) * (co.D_node k 0 * dxDiff dx (sub2 h.Caex Ca (k + 1)) 0
            - sub2 h.Caex Ca (k + 1) 0 / p.Rd0)
        + ((exactB h.epsHE h.uE 0 - (-(co.epsH k 0 * co.u k 0)))
              * dxDiff dx (h.Caex (k + 1)) 0
          + (2 / dx) * (h.DnodeE 0 - co.D_node k 0)
              * dxDiff dx (h.Caex (k + 1)) 0
          + (co.eps k 0 - h.epsE 0) * dtDiff dt h.Caex k 0
          + h.R2 0) := by
  have hEx := h.hCab0
  have hS' : co.eps k 0 * dtDiff dt Ca k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (Ca (k + 1)) 0
        - gamCE co k 0 T Ca
        - gamS p nc co k 0 T Ca
        + (2 / dx) * (co.D_node k 0 * dxDiff dx (Ca (k + 1)) 0
            - (Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0) := by
    simpa using hS
  have hdx : dxDiff dx (sub2 h.Caex Ca (k + 1)) 0
      = dxDiff dx (h.Caex (k + 1)) 0 - dxDiff dx (Ca (k + 1)) 0 := by
    have hsub : sub2 h.Caex Ca (k + 1) = fun i => h.Caex (k + 1) i - Ca (k + 1) i := rfl
    rw [hsub]
    exact dxDiff_sub dx (h.Caex (k + 1)) (Ca (k + 1)) 0
  rw [dtDiff_sub2, hdx]
  simp only [dGamCE, dGamS, gamCE, gamSerr, gamSlag, gamS, exactGamCE, sub2,
    sC, sT, s0] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- Ca 右边界 `Ca_bM` 误差方程与显式 `RTM_C` 分解。 -/
theorem ExactInteriorData.error_Ca_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ}
    (hS : co.eps k M * dtDiff dt Ca k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (Ca (k + 1)) (M - 1)
        - gamCE co k M T Ca
        - gamS p nc co k M T Ca
        + (2 / dx) * ((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p
            - co.D_node k M * dxDiff dx (Ca (k + 1)) (M - 1))) :
    co.eps k M * dtDiff dt (sub2 h.Caex Ca) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (sub2 h.Caex Ca (k + 1)) (M - 1)
        - dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca M
        - dGamS p co nc k h.GamSExact h.Tex T h.Caex Ca M
        + (2 / dx) * ((-sub2 h.Caex Ca (k + 1) M) / RdM p
            - co.D_node k M * dxDiff dx (sub2 h.Caex Ca (k + 1)) (M - 1))
        + ((exactB h.epsHE h.uE (M - 1)
              - (-(co.epsH k (M - 1) * co.u k (M - 1))))
              * dxDiff dx (h.Caex (k + 1)) (M - 1)
          - (2 / dx) * (h.DnodeE M - co.D_node k M)
              * dxDiff dx (h.Caex (k + 1)) (M - 1)
          + (co.eps k M - h.epsE M) * dtDiff dt h.Caex k M
          + h.R2 M) := by
  have hEx := h.hCabM
  have hS' : co.eps k M * dtDiff dt Ca k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (Ca (k + 1)) (M - 1)
        - gamCE co k M T Ca
        - gamS p nc co k M T Ca
        + (2 / dx) * ((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p
            - co.D_node k M * dxDiff dx (Ca (k + 1)) (M - 1)) := by
    simpa using hS
  have hdx : dxDiff dx (sub2 h.Caex Ca (k + 1)) (M - 1)
      = dxDiff dx (h.Caex (k + 1)) (M - 1) - dxDiff dx (Ca (k + 1)) (M - 1) := by
    have hsub : sub2 h.Caex Ca (k + 1) = fun i => h.Caex (k + 1) i - Ca (k + 1) i := rfl
    rw [hsub]
    exact dxDiff_sub dx (h.Caex (k + 1)) (Ca (k + 1)) (M - 1)
  rw [dtDiff_sub2, hdx]
  simp only [dGamCE, dGamS, gamCE, gamSerr, gamSlag, gamS, exactGamCE, sub2,
    sC, sT, s0] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- W 左边界 `W_b0` 误差方程与显式 `RT0_W` 分解。 -/
theorem ExactInteriorData.error_W_b0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ}
    (hS : p.rho * (1 - co.eps k 0) * dtDiff dt W k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (W (k + 1)) 0
        + gamCE co k 0 T Ca) :
    p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 h.Wex W) k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 h.Wex W (k + 1)) 0
        + dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca 0
        + ((2 / dx) * (h.DwE 0 - co.Dw k 0) * dxDiff dx (h.Wex (k + 1)) 0
          + p.rho * (h.epsE 0 - co.eps k 0) * dtDiff dt h.Wex k 0
          + h.R3 0) := by
  have hEx := h.hWb0
  have hS' : p.rho * (1 - co.eps k 0) * dtDiff dt W k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (W (k + 1)) 0
        + gamCE co k 0 T Ca := by
    simpa using hS
  have hdx : dxDiff dx (sub2 h.Wex W (k + 1)) 0
      = dxDiff dx (h.Wex (k + 1)) 0 - dxDiff dx (W (k + 1)) 0 := by
    have hsub : sub2 h.Wex W (k + 1) = fun i => h.Wex (k + 1) i - W (k + 1) i := rfl
    rw [hsub]
    exact dxDiff_sub dx (h.Wex (k + 1)) (W (k + 1)) 0
  rw [dtDiff_sub2, hdx]
  simp only [dGamCE, gamCE, exactGamCE, sub2] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- W 右边界 `W_bM` 误差方程与显式 `RTM_W` 分解。 -/
theorem ExactInteriorData.error_W_bM {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    {T Ca W : ℕ → ℕ → ℝ}
    (hS : p.rho * (1 - co.eps k M) * dtDiff dt W k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (W (k + 1)) (M - 1)
        + gamCE co k M T Ca) :
    p.rho * (1 - co.eps k M) * dtDiff dt (sub2 h.Wex W) k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 h.Wex W (k + 1)) (M - 1)
        + dGamCE co k h.GamE h.dTGamE h.HE h.Tex T h.Caex Ca M
        + (-(2 / dx) * (h.DwE (M - 1) - co.Dw k (M - 1))
              * dxDiff dx (h.Wex (k + 1)) (M - 1)
          + p.rho * (h.epsE M - co.eps k M) * dtDiff dt h.Wex k M
          + h.R3 M) := by
  have hEx := h.hWbM
  have hS' : p.rho * (1 - co.eps k M) * dtDiff dt W k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (W (k + 1)) (M - 1)
        + gamCE co k M T Ca := by
    simpa using hS
  have hdx : dxDiff dx (sub2 h.Wex W (k + 1)) (M - 1)
      = dxDiff dx (h.Wex (k + 1)) (M - 1) - dxDiff dx (W (k + 1)) (M - 1) := by
    have hsub : sub2 h.Wex W (k + 1) = fun i => h.Wex (k + 1) i - W (k + 1) i := rfl
    rw [hsub]
    exact dxDiff_sub dx (h.Wex (k + 1)) (W (k + 1)) (M - 1)
  rw [dtDiff_sub2, hdx]
  simp only [dGamCE, gamCE, exactGamCE, sub2] at hEx hS' ⊢
  linear_combination hEx - hS'

/-- 由精确关系导出的 T 内点 `RT_T` 序列。 -/
def exactRT_T {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => fluxDiv dx (exactA p h.epsHE h.uE) (h.Tex (k + 1)) j
    - fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (h.Tex (k + 1)) j
    + h.Tex (k + 1) j * divX dx (fun i => h.epsHE i * h.uE i * p.Cva) j
    - h.Tex (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
    + diffDiv dx h.KeE (h.Tex (k + 1)) j
    - diffDiv dx (fun i => co.Ke k i) (h.Tex (k + 1)) j
    + (co.Cv k j - h.CvE j) * dtDiff dt h.Tex k j
    + h.R1 j

/-- 由精确关系导出的 Ca 内点 `RT_C` 序列。 -/
def exactRT_C {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => fluxDiv dx (exactB h.epsHE h.uE) (h.Caex (k + 1)) j
    - fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (h.Caex (k + 1)) j
    + h.Caex (k + 1) j * divX dx (fun i => h.epsHE i * h.uE i) j
    - h.Caex (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
    + diffDiv dx h.DHalfE (h.Caex (k + 1)) j
    - diffDiv dx (fun i => co.D_half k i) (h.Caex (k + 1)) j
    - divX dx h.DHalfE j * DeltaX dx (h.Caex (k + 1)) j
    + divX dx (fun i => co.D_half k i) j * DeltaX dx (h.Caex (k + 1)) j
    + (co.eps k j - h.epsE j) * dtDiff dt h.Caex k j
    + h.R2 j

/-- 由精确关系导出的 W 内点 `RT_W` 序列。 -/
def exactRT_W {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => diffDiv dx h.DwE (h.Wex (k + 1)) j
    - diffDiv dx (fun i => co.Dw k i) (h.Wex (k + 1)) j
    - divX dx h.DwE j * DeltaX dx (h.Wex (k + 1)) j
    + divX dx (fun i => co.Dw k i) j * DeltaX dx (h.Wex (k + 1)) j
    + p.rho * (h.epsE j - co.eps k j) * dtDiff dt h.Wex k j
    + h.R3 j

def exactRT0_T {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (exactA p h.epsHE h.uE 0 - (-(co.epsH k 0 * co.u k 0 * p.Cva)))
      * dxDiff dx (h.Tex (k + 1)) 0
    + (2 / dx) * (h.KeE 0 - co.Ke k 0) * dxDiff dx (h.Tex (k + 1)) 0
    + (co.Cv k 0 - h.CvE 0) * dtDiff dt h.Tex k 0
    + h.R1 0

def exactRTM_T {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (exactA p h.epsHE h.uE (M - 1)
      - (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva)))
      * dxDiff dx (h.Tex (k + 1)) (M - 1)
    - (2 / dx) * (h.KeE (M - 1) - co.Ke k (M - 1))
        * dxDiff dx (h.Tex (k + 1)) (M - 1)
    + (co.Cv k M - h.CvE M) * dtDiff dt h.Tex k M
    + h.R1 M

def exactRT0_C {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (exactB h.epsHE h.uE 0 - (-(co.epsH k 0 * co.u k 0)))
      * dxDiff dx (h.Caex (k + 1)) 0
    + (2 / dx) * (h.DnodeE 0 - co.D_node k 0) * dxDiff dx (h.Caex (k + 1)) 0
    + (co.eps k 0 - h.epsE 0) * dtDiff dt h.Caex k 0
    + h.R2 0

def exactRTM_C {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (exactB h.epsHE h.uE (M - 1) - (-(co.epsH k (M - 1) * co.u k (M - 1))))
      * dxDiff dx (h.Caex (k + 1)) (M - 1)
    - (2 / dx) * (h.DnodeE M - co.D_node k M)
        * dxDiff dx (h.Caex (k + 1)) (M - 1)
    + (co.eps k M - h.epsE M) * dtDiff dt h.Caex k M
    + h.R2 M

def exactRT0_W {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (2 / dx) * (h.DwE 0 - co.Dw k 0) * dxDiff dx (h.Wex (k + 1)) 0
    + p.rho * (h.epsE 0 - co.eps k 0) * dtDiff dt h.Wex k 0
    + h.R3 0

def exactRTM_W {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  -(2 / dx) * (h.DwE (M - 1) - co.Dw k (M - 1))
      * dxDiff dx (h.Wex (k + 1)) (M - 1)
    + p.rho * (h.epsE M - co.eps k M) * dtDiff dt h.Wex k M
    + h.R3 M

/-- 九条精确误差方程组装成论文原样 `MasterErrorEqsFull`（RT 显式给出）。 -/
theorem masterErrorEqsFull_of_exactInterior {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k)
    (hs : CoupledSchemeNew p M N dx dt co nc T Ca W)
    (hk : k < N) :
    MasterErrorEqsFull p M N dx dt co nc T Ca W h.Tex h.Caex h.Wex k
      h.GamE h.dTGamE h.HE h.GamSExact
      (exactRT_T h) (exactRT_C h) (exactRT_W h)
      (exactRT0_T h) (exactRTM_T h) (exactRT0_C h) (exactRTM_C h)
      (exactRT0_W h) (exactRTM_W h) := by
  refine
    { T_int := ?_
      T_b0 := ?_
      T_bM := ?_
      Ca_int := ?_
      Ca_b0 := ?_
      Ca_bM := ?_
      W_int := ?_
      W_b0 := ?_
      W_bM := ?_ }
  · intro j hj0 hjM
    have hf : (fun i => -(co.epsH k i * co.u k i * p.Cva))
        = fun i => -(p.Cva * co.epsH k i * co.u k i) := by
      funext i
      ring
    have hd : (fun i => co.epsH k i * co.u k i * p.Cva)
        = fun i => p.Cva * co.epsH k i * co.u k i := by
      funext i
      ring
    simpa only [exactRT_T, hf, hd] using
      h.error_T_int (nc := nc) (T := T) (Ca := Ca) (W := W) hj0 hjM
        (hs.T_int k j hk hj0 hjM)
  · simpa only [exactRT0_T] using
      h.error_T_b0 (nc := nc) (T := T) (Ca := Ca) (W := W) (hs.T_b0 k hk)
  · simpa only [exactRTM_T] using
      h.error_T_bM (nc := nc) (T := T) (Ca := Ca) (W := W) (hs.T_bM k hk)
  · intro j hj0 hjM
    simpa only [exactRT_C] using
      h.error_Ca_int (nc := nc) (T := T) (Ca := Ca) (W := W) hj0 hjM
        (hs.Ca_int k j hk hj0 hjM)
  · simpa only [exactRT0_C] using
      h.error_Ca_b0 (nc := nc) (T := T) (Ca := Ca) (W := W) (hs.Ca_b0 k hk)
  · simpa only [exactRTM_C] using
      h.error_Ca_bM (nc := nc) (T := T) (Ca := Ca) (W := W) (hs.Ca_bM k hk)
  · intro j hj0 hjM
    simpa only [exactRT_W] using
      h.error_W_int (nc := nc) (T := T) (Ca := Ca) (W := W) hj0 hjM
        (hs.W_int k j hk hj0 hjM)
  · simpa only [exactRT0_W] using
      h.error_W_b0 (nc := nc) (T := T) (Ca := Ca) (W := W) (hs.W_b0 k hk)
  · simpa only [exactRTM_W] using
      h.error_W_bM (nc := nc) (T := T) (Ca := Ca) (W := W) (hs.W_bM k hk)

end FVMNew
