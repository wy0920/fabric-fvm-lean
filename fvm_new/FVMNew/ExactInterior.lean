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

end FVMNew
