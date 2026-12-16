import FVMNew.JDefs

/-!
# 第 3 步：master tested inequality 的宏观储存项

tex 748–757（`eq:master_tested`）的左端：

`⟨C_v^k δ_t e^{k+1/2}, μ_T^k δ_t e^{k+1/2}⟩
 + ⟨ε^k δ_t ξ^{k+1/2}, μ_C^k δ_t ξ^{k+1/2}⟩
 + ⟨ρ_s^k δ_t ζ^{k+1/2}, δ_t ζ^{k+1/2}⟩ + (径向两项) ≤ Σ_{r=1}^7 J_r^k`。

本文件定义宏观三项 `storageMac`，并把 `ip`（= `Σ_{j=0}^M wMac_j f_j g_j`）按
`{0} ∪ Ico 1 M ∪ {M}` 拆成内点和两端，从而与 `tested_*_dt`（内点 `Ico` 和、边界单点）对接。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `Σ_{j∈range (M+1)} f j = f 0 + Σ_{j∈Ico 1 M} f j + f M`（`1 ≤ M`）。 -/
theorem sum_range_eq_zero_Ico_last {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (M + 1), f j) = f 0 + (∑ j ∈ Finset.Ico 1 M, f j) + f M := by
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [Finset.sum_range_succ f M, hrange, Finset.sum_insert (by simp)]

/-- master tested inequality 的宏观储存项（tex 750–752）。 -/
def storageMac {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  ip M dx (fun j => co.Cv k j * dtDiff dt (sub2 Tex T) k j)
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    + ip M dx (fun j => co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    + ip M dx (fun j => p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
      (fun j => dtDiff dt (sub2 Wex W) k j)

/-- **储存项按内点 + 两端拆分**。 -/
theorem storageMac_split {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          + ∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          + ∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
            * dtDiff dt (sub2 Wex W) k j)
        + (wMac M dx 0 * (co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0)
              * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
            + wMac M dx 0 * (co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0)
              * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
            + wMac M dx 0 * (p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0)
              * dtDiff dt (sub2 Wex W) k 0)
        + (wMac M dx M * (co.Cv k M * dtDiff dt (sub2 Tex T) k M)
              * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
            + wMac M dx M * (co.eps k M * dtDiff dt (sub2 Caex Ca) k M)
              * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
            + wMac M dx M * (p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M)
              * dtDiff dt (sub2 Wex W) k M) := by
  unfold storageMac ip
  rw [sum_range_eq_zero_Ico_last hM, sum_range_eq_zero_Ico_last hM, sum_range_eq_zero_Ico_last hM]
  ring

/-- **`eq:lhs_storage` 的宏观储存项下界**：
`c₀(‖δ_te‖²+‖δ_tξ‖²+‖δ_tζ‖²) ≤ storageMac`（`c₀ ≤ C_min μ_{T,min}`、`c₀ ≤ ε_min μ_{C,min}`、
`c₀ ≤ ρ(1−ε₀)`）。 -/
theorem storageMac_ge {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {Cmin muTmin epsMin muCmin eps0 c0 : ℝ}
    (hdx : 0 < dx)
    (hCmin : 0 ≤ Cmin) (hmuTmin : 0 ≤ muTmin)
    (hepsMin : 0 ≤ epsMin) (hmuCmin : 0 ≤ muCmin)
    (hrho : 0 ≤ p.rho) (heps0 : eps0 < 1) (hc0 : 0 ≤ c0)
    (hc0T : c0 ≤ Cmin * muTmin) (hc0C : c0 ≤ epsMin * muCmin)
    (hc0W : c0 ≤ p.rho * (1 - eps0))
    (hCv : ∀ j, Cmin ≤ co.Cv k j)
    (hmuT : ∀ j, muTmin ≤ muT co nc k j)
    (heps : ∀ j, epsMin ≤ co.eps k j)
    (hmuC : ∀ j, muCmin ≤ muC co nc k j)
    (hWeps : ∀ j, co.eps k j ≤ eps0) :
    c0 * (l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k))
      ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
          (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k := by
  unfold storageMac ip l2sq
  have hw : ∀ j, 0 ≤ wMac M dx j := fun j => le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have hTterm : ∀ j, c0 * (wMac M dx j * (dtDiff dt (sub2 Tex T) k j) ^ 2)
      ≤ wMac M dx j * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
    intro j
    have hprod : c0 ≤ co.Cv k j * muT co nc k j := by
      have h1 : Cmin ≤ co.Cv k j := hCv j
      have h2 : muTmin ≤ muT co nc k j := hmuT j
      have h3 : Cmin * muTmin ≤ co.Cv k j * muT co nc k j :=
        mul_le_mul h1 h2 hmuTmin (le_trans hCmin h1)
      exact le_trans hc0T h3
    have hd : 0 ≤ (dtDiff dt (sub2 Tex T) k j) ^ 2 := sq_nonneg _
    have hprod_d : c0 * (dtDiff dt (sub2 Tex T) k j) ^ 2
        ≤ (co.Cv k j * muT co nc k j) * (dtDiff dt (sub2 Tex T) k j) ^ 2 :=
      mul_le_mul_of_nonneg_right hprod hd
    have hm := mul_le_mul_of_nonneg_left hprod_d (hw j)
    have e1 : c0 * (wMac M dx j * (dtDiff dt (sub2 Tex T) k j) ^ 2)
        = wMac M dx j * (c0 * (dtDiff dt (sub2 Tex T) k j) ^ 2) := by ring
    have e2 : wMac M dx j * (co.Cv k j * muT co nc k j * (dtDiff dt (sub2 Tex T) k j) ^ 2)
        = wMac M dx j * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by ring
    linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
  have hCterm : ∀ j, c0 * (wMac M dx j * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
      ≤ wMac M dx j * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
    intro j
    have hprod : c0 ≤ co.eps k j * muC co nc k j := by
      have h1 : epsMin ≤ co.eps k j := heps j
      have h2 : muCmin ≤ muC co nc k j := hmuC j
      have h3 : epsMin * muCmin ≤ co.eps k j * muC co nc k j :=
        mul_le_mul h1 h2 hmuCmin (le_trans hepsMin h1)
      exact le_trans hc0C h3
    have hd : 0 ≤ (dtDiff dt (sub2 Caex Ca) k j) ^ 2 := sq_nonneg _
    have hprod_d : c0 * (dtDiff dt (sub2 Caex Ca) k j) ^ 2
        ≤ (co.eps k j * muC co nc k j) * (dtDiff dt (sub2 Caex Ca) k j) ^ 2 :=
      mul_le_mul_of_nonneg_right hprod hd
    have hm := mul_le_mul_of_nonneg_left hprod_d (hw j)
    have e1 : c0 * (wMac M dx j * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        = wMac M dx j * (c0 * (dtDiff dt (sub2 Caex Ca) k j) ^ 2) := by ring
    have e2 : wMac M dx j * (co.eps k j * muC co nc k j * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        = wMac M dx j * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by ring
    linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
  have hWterm : ∀ j, c0 * (wMac M dx j * (dtDiff dt (sub2 Wex W) k j) ^ 2)
      ≤ wMac M dx j * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
          * dtDiff dt (sub2 Wex W) k j := by
    intro j
    have hle : co.eps k j ≤ eps0 := hWeps j
    have hprod : c0 ≤ p.rho * (1 - co.eps k j) := by
      have h1 : 1 - eps0 ≤ 1 - co.eps k j := by linarith
      have h2 : p.rho * (1 - eps0) ≤ p.rho * (1 - co.eps k j) :=
        mul_le_mul_of_nonneg_left h1 hrho
      exact le_trans hc0W h2
    have hd : 0 ≤ (dtDiff dt (sub2 Wex W) k j) ^ 2 := sq_nonneg _
    have hprod_d : c0 * (dtDiff dt (sub2 Wex W) k j) ^ 2
        ≤ (p.rho * (1 - co.eps k j)) * (dtDiff dt (sub2 Wex W) k j) ^ 2 :=
      mul_le_mul_of_nonneg_right hprod hd
    have hm := mul_le_mul_of_nonneg_left hprod_d (hw j)
    have e1 : c0 * (wMac M dx j * (dtDiff dt (sub2 Wex W) k j) ^ 2)
        = wMac M dx j * (c0 * (dtDiff dt (sub2 Wex W) k j) ^ 2) := by ring
    have e2 : wMac M dx j * (p.rho * (1 - co.eps k j) * (dtDiff dt (sub2 Wex W) k j) ^ 2)
        = wMac M dx j * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
            * dtDiff dt (sub2 Wex W) k j := by ring
    linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
  have hS1 : c0 * (∑ j ∈ Finset.range (M + 1),
        wMac M dx j * (dtDiff dt (sub2 Tex T) k j) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), wMac M dx j * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hTterm j)
  have hS2 : c0 * (∑ j ∈ Finset.range (M + 1),
        wMac M dx j * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), wMac M dx j * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hCterm j)
  have hS3 : c0 * (∑ j ∈ Finset.range (M + 1),
        wMac M dx j * (dtDiff dt (sub2 Wex W) k j) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), wMac M dx j * (p.rho * (1 - co.eps k j)
          * dtDiff dt (sub2 Wex W) k j) * dtDiff dt (sub2 Wex W) k j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hWterm j)
  have e : c0 * ((∑ j ∈ Finset.range (M + 1), wMac M dx j * (dtDiff dt (sub2 Tex T) k j) ^ 2)
        + (∑ j ∈ Finset.range (M + 1), wMac M dx j * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + (∑ j ∈ Finset.range (M + 1), wMac M dx j * (dtDiff dt (sub2 Wex W) k j) ^ 2))
      = c0 * (∑ j ∈ Finset.range (M + 1), wMac M dx j * (dtDiff dt (sub2 Tex T) k j) ^ 2)
        + c0 * (∑ j ∈ Finset.range (M + 1), wMac M dx j * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + c0 * (∑ j ∈ Finset.range (M + 1), wMac M dx j * (dtDiff dt (sub2 Wex W) k j) ^ 2) := by ring
  linarith [hS1, hS2, hS3, e.le, e.ge]

/-- 论文 `c_mac := min{C_min μ_{T,min}, ε_min μ_{C,min}, ρ(1−ε₀)}`。 -/
def cmac (Cmin muTmin epsMin muCmin rho eps0 : ℝ) : ℝ :=
  min (Cmin * muTmin) (min (epsMin * muCmin) (rho * (1 - eps0)))

/-- **`eq:lhs_storage` 的 `c_mac` 版本**。 -/
theorem storageMac_ge_cmac {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {Cmin muTmin epsMin muCmin eps0 : ℝ}
    (hdx : 0 < dx)
    (hCmin : 0 ≤ Cmin) (hmuTmin : 0 ≤ muTmin)
    (hepsMin : 0 ≤ epsMin) (hmuCmin : 0 ≤ muCmin)
    (hrho : 0 ≤ p.rho) (heps0 : eps0 < 1)
    (hCv : ∀ j, Cmin ≤ co.Cv k j)
    (hmuT : ∀ j, muTmin ≤ muT co nc k j)
    (heps : ∀ j, epsMin ≤ co.eps k j)
    (hmuC : ∀ j, muCmin ≤ muC co nc k j)
    (hWeps : ∀ j, co.eps k j ≤ eps0) :
    cmac Cmin muTmin epsMin muCmin p.rho eps0
      * (l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k))
      ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
          (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k := by
  refine storageMac_ge (c0 := cmac Cmin muTmin epsMin muCmin p.rho eps0)
    hdx hCmin hmuTmin hepsMin hmuCmin hrho heps0 ?_ ?_ ?_ ?_
    hCv hmuT heps hmuC hWeps
  · unfold cmac
    exact le_min (mul_nonneg hCmin hmuTmin)
      (le_min (mul_nonneg hepsMin hmuCmin) (mul_nonneg hrho (by linarith)))
  · unfold cmac
    exact min_le_left _ _
  · unfold cmac
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · unfold cmac
    exact le_trans (min_le_right _ _) (min_le_right _ _)

end FVMNew
