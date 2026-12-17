import FVMNew.MasterRows
import FVMNew.JInst

/-!
# 耗散项与 `storageMac` 的衔接

`storageMac_ge_cmac`（`eq:lhs_storage` 的逐点形式）与 `Tseq_eq` 结合，给出
`c₀𝓣^{k+1/2} ≤ storageMac + (2/R_f²)δ_tη`：宏观储存项下界 + 径向耗散项。
这是逐层 master 不等式向能量/耗散不等式过渡的一个接口。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **耗散项下界**：`c₀𝓣^{k+1/2} ≤ storageMac + (2/R_f²)δ_tη`。 -/
theorem Tseq_le_storage_add_rad {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {Cmin muTmin epsMin muCmin eps0 c0 : ℝ} (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx)
    (hCmin : 0 ≤ Cmin) (hmuTmin : 0 ≤ muTmin)
    (hepsMin : 0 ≤ epsMin) (hmuCmin : 0 ≤ muCmin)
    (hrho : 0 ≤ p.rho) (heps0 : eps0 < 1)
    (hc0 : 0 ≤ c0)
    (hc0cmac : c0 ≤ cmac Cmin muTmin epsMin muCmin p.rho eps0)
    (hc01 : c0 ≤ 1)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hCv : ∀ j, Cmin ≤ co.Cv k j)
    (hmuT : ∀ j, muTmin ≤ muT co nc k j)
    (heps : ∀ j, epsMin ≤ co.eps k j)
    (hmuC : ∀ j, muCmin ≤ muC co nc k j)
    (hWeps : ∀ j, co.eps k j ≤ eps0) :
    c0 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
      ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
          (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        + 2 / Rf ^ 2 * dtEtaSq k := by
  have hge := storageMac_ge_cmac (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) (Cmin := Cmin) (muTmin := muTmin) (epsMin := epsMin)
    (muCmin := muCmin) (eps0 := eps0) hdx hCmin hmuTmin hepsMin hmuCmin hrho heps0
    hCv hmuT heps hmuC hWeps
  have hL1 := l2sq_nonneg (M := M) (dx := dx) hdx (dtDiff dt (sub2 Tex T) k)
  have hL2 := l2sq_nonneg (M := M) (dx := dx) hdx (dtDiff dt (sub2 Caex Ca) k)
  have hL3 := l2sq_nonneg (M := M) (dx := dx) hdx (dtDiff dt (sub2 Wex W) k)
  have hsum : 0 ≤ l2sq M dx (dtDiff dt (sub2 Tex T) k)
      + l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
      + l2sq M dx (dtDiff dt (sub2 Wex W) k) := by linarith
  have hcmul := mul_le_mul_of_nonneg_right hc0cmac hsum
  have hle := le_trans hcmul hge
  have hrad : c0 * (2 / Rf ^ 2 * dtEtaSq k) ≤ 2 / Rf ^ 2 * dtEtaSq k := by
    have := mul_le_mul_of_nonneg_right hc01 hEta
    simpa using this
  rw [Tseq_eq]
  linarith [hle, hrad]

end FVMNew
