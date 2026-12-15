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

end FVMNew
