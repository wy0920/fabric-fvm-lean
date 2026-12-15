import FVMNew.J2Main

/-!
# `J_2` 的界：主部 + 余项 → `j2_telescope` 的假设形式

由 `J2_telescoped_H`：

`J_2 = −(1/Δt)(Hgrad_{k+1}−Hgrad_k) − (Δt/2)(正项) − WT − WC − (4 Robin) + S_0 − S_M`，

正项（`Δt/2` 乘、且 `A ≥ 0`）≤ 0；其余项的绝对值之和由假设 `hcap` 控制，于是

`J_2 ≤ −(1/Δt)(Hgrad_{k+1}−Hgrad_k) + ε(T₁+T₂) + C(H₁+H₂)`，

这正是 `j2_telescope` 的假设形状。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`J_2` 的 `j2_telescope` 形式**。 -/
theorem J2_le_j2form {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hAT : 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
    (hAC : 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
    (hAW : 0 ≤ ∑ j ∈ Finset.range M,
        co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
    {eps C T1 T2 : ℝ}
    (hcap : |∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
          * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
          * dxDiff dx (muT co nc k) j * dx|
        + |∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
          * dxDiff dx (muC co nc k) j * dx|
        + |(muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0|
        + |(muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M|
        + |(muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0|
        + |(muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M|
        + |(co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0|
        + |(co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M|
        ≤ eps * (T1 + T2) + C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            + Hgrad dx co nc Tex T Caex Ca Wex W k k)) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      ≤ - (1 / dt) * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + eps * (T1 + T2) + C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            + Hgrad dx co nc Tex T Caex Ca Wex W k k) := by
  rw [J2_telescoped_H hdx.ne' hdt.ne' hM]
  have hA1 : - (dt / 2) * (∑ j ∈ Finset.range M, co.Ke k j
      * ((muT co nc k j + muT co nc k (j + 1)) / 2)
      * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx) ≤ 0 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ dt / 2) hAT
    linarith
  have hA2 : - (dt / 2) * (∑ j ∈ Finset.range M, co.D_half k j
      * ((muC co nc k j + muC co nc k (j + 1)) / 2)
      * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx) ≤ 0 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ dt / 2) hAC
    linarith
  have hA3 : - (dt / 2) * (∑ j ∈ Finset.range M,
      co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx) ≤ 0 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ dt / 2) hAW
    linarith
  have hW1 := neg_le_abs (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
      * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
      * dxDiff dx (muT co nc k) j * dx)
  have hW2 := neg_le_abs (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
      * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
      * dxDiff dx (muC co nc k) j * dx)
  have hR1 := neg_le_abs ((muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0
      * dtDiff dt (sub2 Tex T) k 0)
  have hR2 := neg_le_abs ((muT co nc k M / RtM p) * sub2 Tex T (k + 1) M
      * dtDiff dt (sub2 Tex T) k M)
  have hR3 := neg_le_abs ((muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0
      * dtDiff dt (sub2 Caex Ca) k 0)
  have hR4 := neg_le_abs ((muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M
      * dtDiff dt (sub2 Caex Ca) k M)
  have hS1 := le_abs_self ((co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
      * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
  have hS2 := neg_le_abs ((co.D_node k M - co.D_half k (M - 1))
      * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
      * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
  have hcap' := hcap
  linarith [hA1, hA2, hA3, hW1, hW2, hR1, hR2, hR3, hR4, hS1, hS2, hcap']

end FVMNew
