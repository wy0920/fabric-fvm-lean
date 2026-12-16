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

/-- **Robin 项系数吸收到 `Hbdy` 边界项**：`(μ/R)²e² = 4·(μ/(2R))·[(μ/(2R))e²]`，
而 `[(μ/(2R))e²] ≤ Hbdy`（当 `Hgrad ≥ 0` 且另三项边界非负）。 -/
theorem J2_robin_Hbdy_absorb {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    (hT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hCM : 0 ≤ muC co nc k M / (2 * RdM p))
    (hHg : 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)) :
    (muT co nc k 0 / p.Rt0) ^ 2 * (sub2 Tex T (k + 1) 0) ^ 2
      + (muT co nc k M / RtM p) ^ 2 * (sub2 Tex T (k + 1) M) ^ 2
      + (muC co nc k 0 / p.Rd0) ^ 2 * (sub2 Caex Ca (k + 1) 0) ^ 2
      + (muC co nc k M / RdM p) ^ 2 * (sub2 Caex Ca (k + 1) M) ^ 2
    ≤ (4 * (muT co nc k 0 / (2 * p.Rt0)) + 4 * (muT co nc k M / (2 * RtM p))
        + 4 * (muC co nc k 0 / (2 * p.Rd0)) + 4 * (muC co nc k M / (2 * RdM p)))
      * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
  unfold Hbdy
  have n0 : 0 ≤ (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2 :=
    mul_nonneg hT0 (sq_nonneg _)
  have nM : 0 ≤ (muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2 :=
    mul_nonneg hTM (sq_nonneg _)
  have nC0 : 0 ≤ (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2 :=
    mul_nonneg hC0 (sq_nonneg _)
  have nCM : 0 ≤ (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2 :=
    mul_nonneg hCM (sq_nonneg _)
  have hb0 : (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2
      ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
        + (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2
        + (muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2
        + (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2
        + (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2 := by
    linarith [hHg, n0, nM, nC0, nCM]
  have hbM : (muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2
      ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
        + (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2
        + (muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2
        + (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2
        + (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2 := by
    linarith [hHg, n0, nM, nC0, nCM]
  have hbC0 : (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2
      ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
        + (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2
        + (muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2
        + (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2
        + (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2 := by
    linarith [hHg, n0, nM, nC0, nCM]
  have hbCM : (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2
      ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
        + (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2
        + (muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2
        + (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2
        + (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2 := by
    linarith [hHg, n0, nM, nC0, nCM]
  have m0 := mul_le_mul_of_nonneg_left hb0
    (by linarith [hT0] : (0 : ℝ) ≤ 4 * (muT co nc k 0 / (2 * p.Rt0)))
  have mM := mul_le_mul_of_nonneg_left hbM
    (by linarith [hTM] : (0 : ℝ) ≤ 4 * (muT co nc k M / (2 * RtM p)))
  have mC0 := mul_le_mul_of_nonneg_left hbC0
    (by linarith [hC0] : (0 : ℝ) ≤ 4 * (muC co nc k 0 / (2 * p.Rd0)))
  have mCM := mul_le_mul_of_nonneg_left hbCM
    (by linarith [hCM] : (0 : ℝ) ≤ 4 * (muC co nc k M / (2 * RdM p)))
  have e0 : (muT co nc k 0 / p.Rt0) ^ 2 * (sub2 Tex T (k + 1) 0) ^ 2
      = 4 * (muT co nc k 0 / (2 * p.Rt0))
        * ((muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T (k + 1) 0) ^ 2) := by
    field_simp
    ring
  have eM : (muT co nc k M / RtM p) ^ 2 * (sub2 Tex T (k + 1) M) ^ 2
      = 4 * (muT co nc k M / (2 * RtM p))
        * ((muT co nc k M / (2 * RtM p)) * (sub2 Tex T (k + 1) M) ^ 2) := by
    field_simp
    ring
  have eC0 : (muC co nc k 0 / p.Rd0) ^ 2 * (sub2 Caex Ca (k + 1) 0) ^ 2
      = 4 * (muC co nc k 0 / (2 * p.Rd0))
        * ((muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca (k + 1) 0) ^ 2) := by
    field_simp
    ring
  have eCM : (muC co nc k M / RdM p) ^ 2 * (sub2 Caex Ca (k + 1) M) ^ 2
      = 4 * (muC co nc k M / (2 * RdM p))
        * ((muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca (k + 1) M) ^ 2) := by
    field_simp
    ring
  rw [e0, eM, eC0, eCM]
  nlinarith [m0, mM, mC0, mCM]

/-- **`gradT` 的权下界形式**：若 `c_γ ≤ K_{e,j} μ̄_{T,j+1/2}`，则
`c_γ·Δx·Σ(δ_xe^m)² ≤ gradT`。 -/
theorem gradT_ge {M N : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T : ℕ → ℕ → ℝ} {k m : ℕ} {cγ : ℝ}
    (hw : ∀ j ∈ Finset.range M,
      cγ ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2)) :
    cγ * dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T m) j) ^ 2)
      ≤ gradT dx co nc Tex T k m := by
  unfold gradT
  have h1 : cγ * dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T m) j) ^ 2)
      = dx * (∑ j ∈ Finset.range M, cγ * (dxDiff dx (sub2 Tex T m) j) ^ 2) := by
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Tex T m) j) ^ 2 * dx)
      = dx * (∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Tex T m) j) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_left _ hdx
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (hw j hj) (sq_nonneg _)

/-- **`gradC` 的权下界形式**。 -/
theorem gradC_ge {M N : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Caex Ca : ℕ → ℕ → ℝ} {k m : ℕ} {cγ : ℝ}
    (hw : ∀ j ∈ Finset.range M,
      cγ ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2)) :
    cγ * dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca m) j) ^ 2)
      ≤ gradC dx co nc Caex Ca k m := by
  unfold gradC
  have h1 : cγ * dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca m) j) ^ 2)
      = dx * (∑ j ∈ Finset.range M, cγ * (dxDiff dx (sub2 Caex Ca m) j) ^ 2) := by
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx)
      = dx * (∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Caex Ca m) j) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_left _ hdx
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (hw j hj) (sq_nonneg _)

/-- **`gradW` 的权下界形式**（权为 `D_w`）。 -/
theorem gradW_ge {M N : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    {co : DiscCoeffs M N}
    {Wex W : ℕ → ℕ → ℝ} {k m : ℕ} {cγ : ℝ}
    (hw : ∀ j ∈ Finset.range M, cγ ≤ co.Dw k j) :
    cγ * dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Wex W m) j) ^ 2)
      ≤ gradW dx co Wex W k m := by
  unfold gradW
  have h1 : cγ * dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Wex W m) j) ^ 2)
      = dx * (∑ j ∈ Finset.range M, cγ * (dxDiff dx (sub2 Wex W m) j) ^ 2) := by
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W m) j) ^ 2 * dx)
      = dx * (∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W m) j) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_left _ hdx
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (hw j hj) (sq_nonneg _)

/-- **Robin 项的 `a(a−b)` 恒等式**：
`−2b·a·(a−b')/Δt = −(b(a²−b'²))/Δt − b(a−b')²/Δt`。
（由 `a(a−b') = (a²−b'²)/2 + (a−b')²/2`。） -/
theorem robin_dt_identity (a b0 b1 dt : ℝ) (hdt : dt ≠ 0) :
    - (2 * b0) * (a * ((a - b1) / dt))
      = - ((b0 * a ^ 2 - b0 * b1 ^ 2) / dt) - b0 * (((a - b1) ^ 2) / dt) := by
  field_simp
  ring

/-- 层 k 系数、层 m 误差的**边界能量**（`𝓗` 的四个边界项）。 -/
def Bnd {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Tex T Caex Ca : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T m 0) ^ 2
    + (muT co nc k M / (2 * RtM p)) * (sub2 Tex T m M) ^ 2
    + (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca m 0) ^ 2
    + (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca m M) ^ 2

/-- 四个 Robin 项 = `−(1/Δt)(Bnd_{k+1}−Bnd_k) − (1/Δt)·(平方项)`。 -/
theorem J2_robin_dt {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (hdt : dt ≠ 0) :
    - (muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0
      - (muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M
      - (muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0
      - (muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M
      = - (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k (k + 1)
          - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k k)
        - (1 / dt) * ((muT co nc k 0 / (2 * p.Rt0))
              * (sub2 Tex T (k + 1) 0 - sub2 Tex T k 0) ^ 2
            + (muT co nc k M / (2 * RtM p))
              * (sub2 Tex T (k + 1) M - sub2 Tex T k M) ^ 2
            + (muC co nc k 0 / (2 * p.Rd0))
              * (sub2 Caex Ca (k + 1) 0 - sub2 Caex Ca k 0) ^ 2
            + (muC co nc k M / (2 * RdM p))
              * (sub2 Caex Ca (k + 1) M - sub2 Caex Ca k M) ^ 2) := by
  unfold Bnd dtDiff
  have e1 : (muT co nc k 0 / p.Rt0) = 2 * (muT co nc k 0 / (2 * p.Rt0)) := by ring
  have e2 : (muT co nc k M / RtM p) = 2 * (muT co nc k M / (2 * RtM p)) := by ring
  have e3 : (muC co nc k 0 / p.Rd0) = 2 * (muC co nc k 0 / (2 * p.Rd0)) := by ring
  have e4 : (muC co nc k M / RdM p) = 2 * (muC co nc k M / (2 * RdM p)) := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- `Hbdy = Hgrad + Bnd`。 -/
theorem Hbdy_eq {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k m : ℕ} :
    Hbdy p dx co nc Tex T Caex Ca Wex W k m
      = Hgrad dx co nc Tex T Caex Ca Wex W k m
        + Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k m := by
  unfold Hbdy Bnd
  ring

/-- **`J_2` 的梯度+边界形式**：把 `J2_telescoped_H` 的四个 Robin 项换成
`−(1/Δt)(Bnd_{k+1}−Bnd_k) − (1/Δt)(平方差)`（`J2_robin_dt`）。 -/
theorem J2_eq_grad_bnd {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hM : 1 ≤ M) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = - (1 / dt) * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        - (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k)
        - dt / 2 * (∑ j ∈ Finset.range M, co.Ke k j
            * ((muT co nc k j + muT co nc k (j + 1)) / 2)
            * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
        - dt / 2 * (∑ j ∈ Finset.range M, co.D_half k j
            * ((muC co nc k j + muC co nc k (j + 1)) / 2)
            * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
        - dt / 2 * (∑ j ∈ Finset.range M,
            co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
        - (1 / dt) * ((muT co nc k 0 / (2 * p.Rt0))
              * (sub2 Tex T (k + 1) 0 - sub2 Tex T k 0) ^ 2
            + (muT co nc k M / (2 * RtM p))
              * (sub2 Tex T (k + 1) M - sub2 Tex T k M) ^ 2
            + (muC co nc k 0 / (2 * p.Rd0))
              * (sub2 Caex Ca (k + 1) 0 - sub2 Caex Ca k 0) ^ 2
            + (muC co nc k M / (2 * RdM p))
              * (sub2 Caex Ca (k + 1) M - sub2 Caex Ca k M) ^ 2)
        - (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
            * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
            * dxDiff dx (muT co nc k) j * dx)
        - (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
            * dxDiff dx (muC co nc k) j * dx)
        + (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M := by
  have hmain := J2_telescoped_H (p := p) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k) hdx hdt hM
  have hr := J2_robin_dt (p := p) (dx := dx) (co := co) (nc := nc) (T := T) (Tex := Tex)
    (Ca := Ca) (Caex := Caex) (k := k) hdt
  linear_combination hmain + hr

/-- **`J_2` 的展开上界**：非正项丢弃，权变与分裂两块用和界（`wtvar_sum_bound`、
`J2_split_sum_bound`）控制。 -/
theorem J2_le_expanded {M N : ℕ} {p : Params} {dx dt : ℝ}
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
    (hbT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : 0 ≤ muC co nc k M / (2 * RdM p))
    {AmaxT AmaxC eps K1 K2 : ℝ}
    (heps : 0 < eps) (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC)
    (hD1 : (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (hD2 : (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      ≤ - (1 / dt) * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        - (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k)
        + dx * (eps * ((∑ j ∈ Finset.range M,
                ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
              + (∑ j ∈ Finset.range M,
                ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
            + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps))
                * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
            + (AmaxC ^ 2 * 1 ^ 2 / (4 * eps))
                * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        + (eps * ((dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
            + K1 / (4 * eps) * ((muC co nc k 0) ^ 2
                * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
            + K2 / (4 * eps) * ((muC co nc k M) ^ 2
                * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)) := by
  have hmain := J2_eq_grad_bnd (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    hdx.ne' hdt.ne' hM
  have hWT := wtvar_sum_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (Ca := Ca) (Caex := Caex) (k := k)
    (AmaxT := AmaxT) (AmaxC := AmaxC) (eps := eps)
    (by linarith) heps hAmaxT hAmaxC hA hB
  have hSP := J2_split_sum_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) (eps := eps)
    (K1 := K1) (K2 := K2) heps hK1 hK2 hD1 hD2
  have hsq0 : 0 ≤ (muT co nc k 0 / (2 * p.Rt0))
        * (sub2 Tex T (k + 1) 0 - sub2 Tex T k 0) ^ 2
      + (muT co nc k M / (2 * RtM p))
        * (sub2 Tex T (k + 1) M - sub2 Tex T k M) ^ 2
      + (muC co nc k 0 / (2 * p.Rd0))
        * (sub2 Caex Ca (k + 1) 0 - sub2 Caex Ca k 0) ^ 2
      + (muC co nc k M / (2 * RdM p))
        * (sub2 Caex Ca (k + 1) M - sub2 Caex Ca k M) ^ 2 := by
    have s1 := mul_nonneg hbT0 (sq_nonneg (sub2 Tex T (k + 1) 0 - sub2 Tex T k 0))
    have s2 := mul_nonneg hbTM (sq_nonneg (sub2 Tex T (k + 1) M - sub2 Tex T k M))
    have s3 := mul_nonneg hbC0 (sq_nonneg (sub2 Caex Ca (k + 1) 0 - sub2 Caex Ca k 0))
    have s4 := mul_nonneg hbCM (sq_nonneg (sub2 Caex Ca (k + 1) M - sub2 Caex Ca k M))
    linarith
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
  have hsq : - (1 / dt) * ((muT co nc k 0 / (2 * p.Rt0))
          * (sub2 Tex T (k + 1) 0 - sub2 Tex T k 0) ^ 2
        + (muT co nc k M / (2 * RtM p))
          * (sub2 Tex T (k + 1) M - sub2 Tex T k M) ^ 2
        + (muC co nc k 0 / (2 * p.Rd0))
          * (sub2 Caex Ca (k + 1) 0 - sub2 Caex Ca k 0) ^ 2
        + (muC co nc k M / (2 * RdM p))
          * (sub2 Caex Ca (k + 1) M - sub2 Caex Ca k M) ^ 2) ≤ 0 := by
    have h1 : (0 : ℝ) ≤ 1 / dt := by positivity
    have := mul_nonneg h1 hsq0
    linarith
  have n1 := neg_le_abs (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
      * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
      * dxDiff dx (muT co nc k) j * dx)
  have n2 := neg_le_abs (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
      * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
      * dxDiff dx (muC co nc k) j * dx)
  have n3 := le_abs_self ((co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
      * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
  have n4 := neg_le_abs ((co.D_node k M - co.D_half k (M - 1))
      * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
      * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
  rw [hmain]
  linarith [hWT, hSP, hA1, hA2, hA3, hsq, n1, n2, n3, n4]

end FVMNew