import FVMNew.AvgBound
import FVMNew.JInst

/-!
# `J_2` 的主部：`−(1/Δt)(H_grad^{k+1} − H_grad^k)`

定义层 k 系数下、层 m 误差的加权梯度能（论文 `𝓗^{k+1}` 的梯度部分）：

* `gradT k m = Σ_{j<M} K_e,j^k μ̄_{T,j+1/2}^k (δ_x e^m_j)² Δx`
* `gradC k m = Σ_{j<M} D_j^k μ̄_{C,j+1/2}^k (δ_x ξ^m_j)² Δx`
* `gradW k m = Σ_{j<M} D_{w,j}^k (δ_x ζ^m_j)² Δx`
* `Hgrad k m := (gradT k m + gradC k m + gradW k m)/2`

则 `J2_telescoped` 的主部为 `−(1/Δt)(Hgrad k (k+1) − Hgrad k k)`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 温度加权梯度能（层 k 系数、层 m 误差）。 -/
def gradT {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Tex T : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2)
    * (dxDiff dx (sub2 Tex T m) j) ^ 2 * dx

/-- 水蒸气加权梯度能。 -/
def gradC {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Caex Ca : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2)
    * (dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx

/-- 自由水梯度能。 -/
def gradW {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N)
    (Wex W : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W m) j) ^ 2 * dx

/-- `Hgrad k m := (gradT + gradC + gradW)/2`（论文 `𝓗` 的梯度部分）。 -/
def Hgrad {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Tex T Caex Ca Wex W : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  (gradT dx co nc Tex T k m + gradC dx co nc Caex Ca k m + gradW dx co Wex W k m) / 2

/-- **`J_2` 的记法形式**：`J_2 = −(1/Δt)(Hgrad k (k+1) − Hgrad k k) − (Δt/2)Σ正项 − 权变 − Robin + 分裂`。 -/
theorem J2_telescoped_H {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hM : 1 ≤ M) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = - (1 / dt) * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        - dt / 2 * (∑ j ∈ Finset.range M, co.Ke k j
            * ((muT co nc k j + muT co nc k (j + 1)) / 2)
            * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
        - dt / 2 * (∑ j ∈ Finset.range M, co.D_half k j
            * ((muC co nc k j + muC co nc k (j + 1)) / 2)
            * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
        - dt / 2 * (∑ j ∈ Finset.range M,
            co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
        - (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
            * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
            * dxDiff dx (muT co nc k) j * dx)
        - (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
            * dxDiff dx (muC co nc k) j * dx)
        - (muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0
        - (muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M
        - (muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M
        + (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M := by
  rw [J2_telescoped hdx hdt hM]
  unfold Hgrad gradT gradC gradW
  ring

/-- 论文 `𝓗` 的宏观部分（层 k 系数、层 m 误差）：

`Hgrad k m + μ_{T,0}/(2R_{t0}) (e_0)² + μ_{T,M}/(2R_{t,out}) (e_M)²
          + μ_{C,0}/(2R_{d0}) (ξ_0)² + μ_{C,M}/(2R_{d,out}) (ξ_M)²`

（tex 733–734 的四个边界项）。 -/
def Hbdy {M N : ℕ} (p : Params) (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Tex T Caex Ca Wex W : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  Hgrad dx co nc Tex T Caex Ca Wex W k m
    + (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T m 0) ^ 2
    + (muT co nc k M / (2 * RtM p)) * (sub2 Tex T m M) ^ 2
    + (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca m 0) ^ 2
    + (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca m M) ^ 2

/-- 若边界系数非负，则 `Hgrad ≤ Hbdy`。 -/
theorem Hgrad_le_Hbdy {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k m : ℕ}
    (hT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hCM : 0 ≤ muC co nc k M / (2 * RdM p)) :
    Hgrad dx co nc Tex T Caex Ca Wex W k m ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k m := by
  unfold Hbdy
  have h1 := mul_nonneg hT0 (sq_nonneg (sub2 Tex T m 0))
  have h2 := mul_nonneg hTM (sq_nonneg (sub2 Tex T m M))
  have h3 := mul_nonneg hC0 (sq_nonneg (sub2 Caex Ca m 0))
  have h4 := mul_nonneg hCM (sq_nonneg (sub2 Caex Ca m M))
  linarith

/-- **`Hbdy` 与常数系数 `Henergy` 的对齐**：若层 `k` 的系数满足逐点半节点/边界上界，
则 `Hbdy k m ≤ Henergy`（参数 `aT,aC,aW,bT0,...`）。 -/
theorem Hbdy_le_Henergy {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k m : ℕ}
    {aT aC aW bT0 bTM bC0 bCM : ℝ}
    (hdx : 0 < dx)
    (hT : ∀ j ∈ Finset.range M,
      co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2) ≤ 2 * aT)
    (hC : ∀ j ∈ Finset.range M,
      co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2) ≤ 2 * aC)
    (hW : ∀ j ∈ Finset.range M, co.Dw k j ≤ 2 * aW)
    (hbT0 : muT co nc k 0 / (2 * p.Rt0) ≤ bT0)
    (hbTM : muT co nc k M / (2 * RtM p) ≤ bTM)
    (hbC0 : muC co nc k 0 / (2 * p.Rd0) ≤ bC0)
    (hbCM : muC co nc k M / (2 * RdM p) ≤ bCM) :
    Hbdy p dx co nc Tex T Caex Ca Wex W k m
      ≤ Henergy M dx (sub2 Tex T m) (sub2 Caex Ca m) (sub2 Wex W m)
          aT aC aW bT0 bTM bC0 bCM := by
  have hTsum : (∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Tex T m) j) ^ 2 * dx) / 2
      ≤ aT * (∑ j ∈ Finset.range M,
          (sub2 Tex T m (j + 1) - sub2 Tex T m j) ^ 2 / dx) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hh := hT j hj
    have hw : 0 ≤ (dxDiff dx (sub2 Tex T m) j) ^ 2 * dx / 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_right hh hw
    calc co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2)
            * (dxDiff dx (sub2 Tex T m) j) ^ 2 * dx / 2
        = (co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
            * ((dxDiff dx (sub2 Tex T m) j) ^ 2 * dx / 2) := by ring
      _ ≤ (2 * aT) * ((dxDiff dx (sub2 Tex T m) j) ^ 2 * dx / 2) := hstep
      _ = aT * ((sub2 Tex T m (j + 1) - sub2 Tex T m j) ^ 2 / dx) := by
          unfold dxDiff
          field_simp
  have hCsum : (∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx) / 2
      ≤ aC * (∑ j ∈ Finset.range M,
          (sub2 Caex Ca m (j + 1) - sub2 Caex Ca m j) ^ 2 / dx) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hh := hC j hj
    have hw : 0 ≤ (dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx / 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_right hh hw
    calc co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2)
            * (dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx / 2
        = (co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
            * ((dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx / 2) := by ring
      _ ≤ (2 * aC) * ((dxDiff dx (sub2 Caex Ca m) j) ^ 2 * dx / 2) := hstep
      _ = aC * ((sub2 Caex Ca m (j + 1) - sub2 Caex Ca m j) ^ 2 / dx) := by
          unfold dxDiff
          field_simp
  have hWsum : (∑ j ∈ Finset.range M, co.Dw k j
        * (dxDiff dx (sub2 Wex W m) j) ^ 2 * dx) / 2
      ≤ aW * (∑ j ∈ Finset.range M,
          (sub2 Wex W m (j + 1) - sub2 Wex W m j) ^ 2 / dx) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hh := hW j hj
    have hw : 0 ≤ (dxDiff dx (sub2 Wex W m) j) ^ 2 * dx / 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_right hh hw
    calc co.Dw k j * (dxDiff dx (sub2 Wex W m) j) ^ 2 * dx / 2
        = co.Dw k j * ((dxDiff dx (sub2 Wex W m) j) ^ 2 * dx / 2) := by ring
      _ ≤ (2 * aW) * ((dxDiff dx (sub2 Wex W m) j) ^ 2 * dx / 2) := hstep
      _ = aW * ((sub2 Wex W m (j + 1) - sub2 Wex W m j) ^ 2 / dx) := by
          unfold dxDiff
          field_simp
  have hb0 := mul_le_mul_of_nonneg_right hbT0 (sq_nonneg (sub2 Tex T m 0))
  have hbM := mul_le_mul_of_nonneg_right hbTM (sq_nonneg (sub2 Tex T m M))
  have hc0 := mul_le_mul_of_nonneg_right hbC0 (sq_nonneg (sub2 Caex Ca m 0))
  have hcM := mul_le_mul_of_nonneg_right hbCM (sq_nonneg (sub2 Caex Ca m M))
  unfold Hbdy Hgrad gradT gradC gradW Henergy slopeSq
  linarith [hTsum, hCsum, hWsum, hb0, hbM, hc0, hcM]

end FVMNew
