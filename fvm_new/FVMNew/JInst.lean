import FVMNew.JDefs
import FVMNew.MainTheoremScheme
import FVMNew.J3Convection
import FVMNew.J4Coeff
import FVMNew.J7TimeSum
import FVMNew.V2Assembly
import FVMNew.J1Young
import FVMNew.AvgBound

/-!
# 第 4 步开始：把标量估计实例化到网格层 `J_i` 上

第一步：`j3_convection`（`FVMNew/J3Convection.lean`）实例化到 `J_3` 的温度部分

`|Σ_{j<M} A_{j+1/2} δ_x e^{k+1}_j (μ_T δ_t e)_{j+1/2}|`

（取 `muT ≡ 1`、`dtE := avg(μ_T δ_t e)`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`J_3` 温度部分的 `j3_convection` 实例化**。 -/
theorem j3_T_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} {Amax eps : ℝ}
    (heps : 0 < eps) (hAmax : 0 ≤ Amax)
    (hA : ∀ j ∈ Finset.range M,
      |-(co.epsH k j * co.u k j * p.Cva)| ≤ Amax) :
    |∑ j ∈ Finset.range M,
        (-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
          * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j|
      ≤ eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
        + (Amax ^ 2 * 1 ^ 2 / (4 * eps))
            * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2) := by
  have h := j3_convection (s := Finset.range M)
    (aT := fun j => -(co.epsH k j * co.u k j * p.Cva))
    (muT := fun _ => (1 : ℝ))
    (gde := fun j => dxDiff dx (sub2 Tex T (k + 1)) j)
    (dtE := fun j => avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
    (Amax := Amax) (muMax := 1) (eps := eps) heps hAmax (by norm_num)
    (by intro j hj; simpa using hA j hj)
    (by intro j hj; simp)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- **`J_3` 水蒸气部分的 `j3_convection` 实例化**。 -/
theorem j3_Ca_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {Amax eps : ℝ}
    (heps : 0 < eps) (hAmax : 0 ≤ Amax)
    (hB : ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j)| ≤ Amax) :
    |∑ j ∈ Finset.range M,
        (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j|
      ≤ eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
        + (Amax ^ 2 * 1 ^ 2 / (4 * eps))
            * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by
  have h := j3_convection (s := Finset.range M)
    (aT := fun j => -(co.epsH k j * co.u k j))
    (muT := fun _ => (1 : ℝ))
    (gde := fun j => dxDiff dx (sub2 Caex Ca (k + 1)) j)
    (dtE := fun j => avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
    (Amax := Amax) (muMax := 1) (eps := eps) heps hAmax (by norm_num)
    (by intro j hj; simpa using hB j hj)
    (by intro j hj; simp)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- **`J_4` 的 `ΔA` 和：`j4_coeff_sum` 实例化**。 -/
theorem j4_A_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} (dA : ℕ → ℝ) {eps K : ℝ}
    (heps : 0 < eps) (hK : 0 ≤ K)
    (hdA : ∀ j ∈ Finset.range M, (dA j) ^ 2 ≤ K) :
    |∑ j ∈ Finset.range M, dA j * dxDiff dx (Tex (k + 1)) j
        * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j|
      ≤ eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
        + K / (4 * eps)
            * (∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2) := by
  have h := j4_coeff_sum (s := Finset.range M)
    (dA := dA) (g := fun j => dxDiff dx (Tex (k + 1)) j)
    (mu := fun _ => (1 : ℝ))
    (d := fun j => avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
    (eps := eps) (K := K) heps hK
    (by intro j hj; simpa using hdA j hj)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- **`J_4` 的 `ΔB` 和：`j4_coeff_sum` 实例化**。 -/
theorem j4_B_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (dB : ℕ → ℝ) {eps K : ℝ}
    (heps : 0 < eps) (hK : 0 ≤ K)
    (hdB : ∀ j ∈ Finset.range M, (dB j) ^ 2 ≤ K) :
    |∑ j ∈ Finset.range M, dB j * dxDiff dx (Caex (k + 1)) j
        * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j|
      ≤ eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
        + K / (4 * eps)
            * (∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2) := by
  have h := j4_coeff_sum (s := Finset.range M)
    (dA := dB) (g := fun j => dxDiff dx (Caex (k + 1)) j)
    (mu := fun _ => (1 : ℝ))
    (d := fun j => avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
    (eps := eps) (K := K) heps hK
    (by intro j hj; simpa using hdB j hj)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- **`J_4` 的 `δ̄_x(ΔD)` 和：`j4_coeff_sum` 实例化**。 -/
theorem j4_D_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (dD : ℕ → ℝ) {eps K : ℝ}
    (heps : 0 < eps) (hK : 0 ≤ K)
    (hdD : ∀ j ∈ Finset.Ico 1 M, (divX dx dD j) ^ 2 ≤ K) :
    |∑ j ∈ Finset.Ico 1 M, divX dx dD j * DeltaX dx (Caex (k + 1)) j
        * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + K / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
            (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2) := by
  have h := j4_coeff_sum (s := Finset.Ico 1 M)
    (dA := fun j => divX dx dD j) (g := fun j => DeltaX dx (Caex (k + 1)) j)
    (mu := fun j => muC co nc k j)
    (d := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (eps := eps) (K := K) heps hK
    (by intro j hj; simpa using hdD j hj)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- **`J_4` 的 `δ̄_x(ΔD_w)` 和：`j4_coeff_sum` 实例化**。 -/
theorem j4_Dw_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {W Wex : ℕ → ℕ → ℝ} {k : ℕ} (dDw : ℕ → ℝ) {eps K : ℝ}
    (heps : 0 < eps) (hK : 0 ≤ K)
    (hdDw : ∀ j ∈ Finset.Ico 1 M, (divX dx dDw j) ^ 2 ≤ K) :
    |∑ j ∈ Finset.Ico 1 M, divX dx dDw j * DeltaX dx (Wex (k + 1)) j
        * dtDiff dt (sub2 Wex W) k j|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)
        + K / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (Wex (k + 1)) j) ^ 2) := by
  have h := j4_coeff_sum (s := Finset.Ico 1 M)
    (dA := fun j => divX dx dDw j) (g := fun j => DeltaX dx (Wex (k + 1)) j)
    (mu := fun _ => (1 : ℝ))
    (d := fun j => dtDiff dt (sub2 Wex W) k j)
    (eps := eps) (K := K) heps hK
    (by intro j hj; simpa using hdDw j hj)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- **`J_5` 的切线相变项 Young 缩并**：
`|⟨ΔΓ_ce, λμ_Tδ_t e − μ_Cδ_t ξ + δ_t ζ⟩| ≤ (ε/2)·⟨ΔΓ_ce,ΔΓ_ce⟩ + (1/(2ε))·⟨v,v⟩`。 -/
theorem J5_tangent_young {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {ε : ℝ} (hdx : 0 ≤ dx) (hε : 0 < ε) (dGam : ℕ → ℝ) :
    |ip M dx dGam (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
        + dtDiff dt (sub2 Wex W) k j)|
      ≤ (ε / 2) * ip M dx dGam dGam
        + (1 / (2 * ε)) * ip M dx
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j) :=
  ip_abs_le_young hdx hε _ _

/-- **`J_5` 的储存权项 Young 缩并**（以第一项 `[C_v − C_v(t_k)]δ_t T` 为例）。 -/
theorem J5_Cv_young {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} {ε : ℝ}
    (hdx : 0 ≤ dx) (hε : 0 < ε) (CvEx dTEx : ℕ → ℝ) :
    |ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)|
      ≤ (ε / 2) * ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
            (fun j => (co.Cv k j - CvEx j) * dTEx j)
        + (1 / (2 * ε)) * ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) :=
  ip_abs_le_young hdx hε _ _

/-- **`J_1` 的 `Γ_s` 项 Young 缩并**（第一项为例）。 -/
theorem J1_GamS_young {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} {ε : ℝ}
    (hdx : 0 ≤ dx) (hε : 0 < ε) (GamSEx GamS : ℕ → ℝ) :
    |ip M dx (fun j => co.lam k j * (GamSEx j - GamS j))
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)|
      ≤ (ε / 2) * ip M dx (fun j => co.lam k j * (GamSEx j - GamS j))
            (fun j => co.lam k j * (GamSEx j - GamS j))
        + (1 / (2 * ε)) * ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) :=
  ip_abs_le_young hdx hε _ _

/-- **`J_5` 的 `[ε − ε(t_k)]δ_t C_a` 项 Young 缩并**。 -/
theorem J5_eps_young {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {ε : ℝ}
    (hdx : 0 ≤ dx) (hε : 0 < ε) (epsEx dCaEx : ℕ → ℝ) :
    |ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
      ≤ (ε / 2) * ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
            (fun j => (co.eps k j - epsEx j) * dCaEx j)
        + (1 / (2 * ε)) * ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) :=
  ip_abs_le_young hdx hε _ _

/-- **`J_5` 的 `[ρ_s − ρ_s(t_k)]δ_t W̃` 项 Young 缩并**。 -/
theorem J5_rhos_young {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {W Wex : ℕ → ℕ → ℝ} {k : ℕ} {ε : ℝ}
    (hdx : 0 ≤ dx) (hε : 0 < ε) (rhosEx dWEx : ℕ → ℝ) :
    |ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        (fun j => dtDiff dt (sub2 Wex W) k j)|
      ≤ (ε / 2) * ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
            (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        + (1 / (2 * ε)) * ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
            (fun j => dtDiff dt (sub2 Wex W) k j) :=
  ip_abs_le_young hdx hε _ _

/-- **`J_6` 的 `⟨L_x(ΔK_e, T(t_{k+1})), μ_Tδ_t e⟩` 项的估计**：
用 `sbp_Lx` 化为梯度之和后套 `j4_coeff_sum`。 -/
theorem J6_T_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} (dKe : ℕ → ℝ) {eps K : ℝ}
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps) (hK : 0 ≤ K)
    (hdKe : ∀ j ∈ Finset.range M, (dKe j) ^ 2 ≤ K) :
    |ip M dx (Lx M dx dKe (Tex (k + 1)))
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)|
      ≤ dx * (eps * (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2)
          + K / (4 * eps)
              * (∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2)) := by
  rw [sbp_Lx hdx.ne' hM dKe (Tex (k + 1))
    (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)]
  rw [abs_neg]
  have hfac : (∑ j ∈ Finset.range M, dKe j * dxDiff dx (Tex (k + 1)) j
        * dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j * dx)
      = dx * (∑ j ∈ Finset.range M, dKe j * dxDiff dx (Tex (k + 1)) j
          * (1 * dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfac, abs_mul, abs_of_pos hdx]
  have h_main := mul_le_mul_of_nonneg_left
    (j4_coeff_sum (s := Finset.range M)
      (dA := dKe) (g := fun j => dxDiff dx (Tex (k + 1)) j)
      (mu := fun _ => (1 : ℝ))
      (d := fun j => dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j)
      (eps := eps) (K := K) heps hK
      (by intro j hj; simpa using hdKe j hj)) hdx.le
  simpa [mul_assoc, mul_comm, mul_left_comm] using h_main

/-- **`J_6` 的 `⟨L_x(ΔD, C_a(t_{k+1})), μ_Cδ_t ξ⟩` 项的估计**。 -/
theorem J6_Ca_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (dD : ℕ → ℝ) {eps K : ℝ}
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps) (hK : 0 ≤ K)
    (hdD : ∀ j ∈ Finset.range M, (dD j) ^ 2 ≤ K) :
    |ip M dx (Lx M dx dD (Caex (k + 1)))
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
      ≤ dx * (eps * (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2)
          + K / (4 * eps)
              * (∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2)) := by
  rw [sbp_Lx hdx.ne' hM dD (Caex (k + 1))
    (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)]
  rw [abs_neg]
  have hfac : (∑ j ∈ Finset.range M, dD j * dxDiff dx (Caex (k + 1)) j
        * dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j * dx)
      = dx * (∑ j ∈ Finset.range M, dD j * dxDiff dx (Caex (k + 1)) j
          * (1 * dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfac, abs_mul, abs_of_pos hdx]
  have h_main := mul_le_mul_of_nonneg_left
    (j4_coeff_sum (s := Finset.range M)
      (dA := dD) (g := fun j => dxDiff dx (Caex (k + 1)) j)
      (mu := fun _ => (1 : ℝ))
      (d := fun j => dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j)
      (eps := eps) (K := K) heps hK
      (by intro j hj; simpa using hdD j hj)) hdx.le
  simpa [mul_assoc, mul_comm, mul_left_comm] using h_main

/-- **`J_6` 的 `⟨L_x(ΔD_w, W̃(t_{k+1})), δ_t ζ⟩` 项的估计**。 -/
theorem J6_W_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {W Wex : ℕ → ℕ → ℝ} {k : ℕ} (dDw : ℕ → ℝ) {eps K : ℝ}
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps) (hK : 0 ≤ K)
    (hdDw : ∀ j ∈ Finset.range M, (dDw j) ^ 2 ≤ K) :
    |ip M dx (Lx M dx dDw (Wex (k + 1)))
        (fun j => dtDiff dt (sub2 Wex W) k j)|
      ≤ dx * (eps * (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j) ^ 2)
          + K / (4 * eps)
              * (∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2)) := by
  rw [sbp_Lx hdx.ne' hM dDw (Wex (k + 1))
    (fun j => dtDiff dt (sub2 Wex W) k j)]
  rw [abs_neg]
  have hfac : (∑ j ∈ Finset.range M, dDw j * dxDiff dx (Wex (k + 1)) j
        * dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j * dx)
      = dx * (∑ j ∈ Finset.range M, dDw j * dxDiff dx (Wex (k + 1)) j
          * (1 * dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfac, abs_mul, abs_of_pos hdx]
  have h_main := mul_le_mul_of_nonneg_left
    (j4_coeff_sum (s := Finset.range M)
      (dA := dDw) (g := fun j => dxDiff dx (Wex (k + 1)) j)
      (mu := fun _ => (1 : ℝ))
      (d := fun j => dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j)
      (eps := eps) (K := K) heps hK
      (by intro j hj; simpa using hdDw j hj)) hdx.le
  simpa [mul_assoc, mul_comm, mul_left_comm] using h_main

/-- **`J_6` 左边界分裂项 `(ΔD_0 − ΔD_{1/2}) δ_x C_a(x_{1/2}) μ_{C,0} δ_t ξ_0` 的界**。 -/
theorem J6_bdry0_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (dDn dD : ℕ → ℝ) {eps K : ℝ}
    (heps : 0 < eps) (hK : 0 ≤ K)
    (h : (dDn 0 - dD 0) ^ 2 ≤ K) :
    |(dDn 0 - dD 0) * dxDiff dx (Caex (k + 1)) 0
        * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0|
      ≤ eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
        + K / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (Caex (k + 1)) 0) ^ 2) := by
  have hh := j4_coeff_sum (s := {0})
    (dA := fun _ => dDn 0 - dD 0) (g := fun _ => dxDiff dx (Caex (k + 1)) 0)
    (mu := fun _ => muC co nc k 0) (d := fun _ => dtDiff dt (sub2 Caex Ca) k 0)
    (eps := eps) (K := K) heps hK
    (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; simpa using h)
  simpa only [Finset.sum_singleton, mul_assoc] using hh

/-- **`J_6` 右边界分裂项 `(ΔD_M − ΔD_{M−1/2}) δ_x C_a(x_{M−1/2}) μ_{C,M} δ_t ξ_M` 的界**。 -/
theorem J6_bdryM_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (dDn dD : ℕ → ℝ) {eps K : ℝ}
    (heps : 0 < eps) (hK : 0 ≤ K)
    (h : (dDn M - dD (M - 1)) ^ 2 ≤ K) :
    |(dDn M - dD (M - 1)) * dxDiff dx (Caex (k + 1)) (M - 1)
        * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M|
      ≤ eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
        + K / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2) := by
  have hh := j4_coeff_sum (s := {M})
    (dA := fun _ => dDn M - dD (M - 1)) (g := fun _ => dxDiff dx (Caex (k + 1)) (M - 1))
    (mu := fun _ => muC co nc k M) (d := fun _ => dtDiff dt (sub2 Caex Ca) k M)
    (eps := eps) (K := K) heps hK
    (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; simpa using h)
  simpa only [Finset.sum_singleton, mul_assoc] using hh

/-- 五项三角不等式（4 加 1 减）：`|a+b+c+d−e| ≤ |a|+|b|+|c|+|d|+|e|`。 -/
theorem abs_add4_sub_le (a b c d e : ℝ) :
    |a + b + c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_add_le (a + b + c + d) (-e)
  have h2 := abs_add_le (a + b + c) d
  have h3 := abs_add_le (a + b) c
  have h4 := abs_add_le a b
  rw [abs_neg] at h1
  rw [sub_eq_add_neg]
  have n1 := abs_nonneg a
  have n2 := abs_nonneg b
  have n3 := abs_nonneg c
  have n4 := abs_nonneg d
  linarith

/-- **`J_6` 的整体界**：五个组成项的界之和（三角不等式）。 -/
theorem J6_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dKe dD dDw dDn dDwn : ℕ → ℝ) {eps K1 K2 K3 K4 K5 : ℝ}
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hdKe : ∀ j ∈ Finset.range M, (dKe j) ^ 2 ≤ K1)
    (hdD : ∀ j ∈ Finset.range M, (dD j) ^ 2 ≤ K2)
    (hdDw : ∀ j ∈ Finset.range M, (dDw j) ^ 2 ≤ K3)
    (hdD0 : (dDn 0 - dD 0) ^ 2 ≤ K4)
    (hdDM : (dDn M - dD (M - 1)) ^ 2 ≤ K5) :
    |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dKe dD dDw dDn dDwn|
      ≤ dx * (eps * (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2)
          + K1 / (4 * eps) * (∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2))
        + dx * (eps * (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2)
          + K2 / (4 * eps) * (∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2))
        + dx * (eps * (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j) ^ 2)
          + K3 / (4 * eps) * (∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2))
        + (eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
            + K4 / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2))
        + (eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
            + K5 / (4 * eps) * ((muC co nc k M) ^ 2
                * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)) := by
  unfold J6
  have h1 := J6_T_bound (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (k := k) (dt := dt) dKe (eps := eps) (K := K1) hdx hM heps hK1 hdKe
  have h2 := J6_Ca_bound (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) (dt := dt) dD (eps := eps) (K := K2) hdx hM heps hK2 hdD
  have h3 := J6_W_bound (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
    (W := W) (Wex := Wex) (k := k) (dt := dt) dDw (eps := eps) (K := K3) hdx hM heps hK3 hdDw
  have h4 := J6_bdry0_bound (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) (dt := dt) dDn dD (eps := eps) (K := K4) heps hK4 hdD0
  have h5 := J6_bdryM_bound (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) (dt := dt) dDn dD (eps := eps) (K := K5) heps hK5 hdDM
  have tri := abs_add4_sub_le
    (ip M dx (Lx M dx dKe (Tex (k + 1)))
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j))
    (ip M dx (Lx M dx dD (Caex (k + 1)))
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    (ip M dx (Lx M dx dDw (Wex (k + 1)))
        (fun j => dtDiff dt (sub2 Wex W) k j))
    ((dDn 0 - dD 0) * dxDiff dx (Caex (k + 1)) 0
        * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
    ((dDn M - dD (M - 1)) * dxDiff dx (Caex (k + 1)) (M - 1)
        * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
  linarith

/-- **`J_7` 的时间求和**（`j7_time_sum` 的实例化）：
若逐层 `|J_7^k| ≤ c(Δx²+Δt)` 且 `(m+1)Δt ≤ T_e`，则
`Δt Σ_{k≤m} |J_7^k| ≤ T_e·c(Δx²+Δt)`。 -/
theorem J7_time_sum_bound {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {dt dx c Te : ℝ} {m : ℕ}
    (rT0 rTM rC0 rCM rW0 rWM : ℕ → ℝ)
    (hdt : 0 ≤ dt) (hc : 0 ≤ c) (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (h : ∀ k, k ≤ m →
      |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)| ≤ c * (dx ^ 2 + dt)) :
    dt * (∑ k ∈ Finset.range (m + 1),
        |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
            (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|)
      ≤ Te * (c * (dx ^ 2 + dt)) :=
  j7_time_sum (r := fun k =>
      J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)) hdt hc hTe h

/-- **`J_2` 温度扩散和的时间步形式**（`diffDiv_time_leibniz`，取 `K := co.Ke k`、`μ := muT`）。 -/
theorem J2_T_telescope {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    - (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
          * dxDiff dx (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j * dx)
      = - (((∑ j ∈ Finset.range M, co.Ke k j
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
                * dxDiff dx (muT co nc k) j * dx)) := by
  rw [diffDiv_time_leibniz hdx hdt (fun j => co.Ke k j) (muT co nc k) (sub2 Tex T) k]

/-- **`J_2` 水蒸气扩散和的时间步形式**（取 `K := co.D_half k`、`μ := muC`）。 -/
theorem J2_Ca_telescope {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    - (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * dxDiff dx (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j * dx)
      = - (((∑ j ∈ Finset.range M, co.D_half k j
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
                * dxDiff dx (muC co nc k) j * dx)) := by
  rw [diffDiv_time_leibniz hdx hdt (fun j => co.D_half k j) (muC co nc k) (sub2 Caex Ca) k]

/-- **`J_2` 自由水扩散和的时间步形式**（`grad_time_step`，`K := co.Dw k`、无 μ 权）。 -/
theorem J2_W_telescope {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {W Wex : ℕ → ℕ → ℝ} {k : ℕ} (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    - (∑ j ∈ Finset.range M, co.Dw k j * dxDiff dx (sub2 Wex W (k + 1)) j
          * dxDiff dx (dtDiff dt (sub2 Wex W) k) j * dx)
      = - (((∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W k) j) ^ 2 * dx)) / (2 * dt))
        - dt / 2 * (∑ j ∈ Finset.range M,
            co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx) := by
  have hg := grad_time_step (M := M) (dx := dx) hdt (fun j => co.Dw k j) (sub2 Wex W) k
  have hg' : (∑ j ∈ Finset.range M, co.Dw k j * dxDiff dx (sub2 Wex W (k + 1)) j
        * dxDiff dx (dtDiff dt (sub2 Wex W) k) j * dx)
      = ((∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
            - (∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M,
            co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx) := hg
  rw [hg']
  ring

/-- **`J_2` 的逐步展开形式**：把 `J2_eq` 的三个扩散和换成 `J2_*_telescope` 的右端。 -/
theorem J2_telescoped {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hM : 1 ≤ M) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = - (((∑ j ∈ Finset.range M, co.Ke k j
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
        - (((∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W k) j) ^ 2 * dx)) / (2 * dt))
        - dt / 2 * (∑ j ∈ Finset.range M,
            co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
        - (muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0
        - (muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M
        - (muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M
        + (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M := by
  rw [J2_eq hdx hM]
  simp only [sub_eq_add_neg]
  rw [J2_T_telescope (p := p) (nc := nc) hdx hdt, J2_Ca_telescope (p := p) (nc := nc) hdx hdt, J2_W_telescope (p := p) (nc := nc) hdx hdt]
  simp only [sub_eq_add_neg]
  ring

/-- **`J_2` 温度权变余项的界**（`j3_convection` 型 Young）：

`|Σ_{j<M} K_e·δ_xe^{k+1}·((δ_te)_j+(δ_te)_{j+1})/2·δ_xμ_T·Δx|`
`≤ Δx·(ε·Σ(avg…)² + Amax²/(4ε)·Σ(δ_xe^{k+1})²)`，其中 `Amax` 控制 `|K_e·δ_xμ_T|`。 -/
theorem wtvar_T_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} {Amax eps : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hAmax : 0 ≤ Amax)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ Amax) :
    |∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
        * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
        * dxDiff dx (muT co nc k) j * dx|
      ≤ dx * (eps * (∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
          + (Amax ^ 2 * 1 ^ 2 / (4 * eps))
              * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)) := by
  rw [show (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
        * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
        * dxDiff dx (muT co nc k) j * dx)
      = dx * (∑ j ∈ Finset.range M,
          (co.Ke k j * dxDiff dx (muT co nc k) j * dxDiff dx (sub2 Tex T (k + 1)) j)
            * (1 * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2))) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [abs_mul, abs_of_pos hdx]
  exact mul_le_mul_of_nonneg_left (j3_convection (s := Finset.range M)
    (aT := fun j => co.Ke k j * dxDiff dx (muT co nc k) j)
    (muT := fun _ => (1 : ℝ))
    (gde := fun j => dxDiff dx (sub2 Tex T (k + 1)) j)
    (dtE := fun j => (dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
    heps hAmax (by norm_num) (by intro j hj; exact hA j hj) (by intro j hj; simp)) hdx.le

/-- **`J_2` 水蒸气权变余项的界**（同型，`D_half`、`μ_C`）。 -/
theorem wtvar_Ca_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {Amax eps : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hAmax : 0 ≤ Amax)
    (hA : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ Amax) :
    |∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
        * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
        * dxDiff dx (muC co nc k) j * dx|
      ≤ dx * (eps * (∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2)
          + (Amax ^ 2 * 1 ^ 2 / (4 * eps))
              * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by
  rw [show (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
        * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
        * dxDiff dx (muC co nc k) j * dx)
      = dx * (∑ j ∈ Finset.range M,
          (co.D_half k j * dxDiff dx (muC co nc k) j * dxDiff dx (sub2 Caex Ca (k + 1)) j)
            * (1 * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2))) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [abs_mul, abs_of_pos hdx]
  exact mul_le_mul_of_nonneg_left (j3_convection (s := Finset.range M)
    (aT := fun j => co.D_half k j * dxDiff dx (muC co nc k) j)
    (muT := fun _ => (1 : ℝ))
    (gde := fun j => dxDiff dx (sub2 Caex Ca (k + 1)) j)
    (dtE := fun j => (dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
    heps hAmax (by norm_num) (by intro j hj; exact hA j hj) (by intro j hj; simp)) hdx.le

/-- **三因子 Young**：`|a·b·d| ≤ ε·d² + (a²b²)/(4ε)`（`ε > 0`）。 -/
theorem abs_mul_mul_le (a b d eps : ℝ) (heps : 0 < eps) :
    |a * b * d| ≤ eps * d ^ 2 + (a ^ 2 * b ^ 2) / (4 * eps) := by
  have h : |a| * |b| * |d| ≤ eps * d ^ 2 + |a| ^ 2 * |b| ^ 2 / (4 * eps) := by
    have hq := sq_nonneg (2 * eps * |d| - |a| * |b|)
    have hd : |d| ^ 2 = d ^ 2 := sq_abs d
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb : |b| ^ 2 = b ^ 2 := sq_abs b
    have e1 : (0 : ℝ) < 4 * eps := by linarith
    have hq' : 0 ≤ 4 * eps ^ 2 * d ^ 2 - 4 * eps * |d| * (|a| * |b|) + (|a| * |b|) ^ 2 := by
      nlinarith [hq, hd]
    have hmul : 4 * eps * (|a| * |b| * |d|)
        ≤ 4 * eps * (eps * d ^ 2 + |a| ^ 2 * |b| ^ 2 / (4 * eps)) := by
      have h1 : (|a| * |b|) ^ 2 = |a| ^ 2 * |b| ^ 2 := by ring
      rw [h1] at hq'
      have h2 : 4 * eps * (eps * d ^ 2 + |a| ^ 2 * |b| ^ 2 / (4 * eps))
          = 4 * eps ^ 2 * d ^ 2 + |a| ^ 2 * |b| ^ 2 := by
        field_simp
      rw [h2]
      nlinarith [hq']
    nlinarith [hmul, e1]
  calc |a * b * d| = |a| * |b| * |d| := by
        rw [abs_mul, abs_mul]
    _ ≤ eps * d ^ 2 + |a| ^ 2 * |b| ^ 2 / (4 * eps) := h
    _ = eps * d ^ 2 + a ^ 2 * b ^ 2 / (4 * eps) := by
        rw [sq_abs a, sq_abs b]

/-- **`J_2` 的 `T` 左 Robin 项**：`|(μ_T/R_{t0}) e_0 δ_te_0| ≤ ε(δ_te_0)² + ((μ_T/R_{t0})²(e_0)²)/(4ε)`。 -/
theorem J2_robin_T0_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ} (heps : 0 < eps) :
    |(muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0|
      ≤ eps * (dtDiff dt (sub2 Tex T) k 0) ^ 2
        + ((muT co nc k 0 / p.Rt0) ^ 2 * (sub2 Tex T (k + 1) 0) ^ 2) / (4 * eps) :=
  abs_mul_mul_le _ _ _ eps heps

/-- **`J_2` 的 `T` 右 Robin 项**。 -/
theorem J2_robin_TM_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ} (heps : 0 < eps) :
    |(muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M|
      ≤ eps * (dtDiff dt (sub2 Tex T) k M) ^ 2
        + ((muT co nc k M / RtM p) ^ 2 * (sub2 Tex T (k + 1) M) ^ 2) / (4 * eps) :=
  abs_mul_mul_le _ _ _ eps heps

/-- **`J_2` 的 `Ca` 左 Robin 项**。 -/
theorem J2_robin_Ca0_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ} (heps : 0 < eps) :
    |(muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0|
      ≤ eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
        + ((muC co nc k 0 / p.Rd0) ^ 2 * (sub2 Caex Ca (k + 1) 0) ^ 2) / (4 * eps) :=
  abs_mul_mul_le _ _ _ eps heps

/-- **`J_2` 的 `Ca` 右 Robin 项**。 -/
theorem J2_robin_CaM_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ} (heps : 0 < eps) :
    |(muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M|
      ≤ eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
        + ((muC co nc k M / RdM p) ^ 2 * (sub2 Caex Ca (k + 1) M) ^ 2) / (4 * eps) :=
  abs_mul_mul_le _ _ _ eps heps

/-- **`J_2` 四个 Robin 项的和界**（由 `J2_robin_*_bound` 相加）。 -/
theorem J2_robin_sum_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ} (heps : 0 < eps) :
    |(muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0|
      + |(muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M|
      + |(muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0|
      + |(muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M|
      ≤ eps * ((dtDiff dt (sub2 Tex T) k 0) ^ 2 + (dtDiff dt (sub2 Tex T) k M) ^ 2
          + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + (1 / (4 * eps)) * (((muT co nc k 0 / p.Rt0) ^ 2 * (sub2 Tex T (k + 1) 0) ^ 2)
            + ((muT co nc k M / RtM p) ^ 2 * (sub2 Tex T (k + 1) M) ^ 2)
            + ((muC co nc k 0 / p.Rd0) ^ 2 * (sub2 Caex Ca (k + 1) 0) ^ 2)
            + ((muC co nc k M / RdM p) ^ 2 * (sub2 Caex Ca (k + 1) M) ^ 2)) := by
  have h1 := J2_robin_T0_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc) (T := T) (Tex := Tex) (k := k) (eps := eps) heps
  have h2 := J2_robin_TM_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc) (T := T) (Tex := Tex) (k := k) (eps := eps) heps
  have h3 := J2_robin_Ca0_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc) (Ca := Ca) (Caex := Caex) (k := k) (eps := eps) heps
  have h4 := J2_robin_CaM_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc) (Ca := Ca) (Caex := Caex) (k := k) (eps := eps) heps
  have hRHS : eps * ((dtDiff dt (sub2 Tex T) k 0) ^ 2 + (dtDiff dt (sub2 Tex T) k M) ^ 2
          + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + (1 / (4 * eps)) * (((muT co nc k 0 / p.Rt0) ^ 2 * (sub2 Tex T (k + 1) 0) ^ 2)
            + ((muT co nc k M / RtM p) ^ 2 * (sub2 Tex T (k + 1) M) ^ 2)
            + ((muC co nc k 0 / p.Rd0) ^ 2 * (sub2 Caex Ca (k + 1) 0) ^ 2)
            + ((muC co nc k M / RdM p) ^ 2 * (sub2 Caex Ca (k + 1) M) ^ 2))
      = (eps * (dtDiff dt (sub2 Tex T) k 0) ^ 2
            + ((muT co nc k 0 / p.Rt0) ^ 2 * (sub2 Tex T (k + 1) 0) ^ 2) / (4 * eps))
        + (eps * (dtDiff dt (sub2 Tex T) k M) ^ 2
            + ((muT co nc k M / RtM p) ^ 2 * (sub2 Tex T (k + 1) M) ^ 2) / (4 * eps))
        + (eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
            + ((muC co nc k 0 / p.Rd0) ^ 2 * (sub2 Caex Ca (k + 1) 0) ^ 2) / (4 * eps))
        + (eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
            + ((muC co nc k M / RdM p) ^ 2 * (sub2 Caex Ca (k + 1) M) ^ 2) / (4 * eps)) := by ring
  rw [hRHS]
  linarith [h1, h2, h3, h4]

/-- **两个权变余项的和界**（`wtvar_{T,Ca}_bound` 相加）。 -/
theorem wtvar_sum_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {AmaxT AmaxC eps : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC) :
    |∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
        * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
        * dxDiff dx (muT co nc k) j * dx|
      + |∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
        * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
        * dxDiff dx (muC co nc k) j * dx|
      ≤ dx * (eps * ((∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
            + (∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
          + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps))
              * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
          + (AmaxC ^ 2 * 1 ^ 2 / (4 * eps))
              * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by
  have h1 := wtvar_T_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (k := k) (Amax := AmaxT) (eps := eps) hdx heps hAmaxT hA
  have h2 := wtvar_Ca_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) (Amax := AmaxC) (eps := eps) hdx heps hAmaxC hB
  have hRHS : dx * (eps * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps)) * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      + (AmaxC ^ 2 * 1 ^ 2 / (4 * eps)) * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
    = (dx * (eps * (∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
          + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps))
              * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)))
      + (dx * (eps * (∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2)
          + (AmaxC ^ 2 * 1 ^ 2 / (4 * eps))
              * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))) := by ring
  rw [hRHS]
  linarith [h1, h2]

/-- **两个边界分裂项的和界**（`J6_bdry{0,M}_bound` 相加，取 `dDn := D_node`、`dD := D_half`）。 -/
theorem J2_split_sum_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {eps K1 K2 : ℝ}
    (heps : 0 < eps) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (h1 : (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (h2 : (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2) :
    |(co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0|
      + |(co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M|
      ≤ eps * ((dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + K1 / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2) := by
  have hb1 : |(co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0|
      ≤ eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
        + K1 / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2) := by
    have h := j4_coeff_sum (s := {0})
      (dA := fun _ => co.D_node k 0 - co.D_half k 0)
      (g := fun _ => dxDiff dx (sub2 Caex Ca (k + 1)) 0)
      (mu := fun _ => muC co nc k 0)
      (d := fun _ => dtDiff dt (sub2 Caex Ca) k 0)
      (eps := eps) (K := K1) heps hK1
      (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; simpa using h1)
    simpa only [Finset.sum_singleton, mul_assoc] using h
  have hb2 : |(co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M|
      ≤ eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2) := by
    have h := j4_coeff_sum (s := {M})
      (dA := fun _ => co.D_node k M - co.D_half k (M - 1))
      (g := fun _ => dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
      (mu := fun _ => muC co nc k M)
      (d := fun _ => dtDiff dt (sub2 Caex Ca) k M)
      (eps := eps) (K := K2) heps hK2
      (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; simpa using h2)
    simpa only [Finset.sum_singleton, mul_assoc] using h
  have hRHS2 : eps * ((dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + K1 / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)
      = (eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
            + K1 / (4 * eps) * ((muC co nc k 0) ^ 2
                * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2))
        + (eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
            + K2 / (4 * eps) * ((muC co nc k M) ^ 2
                * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)) := by ring
  rw [hRHS2]
  linarith [hb1, hb2]

/-- **`J_6` 的 `j6_combine` 形**：五项界合并为 `ε·H + (Kmax/(4ε))·D`。 -/
theorem J6_le_shape {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dKe dD dDw dDn dDwn : ℕ → ℝ) {eps K1 K2 K3 K4 K5 Kmax : ℝ}
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hm1 : K1 ≤ Kmax) (hm2 : K2 ≤ Kmax) (hm3 : K3 ≤ Kmax) (hm4 : K4 ≤ Kmax)
    (hm5 : K5 ≤ Kmax)
    (hdKe : ∀ j ∈ Finset.range M, (dKe j) ^ 2 ≤ K1)
    (hdD : ∀ j ∈ Finset.range M, (dD j) ^ 2 ≤ K2)
    (hdDw : ∀ j ∈ Finset.range M, (dDw j) ^ 2 ≤ K3)
    (hdD0 : (dDn 0 - dD 0) ^ 2 ≤ K4)
    (hdDM : (dDn M - dD (M - 1)) ^ 2 ≤ K5) :
    |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dKe dD dDw dDn dDwn|
      ≤ eps * (dx * ((∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2)
            + (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2)
            + (∑ j ∈ Finset.range M,
              (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2))
          + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + (Kmax / (4 * eps)) * (dx * ((∑ j ∈ Finset.range M,
              (dxDiff dx (Tex (k + 1)) j) ^ 2)
            + (∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2)
            + (∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2))
          + ((muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
          + ((muC co nc k M) ^ 2 * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)) := by
  have h6 := J6_bound (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (dKe := dKe) (dD := dD) (dDw := dDw) (dDn := dDn) (dDwn := dDwn)
    (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (K5 := K5)
    hdx hM heps hK1 hK2 hK3 hK4 hK5 hdKe hdD hdDw hdD0 hdDM
  -- 非负事实
  have n_e : 0 ≤ dx * ∑ j ∈ Finset.range M,
      (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range M,
        (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    positivity
  have n_C : 0 ≤ dx * ∑ j ∈ Finset.range M,
      (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range M,
        (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    positivity
  have n_W : 0 ≤ dx * ∑ j ∈ Finset.range M,
      (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range M, (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    positivity
  have n_Tex : 0 ≤ dx * ∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    positivity
  have n_Cex : 0 ≤ dx * ∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    positivity
  have n_Wex : 0 ≤ dx * ∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    positivity
  have nK0 : 0 ≤ (muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2 := by positivity
  have nKM : 0 ≤ (muC co nc k M) ^ 2 * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2 := by positivity
  have hKe : Kmax / (4 * eps) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2)
      ≥ K1 / (4 * eps) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hdx) (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * eps)]
    linarith
  have hCd : Kmax / (4 * eps) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2)
      ≥ K2 / (4 * eps) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hdx) (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * eps)]
    linarith
  have hWd : Kmax / (4 * eps) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2)
      ≥ K3 / (4 * eps) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hdx) (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * eps)]
    linarith
  have hB0 : Kmax / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
      ≥ K4 / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ nK0
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * eps)]
    linarith
  have hBM : Kmax / (4 * eps) * ((muC co nc k M) ^ 2 * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)
      ≥ K5 / (4 * eps) * ((muC co nc k M) ^ 2 * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ nKM
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * eps)]
    linarith
  have hdis : (dx * (eps * (∑ j ∈ Finset.range M,
            (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2)
          + K1 / (4 * eps) * (∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2))
      + dx * (eps * (∑ j ∈ Finset.range M,
            (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2)
          + K2 / (4 * eps) * (∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2))
      + dx * (eps * (∑ j ∈ Finset.range M,
            (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2)
          + K3 / (4 * eps) * (∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2))
      + (eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
          + K4 / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2))
      + (eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2
          + K5 / (4 * eps) * ((muC co nc k M) ^ 2 * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)))
    = eps * (dx * ((∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2)
            + (∑ j ∈ Finset.range M,
              (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2)
            + (∑ j ∈ Finset.range M,
              (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2))
          + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + ((K1 / (4 * eps)) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Tex (k + 1)) j) ^ 2)
          + (K2 / (4 * eps)) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Caex (k + 1)) j) ^ 2)
          + (K3 / (4 * eps)) * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (Wex (k + 1)) j) ^ 2)
          + (K4 / (4 * eps)) * ((muC co nc k 0) ^ 2 * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
          + (K5 / (4 * eps)) * ((muC co nc k M) ^ 2 * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)) := by
    ring
  rw [hdis] at h6
  nlinarith [h6, hKe, hCd, hWd, hB0, hBM, n_e, n_C, n_W, n_Tex, n_Cex, n_Wex, nK0, nKM,
    hK1, hK2, hK3, hK4, hK5, hm1, hm2, hm3, hm4, hm5]

/-- 三项平方和不等式：`(a+b+c)² ≤ 3(a²+b²+c²)`。 -/
theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- `ip` 的三项组合：`⟨a+b+c, a+b+c⟩ ≤ 3(⟨a,a⟩+⟨b,b⟩+⟨c,c⟩)`（`Δx ≥ 0`）。 -/
theorem ip_sum_three_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (a b c : Grid) :
    ip M dx (fun j => a j + b j + c j) (fun j => a j + b j + c j)
      ≤ 3 * (ip M dx a a + ip M dx b b + ip M dx c c) := by
  unfold ip
  have h1 : ∀ j ∈ Finset.range (M + 1),
      wMac M dx j * (a j + b j + c j) * (a j + b j + c j)
        ≤ 3 * (wMac M dx j * a j * a j + wMac M dx j * b j * b j
          + wMac M dx j * c j * c j) := by
    intro j _
    have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
    nlinarith [sq_add_three_le (a j) (b j) (c j), hw]
  have hsum := Finset.sum_le_sum h1
  have hRHS : (∑ j ∈ Finset.range (M + 1), 3 * (wMac M dx j * a j * a j
        + wMac M dx j * b j * b j + wMac M dx j * c j * c j))
      = 3 * ((∑ j ∈ Finset.range (M + 1), wMac M dx j * a j * a j)
        + (∑ j ∈ Finset.range (M + 1), wMac M dx j * b j * b j)
        + (∑ j ∈ Finset.range (M + 1), wMac M dx j * c j * c j)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [hsum, hRHS]

/-- **`J_5` 切线项的分解**：`|⟨ΔΓ_ce, λμ_Tδ_te − μ_Cδ_tξ + δ_tζ⟩|`
`≤ (ε/2)⟨ΔΓ_ce,ΔΓ_ce⟩ + (3/(2ε))·(⟨λμ_Tδ_te⟩ + ⟨μ_Cδ_tξ⟩ + ⟨δ_tζ⟩)`。 -/
theorem J5_tangent_decomp {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (dGam : ℕ → ℝ) :
    |ip M dx dGam (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
        + dtDiff dt (sub2 Wex W) k j)|
      ≤ (eps / 2) * ip M dx dGam dGam
        + (3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j)) := by
  have h1 := J5_tangent_young (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    hdx.le heps dGam
  have h2 := ip_sum_three_le (M := M) (dx := dx) hdx
    (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    (fun j => -(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
    (fun j => dtDiff dt (sub2 Wex W) k j)
  have hv : (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
        + dtDiff dt (sub2 Wex W) k j)
      = (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
          + (-(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
          + dtDiff dt (sub2 Wex W) k j) := by
    funext j
    ring
  rw [hv] at h1 ⊢
  have h2' : ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        + (-(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + dtDiff dt (sub2 Wex W) k j)
      (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        + (-(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + dtDiff dt (sub2 Wex W) k j)
      ≤ 3 * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          + ip M dx (fun j => -(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
            (fun j => -(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
          + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
            (fun j => dtDiff dt (sub2 Wex W) k j)) := h2
  have h2'' : ip M dx (fun j => -(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        (fun j => -(muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      = ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
    unfold ip
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h2''] at h2'
  have h3 := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ 1 / (2 * eps))
  have h4 : (1 / (2 * eps)) * (3 * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
        (fun j => dtDiff dt (sub2 Wex W) k j)))
      = (3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
          (fun j => dtDiff dt (sub2 Wex W) k j)) := by ring
  linarith [h1, h3, h4]

/-- **`J_5` 三个“系数差”内积项的和界**（`J5_{Cv,eps,rhos}_young` 相加）。 -/
theorem J5_three_ips_sum {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {eps : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps)
    (CvEx dTEx epsEx dCaEx rhosEx dWEx : ℕ → ℝ) :
    |ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)|
      + |ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
      + |ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        (fun j => dtDiff dt (sub2 Wex W) k j)|
      ≤ (eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
              (fun j => (co.Cv k j - CvEx j) * dTEx j)
            + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
              (fun j => (co.eps k j - epsEx j) * dCaEx j)
            + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
              (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j))
        + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j)) := by
  have h1 := J5_Cv_young (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (k := k) hdx.le heps CvEx dTEx
  have h2 := J5_eps_young (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) hdx.le heps epsEx dCaEx
  have h3 := J5_rhos_young (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (W := W) (Wex := Wex) (k := k) hdx.le heps rhosEx dWEx
  have hR : (eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
          (fun j => (co.Cv k j - CvEx j) * dTEx j)
        + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
          (fun j => (co.eps k j - epsEx j) * dCaEx j)
        + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
          (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j))
      + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
          (fun j => dtDiff dt (sub2 Wex W) k j))
      = ((eps / 2) * ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
              (fun j => (co.Cv k j - CvEx j) * dTEx j)
          + (1 / (2 * eps)) * ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + ((eps / 2) * ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
              (fun j => (co.eps k j - epsEx j) * dCaEx j)
          + (1 / (2 * eps)) * ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + ((eps / 2) * ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
              (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
          + (1 / (2 * eps)) * ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j)) := by ring
  linarith [h1, h2, h3, hR]

/-- **`J_5` 的 `R`-和项界**（`j4_coeff_sum` 作用在 `s := Ico 1 M` 的三项上）。 -/
theorem J5_R_sum_bound {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (R1 R2 R3 : ℕ → ℝ) {eps K1 K2 K3 : ℝ}
    (hdx : 0 ≤ dx) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (h1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (h2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (h3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3) :
    |dx * (∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        + R2 j * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
        + R3 j * dtDiff dt (sub2 Wex W) k j))|
      ≤ dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
            + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
            + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
          + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
  have hA1 : |∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j)|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
        + K1 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)) := by
    simpa using j4_coeff_sum (s := Finset.Ico 1 M)
      (dA := fun j => R1 j * muT co nc k j) (g := fun _ => (1 : ℝ))
      (mu := fun _ => (1 : ℝ)) (d := fun j => dtDiff dt (sub2 Tex T) k j)
      (eps := eps) (K := K1) heps hK1 h1
  have hA2 : |∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j)|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + K2 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)) := by
    simpa using j4_coeff_sum (s := Finset.Ico 1 M)
      (dA := fun j => R2 j * muC co nc k j) (g := fun _ => (1 : ℝ))
      (mu := fun _ => (1 : ℝ)) (d := fun j => dtDiff dt (sub2 Caex Ca) k j)
      (eps := eps) (K := K2) heps hK2 h2
  have hA3 : |∑ j ∈ Finset.Ico 1 M, (R3 j) * 1 * (1 * dtDiff dt (sub2 Wex W) k j)|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)
        + K3 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)) := by
    simpa using j4_coeff_sum (s := Finset.Ico 1 M)
      (dA := fun j => R3 j) (g := fun _ => (1 : ℝ))
      (mu := fun _ => (1 : ℝ)) (d := fun j => dtDiff dt (sub2 Wex W) k j)
      (eps := eps) (K := K3) heps hK3 h3
  have hsplit : (∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
        + R2 j * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
        + R3 j * dtDiff dt (sub2 Wex W) k j))
      = (∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R3 j) * 1 * (1 * dtDiff dt (sub2 Wex W) k j)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  have htri : |(∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R3 j) * 1 * (1 * dtDiff dt (sub2 Wex W) k j))|
      ≤ |∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j)|
        + |∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j)|
        + |∑ j ∈ Finset.Ico 1 M, (R3 j) * 1 * (1 * dtDiff dt (sub2 Wex W) k j)| := by
    have a := abs_add_le
      (∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j))
      (∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j))
    have b := abs_add_le
      ((∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j)))
      (∑ j ∈ Finset.Ico 1 M, (R3 j) * 1 * (1 * dtDiff dt (sub2 Wex W) k j))
    linarith [a, b]
  rw [hsplit, abs_mul, abs_of_nonneg hdx]
  have hmain : |(∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) * 1 * (1 * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) * 1 * (1 * dtDiff dt (sub2 Caex Ca) k j))
        + (∑ j ∈ Finset.Ico 1 M, (R3 j) * 1 * (1 * dtDiff dt (sub2 Wex W) k j))|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
        + eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)
        + K1 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))
        + K2 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))
        + K3 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)) := by
    linarith [htri, hA1, hA2, hA3]
  have hmul := mul_le_mul_of_nonneg_left hmain hdx
  have hrhs : dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
        + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
      = dx * (eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
        + eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)
        + K1 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))
        + K2 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))
        + K3 / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by ring
  rw [hrhs]
  exact hmul

/-- 除以 2ε 的系数恒等式：`3/(2ε) + 1/(2ε) = 2/ε`（`ε ≠ 0`）。 -/
theorem div_three_two_add (eps : ℝ) (heps : eps ≠ 0) :
    3 / (2 * eps) + 1 / (2 * eps) = 2 / eps := by
  field_simp
  ring

/-- `J_5` 总界合并用的系数恒等式（`E, Jc, Th, R` 为任意实数）。 -/
theorem j5_coeff_identity (eps E Jc Th R : ℝ) (heps : eps ≠ 0) :
    (eps / 2) * E + (3 / (2 * eps)) * Th + ((eps / 2) * Jc + (1 / (2 * eps)) * Th) + R
      = (eps / 2) * (E + Jc) + (2 / eps) * Th + R := by
  have hsc : 3 / (2 * eps) + 1 / (2 * eps) = 2 / eps := div_three_two_add eps heps
  have h1 : (3 / (2 * eps)) * Th + (1 / (2 * eps)) * Th = (2 / eps) * Th := by
    rw [← add_mul, hsc]
  linarith [h1]

/-- **`J_5` 的总界**（右端取 `hmain` 的结合形式，避免结合律对齐问题）。 -/
theorem J5_le_total {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    {eps K1 K2 K3 : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (h1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (h2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (h3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ (eps / 2) * ip M dx dGam dGam
        + (3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
        + ((eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
                (fun j => (co.Cv k j - CvEx j) * dTEx j)
              + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
                (fun j => (co.eps k j - epsEx j) * dCaEx j)
              + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
                (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j))
          + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
                (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
                (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
                (fun j => dtDiff dt (sub2 Wex W) k j)))
        + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
            + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
  unfold J5
  set A := ip M dx dGam (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
      - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
      + dtDiff dt (sub2 Wex W) k j) with hA
  set B1 := ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) with hB1
  set B2 := ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) with hB2
  set B3 := ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
      (fun j => dtDiff dt (sub2 Wex W) k j) with hB3
  set R := dx * (∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
      + R2 j * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
      + R3 j * dtDiff dt (sub2 Wex W) k j)) with hR
  have hA' := J5_tangent_decomp (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k) hdx heps dGam
  have hB' := J5_three_ips_sum (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k) hdx heps
    CvEx dTEx epsEx dCaEx rhosEx dWEx
  have hR' := J5_R_sum_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    R1 R2 R3 hdx.le heps hK1 hK2 hK3 h1 h2 h3
  have habs : A + B1 + B2 + B3 + R ≤ |A| + |B1| + |B2| + |B3| + |R| := by
    have x1 := le_abs_self A
    have x2 := le_abs_self B1
    have x3 := le_abs_self B2
    have x4 := le_abs_self B3
    have x5 := le_abs_self R
    linarith [x1, x2, x3, x4, x5]
  have hmain : |A| + |B1| + |B2| + |B3| + |R|
      ≤ (eps / 2) * ip M dx dGam dGam
        + (3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
        + ((eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
                (fun j => (co.Cv k j - CvEx j) * dTEx j)
              + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
                (fun j => (co.eps k j - epsEx j) * dCaEx j)
              + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
                (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j))
          + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
                (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
                (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
                (fun j => dtDiff dt (sub2 Wex W) k j)))
        + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
            + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
    linarith [hA', hB', hR']
  exact le_trans habs hmain

/-- **`J_5` 的三段分解**（`est_J5` 的 `hJ : J5 ≤ A1 + A2 + A3`）：
`A1 := (ε/2)E`，`A2 := (3/(2ε))Θ + (ε/2)J_c`，`A3 := (1/(2ε))Θ + R`。 -/
theorem J5_le_A123 {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    {eps K1 K2 K3 : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (h1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (h2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (h3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ (eps / 2) * ip M dx dGam dGam
        + ((3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
          + (eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
                (fun j => (co.Cv k j - CvEx j) * dTEx j)
              + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
                (fun j => (co.eps k j - epsEx j) * dCaEx j)
              + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
                (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)))
        + ((1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
          + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
                + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
                + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
              + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))) := by
  have h := J5_le_total (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
    hdx heps hK1 hK2 hK3 h1 h2 h3
  have hring : (eps / 2) * ip M dx dGam dGam
        + (3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
        + ((eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
                (fun j => (co.Cv k j - CvEx j) * dTEx j)
              + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
                (fun j => (co.eps k j - epsEx j) * dCaEx j)
              + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
                (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j))
          + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
                (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
                (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
                (fun j => dtDiff dt (sub2 Wex W) k j)))
        + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
            + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
      = (eps / 2) * ip M dx dGam dGam
        + ((3 / (2 * eps)) * (ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
          + (eps / 2) * (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
                (fun j => (co.Cv k j - CvEx j) * dTEx j)
              + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
                (fun j => (co.eps k j - epsEx j) * dCaEx j)
              + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
                (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)))
        + ((1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
          + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
                + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
                + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
              + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))) := by ring
  linarith [h, hring]

/-- **加权内积的系数界**：若 `|f| ≤ c` 且 `c ≥ 0`，则
`⟨f·g, f·g⟩ ≤ c²·⟨g, g⟩`（`Δx > 0`）。 -/
theorem ip_mul_sq_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {f g : Grid} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ j, |f j| ≤ c) :
    ip M dx (fun j => f j * g j) (fun j => f j * g j)
      ≤ c ^ 2 * ip M dx g g := by
  unfold ip
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have h1 : (f j) ^ 2 ≤ c ^ 2 := by
    have h2 := hf j
    nlinarith [abs_nonneg (f j), sq_abs (f j), hc]
  have h2 : (f j) ^ 2 * (g j) ^ 2 ≤ c ^ 2 * (g j) ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (g j))
  have h3 : wMac M dx j * ((f j) ^ 2 * (g j) ^ 2)
      ≤ wMac M dx j * (c ^ 2 * (g j) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hw
  have e1 : wMac M dx j * (f j * g j) * (f j * g j)
      = wMac M dx j * ((f j) ^ 2 * (g j) ^ 2) := by ring
  have e2 : c ^ 2 * (wMac M dx j * g j * g j)
      = wMac M dx j * (c ^ 2 * (g j) ^ 2) := by ring
  rw [e1, e2]
  exact h3

/-- `ip` 的自积 = `l2sq`：`⟨g,g⟩ = l2sq M dx g`。 -/
theorem ip_self_eq_l2sq {M : ℕ} {dx : ℝ} (g : Grid) :
    ip M dx g g = l2sq M dx g := by
  unfold ip l2sq
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **`J_5` 的 `Θ` 的耗散界**：三项 μ 加权自积 `≤ c₁²·l2sq(δ_te) + c₂²·l2sq(δ_tξ) + l2sq(δ_tζ)`。 -/
theorem J5_Theta_le {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {c1 c2 : ℝ}
    (hdx : 0 < dx) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h1 : ∀ j, |co.lam k j * muT co nc k j| ≤ c1)
    (h2 : ∀ j, |muC co nc k j| ≤ c2) :
    ip M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
        (fun j => dtDiff dt (sub2 Wex W) k j)
      ≤ c1 ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + c2 ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k) := by
  have a1 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => co.lam k j * muT co nc k j) (g := fun j => dtDiff dt (sub2 Tex T) k j)
    (c := c1) hc1 h1
  have a2 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muC co nc k j) (g := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (c := c2) hc2 h2
  have e1 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dtDiff dt (sub2 Tex T) k)
  have e2 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dtDiff dt (sub2 Caex Ca) k)
  have e3 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dtDiff dt (sub2 Wex W) k)
  rw [e1] at a1
  rw [e2] at a2
  rw [e3]
  linarith [a1, a2]

/-- **`J_5` 的 `J_c`（系数差自积）的界**：
`≤ c₁²·l2sq(dT_ex) + c₂²·l2sq(dCa_ex) + c₃²·l2sq(dW_ex)`。 -/
theorem J5_Jc_le {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (CvEx dTEx epsEx dCaEx rhosEx dWEx : ℕ → ℝ) {c1 c2 c3 : ℝ}
    (hdx : 0 < dx) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (h1 : ∀ j, |co.Cv k j - CvEx j| ≤ c1)
    (h2 : ∀ j, |co.eps k j - epsEx j| ≤ c2)
    (h3 : ∀ j, |p.rho * (1 - co.eps k j) - rhosEx j| ≤ c3) :
    ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
        (fun j => (co.Cv k j - CvEx j) * dTEx j)
      + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
        (fun j => (co.eps k j - epsEx j) * dCaEx j)
      + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
      ≤ c1 ^ 2 * l2sq M dx dTEx + c2 ^ 2 * l2sq M dx dCaEx + c3 ^ 2 * l2sq M dx dWEx := by
  have a1 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => co.Cv k j - CvEx j) (g := dTEx) (c := c1) hc1 h1
  have a2 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => co.eps k j - epsEx j) (g := dCaEx) (c := c2) hc2 h2
  have a3 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => p.rho * (1 - co.eps k j) - rhosEx j) (g := dWEx) (c := c3) hc3 h3
  have e1 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dTEx)
  have e2 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dCaEx)
  have e3 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dWEx)
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  linarith [a1, a2, a3]

/-- `l2sq` 的三角型界：`l2sq (u+v) ≤ 2(l2sq u + l2sq v)`（`Δx > 0`）。 -/
theorem l2sq_add_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (u v : Grid) :
    l2sq M dx (fun j => u j + v j) ≤ 2 * (l2sq M dx u + l2sq M dx v) := by
  unfold l2sq
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have h1 : (u j + v j) ^ 2 ≤ 2 * ((u j) ^ 2 + (v j) ^ 2) := by
    nlinarith [sq_nonneg (u j - v j)]
  have h2 : (u j + v j) ^ 2 * wMac M dx j ≤ 2 * ((u j) ^ 2 + (v j) ^ 2) * wMac M dx j := by
    nlinarith [h1, hw]
  linarith [h2]

/-- 内积的 Cauchy–Schwarz（`l2sq` 形式）：`|⟨u,v⟩| ≤ √‖u‖²·√‖v‖²`。 -/
theorem ip_abs_le_sqrt {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u v : Grid) :
    |ip M dx u v| ≤ Real.sqrt (l2sq M dx u) * Real.sqrt (l2sq M dx v) := by
  have h := ip_abs_le (M := M) (dx := dx) hdx u v
  have e1 : _root_.FVM.l2 M dx u = Real.sqrt (l2sq M dx u) := by
    rw [_root_.FVM.l2, ← ip_eq_FVM (M := M) (dx := dx) (f := u) (g := u), ip_self_eq_l2sq]
  have e2 : _root_.FVM.l2 M dx v = Real.sqrt (l2sq M dx v) := by
    rw [_root_.FVM.l2, ← ip_eq_FVM (M := M) (dx := dx) (f := v) (g := v), ip_self_eq_l2sq]
  rw [e1, e2] at h
  exact h

/-- 逐点绝对值界 ⟹ `l2sq` 界：`|f| ≤ g` ⟹ `l2sq f ≤ l2sq g`（`Δx > 0`）。 -/
theorem l2sq_le_of_abs_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {f g : Grid}
    (h : ∀ j, |f j| ≤ g j) : l2sq M dx f ≤ l2sq M dx g := by
  unfold l2sq
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have h2 := h j
  have h3 : 0 ≤ g j := le_trans (abs_nonneg (f j)) h2
  have h1 : (f j) ^ 2 ≤ (g j) ^ 2 := by
    have h4 : 0 ≤ g j - |f j| := by linarith
    have h5 : 0 ≤ g j + |f j| := by linarith [abs_nonneg (f j), h3]
    have h6 : 0 ≤ (g j - |f j|) * (g j + |f j|) := mul_nonneg h4 h5
    have h7 : (g j) ^ 2 - |f j| ^ 2 = (g j - |f j|) * (g j + |f j|) := by ring
    have h8 : |f j| ^ 2 = (f j) ^ 2 := sq_abs (f j)
    linarith [h6, h7, h8]
  exact mul_le_mul_of_nonneg_left h1 hw

/-- 逐点平方界 ⟹ `l2sq` 加权和界：`(f j)² ≤ G j` ⟹ `l2sq f ≤ Σ wMac·G`（`Δx > 0`）。 -/
theorem l2sq_le_sum_of_sq_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {f : Grid} {G : ℕ → ℝ}
    (h : ∀ j, (f j) ^ 2 ≤ G j) :
    l2sq M dx f ≤ ∑ j ∈ Finset.range (M + 1), wMac M dx j * G j := by
  unfold l2sq
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  exact mul_le_mul_of_nonneg_left (h j) hw

/-- 逐点绝对值界 ⟹ `l2sq` 加权和界：`|f j| ≤ g j` ⟹
`l2sq f ≤ Σ wMac·(g j)²`（`Δx > 0`）。 -/
theorem l2sq_le_sum_of_abs_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {f g : Grid}
    (h : ∀ j, |f j| ≤ g j) :
    l2sq M dx f ≤ ∑ j ∈ Finset.range (M + 1), wMac M dx j * (g j) ^ 2 := by
  apply l2sq_le_sum_of_sq_le hdx
  intro j
  have h2 := h j
  have h3 : 0 ≤ g j := le_trans (abs_nonneg (f j)) h2
  have h1 : (f j) ^ 2 ≤ (g j) ^ 2 := by
    have h4 : 0 ≤ g j - |f j| := by linarith
    have h5 : 0 ≤ g j + |f j| := by linarith [abs_nonneg (f j), h3]
    have h6 : 0 ≤ (g j - |f j|) * (g j + |f j|) := mul_nonneg h4 h5
    have h7 : (g j) ^ 2 - |f j| ^ 2 = (g j - |f j|) * (g j + |f j|) := by ring
    have h8 : |f j| ^ 2 = (f j) ^ 2 := sq_abs (f j)
    linarith [h6, h7, h8]
  exact h1

/-- 加权和的线性组合引理：`Σ (c·(w·a) + c·(w·b)) = c·Σ(w·a) + c·Σ(w·b)`。 -/
theorem sum_weighted_lincomb {M : ℕ} (w : ℕ → ℝ) (c : ℝ) (a b : ℕ → ℝ) :
    (∑ j ∈ Finset.range (M + 1), (c * (w j * a j) + c * (w j * b j)))
      = c * (∑ j ∈ Finset.range (M + 1), w j * a j)
        + c * (∑ j ∈ Finset.range (M + 1), w j * b j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **论文的 `|ΔΓ_ce|` 界 ⟹ `l2sq dGam` 的加权和界**（右端写成求和，避免求和恒等式）。 -/
theorem l2sq_dGam_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {dGam e xi ze dTe dTx : Grid} {Ec Δt A B : ℝ}
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ j, |dGam j| ≤ Ec * (|e j| + |xi j| + |ze j|) + Δt * (A * |dTe j| + B * |dTx j|)) :
    l2sq M dx dGam ≤ ∑ j ∈ Finset.range (M + 1), wMac M dx j
        * (6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (ze j) ^ 2)
          + 4 * Δt ^ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2)) := by
  refine le_trans (l2sq_le_sum_of_abs_le (M := M) (dx := dx) (f := dGam)
    (g := fun j => Ec * (|e j| + |xi j| + |ze j|) + Δt * (A * |dTe j| + B * |dTx j|)) hdx h) ?_
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have key : (Ec * (|e j| + |xi j| + |ze j|) + Δt * (A * |dTe j| + B * |dTx j|)) ^ 2
      ≤ 6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (ze j) ^ 2)
        + 4 * Δt ^ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2) := by
    have s1 : (|e j| + |xi j| + |ze j|) ^ 2
        ≤ 3 * ((e j) ^ 2 + (xi j) ^ 2 + (ze j) ^ 2) := by
      have h := sq_add_three_le (|e j|) (|xi j|) (|ze j|)
      nlinarith [h, sq_abs (e j), sq_abs (xi j), sq_abs (ze j)]
    have s2 : (A * |dTe j| + B * |dTx j|) ^ 2
        ≤ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2) := by
      nlinarith [sq_nonneg (A * |dTe j| - B * |dTx j|), sq_abs (dTe j), sq_abs (dTx j),
        sq_nonneg (A * |dTe j| + B * |dTx j|)]
    have s3 : (Ec * (|e j| + |xi j| + |ze j|)) ^ 2
        ≤ Ec ^ 2 * (3 * ((e j) ^ 2 + (xi j) ^ 2 + (ze j) ^ 2)) := by
      have hs := mul_le_mul_of_nonneg_left s1 (sq_nonneg Ec)
      nlinarith [hs]
    have s4 : (Δt * (A * |dTe j| + B * |dTx j|)) ^ 2
        ≤ Δt ^ 2 * (2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2)) := by
      have hs := mul_le_mul_of_nonneg_left s2 (sq_nonneg Δt)
      nlinarith [hs]
    have s5 : (Ec * (|e j| + |xi j| + |ze j|) + Δt * (A * |dTe j| + B * |dTx j|)) ^ 2
        ≤ 2 * (Ec * (|e j| + |xi j| + |ze j|)) ^ 2
          + 2 * (Δt * (A * |dTe j| + B * |dTx j|)) ^ 2 := by
      nlinarith [sq_nonneg (Ec * (|e j| + |xi j| + |ze j|)
        - Δt * (A * |dTe j| + B * |dTx j|))]
    linarith [s3, s4, s5]
  exact mul_le_mul_of_nonneg_left key hw

/-- Young 不等式（`l2sq` 形式）：`|⟨u,v⟩| ≤ (ε/2)l2sq u + (1/(2ε))l2sq v`。 -/
theorem ip_abs_le_young_l2sq {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) {ε : ℝ} (hε : 0 < ε)
    (u v : Grid) :
    |ip M dx u v| ≤ (ε / 2) * l2sq M dx u + (1 / (2 * ε)) * l2sq M dx v := by
  have h := ip_abs_le_young (M := M) (dx := dx) hdx hε u v
  rw [ip_self_eq_l2sq (M := M) (dx := dx) (g := u),
      ip_self_eq_l2sq (M := M) (dx := dx) (g := v)] at h
  exact h

/-- **`J_5` 切线项 + `hΔΓ` 的 Young 估计**：
`|⟨dGam, v⟩| ≤ (ε/2)·[l2sq_dGam_le 的右端] + (1/(2ε))·l2sq v`。 -/
theorem J5_tangent_young_Gam {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {dGam e xi ze dTe dTx v : Grid} {Ec Δt A B eps : ℝ}
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt) (hA : 0 ≤ A) (hB : 0 ≤ B) (heps : 0 < eps)
    (h : ∀ j, |dGam j| ≤ Ec * (|e j| + |xi j| + |ze j|) + Δt * (A * |dTe j| + B * |dTx j|)) :
    |ip M dx dGam v|
      ≤ (eps / 2) * (∑ j ∈ Finset.range (M + 1), wMac M dx j
          * (6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (ze j) ^ 2)
            + 4 * Δt ^ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2)))
        + (1 / (2 * eps)) * l2sq M dx v := by
  have h1 := ip_abs_le_young_l2sq (M := M) (dx := dx) hdx.le heps dGam v
  have h2 := l2sq_dGam_le (M := M) hdx (dGam := dGam) (e := e) (xi := xi) (ze := ze)
    (dTe := dTe) (dTx := dTx) hEc hΔt hA hB h
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ eps / 2)
  linarith [h1, h3]

/-- `l2sq` 对取负不变。 -/
theorem l2sq_neg {M : ℕ} {dx : ℝ} (f : Grid) :
    l2sq M dx (fun j => -f j) = l2sq M dx f := by
  unfold l2sq
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `l2sq` 的差加组合界：`l2sq(a−b+c) ≤ 4 l2sq a + 4 l2sq b + 2 l2sq c`。 -/
theorem l2sq_sub_add_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (a b c : Grid) :
    l2sq M dx (fun j => a j - b j + c j)
      ≤ 4 * l2sq M dx a + 4 * l2sq M dx b + 2 * l2sq M dx c := by
  have h1 := l2sq_add_le (M := M) (dx := dx) hdx (fun j => a j - b j) c
  have h2 := l2sq_add_le (M := M) (dx := dx) hdx a (fun j => -b j)
  have e1 : (fun j => a j - b j) = (fun j => a j + -b j) := by
    funext j
    ring
  rw [e1] at h1
  have e2 : l2sq M dx (fun j => -b j) = l2sq M dx b := l2sq_neg b
  rw [e2] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
  have e3 : 2 * (2 * (l2sq M dx a + l2sq M dx b))
      = 4 * l2sq M dx a + 4 * l2sq M dx b := by ring
  have e4 : 2 * (l2sq M dx (fun j => a j + -b j) + l2sq M dx c)
      = 2 * l2sq M dx (fun j => a j + -b j) + 2 * l2sq M dx c := by ring
  linarith [h1, h3, e3, e4]

/-- 标量提取：`l2sq (c·g) = c²·l2sq g`。 -/
theorem l2sq_const_mul {M : ℕ} {dx : ℝ} (c : ℝ) (g : Grid) :
    l2sq M dx (fun j => c * g j) = c ^ 2 * l2sq M dx g := by
  unfold l2sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `l2sq` 的系数界：`|f| ≤ c ⟹ l2sq(f·g) ≤ c²·l2sq g`（`Δx > 0`）。 -/
theorem l2sq_mul_sq_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {f g : Grid} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ j, |f j| ≤ c) :
    l2sq M dx (fun j => f j * g j) ≤ c ^ 2 * l2sq M dx g := by
  rw [← ip_self_eq_l2sq (M := M) (dx := dx) (g := fun j => f j * g j),
    ← ip_self_eq_l2sq (M := M) (dx := dx) (g := g)]
  exact ip_mul_sq_le (M := M) (dx := dx) hdx hc hf

/-- `J_5` 测试函数 `v = λμ_Tδ_te − μ_Cδ_tξ + δ_tζ` 的 `l2sq` 界：
`l2sq v ≤ 4c₁²l2sq(δ_te) + 4c₂²l2sq(δ_tξ) + 2l2sq(δ_tζ)`。 -/
theorem J5_l2sq_v_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {lam mu dTe dTx ze : Grid} {c1 c2 : ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h1 : ∀ j, |lam j| ≤ c1) (h2 : ∀ j, |mu j| ≤ c2) :
    l2sq M dx (fun j => lam j * dTe j - mu j * dTx j + ze j)
      ≤ 4 * c1 ^ 2 * l2sq M dx dTe + 4 * c2 ^ 2 * l2sq M dx dTx + 2 * l2sq M dx ze := by
  have h0 := l2sq_sub_add_le (M := M) (dx := dx) hdx
    (fun j => lam j * dTe j) (fun j => mu j * dTx j) ze
  have ha := l2sq_mul_sq_le (M := M) (dx := dx) hdx (f := lam) (g := dTe) hc1 h1
  have hb := l2sq_mul_sq_le (M := M) (dx := dx) hdx (f := mu) (g := dTx) hc2 h2
  have ha' : 4 * l2sq M dx (fun j => lam j * dTe j)
      ≤ 4 * (c1 ^ 2 * l2sq M dx dTe) := by linarith [ha]
  have hb' : 4 * l2sq M dx (fun j => mu j * dTx j)
      ≤ 4 * (c2 ^ 2 * l2sq M dx dTx) := by linarith [hb]
  have e1 : 4 * (c1 ^ 2 * l2sq M dx dTe) = 4 * c1 ^ 2 * l2sq M dx dTe := by ring
  have e2 : 4 * (c2 ^ 2 * l2sq M dx dTx) = 4 * c2 ^ 2 * l2sq M dx dTx := by ring
  linarith [h0, ha', hb', e1, e2]

/-- **`J_5` 切线项的最终估计**（用 `J5_l2sq_v_le` 进一步界 `l2sq v`）。 -/
theorem J5_tangent_final {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {dGam e xi zeLag dTe dTx dze lam mu : Grid} {Ec Δt A B eps c1 c2 : ℝ}
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt) (hA : 0 ≤ A) (hB : 0 ≤ B) (heps : 0 < eps)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h : ∀ j, |dGam j| ≤ Ec * (|e j| + |xi j| + |zeLag j|)
      + Δt * (A * |dTe j| + B * |dTx j|))
    (hf1 : ∀ j, |lam j| ≤ c1) (hf2 : ∀ j, |mu j| ≤ c2) :
    |ip M dx dGam (fun j => lam j * dTe j - mu j * dTx j + dze j)|
      ≤ (eps / 2) * (∑ j ∈ Finset.range (M + 1), wMac M dx j
          * (6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (zeLag j) ^ 2)
            + 4 * Δt ^ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2)))
        + (1 / (2 * eps)) * (4 * c1 ^ 2 * l2sq M dx dTe + 4 * c2 ^ 2 * l2sq M dx dTx
            + 2 * l2sq M dx dze) := by
  have h1 := J5_tangent_young_Gam (M := M) (dx := dx) hdx
    (dGam := dGam) (e := e) (xi := xi) (ze := zeLag) (dTe := dTe) (dTx := dTx)
    (v := fun j => lam j * dTe j - mu j * dTx j + dze j) hEc hΔt hA hB heps h
  have h2 := J5_l2sq_v_le (M := M) (dx := dx) hdx (lam := lam) (mu := mu)
    (dTe := dTe) (dTx := dTx) (ze := dze) hc1 hc2 hf1 hf2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (2 * eps))
  linarith [h1, h3]

/-- **`C_ΓΔt ≤ ε` 的代数步骤**（论文 `eq:est_J5` 的关键）：
`Δt·(Aδ + Bδ')·(c₁δ + c₂δ' + δ'') ≤ 3·C_Γ·ε·(δ² + δ'² + δ''²)`
（`A,B,c₁,c₂ ≤ C_Γ`、`1 ≤ C_Γ`、`C_ΓΔt ≤ ε`、`δ,δ',δ'' ≥ 0`）。 -/
theorem CG_step {Δt A B c1 c2 CG eps δ δ' δ'' : ℝ}
    (hA : A ≤ CG) (hB : B ≤ CG) (hc1 : c1 ≤ CG) (hc2 : c2 ≤ CG)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hc10 : 0 ≤ c1) (hc20 : 0 ≤ c2)
    (hCG : 1 ≤ CG) (hΔt : 0 ≤ Δt) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hδ'' : 0 ≤ δ'')
    (hCGt : CG * Δt ≤ eps) :
    Δt * (A * δ + B * δ') * (c1 * δ + c2 * δ' + δ'')
      ≤ 3 * CG * eps * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2) := by
  have hAδ : 0 ≤ A * δ := mul_nonneg hA0 hδ
  have hBδ' : 0 ≤ B * δ' := mul_nonneg hB0 hδ'
  have hc1δ : 0 ≤ c1 * δ := mul_nonneg hc10 hδ
  have hc2δ' : 0 ≤ c2 * δ' := mul_nonneg hc20 hδ'
  have h1 : A * δ + B * δ' ≤ CG * (δ + δ') := by
    have e1 : A * δ ≤ CG * δ := mul_le_mul_of_nonneg_right hA hδ
    have e2 : B * δ' ≤ CG * δ' := mul_le_mul_of_nonneg_right hB hδ'
    linarith [e1, e2]
  have h2 : c1 * δ + c2 * δ' + δ'' ≤ CG * (δ + δ' + δ'') := by
    have e1 : c1 * δ ≤ CG * δ := mul_le_mul_of_nonneg_right hc1 hδ
    have e2 : c2 * δ' ≤ CG * δ' := mul_le_mul_of_nonneg_right hc2 hδ'
    have e3 : δ'' ≤ CG * δ'' := by nlinarith [hCG, hδ'']
    linarith [e1, e2, e3]
  have h12 : (A * δ + B * δ') * (c1 * δ + c2 * δ' + δ'')
      ≤ (CG * (δ + δ')) * (CG * (δ + δ' + δ'')) := by
    apply mul_le_mul h1 h2
    · linarith [hc1δ, hc2δ', hδ'']
    · exact mul_nonneg (by linarith : (0 : ℝ) ≤ CG) (by linarith [hδ, hδ'])
  have h3 : (δ + δ') * (δ + δ' + δ'') ≤ 3 * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2) := by
    nlinarith [sq_nonneg (δ - δ'), sq_nonneg (δ - δ''), sq_nonneg (δ' - δ''),
      sq_nonneg (δ + δ' - 2 * δ''), sq_nonneg (δ + δ' - δ''), sq_nonneg (δ - δ' - δ''),
      sq_nonneg (δ' - δ - δ''), sq_nonneg (δ'' - δ - δ')]
  have hmul : Δt * (A * δ + B * δ') * (c1 * δ + c2 * δ' + δ'')
      ≤ Δt * ((CG * (δ + δ')) * (CG * (δ + δ' + δ''))) := by
    have h := mul_le_mul_of_nonneg_left h12 hΔt
    have e : Δt * (A * δ + B * δ') * (c1 * δ + c2 * δ' + δ'')
        = Δt * ((A * δ + B * δ') * (c1 * δ + c2 * δ' + δ'')) := by ring
    rw [e]
    exact h
  have hCG2 : 0 ≤ CG := by linarith
  have hstep : (CG * (δ + δ')) * (CG * (δ + δ' + δ''))
      ≤ CG ^ 2 * (3 * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2)) := by
    have e : (CG * (δ + δ')) * (CG * (δ + δ' + δ''))
        = CG ^ 2 * ((δ + δ') * (δ + δ' + δ'')) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg CG)
  have hstep2 := mul_le_mul_of_nonneg_left hstep hΔt
  have hfinal : Δt * (CG ^ 2 * (3 * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2)))
      = 3 * CG * (CG * Δt) * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2) := by ring
  have hCGt0 : 0 ≤ CG * Δt := mul_nonneg hCG2 hΔt
  have h4 : 3 * CG * (CG * Δt) * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2)
      ≤ 3 * CG * eps * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2) := by
    have hs : (0 : ℝ) ≤ 3 * CG * (δ ^ 2 + δ' ^ 2 + δ'' ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hCGt hs
    nlinarith [this]
  linarith [hmul, hstep2, hfinal, h4]

/-- **“时间增量块”的加权和形式**（`CG_step` 逐点相加）：
`Σ w·Δt(A|δ_te|+B|δ_tξ|)(c₁|δ_te|+c₂|δ_tξ|+|δ_tζ|) ≤ 3C_Γε·Σ w·(δ_te²+δ_tξ²+δ_tζ²)`。 -/
theorem CG_sum_step {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {Δt A B c1 c2 CG eps : ℝ}
    {dTe dTx ze : Grid}
    (hA : A ≤ CG) (hB : B ≤ CG) (hc1 : c1 ≤ CG) (hc2 : c2 ≤ CG)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hc10 : 0 ≤ c1) (hc20 : 0 ≤ c2)
    (hCG : 1 ≤ CG) (hΔt : 0 ≤ Δt) (hCGt : CG * Δt ≤ eps) :
    (∑ j ∈ Finset.range (M + 1), wMac M dx j
        * (Δt * (A * |dTe j| + B * |dTx j|)
          * (c1 * |dTe j| + c2 * |dTx j| + |ze j|)))
      ≤ 3 * CG * eps * (∑ j ∈ Finset.range (M + 1), wMac M dx j
          * ((dTe j) ^ 2 + (dTx j) ^ 2 + (ze j) ^ 2)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw0 : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have hstep := CG_step (Δt := Δt) (A := A) (B := B) (c1 := c1) (c2 := c2) (CG := CG)
    (eps := eps) (δ := |dTe j|) (δ' := |dTx j|) (δ'' := |ze j|)
    hA hB hc1 hc2 hA0 hB0 hc10 hc20 hCG hΔt (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hCGt
  have e : (|dTe j|) ^ 2 + (|dTx j|) ^ 2 + (|ze j|) ^ 2
      = (dTe j) ^ 2 + (dTx j) ^ 2 + (ze j) ^ 2 := by rw [sq_abs, sq_abs, sq_abs]
  rw [e] at hstep
  have hw := mul_le_mul_of_nonneg_left hstep hw0
  have e2 : wMac M dx j * (Δt * (A * |dTe j| + B * |dTx j|)
        * (c1 * |dTe j| + c2 * |dTx j| + |ze j|))
      = wMac M dx j * (Δt * (A * |dTe j| + B * |dTx j|)
        * (c1 * |dTe j| + c2 * |dTx j| + |ze j|)) := rfl
  have e3 : 3 * CG * eps * (wMac M dx j * ((dTe j) ^ 2 + (dTx j) ^ 2 + (ze j) ^ 2))
      = wMac M dx j * (3 * CG * eps * ((dTe j) ^ 2 + (dTx j) ^ 2 + (ze j) ^ 2)) := by ring
  rw [e3]
  exact hw

/-- **`J_5` 三个系数差内积的最终界**（配 `J5_Jc_le`）：`≤ (ε/2)(c₁²l2sq dT + c₂²l2sq dCa + c₃²l2sq dW)
+ (1/(2ε))(三个加权自积)`。 -/
theorem J5_ips_le {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (CvEx dTEx epsEx dCaEx rhosEx dWEx : ℕ → ℝ) {eps c1 c2 c3 : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (h1 : ∀ j, |co.Cv k j - CvEx j| ≤ c1)
    (h2 : ∀ j, |co.eps k j - epsEx j| ≤ c2)
    (h3 : ∀ j, |p.rho * (1 - co.eps k j) - rhosEx j| ≤ c3) :
    |ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)|
      + |ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
      + |ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        (fun j => dtDiff dt (sub2 Wex W) k j)|
      ≤ (eps / 2) * (c1 ^ 2 * l2sq M dx dTEx + c2 ^ 2 * l2sq M dx dCaEx
          + c3 ^ 2 * l2sq M dx dWEx)
        + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j)) := by
  have hA := J5_three_ips_sum (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    hdx heps CvEx dTEx epsEx dCaEx rhosEx dWEx
  have hB := J5_Jc_le (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    CvEx dTEx epsEx dCaEx rhosEx dWEx (c1 := c1) (c2 := c2) (c3 := c3)
    hdx hc1 hc2 hc3 h1 h2 h3
  have hC := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ eps / 2)
  linarith [hA, hC]

/-- **`J_5` 的逐项组装**（切线 + 系数差 + `R`-和，用论文版各界的右端）。 -/
theorem J5_le_pieces {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam e xi CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    {eps Ec Δt A B cT cC c1 c2 c3 K1 K2 K3 : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcT : 0 ≤ cT) (hcC : 0 ≤ cC)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hG : ∀ j, |dGam j| ≤ Ec * (|e j| + |xi j| + |sub2 Wex W k j|)
            + Δt * (A * |dtDiff dt (sub2 Tex T) k j| + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam : ∀ j, |co.lam k j * muT co nc k j| ≤ cT)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hCv : ∀ j, |co.Cv k j - CvEx j| ≤ c1)
    (heps2 : ∀ j, |co.eps k j - epsEx j| ≤ c2)
    (hrho : ∀ j, |p.rho * (1 - co.eps k j) - rhosEx j| ≤ c3)
    (hR1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (hR2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (hR3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ (eps / 2) * (∑ j ∈ Finset.range (M + 1), wMac M dx j
          * (6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (sub2 Wex W k j) ^ 2)
            + 4 * Δt ^ 2 * (A ^ 2 * (dtDiff dt (sub2 Tex T) k j) ^ 2
              + B ^ 2 * (dtDiff dt (sub2 Caex Ca) k j) ^ 2)))
        + (1 / (2 * eps)) * (4 * cT ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
            + 4 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
            + 2 * l2sq M dx (dtDiff dt (sub2 Wex W) k))
        + (eps / 2) * (c1 ^ 2 * l2sq M dx dTEx + c2 ^ 2 * l2sq M dx dCaEx
            + c3 ^ 2 * l2sq M dx dWEx)
        + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
              (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
              (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
              (fun j => dtDiff dt (sub2 Wex W) k j))
        + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
              + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
            + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
  unfold J5
  have ht := J5_tangent_final (M := M) (dx := dx) hdx
    (dGam := dGam) (e := e) (xi := xi) (zeLag := sub2 Wex W k)
    (dze := fun j => dtDiff dt (sub2 Wex W) k j)
    (dTe := fun j => dtDiff dt (sub2 Tex T) k j)
    (dTx := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (lam := fun j => co.lam k j * muT co nc k j) (mu := fun j => muC co nc k j)
    (Ec := Ec) (Δt := Δt) (A := A) (B := B) (eps := eps) (c1 := cT) (c2 := cC)
    hEc hΔt hA hB heps hcT hcC hG hlam hmu
  have hi := J5_ips_le (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    CvEx dTEx epsEx dCaEx rhosEx dWEx (eps := eps) (c1 := c1) (c2 := c2) (c3 := c3)
    hdx heps hc1 hc2 hc3 hCv heps2 hrho
  have hr := J5_R_sum_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    R1 R2 R3 (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) hdx.le heps hK1 hK2 hK3 hR1 hR2 hR3
  have a1 := le_abs_self (ip M dx dGam (fun j => co.lam k j * muT co nc k j
      * dtDiff dt (sub2 Tex T) k j - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
      + dtDiff dt (sub2 Wex W) k j))
  have a2 := le_abs_self (ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j))
  have a3 := le_abs_self (ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
  have a4 := le_abs_self (ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
      (fun j => dtDiff dt (sub2 Wex W) k j))
  have a5 := le_abs_self (dx * (∑ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j
      * dtDiff dt (sub2 Tex T) k j + R2 j * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
      + R3 j * dtDiff dt (sub2 Wex W) k j)))
  linarith [ht, hi, hr, a1, a2, a3, a4, a5]

/-- 时间差商的 `l2sq` 界：`l2sq((u−v)/Δt) ≤ (2/Δt²)(l2sq u + l2sq v)`（`Δt > 0`）。 -/
theorem l2sq_dtDiv_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {u v : Grid} {dt : ℝ} (hdt : 0 < dt) :
    l2sq M dx (fun j => (u j - v j) / dt)
      ≤ 2 / dt ^ 2 * (l2sq M dx u + l2sq M dx v) := by
  unfold l2sq
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  have h1 : (u j - v j) ^ 2 ≤ 2 * ((u j) ^ 2 + (v j) ^ 2) := by
    nlinarith [sq_nonneg (u j + v j)]
  have h2 : ((u j - v j) / dt) ^ 2 ≤ (2 / dt ^ 2) * ((u j) ^ 2 + (v j) ^ 2) := by
    have hdt2 : (0 : ℝ) < dt ^ 2 := by positivity
    have e : ((u j - v j) / dt) ^ 2 = (u j - v j) ^ 2 / dt ^ 2 := by
      field_simp
    have h3 : (2 / dt ^ 2) * ((u j) ^ 2 + (v j) ^ 2) * dt ^ 2
        = 2 * ((u j) ^ 2 + (v j) ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ hdt2, h3]
    exact h1
  have hw2 := mul_le_mul_of_nonneg_left h2 hw
  have e2 : wMac M dx j * ((2 / dt ^ 2) * ((u j) ^ 2 + (v j) ^ 2))
      = 2 / dt ^ 2 * (wMac M dx j * (u j) ^ 2) + 2 / dt ^ 2 * (wMac M dx j * (v j) ^ 2) := by
    ring
  linarith [hw2, e2]

/-- 时间差商（`dtDiff`）的 `l2sq` 界：
`l2sq (δ_t z^k) ≤ (2/Δt²)(l2sq z^{k+1} + l2sq z^k)`。 -/
theorem l2sq_dtDiff_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {dt : ℝ} (hdt : 0 < dt)
    {z : ℕ → ℕ → ℝ} (k : ℕ) :
    l2sq M dx (dtDiff dt z k)
      ≤ 2 / dt ^ 2 * (l2sq M dx (fun j => z (k + 1) j) + l2sq M dx (fun j => z k j)) :=
  l2sq_dtDiv_le (M := M) hdx hdt
    (u := fun j => z (k + 1) j) (v := fun j => z k j)

/-- `Tseq` 展开：`Tseq = l2sq(δ_te) + l2sq(δ_tξ) + l2sq(δ_tζ) + (2/R_f²)·dtEtaSq`。 -/
theorem Tseq_eq {M : ℕ} {dx Rf : ℝ} (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) (k : ℕ) :
    Tseq M dx Rf dte dtxi dtze dtEtaSq k
      = l2sq M dx (dte k) + l2sq M dx (dtxi k) + l2sq M dx (dtze k)
        + 2 / Rf ^ 2 * dtEtaSq k := by
  unfold Tseq Tdiss
  rfl

/-! ### `J_5` 收尾（1）：`1/(2ε)` 型 Young 余项 → `ℰ₀` -/

/-- `l2sq` 非负（`Δx > 0`）。 -/
theorem l2sq_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (f : Grid) :
    0 ≤ l2sq M dx f := by
  unfold l2sq
  apply Finset.sum_nonneg
  intro j _
  have hw : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
  exact mul_nonneg hw (sq_nonneg (f j))

/-- 宏观误差能量的三项（`ℰ₀` 去掉径向 `η` 项）：`‖e‖²+‖ξ‖²+‖ζ‖²`。 -/
def E3 (M : ℕ) (dx : ℝ) (e xi ze : Grid) : ℝ :=
  l2sq M dx e + l2sq M dx xi + l2sq M dx ze

/-- 三项 `μ` 加权自积的界（测试权 `μ_T` 本身，不含 `λ`）。 -/
theorem J5_Theta_mu_le {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {c1 c2 : ℝ}
    (hdx : 0 < dx) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h1 : ∀ j, |muT co nc k j| ≤ c1)
    (h2 : ∀ j, |muC co nc k j| ≤ c2) :
    ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
        (fun j => dtDiff dt (sub2 Wex W) k j)
      ≤ c1 ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + c2 ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k) := by
  have a1 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muT co nc k j) (g := dtDiff dt (sub2 Tex T) k) (c := c1) hc1 h1
  have a2 := ip_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muC co nc k j) (g := dtDiff dt (sub2 Caex Ca) k) (c := c2) hc2 h2
  have e1 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dtDiff dt (sub2 Tex T) k)
  have e2 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dtDiff dt (sub2 Caex Ca) k)
  have e3 := ip_self_eq_l2sq (M := M) (dx := dx) (g := dtDiff dt (sub2 Wex W) k)
  rw [e1] at a1
  rw [e2] at a2
  rw [e3]
  linarith [a1, a2]

/-- 标量版：`(1/(2ε))` 型 Young 余项合并的算术。 -/
theorem J5_young_arith {eps dt α β γ a1 a2 a3 b1 b2 b3 d1 d2 d3 : ℝ}
    (heps : 0 < eps) (hdt : 0 < dt) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hA : a1 ≤ 2 / dt ^ 2 * (b1 + d1))
    (hB : a2 ≤ 2 / dt ^ 2 * (b2 + d2))
    (hC : a3 ≤ 2 / dt ^ 2 * (b3 + d3)) :
    (1 / (2 * eps)) * (α * a1 + β * a2 + γ * a3)
      ≤ (α + β + γ) / (eps * dt ^ 2) * ((b1 + b2 + b3) + (d1 + d2 + d3)) := by
  have hpos2 : 0 < 2 / dt ^ 2 := by positivity
  have h1 : α * a1 ≤ α * (2 / dt ^ 2 * (b1 + d1)) := mul_le_mul_of_nonneg_left hA hα
  have h2 : β * a2 ≤ β * (2 / dt ^ 2 * (b2 + d2)) := mul_le_mul_of_nonneg_left hB hβ
  have h3 : γ * a3 ≤ γ * (2 / dt ^ 2 * (b3 + d3)) := mul_le_mul_of_nonneg_left hC hγ
  have hE : α * (b1 + d1) + β * (b2 + d2) + γ * (b3 + d3)
      ≤ (α + β + γ) * ((b1 + b2 + b3) + (d1 + d2 + d3)) := by
    have hx : b1 + d1 ≤ (b1 + b2 + b3) + (d1 + d2 + d3) := by linarith
    have hy : b2 + d2 ≤ (b1 + b2 + b3) + (d1 + d2 + d3) := by linarith
    have hz : b3 + d3 ≤ (b1 + b2 + b3) + (d1 + d2 + d3) := by linarith
    have e1 := mul_le_mul_of_nonneg_left hx hα
    have e2 := mul_le_mul_of_nonneg_left hy hβ
    have e3 := mul_le_mul_of_nonneg_left hz hγ
    linarith [e1, e2, e3]
  have hcomb : α * a1 + β * a2 + γ * a3
      ≤ (2 / dt ^ 2) *
          ((α + β + γ) * ((b1 + b2 + b3) + (d1 + d2 + d3))) := by
    have hsum := add_le_add (add_le_add h1 h2) h3
    have heq : α * (2 / dt ^ 2 * (b1 + d1))
        + β * (2 / dt ^ 2 * (b2 + d2)) + γ * (2 / dt ^ 2 * (b3 + d3))
        = (2 / dt ^ 2) * (α * (b1 + d1) + β * (b2 + d2) + γ * (b3 + d3)) := by ring
    have hE' := mul_le_mul_of_nonneg_left hE hpos2.le
    linarith [hsum, heq.le, heq.ge, hE']
  have hstep := mul_le_mul_of_nonneg_left hcomb
    (by positivity : (0 : ℝ) ≤ 1 / (2 * eps))
  have heq2 : (1 / (2 * eps)) * ((2 / dt ^ 2) *
        ((α + β + γ) * ((b1 + b2 + b3) + (d1 + d2 + d3))))
      = (α + β + γ) / (eps * dt ^ 2) * ((b1 + b2 + b3) + (d1 + d2 + d3)) := by
    field_simp
  exact hstep.trans heq2.le

/-- **`J_5` 的 `1/(2ε)` 型 Young 余项转成 `ℰ₀`**：把
`(1/(2ε))·[4c_T²‖δ_te‖²+4c_C²‖δ_tξ‖²+2‖δ_tζ‖²]` 与
`(1/(2ε))·[‖μ_Tδ_te‖²+‖μ_Cδ_tξ‖²+‖δ_tζ‖²]` 用 `l2sq_dtDiff_le` 化为
`((4c_T²+c_{Tμ}²+5c_C²+3)/(εΔt²))·(E3^{k+1}+E3^k)`，
其中 `E3^k = ‖e^k‖²+‖ξ^k‖²+‖ζ^k‖²`（`e=Tex−T` 等）。 -/
theorem J5_young_rem_le {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {eps cT cTm cC : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps)
    (hcT : 0 ≤ cT) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hlam : ∀ j, |co.lam k j * muT co nc k j| ≤ cT)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC) :
    (1 / (2 * eps)) * (4 * cT ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 4 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 2 * l2sq M dx (dtDiff dt (sub2 Wex W) k))
      + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
            (fun j => dtDiff dt (sub2 Wex W) k j))
    ≤ (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) *
        ((l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Caex Ca (k + 1))
            + l2sq M dx (sub2 Wex W (k + 1)))
          + (l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)
            + l2sq M dx (sub2 Wex W k))) := by
  have hTh := J5_Theta_mu_le (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (c1 := cTm) (c2 := cC) hdx hcTm hcC hmuT hmu
  have hA := l2sq_dtDiff_le (M := M) (dx := dx) hdx hdt (z := sub2 Tex T) k
  have hB := l2sq_dtDiff_le (M := M) (dx := dx) hdx hdt (z := sub2 Caex Ca) k
  have hC := l2sq_dtDiff_le (M := M) (dx := dx) hdx hdt (z := sub2 Wex W) k
  have h1 := mul_le_mul_of_nonneg_left hTh
    (by positivity : (0 : ℝ) ≤ 1 / (2 * eps))
  have h2 := J5_young_arith (eps := eps) (dt := dt)
    (α := 4 * cT ^ 2 + cTm ^ 2) (β := 5 * cC ^ 2) (γ := 3)
    (a1 := l2sq M dx (dtDiff dt (sub2 Tex T) k))
    (a2 := l2sq M dx (dtDiff dt (sub2 Caex Ca) k))
    (a3 := l2sq M dx (dtDiff dt (sub2 Wex W) k))
    (b1 := l2sq M dx (sub2 Tex T (k + 1)))
    (b2 := l2sq M dx (sub2 Caex Ca (k + 1)))
    (b3 := l2sq M dx (sub2 Wex W (k + 1)))
    (d1 := l2sq M dx (sub2 Tex T k))
    (d2 := l2sq M dx (sub2 Caex Ca k))
    (d3 := l2sq M dx (sub2 Wex W k))
    heps hdt (by positivity) (by positivity) (by norm_num)
    (l2sq_nonneg hdx _) (l2sq_nonneg hdx _) (l2sq_nonneg hdx _)
    (l2sq_nonneg hdx _) (l2sq_nonneg hdx _) (l2sq_nonneg hdx _)
    hA hB hC
  have h1' : (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
        (fun j => dtDiff dt (sub2 Wex W) k j))
      ≤ (1 / (2 * eps)) * (cTm ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k)) := h1
  have h2' : (1 / (2 * eps)) * ((4 * cT ^ 2 + cTm ^ 2) * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 5 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 3 * l2sq M dx (dtDiff dt (sub2 Wex W) k))
      ≤ (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) *
        ((l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Caex Ca (k + 1))
            + l2sq M dx (sub2 Wex W (k + 1)))
          + (l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)
            + l2sq M dx (sub2 Wex W k))) := h2
  have hadd := add_le_add_left h1'
    ((1 / (2 * eps)) * (4 * cT ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 4 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 2 * l2sq M dx (dtDiff dt (sub2 Wex W) k)))
  have hEq : (1 / (2 * eps)) * (4 * cT ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 4 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 2 * l2sq M dx (dtDiff dt (sub2 Wex W) k))
      + (1 / (2 * eps)) * (cTm ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k))
      = (1 / (2 * eps)) * ((4 * cT ^ 2 + cTm ^ 2) * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 5 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 3 * l2sq M dx (dtDiff dt (sub2 Wex W) k)) := by ring
  have hadd' : (1 / (2 * eps)) * (4 * cT ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 4 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 2 * l2sq M dx (dtDiff dt (sub2 Wex W) k))
      + (1 / (2 * eps)) * (ip M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          + ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          + ip M dx (fun j => dtDiff dt (sub2 Wex W) k j)
            (fun j => dtDiff dt (sub2 Wex W) k j))
      ≤ (1 / (2 * eps)) * (4 * cT ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + 4 * cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + 2 * l2sq M dx (dtDiff dt (sub2 Wex W) k))
      + (1 / (2 * eps)) * (cTm ^ 2 * l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + cC ^ 2 * l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k)) := by
    linarith [hadd]
  exact le_trans (le_trans hadd' hEq.le) h2'

/-- **`J_5` 第一块（`|ΔΓ_ce|` 的平方界）的收尾**：
`(ε/2)·Σ wMac·[6E_c²(e²+ξ²+ζ²) + 4Δt²(A²(δ_te)²+B²(δ_tξ)²)]`
`≤ 3εE_c²(‖e‖²+‖ξ‖²+‖ζ‖²) + 2ε(‖δ_te‖²+‖δ_tξ‖²)`，
其中第二项用 `C_ΓΔt ≤ ε`（`A,B ≤ C_Γ`）与 `ε ≤ 1`。 -/
theorem J5_first_term_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {e xi zeLag dTe dTx : Grid} {Ec eps Δt A B CG : ℝ}
    (heps : 0 < eps) (heps1 : eps ≤ 1) (hΔt : 0 ≤ Δt)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hCG : 1 ≤ CG) (hA : A ≤ CG) (hB : B ≤ CG)
    (hCGt : CG * Δt ≤ eps) :
    (eps / 2) * (∑ j ∈ Finset.range (M + 1), wMac M dx j
        * (6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (zeLag j) ^ 2)
          + 4 * Δt ^ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2)))
      ≤ 3 * eps * Ec ^ 2 * (l2sq M dx e + l2sq M dx xi + l2sq M dx zeLag)
        + 2 * eps * (l2sq M dx dTe + l2sq M dx dTx) := by
  set S1 : ℝ := ∑ j ∈ Finset.range (M + 1), wMac M dx j
    * ((e j) ^ 2 + (xi j) ^ 2 + (zeLag j) ^ 2) with hS1def
  set S2 : ℝ := ∑ j ∈ Finset.range (M + 1), wMac M dx j
    * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2) with hS2def
  have hsplit : (∑ j ∈ Finset.range (M + 1), wMac M dx j
        * (6 * Ec ^ 2 * ((e j) ^ 2 + (xi j) ^ 2 + (zeLag j) ^ 2)
          + 4 * Δt ^ 2 * (A ^ 2 * (dTe j) ^ 2 + B ^ 2 * (dTx j) ^ 2)))
      = 6 * Ec ^ 2 * S1 + 4 * Δt ^ 2 * S2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS1 : S1 = l2sq M dx e + l2sq M dx xi + l2sq M dx zeLag := by
    rw [hS1def]
    unfold l2sq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS2 : S2 = A ^ 2 * l2sq M dx dTe + B ^ 2 * l2sq M dx dTx := by
    rw [hS2def]
    unfold l2sq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hA2 : A ^ 2 ≤ CG ^ 2 := pow_le_pow_left₀ hA0 hA 2
  have hB2 : B ^ 2 ≤ CG ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have hTe := l2sq_nonneg (M := M) hdx dTe
  have hTx := l2sq_nonneg (M := M) hdx dTx
  have hS2le : S2 ≤ CG ^ 2 * (l2sq M dx dTe + l2sq M dx dTx) := by
    rw [hS2]
    have e1 := mul_le_mul_of_nonneg_right hA2 hTe
    have e2 := mul_le_mul_of_nonneg_right hB2 hTx
    linarith [e1, e2]
  have hCGt0 : 0 ≤ CG * Δt := mul_nonneg (by linarith) hΔt
  have hCGsq : (CG * Δt) ^ 2 ≤ eps ^ 2 := pow_le_pow_left₀ hCGt0 hCGt 2
  have heps2 : eps ^ 2 ≤ eps := by nlinarith [heps, heps1]
  have hL0 : 0 ≤ l2sq M dx dTe + l2sq M dx dTx := add_nonneg hTe hTx
  have hstep : 2 * eps * Δt ^ 2 * S2
      ≤ 2 * eps * (CG * Δt) ^ 2 * (l2sq M dx dTe + l2sq M dx dTx) := by
    have hε2 : 0 ≤ 2 * eps * Δt ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hS2le hε2
    have heq : 2 * eps * Δt ^ 2 * (CG ^ 2 * (l2sq M dx dTe + l2sq M dx dTx))
        = 2 * eps * (CG * Δt) ^ 2 * (l2sq M dx dTe + l2sq M dx dTx) := by ring
    linarith [h1, heq.le, heq.ge]
  have hstep2 : 2 * eps * (CG * Δt) ^ 2 * (l2sq M dx dTe + l2sq M dx dTx)
      ≤ 2 * eps * (l2sq M dx dTe + l2sq M dx dTx) := by
    have hcoef : 2 * eps * (CG * Δt) ^ 2 ≤ 2 * eps := by
      have h1 : (CG * Δt) ^ 2 ≤ 1 := le_trans hCGsq (le_trans heps2 heps1)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * eps)
      linarith [h2]
    exact mul_le_mul_of_nonneg_right hcoef hL0
  rw [hsplit, hS1]
  have hring : (eps / 2) * (6 * Ec ^ 2 * (l2sq M dx e + l2sq M dx xi + l2sq M dx zeLag)
        + 4 * Δt ^ 2 * S2)
      = 3 * eps * Ec ^ 2 * (l2sq M dx e + l2sq M dx xi + l2sq M dx zeLag)
        + 2 * eps * Δt ^ 2 * S2 := by ring
  linarith [hring.le, hring.ge, hstep, hstep2]

/-- **`J_5` 收尾（2）**：把 `J5_le_pieces` 的三块合并，第一块用 `J5_first_term_le`，
两块 `1/(2ε)` 余项用 `J5_young_rem_le`，得到
`J_5 ≤ 2ε𝓣 + 3εE_c²‖e,ξ,ζ‖² + C(ε,Δt)(‖e^{k+1}‖²+‖e^k‖²) + (ε/2)J_c + R`。 -/
theorem J5_le_est_step {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam e xi CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    {eps Ec Δt A B CG cT cTm cC c1 c2 c3 K1 K2 K3 Rf : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAC : A ≤ CG) (hBC : B ≤ CG)
    (hCG : 1 ≤ CG) (hCGt : CG * Δt ≤ eps)
    (hcT : 0 ≤ cT) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hG : ∀ j, |dGam j| ≤ Ec * (|e j| + |xi j| + |sub2 Wex W k j|)
            + Δt * (A * |dtDiff dt (sub2 Tex T) k j| + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam : ∀ j, |co.lam k j * muT co nc k j| ≤ cT)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hCv : ∀ j, |co.Cv k j - CvEx j| ≤ c1)
    (heps2 : ∀ j, |co.eps k j - epsEx j| ≤ c2)
    (hrho : ∀ j, |p.rho * (1 - co.eps k j) - rhosEx j| ≤ c3)
    (hR1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (hR2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (hR3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ 2 * eps * Tseq M dx Rf (fun k => dtDiff dt (sub2 Tex T) k)
            (fun k => dtDiff dt (sub2 Caex Ca) k) (fun k => dtDiff dt (sub2 Wex W) k) dtEtaSq k
        + 3 * eps * Ec ^ 2 * E3 M dx e xi (sub2 Wex W k)
        + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) *
            (E3 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              + E3 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k))
        + (eps / 2) * (c1 ^ 2 * l2sq M dx dTEx + c2 ^ 2 * l2sq M dx dCaEx
            + c3 ^ 2 * l2sq M dx dWEx)
        + dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
                + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
                + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
              + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by
  have hp := J5_le_pieces (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (e := e) (xi := xi) dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
    (eps := eps) (Ec := Ec) (Δt := Δt) (A := A) (B := B) (cT := cT) (cC := cC)
    (c1 := c1) (c2 := c2) (c3 := c3) (K1 := K1) (K2 := K2) (K3 := K3)
    hdx heps hEc hΔt hA0 hB0 hcT hcC hc1 hc2 hc3 hK1 hK2 hK3 hG hlam hmu hCv heps2 hrho
    hR1 hR2 hR3
  have hy := J5_young_rem_le (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (eps := eps) (cT := cT) (cTm := cTm) (cC := cC)
    hdx hdt heps hcT hcTm hcC hlam hmuT hmu
  have hf := J5_first_term_le (M := M) (dx := dx) hdx
    (e := e) (xi := xi) (zeLag := sub2 Wex W k)
    (dTe := fun j => dtDiff dt (sub2 Tex T) k j)
    (dTx := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (Ec := Ec) (eps := eps) (Δt := Δt) (A := A) (B := B) (CG := CG)
    heps heps1 hΔt hA0 hB0 hCG hAC hBC hCGt
  have hT : l2sq M dx (dtDiff dt (sub2 Tex T) k) + l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
      ≤ Tseq M dx Rf (fun k => dtDiff dt (sub2 Tex T) k)
          (fun k => dtDiff dt (sub2 Caex Ca) k) (fun k => dtDiff dt (sub2 Wex W) k) dtEtaSq k := by
    rw [Tseq_eq]
    have hz := l2sq_nonneg (M := M) hdx (dtDiff dt (sub2 Wex W) k)
    linarith [hz, hEta]
  have h2eps := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 * eps)
  unfold E3
  linarith [hp, hy, hf, h2eps]

/-- `E3 ≤ E0`（当径向项 `η² ≥ 0`）。 -/
theorem E3_le_E0 {M : ℕ} {dx : ℝ} {e xi ze : Grid} {etaSq : ℝ} (heta : 0 ≤ etaSq) :
    E3 M dx e xi ze ≤ E0 M dx e xi ze etaSq := by
  unfold E3 E0
  linarith

/-- **`J_5` 的 `R`-和中的 `ε` 部分**：内点和 `dx·ε·Σ_{j∈Ico 1 M}(f²+ξ²+ζ²)` 用
`wMac ≥ dx`（内点）吸收进 `ε·(‖f‖²+‖g‖²+‖h‖²)`。 -/
theorem J5_R_eps_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx) {f g h : Grid} {eps : ℝ}
    (heps : 0 ≤ eps) :
    dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (f j) ^ 2)
        + (∑ j ∈ Finset.Ico 1 M, (g j) ^ 2)
        + (∑ j ∈ Finset.Ico 1 M, (h j) ^ 2)))
      ≤ eps * (l2sq M dx f + l2sq M dx g + l2sq M dx h) := by
  have hw : ∀ j ∈ Finset.Ico 1 M, wMac M dx j = dx := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    unfold wMac
    have h0 : j ≠ 0 := by omega
    have hM : j ≠ M := by omega
    simp [h0, hM]
  have single : ∀ u : Grid, dx * (∑ j ∈ Finset.Ico 1 M, (u j) ^ 2) ≤ l2sq M dx u := by
    intro u
    have hcong : (∑ j ∈ Finset.Ico 1 M, dx * (u j) ^ 2)
        = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * (u j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hw j hj]
    rw [Finset.mul_sum, hcong]
    unfold l2sq
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]
      omega
    · intro j _ _
      have hwj : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
      exact mul_nonneg hwj (sq_nonneg (u j))
  have hf := single f
  have hg := single g
  have hh := single h
  have hsum : dx * (∑ j ∈ Finset.Ico 1 M, (f j) ^ 2)
        + dx * (∑ j ∈ Finset.Ico 1 M, (g j) ^ 2)
        + dx * (∑ j ∈ Finset.Ico 1 M, (h j) ^ 2)
      ≤ l2sq M dx f + l2sq M dx g + l2sq M dx h := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum heps
  have heq : dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (f j) ^ 2)
        + (∑ j ∈ Finset.Ico 1 M, (g j) ^ 2)
        + (∑ j ∈ Finset.Ico 1 M, (h j) ^ 2)))
      = eps * (dx * (∑ j ∈ Finset.Ico 1 M, (f j) ^ 2)
        + dx * (∑ j ∈ Finset.Ico 1 M, (g j) ^ 2)
        + dx * (∑ j ∈ Finset.Ico 1 M, (h j) ^ 2)) := by ring
  linarith [hmul, heq.le, heq.ge]

/-- **`eq:est_J5` 的显式常数版**：合并 `J5_le_est_step`、`R`-和的 `ε` 部分与
`E3 ≤ E0`，把储存权/截断余项归入 `D²`，得到
`J_5 ≤ 3ε𝓣 + C(ε,Δt)(ℰ₀^k+ℰ₀^{k+1}) + C_D D²`。 -/
theorem J5_le_est {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    {eps Ec Δt A B CG cT cTm cC c1 c2 c3 K1 K2 K3 Rf CD : ℝ}
    (dtEtaSq etaSq : ℕ → ℝ) (D2 : ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAC : A ≤ CG) (hBC : B ≤ CG)
    (hCG : 1 ≤ CG) (hCGt : CG * Δt ≤ eps)
    (hcT : 0 ≤ cT) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hetaK : 0 ≤ etaSq k) (hetaK1 : 0 ≤ etaSq (k + 1))
    (hG : ∀ j, |dGam j| ≤ Ec * (|sub2 Tex T k j| + |sub2 Caex Ca k j|
            + |sub2 Wex W k j|)
            + Δt * (A * |dtDiff dt (sub2 Tex T) k j| + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam : ∀ j, |co.lam k j * muT co nc k j| ≤ cT)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hCv : ∀ j, |co.Cv k j - CvEx j| ≤ c1)
    (heps2 : ∀ j, |co.eps k j - epsEx j| ≤ c2)
    (hrho : ∀ j, |p.rho * (1 - co.eps k j) - rhosEx j| ≤ c3)
    (hR1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (hR2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (hR3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3)
    (hD2 : (eps / 2) * (c1 ^ 2 * l2sq M dx dTEx + c2 ^ 2 * l2sq M dx dCaEx
            + c3 ^ 2 * l2sq M dx dWEx)
          + dx * ((K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
        ≤ CD * D2) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ 3 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        + (3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
        + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2)
            * E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
                (etaSq (k + 1))
        + CD * D2 := by
  have hstep := J5_le_est_step (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (e := sub2 Tex T k) (xi := sub2 Caex Ca k)
    dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
    (eps := eps) (Ec := Ec) (Δt := Δt) (A := A) (B := B) (CG := CG) (cT := cT)
    (cTm := cTm) (cC := cC) (c1 := c1) (c2 := c2) (c3 := c3)
    (K1 := K1) (K2 := K2) (K3 := K3) (Rf := Rf) (dtEtaSq := dtEtaSq)
    hdx hdt heps heps1 hEc hΔt hA0 hB0 hAC hBC hCG hCGt hcT hcTm hcC hc1 hc2 hc3
    hK1 hK2 hK3 hEta hG hlam hmuT hmu hCv heps2 hrho hR1 hR2 hR3
  have hR := J5_R_eps_le (M := M) (dx := dx) hdx
    (f := fun j => dtDiff dt (sub2 Tex T) k j)
    (g := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (h := fun j => dtDiff dt (sub2 Wex W) k j)
    (eps := eps) (le_of_lt heps)
  have hTsum : l2sq M dx (dtDiff dt (sub2 Tex T) k)
        + l2sq M dx (dtDiff dt (sub2 Caex Ca) k)
        + l2sq M dx (dtDiff dt (sub2 Wex W) k)
      ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
    rw [Tseq_eq]
    linarith [hEta]
  have hR' : dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)))
      ≤ eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k :=
    le_trans hR (mul_le_mul_of_nonneg_left hTsum (le_of_lt heps))
  have hE0K := E3_le_E0 (M := M) (dx := dx)
    (e := sub2 Tex T k) (xi := sub2 Caex Ca k) (ze := sub2 Wex W k)
    (etaSq := etaSq k) hetaK
  have hE0K1 := E3_le_E0 (M := M) (dx := dx)
    (e := sub2 Tex T (k + 1)) (xi := sub2 Caex Ca (k + 1))
    (ze := sub2 Wex W (k + 1)) (etaSq := etaSq (k + 1)) hetaK1
  have h1 := mul_le_mul_of_nonneg_left hE0K
    (by positivity : (0 : ℝ) ≤ 3 * eps * Ec ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hE0K
    (by positivity : (0 : ℝ) ≤ (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
  have h3 := mul_le_mul_of_nonneg_left hE0K1
    (by positivity : (0 : ℝ) ≤ (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
  have hdxsplit : dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2))
        + (K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
      = dx * (eps * ((∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Tex T) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)))
        + dx * ((K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := by ring
  linarith [hstep, hR', hD2, h1, h2, h3, hdxsplit]

/-- **`J_5` 通过 `V2Assembly.est_J5` 的装配形式**（三段 `A1,A2,A3`）：
由 `J5_le_est` 取 `A1 = 3ε𝓣`、`A2 = (3εE_c²+C_{J5}(ε))ℰ₀^k + C_{J5}(ε)ℰ₀^{k+1}`、
`A3 = C_D D²`、`Tlag = 3𝓣`，得 `J_5 ≤ 6ε𝓣 + C_{J5}(ε)(ℰ₀^k+ℰ₀^{k+1}) + C_D D²`。 -/
theorem J5_le_est_assembled {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    {eps Ec Δt A B CG cT cTm cC c1 c2 c3 K1 K2 K3 Rf CD : ℝ}
    (dtEtaSq etaSq : ℕ → ℝ) (D2 : ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAC : A ≤ CG) (hBC : B ≤ CG)
    (hCG : 1 ≤ CG) (hCGt : CG * Δt ≤ eps)
    (hcT : 0 ≤ cT) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hetaK : 0 ≤ etaSq k) (hetaK1 : 0 ≤ etaSq (k + 1))
    (hG : ∀ j, |dGam j| ≤ Ec * (|sub2 Tex T k j| + |sub2 Caex Ca k j|
            + |sub2 Wex W k j|)
            + Δt * (A * |dtDiff dt (sub2 Tex T) k j| + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam : ∀ j, |co.lam k j * muT co nc k j| ≤ cT)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hCv : ∀ j, |co.Cv k j - CvEx j| ≤ c1)
    (heps2 : ∀ j, |co.eps k j - epsEx j| ≤ c2)
    (hrho : ∀ j, |p.rho * (1 - co.eps k j) - rhosEx j| ≤ c3)
    (hR1 : ∀ j ∈ Finset.Ico 1 M, (R1 j * muT co nc k j) ^ 2 ≤ K1)
    (hR2 : ∀ j ∈ Finset.Ico 1 M, (R2 j * muC co nc k j) ^ 2 ≤ K2)
    (hR3 : ∀ j ∈ Finset.Ico 1 M, (R3 j) ^ 2 ≤ K3)
    (hD2 : (eps / 2) * (c1 ^ 2 * l2sq M dx dTEx + c2 ^ 2 * l2sq M dx dCaEx
            + c3 ^ 2 * l2sq M dx dWEx)
          + dx * ((K1 + K2 + K3) / (4 * eps) * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
        ≤ CD * D2)
    (hE0K : 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hE0K1 : 0 ≤ E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
      (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    (hTseq : 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ 6 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        + (3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
              + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                  (sub2 Wex W (k + 1)) (etaSq (k + 1)))
        + CD * D2 := by
  have hstep := J5_le_est (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
    (eps := eps) (Ec := Ec) (Δt := Δt) (A := A) (B := B) (CG := CG) (cT := cT)
    (cTm := cTm) (cC := cC) (c1 := c1) (c2 := c2) (c3 := c3)
    (K1 := K1) (K2 := K2) (K3 := K3) (Rf := Rf) (CD := CD)
    (dtEtaSq := dtEtaSq) (etaSq := etaSq) (D2 := D2)
    hdx hdt heps heps1 hEc hΔt hA0 hB0 hAC hBC hCG hCGt hcT hcTm hcC hc1 hc2 hc3
    hK1 hK2 hK3 hEta hetaK hetaK1 hG hlam hmuT hmu hCv heps2 hrho hR1 hR2 hR3 hD2
  have hnonneg1 : 0 ≤ eps / 2 * (3 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) hTseq)
  have hCL : (0 : ℝ) ≤ 3 * eps * Ec ^ 2
      + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) := by positivity
  have hA2 : (3 * eps * Ec ^ 2
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
          * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
        + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2)
          * E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              (etaSq (k + 1))
      ≤ eps / 2 * (3 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + (3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
              + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                  (sub2 Wex W (k + 1)) (etaSq (k + 1))) := by
    have hCE0 : (0 : ℝ) ≤ (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) := by positivity
    have hmul1 := mul_le_mul_of_nonneg_left hE0K hCL
    have hmul2 := mul_le_mul_of_nonneg_left hE0K1 hCE0
    have hR1 : (3 * eps * Ec ^ 2
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
          * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
        = 3 * eps * Ec ^ 2 * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2)
            * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k) := by ring
    have hR2 : (3 * eps * Ec ^ 2
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
          * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
            + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1)))
        = (3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + (3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1)) := by ring
    have hCEm : (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2)
          ≤ 3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) := by
      have : (0 : ℝ) ≤ 3 * eps * Ec ^ 2 := by positivity
      linarith
    have hmul3 := mul_le_mul_of_nonneg_left hCEm hE0K1
    linarith [hmul1, hmul2, hmul3, hnonneg1, hR1.le, hR1.ge, hR2.le, hR2.ge]
  have hA3 : CD * D2 ≤ eps / 2 * (3 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      + (0 : ℝ) * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
        + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
            (sub2 Wex W (k + 1)) (etaSq (k + 1)))
      + CD * D2 := by linarith [hnonneg1]
  have hA1 : 3 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
      ≤ eps * (3 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) :=
    le_of_eq (by ring)
  have hJ : J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      ≤ 3 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        + ((3 * eps * Ec ^ 2
              + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2)
            * E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
                (etaSq (k + 1)))
        + CD * D2 := by
    linarith [hstep]
  have hfinal := est_J5
    (J5 := J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3)
    (A1 := 3 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (A2 := (3 * eps * Ec ^ 2
              + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2)
            * E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
                (etaSq (k + 1)))
    (A3 := CD * D2)
    (Tlag := 3 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (E0v := E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
      + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
          (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    (D2 := D2) (eps := eps)
    (CL1 := 3 * eps * Ec ^ 2
      + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
    (CL2 := 0) (CL3 := CD)
    hJ hA1 hA2 hA3
  have hring : 2 * eps * (3 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      + (3 * eps * Ec ^ 2
          + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2) + 0)
        * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1)))
      + CD * D2
      = 6 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        + (3 * eps * Ec ^ 2
            + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (eps * dt ^ 2))
            * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
              + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                  (sub2 Wex W (k + 1)) (etaSq (k + 1)))
        + CD * D2 := by ring
  linarith [hfinal, hring.le, hring.ge]

/-! ### `J_1`：`est_J1` 与 `Γ_s` 项的 Young 组装 -/

/-- **`J_1` 的 `Γ_s` 项（水蒸气测试）Young 缩并**。 -/
theorem J1_GamS_young_C {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} {ε : ℝ}
    (hdx : 0 ≤ dx) (hε : 0 < ε) (GamSEx GamS : ℕ → ℝ) :
    |ip M dx (fun j => GamSEx j - GamS j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
      ≤ (ε / 2) * ip M dx (fun j => GamSEx j - GamS j)
            (fun j => GamSEx j - GamS j)
        + (1 / (2 * ε)) * ip M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
            (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) :=
  ip_abs_le_young hdx hε _ _

/-- **`J_1` 的 `est_J1` 实例化 + 两个 `Γ_s` 项**：
`J_1 = tq + tR + ⟨λG, μ_Tδ_te⟩ − ⟨G, μ_Cδ_tξ⟩`，其中 `tq = q·R_b`、`tR ≤ (2/R_f²)n₂n₁`，
且 `q, R_b` 满足 `est_J1` 的两条假设；四个 `Γ_s` 项用 Young 缩并。 -/
theorem J1_le_pieces {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (GamSEx GamS : ℕ → ℝ)
    {q Rb n1 n2 Rf Cb S D eps : ℝ}
    (hdx : 0 ≤ dx) (heps : 0 < eps) (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (htq : tq = q * Rb) (htR : tR ≤ 2 / Rf ^ 2 * (n2 * n1))
    (hq2 : q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb2 : Rb ^ 2 ≤ Cb * (S ^ 2 + D ^ 2)) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR GamSEx GamS
      ≤ (1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2))
        + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4)
        + (eps / 2) * (l2sq M dx (fun j => co.lam k j * (GamSEx j - GamS j))
            + l2sq M dx (fun j => GamSEx j - GamS j))
        + (1 / (2 * eps)) * (l2sq M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
            + l2sq M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)) := by
  have hq : |q * Rb| ≤ 1 / 16 * q ^ 2 + 4 * Rb ^ 2 := j1_cross_young
  have hmain := est_J1 hRf hCb hq hq2 hRb2
  have hA := J1_GamS_young (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (k := k) hdx heps GamSEx GamS
  have hB := J1_GamS_young_C (M := M) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) hdx heps GamSEx GamS
  simp only [ip_self_eq_l2sq] at hA hB
  unfold J1
  have htq_le : tq ≤ |q * Rb| := by
    rw [htq]
    exact le_abs_self _
  have hpos2 : -(ip M dx (fun j => GamSEx j - GamS j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      ≤ |ip M dx (fun j => GamSEx j - GamS j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)| := by
    have h := le_abs_self (-(ip M dx (fun j => GamSEx j - GamS j)
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)))
    simpa [abs_neg] using h
  have htri : ip M dx (fun j => co.lam k j * (GamSEx j - GamS j))
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      - ip M dx (fun j => GamSEx j - GamS j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      ≤ |ip M dx (fun j => co.lam k j * (GamSEx j - GamS j))
          (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)|
        + |ip M dx (fun j => GamSEx j - GamS j)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)| := by
    linarith [le_abs_self (ip M dx (fun j => co.lam k j * (GamSEx j - GamS j))
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)), hpos2]
  linarith [hmain, hA, hB, htq_le, htR, htri]

/-- **`J_1` 的显式估计（`T/E0` 形态）**：把 `J1_le_pieces` 的两个测试自积用
`l2sq_dtDiff_le` 化为 `E0^{k+1}+E0^k`，并用 `hGerr` 界住 `Γ_s` 误差项。 -/
theorem J1_le_est {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (GamSEx GamS : ℕ → ℝ)
    {q Rb n1 n2 Rf Cb S D eps cTm cC CG : ℝ}
    (etaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC) (hCG : 0 ≤ CG)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (htq : tq = q * Rb) (htR : tR ≤ 2 / Rf ^ 2 * (n2 * n1))
    (hq2 : q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb2 : Rb ^ 2 ≤ Cb * (S ^ 2 + D ^ 2))
    (hGerr : l2sq M dx (fun j => co.lam k j * (GamSEx j - GamS j))
        + l2sq M dx (fun j => GamSEx j - GamS j)
        ≤ CG * (l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Caex Ca (k + 1))
            + l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)))
    (hetaK : 0 ≤ etaSq k) (hetaK1 : 0 ≤ etaSq (k + 1)) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR GamSEx GamS
      ≤ ((1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2))
          + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4))
        + (eps * CG / 2 + (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2))
          * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
                (etaSq (k + 1))
            + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)) := by
  have h := J1_le_pieces (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k) tq tR GamSEx GamS
    (q := q) (Rb := Rb) (n1 := n1) (n2 := n2) (Rf := Rf) (Cb := Cb)
    (S := S) (D := D) (eps := eps) hdx.le heps hRf hCb htq htR hq2 hRb2
  have hmuTle := l2sq_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muT co nc k j) (g := dtDiff dt (sub2 Tex T) k) (c := cTm) hcTm hmuT
  have hmuCle := l2sq_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muC co nc k j) (g := dtDiff dt (sub2 Caex Ca) k) (c := cC) hcC hmu
  have hT := l2sq_dtDiff_le (M := M) (dx := dx) hdx hdt (z := sub2 Tex T) k
  have hC := l2sq_dtDiff_le (M := M) (dx := dx) hdx hdt (z := sub2 Caex Ca) k
  have hAe0 := l2sq_nonneg (M := M) hdx (sub2 Tex T (k + 1))
  have hAe1 := l2sq_nonneg (M := M) hdx (sub2 Tex T k)
  have hAx0 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca (k + 1))
  have hAx1 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca k)
  have htest : (1 / (2 * eps)) *
        (l2sq M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          + l2sq M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      ≤ (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2) *
        (l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Caex Ca (k + 1))
          + l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)) := by
    have hm1 : l2sq M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        ≤ cTm ^ 2 * (2 / dt ^ 2 * (l2sq M dx (sub2 Tex T (k + 1))
            + l2sq M dx (sub2 Tex T k))) :=
      le_trans hmuTle (mul_le_mul_of_nonneg_left hT (sq_nonneg cTm))
    have hm2 : l2sq M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        ≤ cC ^ 2 * (2 / dt ^ 2 * (l2sq M dx (sub2 Caex Ca (k + 1))
            + l2sq M dx (sub2 Caex Ca k))) :=
      le_trans hmuCle (mul_le_mul_of_nonneg_left hC (sq_nonneg cC))
    have hc1 : (0 : ℝ) ≤ 1 / (2 * eps) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) hc1
    have hAL : 0 ≤ l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Tex T k) := by linarith
    have hBL : 0 ≤ l2sq M dx (sub2 Caex Ca (k + 1)) + l2sq M dx (sub2 Caex Ca k) := by linarith
    have hcA : cTm ^ 2 / (eps * dt ^ 2) ≤ (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [sq_nonneg cC]
    have hcB : cC ^ 2 / (eps * dt ^ 2) ≤ (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [sq_nonneg cTm]
    have hcoefA := mul_le_mul_of_nonneg_right hcA hAL
    have hcoefB := mul_le_mul_of_nonneg_right hcB hBL
    have heq1 : (1 / (2 * eps)) *
          (cTm ^ 2 * (2 / dt ^ 2 * (l2sq M dx (sub2 Tex T (k + 1))
              + l2sq M dx (sub2 Tex T k)))
            + cC ^ 2 * (2 / dt ^ 2 * (l2sq M dx (sub2 Caex Ca (k + 1))
                + l2sq M dx (sub2 Caex Ca k))))
        = cTm ^ 2 / (eps * dt ^ 2)
            * (l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Tex T k))
          + cC ^ 2 / (eps * dt ^ 2)
            * (l2sq M dx (sub2 Caex Ca (k + 1)) + l2sq M dx (sub2 Caex Ca k)) := by
      field_simp
    rw [heq1] at hmul
    linarith [hmul, hcoefA, hcoefB]
  have hGpart := mul_le_mul_of_nonneg_left hGerr (by positivity : (0 : ℝ) ≤ eps / 2)
  have hE2 : l2sq M dx (sub2 Tex T (k + 1)) + l2sq M dx (sub2 Caex Ca (k + 1))
        + l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)
      ≤ E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
            (etaSq (k + 1))
        + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k) := by
    unfold E0
    have hz0 := l2sq_nonneg (M := M) hdx (sub2 Wex W (k + 1))
    have hz1 := l2sq_nonneg (M := M) hdx (sub2 Wex W k)
    linarith [hz0, hz1, hetaK, hetaK1]
  have hcoef : 0 ≤ eps * CG / 2 + (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2) := by positivity
  have hmulE := mul_le_mul_of_nonneg_left hE2 hcoef
  linarith [h, htest, hGpart, hmulE]

/-! ### `J_6` 的账本形状 -/

/-- 帮助引理：`dx * (ε * Σ (δ_x(w·v))²) ≤ ε * (8/Δx²·c²·T)`（`|w| ≤ c`、`l2sq v ≤ T`）。 -/
theorem dx_slope_mul_le {M : ℕ} {dx eps c T : ℝ} (hdx : 0 < dx) (heps : 0 < eps) (hc : 0 ≤ c)
    {w v : Grid} (hw : ∀ j, |w j| ≤ c) (hT : l2sq M dx v ≤ T) :
    dx * (eps * (∑ j ∈ Finset.range M, (dxDiff dx (fun j => w j * v j) j) ^ 2))
      ≤ eps * (8 / dx ^ 2 * c ^ 2 * T) := by
  have hdxne : dx ≠ 0 := hdx.ne'
  have hd : dx * (∑ j ∈ Finset.range M, (dxDiff dx (fun j => w j * v j) j) ^ 2)
      = slopeSq M dx (fun j => w j * v j) := dx_sum_dxDiff_sq hdxne _
  have hsp := slopeSq_le_l2sq (M := M) hdx (fun j => w j * v j)
  have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx (f := w) (g := v) (c := c) hc hw
  have h8 : 0 ≤ 8 / dx ^ 2 := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left hmul h8
  have heq1 : 8 / dx ^ 2 * (c ^ 2 * l2sq M dx v) = 8 / dx ^ 2 * c ^ 2 * l2sq M dx v := by ring
  have hstep2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 8 / dx ^ 2 * c ^ 2)
  have hkey : slopeSq M dx (fun j => w j * v j) ≤ 8 / dx ^ 2 * c ^ 2 * T := by
    linarith [hsp, hstep1, heq1.le, heq1.ge, hstep2]
  have heqL : dx * (eps * (∑ j ∈ Finset.range M, (dxDiff dx (fun j => w j * v j) j) ^ 2))
      = eps * (dx * (∑ j ∈ Finset.range M, (dxDiff dx (fun j => w j * v j) j) ^ 2)) := by ring
  rw [heqL, hd]
  exact mul_le_mul_of_nonneg_left hkey (le_of_lt heps)

/-- **`J_6` 的账本形状**：把 `J6_bound` 的耗散项用离散 Poincaré 界化为 `ε·C·𝓣`，
系数误差项留作 `C₆`。 -/
theorem J6_le_ledger {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dKe dD dDw dDn dDwn : ℕ → ℝ) {eps K1 K2 K3 K4 K5 cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdKe : ∀ j ∈ Finset.range M, (dKe j) ^ 2 ≤ K1)
    (hdD : ∀ j ∈ Finset.range M, (dD j) ^ 2 ≤ K2)
    (hdDw : ∀ j ∈ Finset.range M, (dDw j) ^ 2 ≤ K3)
    (hdD0 : (dDn 0 - dD 0) ^ 2 ≤ K4)
    (hdDM : (dDn M - dD (M - 1)) ^ 2 ≤ K5) :
    |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dKe dD dDw dDn dDwn|
      ≤ eps * ((8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + (K1 / (4 * eps) * slopeSq M dx (Tex (k + 1))
          + K2 / (4 * eps) * slopeSq M dx (Caex (k + 1))
          + K3 / (4 * eps) * slopeSq M dx (Wex (k + 1))
          + K4 / (4 * eps) * ((muC co nc k 0) ^ 2
              * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
          + K5 / (4 * eps) * ((muC co nc k M) ^ 2
              * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)) := by
  set Ts : ℝ := Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k with hTs
  have h := J6_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    dKe dD dDw dDn dDwn (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (K5 := K5)
    hdx hM heps hK1 hK2 hK3 hK4 hK5 hdKe hdD hdDw hdD0 hdDM
  have hTseq : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Wex W) k j) ≤ Ts := by
    rw [hTs, Tseq_eq]
    linarith [hEta]
  have hT1 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Tex T) k j)
  have hT2 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Caex Ca) k j)
  have hT3 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Wex W) k j)
  have hdTe : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j) ≤ Ts := by linarith
  have hdTx : l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) ≤ Ts := by linarith
  have hdW : l2sq M dx (fun j => dtDiff dt (sub2 Wex W) k j) ≤ Ts := by linarith
  have hS1 := dx_slope_mul_le (M := M) (dx := dx) (eps := eps) (c := cTm) (T := Ts)
    hdx heps hcTm (w := fun j => muT co nc k j) (v := fun j => dtDiff dt (sub2 Tex T) k j)
    hmuT hdTe
  have hS2 := dx_slope_mul_le (M := M) (dx := dx) (eps := eps) (c := cC) (T := Ts)
    hdx heps hcC (w := fun j => muC co nc k j) (v := fun j => dtDiff dt (sub2 Caex Ca) k j)
    hmu hdTx
  have hS3 := dx_slope_mul_le (M := M) (dx := dx) (eps := eps) (c := 1) (T := Ts)
    hdx heps (by norm_num) (w := fun _ => (1 : ℝ)) (v := fun j => dtDiff dt (sub2 Wex W) k j)
    (fun j => by norm_num) hdW
  have hS3' : dx * (eps * (∑ j ∈ Finset.range M,
        (dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j) ^ 2))
      ≤ eps * (8 / dx ^ 2 * 1 ^ 2 * Ts) := by simpa [one_mul] using hS3
  have hb0 := sobolev_linf (M := M) hdx
    (v := fun j => dtDiff dt (sub2 Caex Ca) k j) (j := 0) (Nat.zero_le M)
  have hbM := sobolev_linf (M := M) hdx
    (v := fun j => dtDiff dt (sub2 Caex Ca) k j) (j := M) (le_refl M)
  have hb0' : eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 ≤ eps * (2 / dx * Ts) := by
    have h1 := mul_le_mul_of_nonneg_left hb0 (le_of_lt heps)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdTx (by positivity : (0 : ℝ) ≤ 2 / dx)) (le_of_lt heps)
    linarith [h1, h2]
  have hbM' : eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2 ≤ eps * (2 / dx * Ts) := by
    have h1 := mul_le_mul_of_nonneg_left hbM (le_of_lt heps)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdTx (by positivity : (0 : ℝ) ≤ 2 / dx)) (le_of_lt heps)
    linarith [h1, h2]
  have hb : eps * (dtDiff dt (sub2 Caex Ca) k 0) ^ 2
        + eps * (dtDiff dt (sub2 Caex Ca) k M) ^ 2 ≤ eps * (4 / dx * Ts) := by
    have hsum := add_le_add hb0' hbM'
    have heq : eps * (2 / dx * Ts) + eps * (2 / dx * Ts) = eps * (4 / dx * Ts) := by ring
    linarith [hsum, heq.le, heq.ge]
  have hsplit1 : dx * (eps * (∑ j ∈ Finset.range M,
        (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2)
        + K1 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Tex (k + 1)) j) ^ 2))
      = dx * (eps * (∑ j ∈ Finset.range M,
          (dxDiff dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) j) ^ 2))
        + dx * (K1 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Tex (k + 1)) j) ^ 2)) := by ring
  have hsplit2 : dx * (eps * (∑ j ∈ Finset.range M,
        (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2)
        + K2 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Caex (k + 1)) j) ^ 2))
      = dx * (eps * (∑ j ∈ Finset.range M,
          (dxDiff dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) j) ^ 2))
        + dx * (K2 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Caex (k + 1)) j) ^ 2)) := by ring
  have hsplit3 : dx * (eps * (∑ j ∈ Finset.range M,
        (dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j) ^ 2)
        + K3 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Wex (k + 1)) j) ^ 2))
      = dx * (eps * (∑ j ∈ Finset.range M,
          (dxDiff dx (fun j => dtDiff dt (sub2 Wex W) k j) j) ^ 2))
        + dx * (K3 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Wex (k + 1)) j) ^ 2)) := by ring
  have hK1 : dx * (K1 / (4 * eps) * (∑ j ∈ Finset.range M,
        (dxDiff dx (Tex (k + 1)) j) ^ 2))
      = K1 / (4 * eps) * slopeSq M dx (Tex (k + 1)) := by
    rw [show dx * (K1 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Tex (k + 1)) j) ^ 2))
        = K1 / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
          (dxDiff dx (Tex (k + 1)) j) ^ 2)) by ring]
    rw [dx_sum_dxDiff_sq hdx.ne' (Tex (k + 1))]
  have hK2 : dx * (K2 / (4 * eps) * (∑ j ∈ Finset.range M,
        (dxDiff dx (Caex (k + 1)) j) ^ 2))
      = K2 / (4 * eps) * slopeSq M dx (Caex (k + 1)) := by
    rw [show dx * (K2 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Caex (k + 1)) j) ^ 2))
        = K2 / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
          (dxDiff dx (Caex (k + 1)) j) ^ 2)) by ring]
    rw [dx_sum_dxDiff_sq hdx.ne' (Caex (k + 1))]
  have hK3 : dx * (K3 / (4 * eps) * (∑ j ∈ Finset.range M,
        (dxDiff dx (Wex (k + 1)) j) ^ 2))
      = K3 / (4 * eps) * slopeSq M dx (Wex (k + 1)) := by
    rw [show dx * (K3 / (4 * eps) * (∑ j ∈ Finset.range M,
          (dxDiff dx (Wex (k + 1)) j) ^ 2))
        = K3 / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
          (dxDiff dx (Wex (k + 1)) j) ^ 2)) by ring]
    rw [dx_sum_dxDiff_sq hdx.ne' (Wex (k + 1))]
  rw [hsplit1, hsplit2, hsplit3, hK1, hK2, hK3] at h
  have hcomb : eps * (8 / dx ^ 2 * cTm ^ 2 * Ts) + eps * (8 / dx ^ 2 * cC ^ 2 * Ts)
        + eps * (8 / dx ^ 2 * 1 ^ 2 * Ts) + eps * (4 / dx * Ts)
      = eps * ((8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx) * Ts) := by ring
  linarith [h, hS1, hS2, hS3', hb, hcomb.le, hcomb.ge]

/-! ### `J_3` 的账本形状 -/

/-- **`J_3` 的账本形状**：两条对流项用 `j3_T_bound/j3_Ca_bound`，两条非保守扩散项用
`j4_coeff_sum`，耗散部分化为 `ε·C·𝓣`，其余进入 `C₃`。 -/
theorem J3_le_ledger {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (heps : 0 < eps)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC) (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hAT : ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j * p.Cva)| ≤ AmaxT)
    (hAC : ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j)| ≤ AmaxC)
    (hDivD : ∀ j ∈ Finset.Ico 1 M, (divX dx (fun i => co.D_half k i) j) ^ 2 ≤ KCa)
    (hDivW : ∀ j ∈ Finset.Ico 1 M, (divX dx (fun i => co.Dw k i) j) ^ 2 ≤ KW) :
    J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      ≤ eps * ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + (AmaxT ^ 2 / (4 * eps) * slopeSq M dx (sub2 Tex T (k + 1))
          + AmaxC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1))
          + dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
                (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
            + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
                (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))) := by
  set Ts : ℝ := Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k with hTs
  have hTseq : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Wex W) k j) ≤ Ts := by
    rw [hTs, Tseq_eq]
    linarith [hEta]
  have hT1 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Tex T) k j)
  have hT2 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Caex Ca) k j)
  have hT3 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Wex W) k j)
  have hdTe : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j) ≤ Ts := by linarith
  have hdTx : l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) ≤ Ts := by linarith
  have hT := j3_T_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (k := k) (eps := eps) (Amax := AmaxT) heps hAmaxT hAT
  have hC := j3_Ca_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) (eps := eps) (Amax := AmaxC) heps hAmaxC hAC
  have hTsum : dx * (∑ j ∈ Finset.range M,
        (-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
          * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
      ≤ eps * (2 * cTm ^ 2 * Ts)
        + AmaxT ^ 2 / (4 * eps) * slopeSq M dx (sub2 Tex T (k + 1)) := by
    have hle : dx * (∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
        ≤ dx * |∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hdx)
    have hstep := mul_le_mul_of_nonneg_left hT (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
          + AmaxT ^ 2 * 1 ^ 2 / (4 * eps) * (∑ j ∈ Finset.range M,
              (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.range M,
              (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2))
          + AmaxT ^ 2 / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
              (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)) := by ring
    have hslope := dx_sum_dxDiff_sq (M := M) hdx.ne' (sub2 Tex T (k + 1))
    have havg := dx_avg_sq_le_two_l2sq (M := M) hdx
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    have havg' : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
        ≤ 2 * l2sq M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
      simpa [avg] using havg
    have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
      (f := fun j => muT co nc k j) (g := dtDiff dt (sub2 Tex T) k) (c := cTm) hcTm hmuT
    have havg2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
    have havg3 := mul_le_mul_of_nonneg_left hdTe (by positivity : (0 : ℝ) ≤ 2 * cTm ^ 2)
    have heq2 : 2 * (cTm ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j))
        = 2 * cTm ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j) := by ring
    have havg_le : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
        ≤ 2 * cTm ^ 2 * Ts := by linarith [havg', havg2, heq2.le, heq2.ge, havg3]
    have hfinal := mul_le_mul_of_nonneg_left havg_le (le_of_lt heps)
    rw [heq] at hstep
    rw [hslope] at hstep
    linarith [hle, hstep, hfinal]
  have hCsum : dx * (∑ j ∈ Finset.range M,
        (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
      ≤ eps * (2 * cC ^ 2 * Ts)
        + AmaxC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1)) := by
    have hle : dx * (∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
        ≤ dx * |∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hdx)
    have hstep := mul_le_mul_of_nonneg_left hC (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
          + AmaxC ^ 2 * 1 ^ 2 / (4 * eps) * (∑ j ∈ Finset.range M,
              (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.range M,
              (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2))
          + AmaxC ^ 2 / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
              (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by ring
    have hslope := dx_sum_dxDiff_sq (M := M) hdx.ne' (sub2 Caex Ca (k + 1))
    have havg := dx_avg_sq_le_two_l2sq (M := M) hdx
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    have havg' : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
        ≤ 2 * l2sq M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
      simpa [avg] using havg
    have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
      (f := fun j => muC co nc k j) (g := dtDiff dt (sub2 Caex Ca) k) (c := cC) hcC hmu
    have havg2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
    have havg3 := mul_le_mul_of_nonneg_left hdTx (by positivity : (0 : ℝ) ≤ 2 * cC ^ 2)
    have heq2 : 2 * (cC ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j))
        = 2 * cC ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) := by ring
    have havg_le : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
        ≤ 2 * cC ^ 2 * Ts := by linarith [havg', havg2, heq2.le, heq2.ge, havg3]
    have hfinal := mul_le_mul_of_nonneg_left havg_le (le_of_lt heps)
    rw [heq] at hstep
    rw [hslope] at hstep
    linarith [hle, hstep, hfinal]
  have hD := j4_coeff_sum (s := Finset.Ico 1 M)
    (dA := fun j => divX dx (fun i => co.D_half k i) j)
    (g := fun j => DeltaX dx (sub2 Caex Ca (k + 1)) j)
    (mu := fun j => muC co nc k j)
    (d := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (eps := eps) (K := KCa) heps hKCa hDivD
  have hW := j4_coeff_sum (s := Finset.Ico 1 M)
    (dA := fun j => divX dx (fun i => co.Dw k i) j)
    (g := fun j => DeltaX dx (sub2 Wex W (k + 1)) j)
    (mu := fun _ => (1 : ℝ))
    (d := fun j => dtDiff dt (sub2 Wex W) k j)
    (eps := eps) (K := KW) heps hKW hDivW
  have hD' : |∑ j ∈ Finset.Ico 1 M,
        divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
        + KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by
    simpa [mul_assoc] using hD
  have hW' : |∑ j ∈ Finset.Ico 1 M,
        divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          * dtDiff dt (sub2 Wex W) k j|
      ≤ eps * (∑ j ∈ Finset.Ico 1 M, (dtDiff dt (sub2 Wex W) k j) ^ 2)
        + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2) := by
    simpa [mul_assoc] using hW
  have hDsum : - dx * (∑ j ∈ Finset.Ico 1 M,
        divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      ≤ eps * Ts + dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by
    have hle : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        ≤ dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j| := by
      have h := le_abs_self (-(∑ j ∈ Finset.Ico 1 M,
        divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt hdx)
      have e1 : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          = dx * (-(∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)) := by ring
      have e2 : dx * |-(∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
          = dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j| := by rw [abs_neg]
      linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
    have hstep := mul_le_mul_of_nonneg_left hD' (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.Ico 1 M,
            (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
          + KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.Ico 1 M,
              (dtDiff dt (sub2 Caex Ca) k j) ^ 2))
          + dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by ring
    have hIco := dx_Ico_sum_le_l2sq (M := M) hdx (dtDiff dt (sub2 Caex Ca) k)
    have hmid := mul_le_mul_of_nonneg_left hIco (le_of_lt heps)
    have hle2 : eps * (dx * (∑ j ∈ Finset.Ico 1 M,
          (dtDiff dt (sub2 Caex Ca) k j) ^ 2)) ≤ eps * Ts := by
      have := mul_le_mul_of_nonneg_left hdTx (le_of_lt heps)
      linarith [hmid, this]
    rw [heq] at hstep
    linarith [hle, hstep, hle2]
  have hWsum : - dx * (∑ j ∈ Finset.Ico 1 M,
        divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          * dtDiff dt (sub2 Wex W) k j)
      ≤ eps * Ts + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)) := by
    have hle : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)
        ≤ dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j| := by
      have h := le_abs_self (-(∑ j ∈ Finset.Ico 1 M,
        divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          * dtDiff dt (sub2 Wex W) k j))
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt hdx)
      have e1 : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)
          = dx * (-(∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)) := by ring
      have e2 : dx * |-(∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)|
          = dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j| := by rw [abs_neg]
      linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
    have hstep := mul_le_mul_of_nonneg_left hW' (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.Ico 1 M,
            (dtDiff dt (sub2 Wex W) k j) ^ 2)
          + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.Ico 1 M,
              (dtDiff dt (sub2 Wex W) k j) ^ 2))
          + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)) := by ring
    have hIco := dx_Ico_sum_le_l2sq (M := M) hdx (dtDiff dt (sub2 Wex W) k)
    have hmid := mul_le_mul_of_nonneg_left hIco (le_of_lt heps)
    have hle2 : eps * (dx * (∑ j ∈ Finset.Ico 1 M,
          (dtDiff dt (sub2 Wex W) k j) ^ 2)) ≤ eps * Ts := by
      have hT3' := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Wex W) k j)
      have hdW : l2sq M dx (fun j => dtDiff dt (sub2 Wex W) k j) ≤ Ts := by
        linarith [hTseq, hT1, hT2]
      have h2 := mul_le_mul_of_nonneg_left hdW (le_of_lt heps)
      linarith [hmid, h2]
    rw [heq] at hstep
    linarith [hle, hstep, hle2]
  unfold J3
  have hsplitT : dx * (∑ j ∈ Finset.range M,
        ((-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j
          + (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j))
      = dx * (∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
        + dx * (∑ j ∈ Finset.range M,
          (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) := by
    rw [Finset.sum_add_distrib]
    ring
  have hsplitD : dx * (∑ j ∈ Finset.Ico 1 M,
        (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
          + divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j))
      = dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplitT, hsplitD]
  have hcomb : eps * (2 * cTm ^ 2 * Ts) + eps * (2 * cC ^ 2 * Ts)
        + eps * Ts + eps * Ts
      = eps * ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) * Ts) := by ring
  have hcomb2 : dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
      = dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)) := by ring
  linarith [hTsum, hCsum, hDsum, hWsum, hcomb.le, hcomb.ge, hcomb2.le, hcomb2.ge]

/-! ### `J_4` 的账本形状 -/

/-- **`J_4` 的账本形状**：四个系数误差项分别用 `j4_{A,B,D,Dw}_bound`，
耗散部分化为 `ε·C·𝓣`，其余进入 `C₄`。 -/
theorem J4_le_ledger {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dA dB dD dDw : ℕ → ℝ) {eps KA KB KD KW cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (heps : 0 < eps)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdA : ∀ j ∈ Finset.range M, (dA j) ^ 2 ≤ KA)
    (hdB : ∀ j ∈ Finset.range M, (dB j) ^ 2 ≤ KB)
    (hdD : ∀ j ∈ Finset.Ico 1 M, (divX dx dD j) ^ 2 ≤ KD)
    (hdDw : ∀ j ∈ Finset.Ico 1 M, (divX dx dDw j) ^ 2 ≤ KW) :
    J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dA dB dD dDw
      ≤ eps * ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + (KA / (4 * eps) * slopeSq M dx (Tex (k + 1))
          + KB / (4 * eps) * slopeSq M dx (Caex (k + 1))
          + dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
                (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
            + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
                (DeltaX dx (Wex (k + 1)) j) ^ 2))) := by
  set Ts : ℝ := Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k with hTs
  have hTseq : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Wex W) k j) ≤ Ts := by
    rw [hTs, Tseq_eq]
    linarith [hEta]
  have hT1 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Tex T) k j)
  have hT2 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Caex Ca) k j)
  have hT3 := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Wex W) k j)
  have hdTe : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j) ≤ Ts := by linarith
  have hdTx : l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) ≤ Ts := by linarith
  have hA := j4_A_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Tex := Tex) (k := k) dA (eps := eps) (K := KA) heps hKA hdA
  have hB := j4_B_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) dB (eps := eps) (K := KB) heps hKB hdB
  have hD := j4_D_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (Ca := Ca) (Caex := Caex) (k := k) dD (eps := eps) (K := KD) heps hKD hdD
  have hW := j4_Dw_bound (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (W := W) (Wex := Wex) (k := k) dDw (eps := eps) (K := KW) heps hKW hdDw
  have hAsum : dx * (∑ j ∈ Finset.range M,
        dA j * dxDiff dx (Tex (k + 1)) j
          * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
      ≤ eps * (2 * cTm ^ 2 * Ts)
        + KA / (4 * eps) * slopeSq M dx (Tex (k + 1)) := by
    have hle : dx * (∑ j ∈ Finset.range M,
          dA j * dxDiff dx (Tex (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
        ≤ dx * |∑ j ∈ Finset.range M,
          dA j * dxDiff dx (Tex (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hdx)
    have hstep := mul_le_mul_of_nonneg_left hA (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
          + KA / (4 * eps) * (∑ j ∈ Finset.range M,
              (dxDiff dx (Tex (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.range M,
              (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2))
          + KA / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
              (dxDiff dx (Tex (k + 1)) j) ^ 2)) := by ring
    have hslope := dx_sum_dxDiff_sq (M := M) hdx.ne' (Tex (k + 1))
    have havg := dx_avg_sq_le_two_l2sq (M := M) hdx
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    have havg' : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
        ≤ 2 * l2sq M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
      simpa [avg] using havg
    have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
      (f := fun j => muT co nc k j) (g := dtDiff dt (sub2 Tex T) k) (c := cTm) hcTm hmuT
    have havg2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
    have heq2 : 2 * (cTm ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j))
        = 2 * cTm ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j) := by ring
    have havg3 := mul_le_mul_of_nonneg_left hdTe (by positivity : (0 : ℝ) ≤ 2 * cTm ^ 2)
    have havg_le : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j) ^ 2)
        ≤ 2 * cTm ^ 2 * Ts := by linarith [havg', havg2, heq2.le, heq2.ge, havg3]
    have hfinal := mul_le_mul_of_nonneg_left havg_le (le_of_lt heps)
    rw [heq] at hstep
    rw [hslope] at hstep
    linarith [hle, hstep, hfinal]
  have hBsum : dx * (∑ j ∈ Finset.range M,
        dB j * dxDiff dx (Caex (k + 1)) j
          * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
      ≤ eps * (2 * cC ^ 2 * Ts)
        + KB / (4 * eps) * slopeSq M dx (Caex (k + 1)) := by
    have hle : dx * (∑ j ∈ Finset.range M,
          dB j * dxDiff dx (Caex (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j)
        ≤ dx * |∑ j ∈ Finset.range M,
          dB j * dxDiff dx (Caex (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hdx)
    have hstep := mul_le_mul_of_nonneg_left hB (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.range M,
            (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
          + KB / (4 * eps) * (∑ j ∈ Finset.range M,
              (dxDiff dx (Caex (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.range M,
              (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2))
          + KB / (4 * eps) * (dx * (∑ j ∈ Finset.range M,
              (dxDiff dx (Caex (k + 1)) j) ^ 2)) := by ring
    have hslope := dx_sum_dxDiff_sq (M := M) hdx.ne' (Caex (k + 1))
    have havg := dx_avg_sq_le_two_l2sq (M := M) hdx
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    have havg' : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
        ≤ 2 * l2sq M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
      simpa [avg] using havg
    have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
      (f := fun j => muC co nc k j) (g := dtDiff dt (sub2 Caex Ca) k) (c := cC) hcC hmu
    have havg2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
    have heq2 : 2 * (cC ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j))
        = 2 * cC ^ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) := by ring
    have havg3 := mul_le_mul_of_nonneg_left hdTx (by positivity : (0 : ℝ) ≤ 2 * cC ^ 2)
    have havg_le : dx * (∑ j ∈ Finset.range M,
          (avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) ^ 2)
        ≤ 2 * cC ^ 2 * Ts := by linarith [havg', havg2, heq2.le, heq2.ge, havg3]
    have hfinal := mul_le_mul_of_nonneg_left havg_le (le_of_lt heps)
    rw [heq] at hstep
    rw [hslope] at hstep
    linarith [hle, hstep, hfinal]
  have hDsum : - dx * (∑ j ∈ Finset.Ico 1 M,
        divX dx dD j * DeltaX dx (Caex (k + 1)) j
          * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      ≤ eps * Ts + dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)) := by
    have hle : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        ≤ dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j| := by
      have hv := le_abs_self (-(∑ j ∈ Finset.Ico 1 M,
        divX dx dD j * DeltaX dx (Caex (k + 1)) j
          * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      have hm := mul_le_mul_of_nonneg_left hv (le_of_lt hdx)
      have e1 : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          = dx * (-(∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)) := by ring
      have e2 : dx * |-(∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)|
          = dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j| := by rw [abs_neg]
      linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
    have hstep := mul_le_mul_of_nonneg_left hD (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.Ico 1 M,
            (dtDiff dt (sub2 Caex Ca) k j) ^ 2)
          + KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.Ico 1 M,
              (dtDiff dt (sub2 Caex Ca) k j) ^ 2))
          + dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)) := by ring
    have hIco := dx_Ico_sum_le_l2sq (M := M) hdx (dtDiff dt (sub2 Caex Ca) k)
    have hmid := mul_le_mul_of_nonneg_left hIco (le_of_lt heps)
    have hle2 : eps * (dx * (∑ j ∈ Finset.Ico 1 M,
          (dtDiff dt (sub2 Caex Ca) k j) ^ 2)) ≤ eps * Ts := by
      have h2 := mul_le_mul_of_nonneg_left hdTx (le_of_lt heps)
      linarith [hmid, h2]
    rw [heq] at hstep
    linarith [hle, hstep, hle2]
  have hWsum : - dx * (∑ j ∈ Finset.Ico 1 M,
        divX dx dDw j * DeltaX dx (Wex (k + 1)) j
          * dtDiff dt (sub2 Wex W) k j)
      ≤ eps * Ts + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (Wex (k + 1)) j) ^ 2)) := by
    have hle : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)
        ≤ dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j| := by
      have hv := le_abs_self (-(∑ j ∈ Finset.Ico 1 M,
        divX dx dDw j * DeltaX dx (Wex (k + 1)) j
          * dtDiff dt (sub2 Wex W) k j))
      have hm := mul_le_mul_of_nonneg_left hv (le_of_lt hdx)
      have e1 : - dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)
          = dx * (-(∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)) := by ring
      have e2 : dx * |-(∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)|
          = dx * |∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j| := by rw [abs_neg]
      linarith [hm, e1.le, e1.ge, e2.le, e2.ge]
    have hstep := mul_le_mul_of_nonneg_left hW (le_of_lt hdx)
    have heq : dx * (eps * (∑ j ∈ Finset.Ico 1 M,
            (dtDiff dt (sub2 Wex W) k j) ^ 2)
          + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (Wex (k + 1)) j) ^ 2))
        = eps * (dx * (∑ j ∈ Finset.Ico 1 M,
              (dtDiff dt (sub2 Wex W) k j) ^ 2))
          + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (Wex (k + 1)) j) ^ 2)) := by ring
    have hIco := dx_Ico_sum_le_l2sq (M := M) hdx (dtDiff dt (sub2 Wex W) k)
    have hmid := mul_le_mul_of_nonneg_left hIco (le_of_lt heps)
    have hdW : l2sq M dx (fun j => dtDiff dt (sub2 Wex W) k j) ≤ Ts := by
      linarith [hTseq, hT1, hT2]
    have hle2 : eps * (dx * (∑ j ∈ Finset.Ico 1 M,
          (dtDiff dt (sub2 Wex W) k j) ^ 2)) ≤ eps * Ts := by
      have h2 := mul_le_mul_of_nonneg_left hdW (le_of_lt heps)
      linarith [hmid, h2]
    rw [heq] at hstep
    linarith [hle, hstep, hle2]
  unfold J4
  have hsplitT : dx * (∑ j ∈ Finset.range M,
        (dA j * dxDiff dx (Tex (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j
          + dB j * dxDiff dx (Caex (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j))
      = dx * (∑ j ∈ Finset.range M,
          dA j * dxDiff dx (Tex (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j)
        + dx * (∑ j ∈ Finset.range M,
          dB j * dxDiff dx (Caex (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j) := by
    rw [Finset.sum_add_distrib]
    ring
  have hsplitD : dx * (∑ j ∈ Finset.Ico 1 M,
        (divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
          + divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j))
      = dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx dD j * DeltaX dx (Caex (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + dx * (∑ j ∈ Finset.Ico 1 M,
          divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplitT, hsplitD]
  have hcomb : eps * (2 * cTm ^ 2 * Ts) + eps * (2 * cC ^ 2 * Ts)
        + eps * Ts + eps * Ts
      = eps * ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) * Ts) := by ring
  have hcomb2 : dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
        + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (Wex (k + 1)) j) ^ 2))
      = dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2))
        + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (Wex (k + 1)) j) ^ 2)) := by ring
  linarith [hAsum, hBsum, hDsum, hWsum, hcomb.le, hcomb.ge, hcomb2.le, hcomb2.ge]

/-! ### `J_3` 的常数项吸收到 `Henergy` -/

/-- **`J_3` 的 `C₃` 吸收到 `Henergy`**：在系数正定假设下，
`J₃ ≤ ε·C_T·𝓣^{k+1/2} + C_H·𝓗^{k+1}`。 -/
theorem J3_le_ledger_H {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (heps : 0 < eps)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC) (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hAT : ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j * p.Cva)| ≤ AmaxT)
    (hAC : ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j)| ≤ AmaxC)
    (hDivD : ∀ j ∈ Finset.Ico 1 M, (divX dx (fun i => co.D_half k i) j) ^ 2 ≤ KCa)
    (hDivW : ∀ j ∈ Finset.Ico 1 M, (divX dx (fun i => co.Dw k i) j) ^ 2 ≤ KW)
    {aT aC aW bT0 bTM bC0 bCM : ℝ}
    (haT : 0 < aT) (haC : 0 < aC) (haW : 0 < aW)
    (hbT0 : 0 ≤ bT0) (hbTM : 0 ≤ bTM) (hbC0 : 0 ≤ bC0) (hbCM : 0 ≤ bCM) :
    J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      ≤ eps * ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + (AmaxT ^ 2 / (4 * eps * aT) + AmaxC ^ 2 / (4 * eps * aC)
            + KCa * cC ^ 2 / (4 * eps * aC) + KW / (4 * eps * aW))
          * Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              aT aC aW bT0 bTM bC0 bCM := by
  have hJ := J3_le_ledger (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC)
    (KCa := KCa) (KW := KW) (cTm := cTm) (cC := cC) dtEtaSq
    hdx heps hAmaxT hAmaxC hKCa hKW hcTm hcC hmuT hmu hEta hAT hAC hDivD hDivW
  have hsT : 0 ≤ slopeSq M dx (sub2 Tex T (k + 1)) := by
    unfold slopeSq
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (sq_nonneg _) (le_of_lt hdx)
  have hsC : 0 ≤ slopeSq M dx (sub2 Caex Ca (k + 1)) := by
    unfold slopeSq
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (sq_nonneg _) (le_of_lt hdx)
  have hsW : 0 ≤ slopeSq M dx (sub2 Wex W (k + 1)) := by
    unfold slopeSq
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (sq_nonneg _) (le_of_lt hdx)
  have hb0 : 0 ≤ bT0 * (sub2 Tex T (k + 1) 0) ^ 2 := mul_nonneg hbT0 (sq_nonneg _)
  have hbM : 0 ≤ bTM * (sub2 Tex T (k + 1) M) ^ 2 := mul_nonneg hbTM (sq_nonneg _)
  have hc0 : 0 ≤ bC0 * (sub2 Caex Ca (k + 1) 0) ^ 2 := mul_nonneg hbC0 (sq_nonneg _)
  have hcM : 0 ≤ bCM * (sub2 Caex Ca (k + 1) M) ^ 2 := mul_nonneg hbCM (sq_nonneg _)
  have hHbound : aT * slopeSq M dx (sub2 Tex T (k + 1))
        + aC * slopeSq M dx (sub2 Caex Ca (k + 1))
        + aW * slopeSq M dx (sub2 Wex W (k + 1))
      ≤ Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
          aT aC aW bT0 bTM bC0 bCM := by
    unfold Henergy
    linarith [hb0, hbM, hc0, hcM]
  have hTe_le : aT * slopeSq M dx (sub2 Tex T (k + 1))
      ≤ Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
          aT aC aW bT0 bTM bC0 bCM := by
    have h1 : 0 ≤ aC * slopeSq M dx (sub2 Caex Ca (k + 1)) := mul_nonneg (le_of_lt haC) hsC
    have h2 : 0 ≤ aW * slopeSq M dx (sub2 Wex W (k + 1)) := mul_nonneg (le_of_lt haW) hsW
    linarith [hHbound, h1, h2, hb0, hbM, hc0, hcM]
  have hTc_le : aC * slopeSq M dx (sub2 Caex Ca (k + 1))
      ≤ Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
          aT aC aW bT0 bTM bC0 bCM := by
    have h1 : 0 ≤ aT * slopeSq M dx (sub2 Tex T (k + 1)) := mul_nonneg (le_of_lt haT) hsT
    have h2 : 0 ≤ aW * slopeSq M dx (sub2 Wex W (k + 1)) := mul_nonneg (le_of_lt haW) hsW
    linarith [hHbound, h1, h2, hb0, hbM, hc0, hcM]
  have hTw_le : aW * slopeSq M dx (sub2 Wex W (k + 1))
      ≤ Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
          aT aC aW bT0 bTM bC0 bCM := by
    have h1 : 0 ≤ aT * slopeSq M dx (sub2 Tex T (k + 1)) := mul_nonneg (le_of_lt haT) hsT
    have h2 : 0 ≤ aC * slopeSq M dx (sub2 Caex Ca (k + 1)) := mul_nonneg (le_of_lt haC) hsC
    linarith [hHbound, h1, h2, hb0, hbM, hc0, hcM]
  have hTterm : AmaxT ^ 2 / (4 * eps) * slopeSq M dx (sub2 Tex T (k + 1))
      ≤ AmaxT ^ 2 / (4 * eps * aT) *
          Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
            aT aC aW bT0 bTM bC0 bCM := by
    have hc : 0 ≤ AmaxT ^ 2 / (4 * eps * aT) := by positivity
    have hm := mul_le_mul_of_nonneg_left hTe_le hc
    have heq : AmaxT ^ 2 / (4 * eps * aT)
          * (aT * slopeSq M dx (sub2 Tex T (k + 1)))
        = AmaxT ^ 2 / (4 * eps) * slopeSq M dx (sub2 Tex T (k + 1)) := by field_simp
    linarith [hm, heq.le, heq.ge]
  have hCterm : AmaxC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1))
      ≤ AmaxC ^ 2 / (4 * eps * aC) *
          Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
            aT aC aW bT0 bTM bC0 bCM := by
    have hc : 0 ≤ AmaxC ^ 2 / (4 * eps * aC) := by positivity
    have hm := mul_le_mul_of_nonneg_left hTc_le hc
    have heq : AmaxC ^ 2 / (4 * eps * aC)
          * (aC * slopeSq M dx (sub2 Caex Ca (k + 1)))
        = AmaxC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1)) := by field_simp
    linarith [hm, heq.le, heq.ge]
  have hmu_sq : ∀ j, (muC co nc k j) ^ 2 ≤ cC ^ 2 := by
    intro j
    have h := pow_le_pow_left₀ (abs_nonneg (muC co nc k j)) (hmu j) 2
    rwa [sq_abs] at h
  have hDeltaC := Ico_DeltaX_sq_le_slopeSq (M := M) hdx (sub2 Caex Ca (k + 1))
  have hCsum : (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ cC ^ 2 * (slopeSq M dx (sub2 Caex Ca (k + 1)) / dx) := by
    calc (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        ≤ ∑ j ∈ Finset.Ico 1 M,
            cC ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hmu_sq j) (sq_nonneg _)
      _ = cC ^ 2 * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ cC ^ 2 * (slopeSq M dx (sub2 Caex Ca (k + 1)) / dx) :=
          mul_le_mul_of_nonneg_left hDeltaC (sq_nonneg cC)
  have hKCaTerm : dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
      ≤ KCa * cC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1)) := by
    have hc : 0 ≤ KCa / (4 * eps) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hCsum hc
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hdx)
    have heq : dx * (KCa / (4 * eps) * cC ^ 2
          * (slopeSq M dx (sub2 Caex Ca (k + 1)) / dx))
        = KCa * cC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1)) := by field_simp
    linarith [h2, heq.le, heq.ge]
  have hKCaH : KCa * cC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1))
      ≤ KCa * cC ^ 2 / (4 * eps * aC) *
          Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
            aT aC aW bT0 bTM bC0 bCM := by
    have hc : 0 ≤ KCa * cC ^ 2 / (4 * eps * aC) := by positivity
    have hm := mul_le_mul_of_nonneg_left hTc_le hc
    have heq : KCa * cC ^ 2 / (4 * eps * aC)
          * (aC * slopeSq M dx (sub2 Caex Ca (k + 1)))
        = KCa * cC ^ 2 / (4 * eps) * slopeSq M dx (sub2 Caex Ca (k + 1)) := by field_simp
    linarith [hm, heq.le, heq.ge]
  have hDeltaW := Ico_DeltaX_sq_le_slopeSq (M := M) hdx (sub2 Wex W (k + 1))
  have hKWTerm : dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
      ≤ KW / (4 * eps) * slopeSq M dx (sub2 Wex W (k + 1)) := by
    have hc : 0 ≤ KW / (4 * eps) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hDeltaW hc
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hdx)
    have heq : dx * (KW / (4 * eps) * (slopeSq M dx (sub2 Wex W (k + 1)) / dx))
        = KW / (4 * eps) * slopeSq M dx (sub2 Wex W (k + 1)) := by field_simp
    linarith [h2, heq.le, heq.ge]
  have hKWH : KW / (4 * eps) * slopeSq M dx (sub2 Wex W (k + 1))
      ≤ KW / (4 * eps * aW) *
          Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
            aT aC aW bT0 bTM bC0 bCM := by
    have hc : 0 ≤ KW / (4 * eps * aW) := by positivity
    have hm := mul_le_mul_of_nonneg_left hTw_le hc
    have heq : KW / (4 * eps * aW) * (aW * slopeSq M dx (sub2 Wex W (k + 1)))
        = KW / (4 * eps) * slopeSq M dx (sub2 Wex W (k + 1)) := by field_simp
    linarith [hm, heq.le, heq.ge]
  have hsplitD : dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
      = dx * (KCa / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)) := by ring
  have hHcomb : AmaxT ^ 2 / (4 * eps * aT)
          * Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              aT aC aW bT0 bTM bC0 bCM
        + AmaxC ^ 2 / (4 * eps * aC)
          * Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              aT aC aW bT0 bTM bC0 bCM
        + KCa * cC ^ 2 / (4 * eps * aC)
          * Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              aT aC aW bT0 bTM bC0 bCM
        + KW / (4 * eps * aW)
          * Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              aT aC aW bT0 bTM bC0 bCM
      = (AmaxT ^ 2 / (4 * eps * aT) + AmaxC ^ 2 / (4 * eps * aC)
            + KCa * cC ^ 2 / (4 * eps * aC) + KW / (4 * eps * aW))
          * Henergy M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1)) (sub2 Wex W (k + 1))
              aT aC aW bT0 bTM bC0 bCM := by ring
  linarith [hJ, hTterm, hCterm, hKCaTerm, hKWH, hKCaH, hKWTerm, hsplitD.le, hsplitD.ge,
    hHcomb.le, hHcomb.ge]

/-! ### `J_4` 的常数项吸收到 `D²` 型常数 -/

/-- **`J_4` 的 `C₄` 吸收到常数 `C_D D²`**：把精确解梯度项合并成一个显式假设。 -/
theorem J4_le_ledger_D {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dA dB dD dDw : ℕ → ℝ) {eps KA KB KD KW cTm cC CD : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (heps : 0 < eps)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdA : ∀ j ∈ Finset.range M, (dA j) ^ 2 ≤ KA)
    (hdB : ∀ j ∈ Finset.range M, (dB j) ^ 2 ≤ KB)
    (hdD : ∀ j ∈ Finset.Ico 1 M, (divX dx dD j) ^ 2 ≤ KD)
    (hdDw : ∀ j ∈ Finset.Ico 1 M, (divX dx dDw j) ^ 2 ≤ KW)
    (D2 : ℝ)
    (hC4 : KA / (4 * eps) * slopeSq M dx (Tex (k + 1))
        + (KB / (4 * eps) + KD * cC ^ 2 / (4 * eps)) * slopeSq M dx (Caex (k + 1))
        + KW / (4 * eps) * slopeSq M dx (Wex (k + 1)) ≤ CD * D2) :
    J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        dA dB dD dDw
      ≤ eps * ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + CD * D2 := by
  have hJ := J4_le_ledger (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) dA dB dD dDw (eps := eps) (KA := KA) (KB := KB)
    (KD := KD) (KW := KW) (cTm := cTm) (cC := cC) dtEtaSq
    hdx heps hKA hKB hKD hKW hcTm hcC hmuT hmu hEta hdA hdB hdD hdDw
  have hmu_sq : ∀ j, (muC co nc k j) ^ 2 ≤ cC ^ 2 := by
    intro j
    have h := pow_le_pow_left₀ (abs_nonneg (muC co nc k j)) (hmu j) 2
    rwa [sq_abs] at h
  have hDeltaC := Ico_DeltaX_sq_le_slopeSq (M := M) hdx (Caex (k + 1))
  have hCsum : (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
      ≤ cC ^ 2 * (slopeSq M dx (Caex (k + 1)) / dx) := by
    calc (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
        ≤ ∑ j ∈ Finset.Ico 1 M,
            cC ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hmu_sq j) (sq_nonneg _)
      _ = cC ^ 2 * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (Caex (k + 1)) j) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ cC ^ 2 * (slopeSq M dx (Caex (k + 1)) / dx) :=
          mul_le_mul_of_nonneg_left hDeltaC (sq_nonneg cC)
  have hKDterm : dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2))
      ≤ KD * cC ^ 2 / (4 * eps) * slopeSq M dx (Caex (k + 1)) := by
    have hc : 0 ≤ KD / (4 * eps) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hCsum hc
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hdx)
    have heq : dx * (KD / (4 * eps) * cC ^ 2
          * (slopeSq M dx (Caex (k + 1)) / dx))
        = KD * cC ^ 2 / (4 * eps) * slopeSq M dx (Caex (k + 1)) := by field_simp
    linarith [h2, heq.le, heq.ge]
  have hDeltaW := Ico_DeltaX_sq_le_slopeSq (M := M) hdx (Wex (k + 1))
  have hKWterm : dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (Wex (k + 1)) j) ^ 2))
      ≤ KW / (4 * eps) * slopeSq M dx (Wex (k + 1)) := by
    have hc : 0 ≤ KW / (4 * eps) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hDeltaW hc
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hdx)
    have heq : dx * (KW / (4 * eps) * (slopeSq M dx (Wex (k + 1)) / dx))
        = KW / (4 * eps) * slopeSq M dx (Wex (k + 1)) := by field_simp
    linarith [h2, heq.le, heq.ge]
  have hsplitD : dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
        + KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (Wex (k + 1)) j) ^ 2))
      = dx * (KD / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2))
        + dx * (KW / (4 * eps) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (Wex (k + 1)) j) ^ 2)) := by ring
  have hcomb : KA / (4 * eps) * slopeSq M dx (Tex (k + 1))
        + KB / (4 * eps) * slopeSq M dx (Caex (k + 1))
        + KD * cC ^ 2 / (4 * eps) * slopeSq M dx (Caex (k + 1))
        + KW / (4 * eps) * slopeSq M dx (Wex (k + 1))
      = KA / (4 * eps) * slopeSq M dx (Tex (k + 1))
        + (KB / (4 * eps) + KD * cC ^ 2 / (4 * eps)) * slopeSq M dx (Caex (k + 1))
        + KW / (4 * eps) * slopeSq M dx (Wex (k + 1)) := by ring
  linarith [hJ, hKDterm, hKWterm, hsplitD.le, hsplitD.ge, hC4, hcomb.le, hcomb.ge]

/-- **`J_6` 的 `C₆` 吸收到常数 `C_D D²`**：把精确解梯度与边界项合并成一个显式假设。 -/
theorem J6_le_ledger_D {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dKe dD dDw dDn dDwn : ℕ → ℝ) {eps K1 K2 K3 K4 K5 cTm cC CD : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hM : 1 ≤ M) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdKe : ∀ j ∈ Finset.range M, (dKe j) ^ 2 ≤ K1)
    (hdD : ∀ j ∈ Finset.range M, (dD j) ^ 2 ≤ K2)
    (hdDw : ∀ j ∈ Finset.range M, (dDw j) ^ 2 ≤ K3)
    (hdD0 : (dDn 0 - dD 0) ^ 2 ≤ K4)
    (hdDM : (dDn M - dD (M - 1)) ^ 2 ≤ K5)
    (D2 : ℝ)
    (hC6 : K1 / (4 * eps) * slopeSq M dx (Tex (k + 1))
        + K2 / (4 * eps) * slopeSq M dx (Caex (k + 1))
        + K3 / (4 * eps) * slopeSq M dx (Wex (k + 1))
        + K4 / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
        + K5 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2) ≤ CD * D2) :
    |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k dKe dD dDw dDn dDwn|
      ≤ eps * ((8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + CD * D2 := by
  have h := J6_le_ledger (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
    (Wex := Wex) (k := k) dKe dD dDw dDn dDwn (eps := eps) (K1 := K1) (K2 := K2)
    (K3 := K3) (K4 := K4) (K5 := K5) (cTm := cTm) (cC := cC) dtEtaSq
    hdx hM heps hK1 hK2 hK3 hK4 hK5 hcTm hcC hmuT hmu hEta hdKe hdD hdDw hdD0 hdDM
  linarith [h, hC6]

end FVMNew
