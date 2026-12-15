import FVMNew.JDefs
import FVMNew.J3Convection
import FVMNew.J4Coeff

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

end FVMNew