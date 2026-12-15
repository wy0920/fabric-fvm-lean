import FVMNew.JDefs
import FVMNew.J3Convection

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

end FVMNew
