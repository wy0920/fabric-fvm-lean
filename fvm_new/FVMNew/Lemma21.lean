import FVMNew.MassConservation
import FVM.Consistency.InstantiateTime

/-!
# Section 4 · Module 2：Lemma 2.1（径向截断，新常数）

`|R̂₄| ≤ ½M_tt·Δt + (d_f/4)M_r4·Δr²`，由三块合成：
* 时间块 `|δ_tψ − ∂_tψ| ≤ ½M_ttΔt`；
* 圆心块 `|(4d_f/Δr²)(ψ(Δr)−ψ(0)) − 2d_f∂_rrψ(0)| ≤ (d_f/6)M_r4Δr²`
  （用到 `∂_rψ(0)=∂_r³ψ(0)=0` 与 `1/6 ≤ 1/4`）；
* 内点块（旧工程已覆盖，常数合并为 `(d_f/4)`）。
-/

noncomputable section

open Set
open FVM

namespace FVMNew

/-- **时间块**：`|(ψ(t+Δt)−ψ(t))/Δt − ∂_tψ(t)| ≤ ½M_ttΔt`。 -/
theorem time_part_bound {ψ : ℝ → ℝ} {t dt Mtt : ℝ} (hdt : 0 < dt)
    (hs : ∀ s, ContDiffAt ℝ 1 ψ s)
    (hc : ContDiffOn ℝ 2 ψ (uIcc t (t + dt)))
    (hM : ∀ s ∈ uIoo t (t + dt), |iteratedDeriv 2 ψ s| ≤ Mtt) :
    |(ψ (t + dt) - ψ t) / dt - deriv ψ t| ≤ Mtt * dt / 2 :=
  FVM.time_taylor_data (T := fun _ u => ψ u) (x := 0) hdt hs hc hM

/-- **圆心块**：`|(4d_f/Δr²)(ψ(Δr)−ψ(0)) − 2d_f∂_rrψ(0)| ≤ (d_f/6)M_r4Δr²`。 -/
theorem center_part_bound {df dr vd v0 v2 R Mr4 : ℝ} (hdr : 0 < dr) (hdf : 0 ≤ df)
    (hM : 0 ≤ Mr4) (hR : |R| ≤ Mr4 * dr ^ 4 / 24)
    (hexp : vd - v0 = dr ^ 2 / 2 * v2 + R) :
    |(4 * df / dr ^ 2) * (vd - v0) - 2 * df * v2| ≤ df / 6 * Mr4 * dr ^ 2 := by
  rw [hexp]
  have hval : (4 * df / dr ^ 2) * (dr ^ 2 / 2 * v2 + R) - 2 * df * v2
      = 4 * df * R / dr ^ 2 := by
    field_simp
    ring
  rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < dr ^ 2)]
  have h4 : |4 * df * R| = 4 * df * |R| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * df)]
  rw [h4]
  have hb : 4 * df * |R| ≤ 4 * df * (Mr4 * dr ^ 4 / 24) := by
    exact mul_le_mul_of_nonneg_left hR (by linarith)
  have hdr2 : 0 < dr ^ 2 := by positivity
  calc 4 * df * |R| / dr ^ 2
      ≤ 4 * df * (Mr4 * dr ^ 4 / 24) / dr ^ 2 := by
        exact div_le_div_of_nonneg_right hb (le_of_lt hdr2)
    _ = df / 6 * Mr4 * dr ^ 2 := by
        field_simp
        ring

/-- **Lemma 2.1（合成）**：三块合并为 `½M_ttΔt + (d_f/4)M_r4Δr²`。 -/
theorem lemma21_combine {Rt Rsp Mtt dt Mr4 df dr : ℝ} (hdf : 0 ≤ df) (hM4 : 0 ≤ Mr4)
    (hRt : |Rt| ≤ Mtt * dt / 2) (hRsp : |Rsp| ≤ df / 6 * Mr4 * dr ^ 2) :
    |Rt + Rsp| ≤ Mtt * dt / 2 + df / 4 * Mr4 * dr ^ 2 := by
  have h1 : |Rt + Rsp| ≤ |Rt| + |Rsp| := abs_add_le _ _
  have h2 : df / 6 * Mr4 * dr ^ 2 ≤ df / 4 * Mr4 * dr ^ 2 := by
    have hX : 0 ≤ df * Mr4 * dr ^ 2 := by positivity
    nlinarith [hX]
  linarith

end FVMNew
