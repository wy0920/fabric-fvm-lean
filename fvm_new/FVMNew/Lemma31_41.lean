import FVMNew.Lemma22_23

/-!
# Section 4 · Module 3–4：切线余项与加权边界余项

* Lemma 3.1：`|r_tan| ≤ ½‖H_g‖(‖∂_tU‖Δt)² = C_{g,2}Δt²`；
* Lemma 4.1(3)：`r̃ = (Δx/2)R̂` 的加权界 `|r̃| ≤ (c/2)(Δx²+Δt)`（需 `Δx ≤ 1`），
  以及其离散时间差商 `|δ_t r̃| ≤ (c/2)(Δx²+Δt)`。
-/

noncomputable section

namespace FVMNew

/-- **Lemma 3.1（值界）**：由积分表示得 `|r_tan| ≤ ½‖H_g‖(M_tΔt)²`。 -/
theorem tan_remainder_bound {Mg Mt dt r : ℝ} (hr : |r| ≤ Mg * (Mt * dt) ^ 2 / 2) :
    |r| ≤ (Mg * Mt ^ 2 / 2) * dt ^ 2 := by
  calc |r| ≤ Mg * (Mt * dt) ^ 2 / 2 := hr
    _ = (Mg * Mt ^ 2 / 2) * dt ^ 2 := by ring

/-- **Lemma 3.1（时间差商）**：`|r^k − r^{k−1}|/Δt ≤ C_{g,3}Δt`。 -/
theorem tan_remainder_time_diff {C2 C3 dt r r' : ℝ} (hdt : 0 < dt)
    (h : |r - r'| ≤ C3 * dt ^ 2) :
    |(r - r') / dt| ≤ C3 * dt := by
  rw [abs_div, abs_of_pos hdt, div_le_iff₀ hdt]
  calc |r - r'| ≤ C3 * dt ^ 2 := h
    _ = C3 * dt * dt := by ring

/-- **Lemma 4.1(3)（加权值界）**：`|r̃| = (Δx/2)|R̂| ≤ (c/2)(Δx²+Δt)`（用 `Δx ≤ 1`）。 -/
theorem weighted_remainder_bound {c dx dt R : ℝ} (hc : 0 ≤ c) (hdx : 0 ≤ dx) (hdx1 : dx ≤ 1)
    (hdt : 0 ≤ dt) (hR : |R| ≤ c * (dx ^ 2 + dt)) :
    |dx / 2 * R| ≤ c / 2 * (dx ^ 2 + dt) := by
  have hdx2 : (0 : ℝ) ≤ dx / 2 := div_nonneg hdx (by norm_num)
  rw [abs_mul, abs_of_nonneg hdx2]
  have hstep : dx / 2 * |R| ≤ dx / 2 * (c * (dx ^ 2 + dt)) :=
    mul_le_mul_of_nonneg_left hR hdx2
  have hdxle : dx * (dx ^ 2 + dt) ≤ dx ^ 2 + dt := by
    have hsq : 0 ≤ dx ^ 2 := sq_nonneg dx
    nlinarith [hdx, hdx1, hdt, hsq]
  have hkey : dx / 2 * (c * (dx ^ 2 + dt)) ≤ c / 2 * (dx ^ 2 + dt) := by
    nlinarith [hdxle, hc]
  linarith [hstep, hkey]

/-- **Lemma 4.1(3)（加权时间差商）**：`|δ_t r̃| = (Δx/2)|δ_t R̂| ≤ (c/2)(Δx²+Δt)`。 -/
theorem weighted_time_diff_bound {c dx dt R1 R0 : ℝ} (hc : 0 ≤ c) (hdx : 0 ≤ dx)
    (hdx1 : dx ≤ 1) (hdt : 0 ≤ dt) (hR : |R1 - R0| ≤ c * (dx ^ 2 + dt)) :
    |dx / 2 * R1 - dx / 2 * R0| ≤ c / 2 * (dx ^ 2 + dt) := by
  have hval : dx / 2 * R1 - dx / 2 * R0 = dx / 2 * (R1 - R0) := by ring
  rw [hval]
  exact weighted_remainder_bound hc hdx hdx1 hdt hR

end FVMNew
