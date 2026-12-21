import FVMNew.E2E.«09b_CleanJ2weight»
import FVMNew.E2E.«09e_CleanJ2corr»

/-! # One diffusion step with the coefficients frozen at layer `k`

Both macroscopic energies use the same coefficients. No coefficient variation
estimate or a priori bound at layer `k + 1` is needed here.
-/

noncomputable section

namespace FVMNew.E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Energy cost of assigning half the dissipation budget to each of the
weight and boundary correction terms. The `+ 1` allows a zero slope bound. -/
def J2StepCH (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  let M := slopeEc m pm hyp ex reg
  let δ := ε / (2 * (M + 1))
  let C := (pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
    * (hyp.alphaCaMax / (1 - pm.eps0))
  M * j2WeightCH hyp * j2WeightCT hyp / δ + (C ^ 2 + 1) / (j3KappaC hyp * (ε / 2))

theorem J2StepCH_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ J2StepCH hyp ex reg ε := by
  have hM := slopeEc_nonneg m pm hyp ex reg
  have hCH := j2WeightCH_nonneg hyp
  have hCT := j2WeightCT_pos hyp
  have hκ := j3KappaC_pos hyp
  unfold J2StepCH
  dsimp only
  positivity

/-- The original `J2`, not a surrogate diffusion term, obeys the signed
frozen-energy estimate. All layer-local hypotheses concern layer `k`. -/
theorem J2_frozen_step_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    J2 m pm ex S k ≤ -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt
      + ε * Tdiss m ex S k + J2StepCH hyp ex reg ε * HmacroNext m pm ex S k := by
  let M := slopeEc m pm hyp ex reg
  let δ := ε / (2 * (M + 1))
  have hM : 0 ≤ M := slopeEc_nonneg m pm hyp ex reg
  have hden : 0 < 2 * (M + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hscale : M * δ ≤ ε / 2 := by
    calc M * δ ≤ (M + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
         _ = ε / 2 := by dsimp only [δ]; field_simp [ne_of_gt (show 0 < M + 1 by positivity)]
  have htime := mul_le_mul_of_nonneg_right hscale (Tdiss_nonneg ex S k)
  have hw := (le_abs_self _).trans (abs_J2weight_clean_eps hyp tb ex S reg hrange hE0
    hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe hδ)
  have hc := (le_abs_self _).trans (abs_J2corr_clean_tdiss hyp tb ex S reg hE0
    hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe (half_pos hε))
  have hm := J2main_robin_le_energy_of_expanded hyp ex S k hbox hx0 hxL ht0 htTe
  rw [J2_full_decomposition]
  unfold J2StepCH
  dsimp only
  dsimp only [δ, M] at hw htime
  linarith only [hw, hc, hm, htime]

end FVMNew.E2E
