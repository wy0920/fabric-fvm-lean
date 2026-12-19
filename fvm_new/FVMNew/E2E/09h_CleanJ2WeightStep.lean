import FVMNew.E2E.«09g_CleanJ2Step»

set_option maxHeartbeats 1000000

/-!
# Clean boundary weight scale in the telescoped `J2` step

This instantiates `J2_clean_step_telescoped` using the clean boundary
weight-variation bound from `09f_CleanJ2BndWeight`.  The boundary part no
longer uses the coarse `4 * mainRHS / dx^2` scale; only the explicitly named
volume weight difference `volWeightDiffBound` remains.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Telescoped clean `J2` step with the boundary weight variation already
absorbed into `eta_b * Tdiss + C_b * dx`. -/
theorem J2_clean_step_volWeight (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {η ηb : ℝ} (hη : 0 < η) (hηb : 0 < ηb) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + volWeightDiffBound hyp ex S reg k / m.dt
          + ηb * Tdiss m ex S k
          + Cb * m.dx
          + η * Tdiss m ex S (k + 1)
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
  obtain ⟨Cb, hCb, hbnd⟩ := bndWeightDiffBound_le_clean (m := m) (pm := pm)
    hyp tb ex S reg hE0 (k := k) hmain hcond hηb
  have hvol := abs_HmacroVol_diff_le_weightCoeff (m := m) (pm := pm)
    hyp tb ex S reg hE0 hmain hcond (by omega : k < m.N)
    hbox0 hbox1 hx0 hxL ht0 htTe
  have hbndAbs := abs_HmacroBnd_diff_le_bound (m := m) (pm := pm) hyp ex S reg
    (by omega : k < m.N) hbox0 hbox1 hx0 hxL
  have hsplit : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k
      = (HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k)
        + (HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k) := by
    unfold HmacroPrevCur
    rw [HmacroNext_eq_vol_add_bnd]
    ring
  have hbndMul : bndWeightDiffBound hyp ex S reg k
      ≤ m.dt * (ηb * Tdiss m ex S k + Cb * m.dx) := by
    have := (div_le_iff₀ m.dt_pos).mp hbnd
    calc bndWeightDiffBound hyp ex S reg k
        ≤ (ηb * Tdiss m ex S k + Cb * m.dx) * m.dt := this
      _ = m.dt * (ηb * Tdiss m ex S k + Cb * m.dx) := by ring
  let W : ℝ := volWeightDiffBound hyp ex S reg k
    + m.dt * (ηb * Tdiss m ex S k + Cb * m.dx)
  have hW : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k ≤ W := by
    dsimp only [W]
    rw [hsplit]
    have h1 : HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k
        ≤ volWeightDiffBound hyp ex S reg k :=
      (le_abs_self _).trans hvol
    have h2 : HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k
        ≤ bndWeightDiffBound hyp ex S reg k :=
      (le_abs_self _).trans hbndAbs
    linarith
  have hstep := J2_clean_step_telescoped (m := m) (pm := pm) hyp tb ex S reg
    hrange hE0 (k := k) hmain hcond hdx1 hk hbox1 hx0 hxL ht0' htTe' hη hW
  refine ⟨Cb, hCb, ?_⟩
  have hWdiv : W / m.dt
      = volWeightDiffBound hyp ex S reg k / m.dt
        + ηb * Tdiss m ex S k + Cb * m.dx := by
    dsimp only [W]
    field_simp [ne_of_gt m.dt_pos]
    ring
  rw [hWdiv] at hstep
  linarith [hstep]

end E2E
end FVMNew
