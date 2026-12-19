import FVMNew.E2E.«09o_CleanJ2VolYoungCombine»

set_option maxHeartbeats 2000000

/-!
# Fully absorbed clean one-step `J2` estimate

Combines `J2_clean_step_volGradRate` with `volWeightGradRate_young`.  The
result has no future-layer `MainH1Bound`, no negative power of `dx`, and no
volume weight rate left: all terms are `Tdiss`, `HmacroNext`, `C*dx`, and the
standard energy telescope.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem J2_clean_step_final (hyp : H1H2H3 m pm) (tb : TruncationBounds)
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
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + C * m.dx
          + C * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨Cb, hCb, hstep⟩ := J2_clean_step_volGradRate (m := m) (pm := pm)
    hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk hbox0 hbox1 hx0 hxL
    ht0 htTe ht0' htTe' hη hη2
  obtain ⟨Cv, hCv, hvol⟩ := volWeightGradRate_young (m := m) (pm := pm)
    hyp tb ex S reg hE0 hmain hcond hbox0 hx0 hxL ht0 htTe hη2
  let C : ℝ := Cb + Cv
  have hC : 0 ≤ C := add_nonneg hCb hCv
  have hHnonneg : 0 ≤ HmacroNext m pm ex S k :=
    HmacroNext_nonneg hyp ex S k hbox0 hx0 hxL ht0 htTe
  refine ⟨C, hC, ?_⟩
  calc J2 m pm ex S (k + 1)
      ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
          + η / 2 * Tdiss m ex S k
          + Cb * m.dx
          + η * Tdiss m ex S (k + 1)
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := hstep
    _ ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η / 2 * Tdiss m ex S k
          + Cv * HmacroNext m pm ex S k
          + η / 2 * Tdiss m ex S k
          + Cb * m.dx
          + η * Tdiss m ex S (k + 1)
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by linarith [hvol]
    _ ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + C * m.dx
          + C * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
        dsimp only [C]
        have hdx := m.dx_pos.le
        nlinarith [hCb, hCv, hHnonneg, hdx]

end E2E
end FVMNew
