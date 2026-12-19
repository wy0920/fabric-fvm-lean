import FVMNew.E2E.«09q_CleanJ2Sum»

set_option maxHeartbeats 1000000

/-!
# Uniform coefficient extraction for the summed clean `J2` bound

The single-step theorem is existential in `C`.  On a finite range `r` we take
the sum of chosen nonnegative coefficients as a common bound; each coefficient
is then at most that sum, so `sum_J2_clean_steps` applies.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem sum_J2_clean_steps_exists (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ} {η : ℝ} (hη : 0 < η)
    (hmain : ∀ k < r, MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hkN : ∀ k < r, k + 1 < m.N)
    (hbox0 : ∀ k < r, LayerInExpanded m pm hyp S k)
    (hbox1 : ∀ k < r, LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : ∀ k < r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k < r, (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : ∀ k < r, 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ∀ k < r, ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∑ k ∈ Finset.range r, J2 m pm ex S (k + 1))
        ≤ -(HmacroNext m pm ex S r - HmacroNext m pm ex S 0) / m.dt
          + η * (∑ k ∈ Finset.range r, Tdiss m ex S k)
          + η * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
          + (r : ℝ) * C * m.dx
          + C * (∑ k ∈ Finset.range r, HmacroNext m pm ex S k)
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) := by
  classical
  let stepProp : ∀ k, k < r → Prop := fun k hk =>
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + C * m.dx
          + C * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1)
  have hstepExists : ∀ k (hk : k < r), stepProp k hk := by
    intro k hk
    exact J2_clean_step_final (m := m) (pm := pm) hyp tb ex S reg hrange hE0
      (hmain k hk) hcond hdx1 (hkN k hk) (hbox0 k hk) (hbox1 k hk)
      hx0 hxL (ht0 k hk) (htTe k hk) (ht0' k hk) (htTe' k hk) hη
  let Ck : ℕ → ℝ := fun k =>
    if hk : k < r then Classical.choose (hstepExists k hk) else 0
  have hCk_nonneg : ∀ k, 0 ≤ Ck k := by
    intro k
    dsimp only [Ck]
    by_cases hk : k < r
    · rw [dif_pos hk]
      exact (Classical.choose_spec (hstepExists k hk)).1
    · rw [dif_neg hk]
  have hCk_step : ∀ k (hk : k < r),
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + Ck k * m.dx
          + Ck k * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
    intro k hk
    dsimp only [Ck]
    rw [dif_pos hk]
    exact (Classical.choose_spec (hstepExists k hk)).2
  let C : ℝ := ∑ k ∈ Finset.range r, Ck k
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact Finset.sum_nonneg (fun k hk => hCk_nonneg k)
  have hCk_le : ∀ k ∈ Finset.range r, Ck k ≤ C := by
    intro k hk
    dsimp only [C]
    exact Finset.single_le_sum (fun i hi => hCk_nonneg i) hk
  have hstepUniform : ∀ k < r,
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + C * m.dx
          + C * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
    intro k hk
    have hkrange : k ∈ Finset.range r := Finset.mem_range.mpr hk
    have hle := hCk_le k hkrange
    have hHk : 0 ≤ HmacroNext m pm ex S k :=
      HmacroNext_nonneg hyp ex S k (hbox0 k hk) hx0 hxL (ht0 k hk) (htTe k hk)
    have hdx := m.dx_pos.le
    nlinarith [hCk_step k hk, hle, hHk, hdx]
  refine ⟨C, hC, ?_⟩
  exact sum_J2_clean_steps (m := m) (pm := pm) hyp ex S reg r hstepUniform

end E2E
end FVMNew
