import FVMNew.E2E.«09p_CleanJ2FinalStep»

set_option maxHeartbeats 1000000

/-!
# Time summation of the final clean `J2` step

This is the purely algebraic summation interface: once the one-step bound of
`J2_clean_step_final` is available with a common coefficient `C` for all
`k < r`, summing telescopes `HmacroNext`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem sum_J2_clean_steps (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (r : ℕ) {η C : ℝ}
    (hstep : ∀ k < r,
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + C * m.dx
          + C * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1)) :
    (∑ k ∈ Finset.range r, J2 m pm ex S (k + 1))
      ≤ -(HmacroNext m pm ex S r - HmacroNext m pm ex S 0) / m.dt
        + η * (∑ k ∈ Finset.range r, Tdiss m ex S k)
        + η * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
        + (r : ℝ) * C * m.dx
        + C * (∑ k ∈ Finset.range r, HmacroNext m pm ex S k)
        + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
            * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) := by
  have hsum := Finset.sum_le_sum
    (fun k hk => hstep k (Finset.mem_range.mp hk))
  refine hsum.trans (le_of_eq ?_)
  have htel := Finset.sum_range_sub (fun k => HmacroNext m pm ex S k) r
  calc (∑ k ∈ Finset.range r,
        (-(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + η * Tdiss m ex S (k + 1)
          + C * m.dx
          + C * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1)))
      = (∑ k ∈ Finset.range r,
          (-(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt))
        + (∑ k ∈ Finset.range r, η * Tdiss m ex S k)
        + (∑ k ∈ Finset.range r, η * Tdiss m ex S (k + 1))
        + (∑ k ∈ Finset.range r, C * m.dx)
        + (∑ k ∈ Finset.range r, C * HmacroNext m pm ex S k)
        + (∑ k ∈ Finset.range r,
          (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ = -(HmacroNext m pm ex S r - HmacroNext m pm ex S 0) / m.dt
        + η * (∑ k ∈ Finset.range r, Tdiss m ex S k)
        + η * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1))
        + (r : ℝ) * C * m.dx
        + C * (∑ k ∈ Finset.range r, HmacroNext m pm ex S k)
        + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
            * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) := by
        have hneg : (∑ k ∈ Finset.range r,
            (-(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt))
            = -(HmacroNext m pm ex S r - HmacroNext m pm ex S 0) / m.dt := by
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
          rw [htel]
        have hT : (∑ k ∈ Finset.range r, η * Tdiss m ex S k)
            = η * (∑ k ∈ Finset.range r, Tdiss m ex S k) := by
          rw [Finset.mul_sum]
        have hT1 : (∑ k ∈ Finset.range r, η * Tdiss m ex S (k + 1))
            = η * (∑ k ∈ Finset.range r, Tdiss m ex S (k + 1)) := by
          rw [Finset.mul_sum]
        have hC : (∑ k ∈ Finset.range r, C * HmacroNext m pm ex S k)
            = C * (∑ k ∈ Finset.range r, HmacroNext m pm ex S k) := by
          rw [Finset.mul_sum]
        have hC1 : (∑ k ∈ Finset.range r,
            (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1))
            = (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * (∑ k ∈ Finset.range r, HmacroNext m pm ex S (k + 1)) := by
          rw [Finset.mul_sum]
        have hdx : (∑ k ∈ Finset.range r, C * m.dx) = (r : ℝ) * C * m.dx := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        rw [hneg, hT, hT1, hdx, hC, hC1]

end E2E
end FVMNew
