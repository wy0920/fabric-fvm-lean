import FVMNew.E2E.«09_EstimateJ1_J5»

/-!
# E2E 10: time-summed estimates for J6 and J7

The boundary contribution `J_7` is summed in time here.  The diffusivity
contribution `J_6` will be added on top of this interface.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Time-summed absolute boundary-remainder estimate. -/
theorem sum_J7_abs_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ ∑ k ∈ Finset.range (r + 1), m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                (hres.r1L * |dtErrT m ex S k 0|
                  + hres.r1R * |dtErrT m ex S k m.M|)
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                (hres.r2L * |dtErrCa m ex S k 0|
                  + hres.r2R * |dtErrCa m ex S k m.M|)
            + (hres.r3L * |dtErrW m ex S k 0|
                + hres.r3R * |dtErrW m ex S k m.M|)) := by
  apply Finset.sum_le_sum
  intro k hkrange
  have hk : k < r + 1 := Finset.mem_range.mp hkrange
  have hkr : k ≤ r := by omega
  have hkN : k < m.N := by omega
  exact abs_J7_le hyp ex S k hkN (hbox k hk) hres (ht0 k hkr) (htTe k hkr)

/-- The same estimate multiplied by `Δt`, in the form used after time summation. -/
theorem dt_sum_J7_abs_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    m.dt * (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ m.dt * ∑ k ∈ Finset.range (r + 1), m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                (hres.r1L * |dtErrT m ex S k 0|
                  + hres.r1R * |dtErrT m ex S k m.M|)
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                (hres.r2L * |dtErrCa m ex S k 0|
                  + hres.r2R * |dtErrCa m ex S k m.M|)
            + (hres.r3L * |dtErrW m ex S k 0|
                + hres.r3R * |dtErrW m ex S k m.M|)) :=
  mul_le_mul_of_nonneg_left
    (sum_J7_abs_le hyp ex S r hr hres hbox ht0 htTe) (le_of_lt m.dt_pos)

/-- Time sum of the boundary bound written through the macro difference norms. -/
theorem sum_J7_abs_le_sqrt (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ ∑ k ∈ Finset.range (r + 1), m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                ((hres.r1L + hres.r1R) *
                  (Real.sqrt (2 / m.dx) *
                    Real.sqrt (normL2Sq m (dtErrT m ex S k))))
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                ((hres.r2L + hres.r2R) *
                  (Real.sqrt (2 / m.dx) *
                    Real.sqrt (normL2Sq m (dtErrCa m ex S k))))
            + (hres.r3L + hres.r3R) *
                (Real.sqrt (2 / m.dx) *
                  Real.sqrt (normL2Sq m (dtErrW m ex S k)))) := by
  apply Finset.sum_le_sum
  intro k hkrange
  have hk : k < r + 1 := Finset.mem_range.mp hkrange
  have hkr : k ≤ r := by omega
  have hkN : k < m.N := by omega
  exact abs_J7_le_sqrt hyp ex S k hkN (hbox k hk) hres (ht0 k hkr) (htTe k hkr)

end E2E
end FVMNew
