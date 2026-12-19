import FVMNew.E2E.«09ai_BoundarySBPDataExists»
import FVMNew.E2E.«09ag_CleanJ4NoData»

set_option maxHeartbeats 2000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- The clean `J2+J3+J7+J4diff` ledger with both the `DwC2Local` and
`BoundarySBPData` parameters eliminated.  The boundary coefficient is the
explicit finite-sum ratio `(boundarySBPDataOf ...).c`; its uniform asymptotic
bound is **not** proved here. -/
theorem sum_J2_J3_J7_J4diff_clean_single_no_packages (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ}
    {η : ℝ} (hη : 0 < η)
    (hmain : ∀ t ≤ r + 1, MainH1Bound m pm ex S E0 t)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdxlt : m.dx < 1)
    (hkN : ∀ k < r + 1, k + 1 < m.N)
    (hbox0 : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (hbox1 : ∀ k < r + 1, LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : ∀ k < r + 1, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k < r + 1, (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : ∀ k < r + 1, 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ∀ k < r + 1, ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    (hmatch : InitialMatch ex S)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te) :
    ∃ C E CD : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ CD ∧
      m.dt * (∑ k ∈ Finset.range (r + 1),
          (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
        + m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
        + m.dt * (∑ k ∈ Finset.Icc 1 r, |J4diff m pm ex S k|)
        ≤ -(HmacroNext m pm ex S (r + 1) - HmacroNext m pm ex S 0)
          + m.dt * E * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
              + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)))
          + m.dt * C * m.dx
          + m.dt * C * ((∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
              + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1)))
          + alpha * (6 * (deltaA m pm hyp * Real.sqrt m.dx) ^ 2
              * (1 + (r : ℝ) * m.dt))
          + 6 * (((boundarySBPDataOf m pm hyp ex S r).c
                * (m.dx ^ 2 + m.dt)) ^ 2 * (1 + Te) / (4 * alpha))
          + m.dt * ((r : ℝ) * CD) := by
  exact sum_J2_J3_J7_J4diff_clean_single_of_smooth (m := m) (pm := pm) hyp tb
    ex S reg hrange hE0 hη hmain hcond hdxlt hkN hbox0 hbox1 hx0 hxL ht0 htTe
    ht0' htTe' hmatch (boundarySBPDataOf m pm hyp ex S r) halpha hTe

end E2E
end FVMNew
