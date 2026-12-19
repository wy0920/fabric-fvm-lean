import FVMNew.E2E.«09s_CleanJ3Sum»
import FVMNew.E2E.«09u_CleanJ7Small»

set_option maxHeartbeats 1000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Combined time ledger for the clean `J2 + J3 + J7` estimates under the
explicit `BoundarySBPData` analytic package. -/
theorem sum_J2_J3_J7_clean (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ} {η : ℝ} (hη : 0 < η)
    (hmain : ∀ t ≤ r + 1, MainH1Bound m pm ex S E0 t)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hkN : ∀ k < r + 1, k + 1 < m.N)
    (hbox0 : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (hbox1 : ∀ k < r + 1, LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : ∀ k < r + 1, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k < r + 1, (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : ∀ k < r + 1, 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ∀ k < r + 1, ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    (hmatch : InitialMatch ex S) (data : BoundarySBPData m pm hyp ex S r)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te) :
    ∃ C : ℝ, 0 ≤ C ∧
      m.dt * (∑ k ∈ Finset.range (r + 1),
          (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
        + m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
        ≤ -(HmacroNext m pm ex S (r + 1) - HmacroNext m pm ex S 0)
          + m.dt * η * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
              + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)))
          + m.dt * C * m.dx
          + m.dt * C * ((∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
              + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1)))
          + alpha * (6 * (deltaA m pm hyp * Real.sqrt m.dx) ^ 2
              * (1 + (r : ℝ) * m.dt))
          + 6 * ((data.c * data.rho) ^ 2 * (1 + Te) / (4 * alpha)) := by
  obtain ⟨C, hC, h23⟩ := sum_J2_J3_clean (m := m) (pm := pm) hyp tb ex S reg
    hrange hE0 (r := r + 1) (η := η) hη
    (fun k hk => hmain (k + 1) (by omega)) hcond hdx1 hkN hbox0 hbox1 hx0 hxL
    ht0 htTe ht0' htTe'
  have h7 := sum_J7_sbp_le_small (m := m) (pm := pm) hyp tb ex S hE0 (r := r)
    hmatch data hmain hcond halpha hTe
  have hdt := mul_le_mul_of_nonneg_left h23 m.dt_pos.le
  refine ⟨C, hC, ?_⟩
  have hdt' : m.dt * (∑ k ∈ Finset.range (r + 1),
        (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
      ≤ -(HmacroNext m pm ex S (r + 1) - HmacroNext m pm ex S 0)
        + m.dt * η * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
            + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)))
        + m.dt * C * m.dx
        + m.dt * C * ((∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
            + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1))) := by
    calc m.dt * (∑ k ∈ Finset.range (r + 1),
          (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
        ≤ m.dt * (-(HmacroNext m pm ex S (r + 1) - HmacroNext m pm ex S 0) / m.dt
            + η * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
                + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)))
            + C * m.dx
            + C * ((∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
                + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1)))) := hdt
      _ = _ := by
          field_simp [ne_of_gt m.dt_pos]
  linarith [hdt', h7]

end E2E
end FVMNew
