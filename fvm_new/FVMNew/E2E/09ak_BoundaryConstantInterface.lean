import FVMNew.E2E.«09aj_CleanJ237J4NoPackages»

set_option maxHeartbeats 2000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- The no-package clean ledger with the only boundary hypothesis isolated as
an upper bound on the explicit finite-sum coefficient
`(boundarySBPDataOf ...).c`. -/
theorem sum_J2_J3_J7_J4diff_clean_single_of_c_bound (hyp : H1H2H3 m pm)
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
    {alpha Te C0 : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te)
    (hc : (boundarySBPDataOf m pm hyp ex S r).c ≤ C0) :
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
          + 6 * ((C0 * (m.dx ^ 2 + m.dt)) ^ 2 * (1 + Te) / (4 * alpha))
          + m.dt * ((r : ℝ) * CD) := by
  obtain ⟨C, E, CD, hC, hE, hCD, h⟩ :=
    sum_J2_J3_J7_J4diff_clean_single_no_packages (m := m) (pm := pm) hyp tb
      ex S reg hrange hE0 hη hmain hcond hdxlt hkN hbox0 hbox1 hx0 hxL ht0 htTe
      ht0' htTe' hmatch halpha hTe
  let b := boundarySBPDataOf m pm hyp ex S r
  have hbc : 0 ≤ b.c := b.c_nonneg
  have hrho : 0 ≤ b.rho := b.rho_nonneg
  have hbrho : b.rho = m.dx ^ 2 + m.dt := b.rho_def
  have hTe0 : 0 ≤ Te := by
    have hrdt : 0 ≤ (r : ℝ) * m.dt := mul_nonneg (Nat.cast_nonneg r) m.dt_pos.le
    linarith
  have hC0 : 0 ≤ C0 := le_trans hbc hc
  have hterm : 6 * ((b.c * b.rho) ^ 2 * (1 + Te) / (4 * alpha))
      ≤ 6 * ((C0 * (m.dx ^ 2 + m.dt)) ^ 2 * (1 + Te) / (4 * alpha)) := by
    rw [hbrho]
    have hsqdx : 0 ≤ m.dx ^ 2 := sq_nonneg _
    have hrho' : 0 ≤ m.dx ^ 2 + m.dt := by linarith [m.dt_pos, hsqdx]
    have hprod : b.c * (m.dx ^ 2 + m.dt) ≤ C0 * (m.dx ^ 2 + m.dt) :=
      mul_le_mul_of_nonneg_right hc hrho'
    have hsq : (b.c * (m.dx ^ 2 + m.dt)) ^ 2 ≤ (C0 * (m.dx ^ 2 + m.dt)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hbc hrho') hprod 2
    have hden : 0 < 4 * alpha := by positivity
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ 1 + Te)) hden.le
    linarith
  have hbrho' : (boundarySBPDataOf m pm hyp ex S r).rho = m.dx ^ 2 + m.dt :=
    (boundarySBPDataOf m pm hyp ex S r).rho_def
  dsimp only [b] at hterm
  rw [hbrho'] at hterm
  refine ⟨C, E, CD, hC, hE, hCD, ?_⟩
  refine h.trans ?_
  nlinarith [hterm]

end E2E
end FVMNew
