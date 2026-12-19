import FVMNew.E2E.«09ab_CleanSumInterface»

set_option maxHeartbeats 1000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Conditional completion of the `J4` part of the clean ledger: assuming the
still-open per-layer `J4conv` clean bound, combine `J4conv` with the already
proved `J2+J3+J7+J4diff` single-coefficient ledger. -/
theorem sum_J2_J3_J7_J4_full_clean_conditional (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {B : ℝ} (hB : 0 ≤ B) {r : ℕ}
    {η : ℝ} (hη : 0 < η)
    (hmain : ∀ t ≤ r + 1, MainH1Bound m pm ex S B t)
    (hcond : AprioriStepCond m pm hyp tb B) (hdx1 : m.dx ≤ 1)
    (hkN : ∀ k < r + 1, k + 1 < m.N)
    (hbox0 : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (hbox1 : ∀ k < r + 1, LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : ∀ k < r + 1, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k < r + 1, (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : ∀ k < r + 1, 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ∀ k < r + 1, ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    (hmatch : InitialMatch ex S) (bdata : BoundarySBPData m pm hyp ex S r)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te)
    (data : ∀ k ∈ Finset.Icc 1 r, DwC2Local m pm hyp ex S k)
    {η4 C4 : ℝ} (hη4 : 0 ≤ η4) (hC4 : 0 ≤ C4)
    (hJ4conv : ∀ k < r, |J4conv m pm ex S k|
      ≤ η4 * Tdiss m ex S k + C4 * E0 m ex S k) :
    ∃ C E CD : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ CD ∧
      m.dt * (∑ k ∈ Finset.range (r + 1),
          (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
        + m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
        + m.dt * (∑ k ∈ Finset.Icc 1 r, |J4diff m pm ex S k|)
        + m.dt * (∑ k ∈ Finset.range r, |J4conv m pm ex S k|)
        ≤ -(HmacroNext m pm ex S (r + 1) - HmacroNext m pm ex S 0)
          + m.dt * E * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
              + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)))
          + m.dt * C * m.dx
          + m.dt * C * ((∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
              + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1)))
          + alpha * (6 * (deltaA m pm hyp * Real.sqrt m.dx) ^ 2
              * (1 + (r : ℝ) * m.dt))
          + 6 * ((bdata.c * bdata.rho) ^ 2 * (1 + Te) / (4 * alpha))
          + m.dt * ((r : ℝ) * CD)
          + m.dt * C4 * (∑ k ∈ Finset.range r, E0 m ex S k) := by
  obtain ⟨C, E, CD, hC, hE, hCD, hledger⟩ :=
    sum_J2_J3_J7_J4diff_clean_single (m := m) (pm := pm) hyp tb ex S reg
      hrange hB hη hmain hcond hdx1 hkN hbox0 hbox1 hx0 hxL ht0 htTe ht0' htTe'
      hmatch bdata halpha hTe data
  have hsum := sum_abs_J4conv_le (m := m) (pm := pm) ex S r hJ4conv
  have hmulconv := mul_le_mul_of_nonneg_left hsum m.dt_pos.le
  have hTnonneg : ∀ k, 0 ≤ Tdiss m ex S k := fun k => by
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m.Rf))
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hTsub : (∑ k ∈ Finset.range r, Tdiss m ex S k)
      ≤ (∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
          + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.le_succ r))
      (fun x hx _ => hTnonneg x)
    have hsecond : 0 ≤ ∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1) :=
      Finset.sum_nonneg (fun k hk => hTnonneg (k + 1))
    linarith [hsub, hsecond]
  have hηmul : m.dt * η4 * (∑ k ∈ Finset.range r, Tdiss m ex S k)
      ≤ m.dt * η4 * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
          + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1))) :=
    mul_le_mul_of_nonneg_left hTsub (mul_nonneg m.dt_pos.le hη4)
  refine ⟨C, E + η4, CD, hC, add_nonneg hE hη4, hCD, ?_⟩
  nlinarith [hledger, hmulconv, hηmul]

end E2E
end FVMNew
