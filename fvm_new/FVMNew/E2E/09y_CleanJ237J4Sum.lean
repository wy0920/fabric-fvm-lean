import FVMNew.E2E.«09v_CleanJ237Sum»
import FVMNew.E2E.«09x_CleanJ4SumExists»

set_option maxHeartbeats 1000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Combined clean time ledger for `J2+J3+J7+J4diff`. -/
theorem sum_J2_J3_J7_J4diff_clean (hyp : H1H2H3 m pm) (tb : TruncationBounds)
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
    (hmatch : InitialMatch ex S) (bdata : BoundarySBPData m pm hyp ex S r)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te)
    (data : ∀ k ∈ Finset.Icc 1 r, DwC2Local m pm hyp ex S k) :
    ∃ C CT CH CD : ℝ, 0 ≤ C ∧ 0 ≤ CT ∧ 0 ≤ CH ∧ 0 ≤ CD ∧
      m.dt * (∑ k ∈ Finset.range (r + 1),
          (J2 m pm ex S (k + 1) + J3 m pm ex S (k + 1)))
        + m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
        + m.dt * (∑ k ∈ Finset.Icc 1 r, |J4diff m pm ex S k|)
        ≤ -(HmacroNext m pm ex S (r + 1) - HmacroNext m pm ex S 0)
          + m.dt * η * ((∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
              + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1)))
          + m.dt * C * m.dx
          + m.dt * C * ((∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
              + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1)))
          + alpha * (6 * (deltaA m pm hyp * Real.sqrt m.dx) ^ 2
              * (1 + (r : ℝ) * m.dt))
          + 6 * ((bdata.c * bdata.rho) ^ 2 * (1 + Te) / (4 * alpha))
          + m.dt * CT * (∑ j ∈ Finset.range r, Tdiss m ex S (j + 1))
          + m.dt * CH * (∑ j ∈ Finset.range r, HmacroNext m pm ex S j)
          + m.dt * ((r : ℝ) * CD) := by
  obtain ⟨C, hC, hledger⟩ := sum_J2_J3_J7_clean (m := m) (pm := pm)
    hyp tb ex S reg hrange hE0 (r := r) (η := η) hη hmain hcond hdx1
    hkN hbox0 hbox1 hx0 hxL ht0 htTe ht0' htTe' hmatch bdata halpha hTe
  obtain ⟨CT, CH, CD, hCT, hCH, hCD, hJ4⟩ :=
    sum_J4diff_exists (m := m) (pm := pm) hyp tb ex S reg hrange hE0 r
      (fun k hkIcc => hmain k (by have := Finset.mem_Icc.mp hkIcc; omega))
      hcond hdx1
      (fun k hkIcc => hkN k (by have := Finset.mem_Icc.mp hkIcc; omega))
      (fun k hkIcc => hbox0 k (by have := Finset.mem_Icc.mp hkIcc; omega))
      (fun k hkIcc => hbox0 (k - 1) (by
        have hkpos := (Finset.mem_Icc.mp hkIcc).1
        have hkr := (Finset.mem_Icc.mp hkIcc).2
        omega))
      (fun i hi => ⟨hx0 i hi, hxL i hi⟩)
      (fun k hkIcc => ht0 (k - 1) (by
        have hkpos := (Finset.mem_Icc.mp hkIcc).1
        have hkr := (Finset.mem_Icc.mp hkIcc).2
        omega))
      (fun k hkIcc => htTe (k - 1) (by
        have hkpos := (Finset.mem_Icc.mp hkIcc).1
        have hkr := (Finset.mem_Icc.mp hkIcc).2
        omega))
      data
  have hmul := mul_le_mul_of_nonneg_left hJ4 m.dt_pos.le
  refine ⟨C, CT, CH, CD, hC, hCT, hCH, hCD, ?_⟩
  linarith [hledger, hmul]

/-- Simplified form of `sum_J2_J3_J7_J4diff_clean`: the extra `Tdiss` and
`HmacroNext` subset sums are absorbed into the two coefficients of the main
ledger, leaving only one `dt*(r*CD)` remainder. -/
theorem sum_J2_J3_J7_J4diff_clean_single (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ}
    {η : ℝ} (hη : 0 < η)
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
    (hmatch : InitialMatch ex S) (bdata : BoundarySBPData m pm hyp ex S r)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te)
    (data : ∀ k ∈ Finset.Icc 1 r, DwC2Local m pm hyp ex S k) :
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
          + 6 * ((bdata.c * bdata.rho) ^ 2 * (1 + Te) / (4 * alpha))
          + m.dt * ((r : ℝ) * CD) := by
  obtain ⟨C0, CT, CH, CD, hC0, hCT, hCH, hCD, hledger⟩ :=
    sum_J2_J3_J7_J4diff_clean (m := m) (pm := pm) hyp tb ex S reg hrange hE0
      hη hmain hcond hdx1 hkN hbox0 hbox1 hx0 hxL ht0 htTe ht0' htTe'
      hmatch bdata halpha hTe data
  have hTnonneg : ∀ k, 0 ≤ Tdiss m ex S k := fun k => by
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m.Rf))
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hHnonneg : ∀ k < r + 1, 0 ≤ HmacroNext m pm ex S k := by
    intro k hk
    exact HmacroNext_nonneg hyp ex S k (hbox0 k hk) hx0 hxL (ht0 k hk) (htTe k hk)
  have hTsub : (∑ j ∈ Finset.range r, Tdiss m ex S (j + 1))
      ≤ ∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.le_succ r))
      (fun x hx _ => hTnonneg (x + 1))
  have hHsub : (∑ j ∈ Finset.range r, HmacroNext m pm ex S j)
      ≤ ∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.le_succ r))
      (fun x hx _ => hHnonneg x (Finset.mem_range.mp hx))
  refine ⟨C0 + CH, η + CT, CD, by linarith, by linarith, hCD, ?_⟩
  have hsumTk : 0 ≤ ∑ k ∈ Finset.range (r + 1), Tdiss m ex S k :=
    Finset.sum_nonneg (fun k hk => hTnonneg k)
  have hsumTk1 : 0 ≤ ∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1) :=
    Finset.sum_nonneg (fun k hk => hTnonneg (k + 1))
  have hdiffT : 0 ≤ (∑ k ∈ Finset.range (r + 1), Tdiss m ex S k)
      + (∑ k ∈ Finset.range (r + 1), Tdiss m ex S (k + 1))
      - (∑ j ∈ Finset.range r, Tdiss m ex S (j + 1)) := by
    linarith [hTsub, hsumTk]
  have hsumHk : 0 ≤ ∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k :=
    Finset.sum_nonneg (fun k hk => hHnonneg k (Finset.mem_range.mp hk))
  have hsumHk1 : 0 ≤ ∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1) := by
    apply Finset.sum_nonneg
    intro k hk
    have hklt := Finset.mem_range.mp hk
    exact HmacroNext_nonneg hyp ex S (k + 1) (hbox1 k hklt) hx0 hxL
      (ht0' k hklt) (htTe' k hklt)
  have hdiffH : 0 ≤ (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S k)
      + (∑ k ∈ Finset.range (r + 1), HmacroNext m pm ex S (k + 1))
      - (∑ j ∈ Finset.range r, HmacroNext m pm ex S j) := by
    linarith [hHsub, hsumHk1]
  nlinarith [hledger, hdiffT, hdiffH,
    mul_nonneg (mul_nonneg m.dt_pos.le hCT) hdiffT,
    mul_nonneg (mul_nonneg m.dt_pos.le hCH) (le_of_lt m.dx_pos),
    mul_nonneg (mul_nonneg m.dt_pos.le hCH) hdiffH]

end E2E
end FVMNew
