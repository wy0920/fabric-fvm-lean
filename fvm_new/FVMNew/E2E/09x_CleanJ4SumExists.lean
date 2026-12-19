import FVMNew.E2E.«09w_CleanJ4Absorb»

set_option maxHeartbeats 1000000

/-!
# Uniform coefficients for the summed absorbed `J4diff` bound

The per-layer theorem `abs_J4diff_le_clean_absorbed_const` is existential in
`CT,CH,CD`.  On the finite range `k = 1..r` we choose the triples and sum
each coordinate, obtaining common nonnegative coefficients for
`sum_J4diff_le`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem sum_J4diff_exists (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) (r : ℕ)
    (hmain : ∀ k ∈ Finset.Icc 1 r, MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : ∀ k ∈ Finset.Icc 1 r, k + 1 < m.N)
    (hbox : ∀ k ∈ Finset.Icc 1 r, LayerInExpanded m pm hyp S k)
    (hboxPrev : ∀ k ∈ Finset.Icc 1 r, LayerInExpanded m pm hyp S (k - 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (htPrev : ∀ k ∈ Finset.Icc 1 r, 0 ≤ ((k - 1 : ℕ) : ℝ) * m.dt)
    (htTePrev : ∀ k ∈ Finset.Icc 1 r, ((k - 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    (data : ∀ k ∈ Finset.Icc 1 r, DwC2Local m pm hyp ex S k) :
    ∃ CT CH CD : ℝ, 0 ≤ CT ∧ 0 ≤ CH ∧ 0 ≤ CD ∧
      (∑ k ∈ Finset.Icc 1 r, |J4diff m pm ex S k|)
        ≤ CT * (∑ j ∈ Finset.range r, Tdiss m ex S (j + 1))
          + CH * (∑ j ∈ Finset.range r, HmacroNext m pm ex S j)
          + (r : ℝ) * CD := by
  classical
  let Srange := Finset.Icc 1 r
  let PropK : ∀ k, k ∈ Srange → Prop := fun k hkrange =>
    ∃ p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      |J4diff m pm ex S k|
        ≤ p.1 * Tdiss m ex S k + p.2.1 * HmacroNext m pm ex S (k - 1)
          + p.2.2
  have hProp : ∀ k hkrange, PropK k hkrange := by
    intro k hkrange
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkrange).1
    obtain ⟨a, b, c, ha, hb, hc, hbd⟩ :=
      abs_J4diff_le_clean_absorbed_const (m := m) (pm := pm)
        hyp tb ex S reg hrange hE0 (hmain k hkrange) hcond hdx1
        (hk k hkrange) (hbox k hkrange) hk1 (hboxPrev k hkrange)
        hx (htPrev k hkrange) (htTePrev k hkrange) (data k hkrange)
    exact ⟨(a, b, c), ha, hb, hc, by simpa only using hbd⟩
  let pk : ℕ → ℝ × ℝ × ℝ := fun k =>
    if hkrange : k ∈ Srange then Classical.choose (hProp k hkrange) else (0, 0, 0)
  let CTk : ℕ → ℝ := fun k => (pk k).1
  let CHk : ℕ → ℝ := fun k => (pk k).2.1
  let CDk : ℕ → ℝ := fun k => (pk k).2.2
  have hspec : ∀ k (hkrange : k ∈ Srange), 0 ≤ CTk k ∧ 0 ≤ CHk k ∧ 0 ≤ CDk k ∧
      |J4diff m pm ex S k|
        ≤ CTk k * Tdiss m ex S k + CHk k * HmacroNext m pm ex S (k - 1)
          + CDk k := by
    intro k hkrange
    have hp := Classical.choose_spec (hProp k hkrange)
    dsimp only [CTk, CHk, CDk, pk]
    rw [dif_pos hkrange]
    exact hp
  let CT : ℝ := ∑ k ∈ Srange, CTk k
  let CH : ℝ := ∑ k ∈ Srange, CHk k
  let CD : ℝ := ∑ k ∈ Srange, CDk k
  have hCT : 0 ≤ CT := Finset.sum_nonneg (fun k hk => (hspec k hk).1)
  have hCH : 0 ≤ CH := Finset.sum_nonneg (fun k hk => (hspec k hk).2.1)
  have hCD : 0 ≤ CD := Finset.sum_nonneg (fun k hk => (hspec k hk).2.2.1)
  have hleCT : ∀ k ∈ Srange, CTk k ≤ CT := fun k hk =>
    Finset.single_le_sum (fun i hi => (hspec i hi).1) hk
  have hleCH : ∀ k ∈ Srange, CHk k ≤ CH := fun k hk =>
    Finset.single_le_sum (fun i hi => (hspec i hi).2.1) hk
  have hleCD : ∀ k ∈ Srange, CDk k ≤ CD := fun k hk =>
    Finset.single_le_sum (fun i hi => (hspec i hi).2.2.1) hk
  have hTnonneg : ∀ k, 0 ≤ Tdiss m ex S k := fun k => by
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m.Rf))
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hHnonneg : ∀ k ∈ Srange, 0 ≤ HmacroNext m pm ex S (k - 1) := by
    intro k hkrange
    exact HmacroNext_nonneg hyp ex S (k - 1) (hboxPrev k hkrange)
      (fun i hi => (hx i hi).1) (fun i hi => (hx i hi).2)
      (htPrev k hkrange) (htTePrev k hkrange)
  have hJ4 : ∀ k ∈ Srange, |J4diff m pm ex S k|
      ≤ CT * Tdiss m ex S k + CH * HmacroNext m pm ex S (k - 1) + CD := by
    intro k hkrange
    have hp := hspec k hkrange
    have h1 := mul_le_mul_of_nonneg_right (hleCT k hkrange) (hTnonneg k)
    have h2 := mul_le_mul_of_nonneg_right (hleCH k hkrange) (hHnonneg k hkrange)
    have h3 := hleCD k hkrange
    nlinarith [hp.2.2.2, h1, h2, h3]
  refine ⟨CT, CH, CD, hCT, hCH, hCD, ?_⟩
  exact sum_J4diff_le (m := m) (pm := pm) ex S r hCT hCH hCD hJ4

end E2E
end FVMNew
