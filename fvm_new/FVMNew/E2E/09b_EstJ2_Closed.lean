import FVMNew.E2E.«09d_CleanJ7»
import FVMNew.E2E.«09b_J2FrozenStep»
import FVMNew.E2E.«09b_J2WeightShift»
import FVMNew.E2E.«09o_CleanJ2VolYoungCombine»

/-! # J2: zero initial energy and the one-sided time telescope

At the last tested row `r`, its new error is kept in `HmacroNext r`. A change
of weights is needed only after a row `i < r`, hence only at layers `i+1 ≤ r`.
-/

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Initial matching on the physical nodes suffices: no values at ghost nodes enter. -/
theorem HmacroPrevCur_zero_of_initialMatch {ex : ExactSolutionData m pm}
    {S : FourVarSolution m pm} (hm : InitialMatch ex S) : HmacroPrevCur m pm ex S 0 = 0 := by
  have hgrad (v : Grid) (hv : ∀ i ≤ m.M, v i = 0) {j : ℕ} (hj : j < m.M) :
      dxDiff m.dx v j = 0 := by simp [dxDiff, hv j hj.le, hv (j+1) hj]
  have hT := fun (i : ℕ) (hi : i ≤ m.M) => errT_zero_of_initialMatch hm hi
  have hC := fun (i : ℕ) (hi : i ≤ m.M) => errCa_zero_of_initialMatch hm hi
  have hW := fun (i : ℕ) (hi : i ≤ m.M) => errW_zero_of_initialMatch hm hi
  have hvol : HmacroVolPrevCur m pm ex S 0 = 0 := by
    unfold HmacroVolPrevCur
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [hgrad _ hT hj', hgrad _ hC hj', hgrad _ hW hj']
  simp [HmacroPrevCur, hvol, HmacroBndPrevCur, hT 0 (Nat.zero_le _), hT m.M le_rfl,
    hC 0 (Nat.zero_le _), hC m.M le_rfl]

/-- Pure time ledger: `A k` is the energy of the new error with old weights,
`P k` the energy of the current error with current weights. No change at `r+1`. -/
private theorem j2_prefix_ledger (A P J F G : ℕ → ℝ) (dt : ℝ) (hdt : 0 < dt) (r : ℕ)
    (h0 : P 0 = 0) (hrow : ∀ k ≤ r, J k ≤ -(A k - P k)/dt + F k)
    (hshift : ∀ k < r, (P (k+1) - A k)/dt ≤ G k) :
    dt * (∑ k ∈ Finset.range (r+1), J k) + A r ≤
      dt * (∑ k ∈ Finset.range (r+1), F k) + dt * ∑ k ∈ Finset.range r, G k := by
  have row (k : ℕ) (hk : k ≤ r) : dt * J k + A k ≤ P k + dt * F k := by
    have h := (le_div_iff₀ hdt).mp (show J k - F k ≤ -(A k - P k)/dt by linarith only [hrow k hk])
    linarith only [h]
  induction r with
  | zero => simpa [h0] using row 0 le_rfl
  | succ r ih =>
    have hp := ih (fun k hk => hrow k (by omega)) (fun k hk => hshift k (by omega))
      (fun k hk => row k (by omega))
    have hc := row (r+1) le_rfl
    have hs := (div_le_iff₀ hdt).mp (hshift r (by omega))
    rw [Finset.sum_range_succ J (r+1), Finset.sum_range_succ F (r+1), Finset.sum_range_succ G r]
    linarith only [hp, hc, hs]

/-- Lemma 2 produces the whole coefficient box at a known layer, including the
radial mean. The quadrature premise concerns exact samples only. -/
theorem layerInExpanded_of_main (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) (hquad : ExactCfQuad m pm ex tb)
    {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm hyp tb E) (hdx : m.dx ≤ 1)
    {k : ℕ} (hk : k ≤ m.N) (hm : MainH1Bound m pm ex S E k) :
    LayerInExpanded m pm hyp S k := by
  have ht := fun j (hj : j ≤ m.M) => apriori_domain_T hyp tb ex S hrange hE hm hj hc hdx hk
  have ha := fun j (hj : j ≤ m.M) => apriori_domain_Ca hyp tb ex S hrange hE hm hj hc hdx hk
  have hw := fun j (hj : j ≤ m.M) => apriori_domain_W hyp tb ex S hrange hE hm hj hc hdx hk
  have hf := fun j (hj : j ≤ m.M) => apriori_domain_Cf hyp tb ex S hrange hE hm hj hc hquad hk
  exact ⟨fun j hj => (ht j hj).1, fun j hj => (ht j hj).2,
    fun j hj => (ha j hj).1, fun j hj => (ha j hj).2,
    fun j hj => (hw j hj).1, fun j hj => (hw j hj).2,
    fun j hj => (hf j hj).1, fun j hj => (hf j hj).2⟩

private theorem j2_node_x (m : MeshSpec) (j : ℕ) (hj : j ≤ m.M) :
    0 ≤ (j : ℝ) * m.dx ∧ (j : ℝ) * m.dx ≤ m.L := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
  cases j with
  | zero => simpa using m.hL.le
  | succ i => exact node_x_succ_le m hj

/-- Allocate `ε/2` to volume variation and `ε/8` to each of four endpoint rates. -/
def J2ShiftCH (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  j2VolYoungCH hyp reg (ε/2) + bndWeightEnergyCoeff hyp reg (ε/8)

theorem J2ShiftCH_nonneg (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ J2ShiftCH hyp reg ε := by
  apply add_nonneg _ (bndWeightEnergyCoeff_nonneg hyp reg (show 0 < ε/8 by positivity))
  unfold j2VolYoungCH
  dsimp only
  have h0 := j2VolC0_nonneg hyp reg
  have hT := j2VolCT_nonneg hyp
  have hW := j2VolCW_nonneg hyp reg
  have hR := j2VolCR_nonneg hyp
  have hc := j2VolCmin_pos hyp
  have hf := m.hRf
  positivity

/-- Lagged quantity, genuinely absent at step zero (not duplicated at index zero). -/
def j2Lag (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f n

section
variable (hyp : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) (hquad : ExactCfQuad m pm ex tb)
    {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm hyp tb E) (hdx : m.dx ≤ 1)
    {r : ℕ} (hr : r < m.N) (ih : IndHyp m pm ex S E r) {ε : ℝ} (hε : 0 < ε)
include hrange hquad hE hc hdx hr ih hε

private theorem j2_ledger_inputs :
    (∀ k ≤ r, J2 m pm ex S k ≤ -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k)/m.dt +
      (ε * Tdiss m ex S k + J2StepCH hyp ex reg ε * HmacroNext m pm ex S k)) ∧
    (∀ k < r, (HmacroPrevCur m pm ex S (k+1) - HmacroNext m pm ex S k)/m.dt ≤
      ε * Tdiss m ex S k + J2ShiftCH hyp reg ε * HmacroNext m pm ex S k) := by
  have box (k : ℕ) (hk : k ≤ r) := layerInExpanded_of_main hyp tb ex S hrange hquad hE hc hdx
    (le_trans hk hr.le) (ih k hk)
  have hx := j2_node_x m
  have ht (k : ℕ) : 0 ≤ (k : ℝ) * m.dt := mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le
  constructor
  · intro k hk
    exact (J2_frozen_step_le hyp tb ex S reg hrange hE (ih k hk) hc hdx (by omega) (box k hk)
      (fun j hj => (hx j hj).1) (fun j hj => (hx j hj).2) (ht k) (node_t_le m (by omega)) hε).trans_eq (add_assoc ..)
  · intro k hk
    have hη : 0 < ε/8 := by positivity
    have hb := Hmacro_weightShift_div_dt_le_of_hmain hyp tb ex S reg hE (ih (k+1) hk) hc
      (by omega) (box k hk.le) (box (k+1) hk) hx (ht k) (node_t_le m (by omega)) hη
    have hv := (volWeightGradRate_young_explicit hyp tb ex S reg hE (ih (k+1) hk) hc (box k hk.le)
      (fun j hj => (hx j hj).1) (fun j hj => (hx j hj).2) (ht k) (node_t_le m (by omega)) (half_pos hε)).2
    unfold J2ShiftCH
    linarith only [hb, hv]

/-- Single-row estimate in the actual time-varying energy, with only `IndHyp ... r`.
At `r=0` both lagged terms vanish; for `r>0` the change of weights ends at `r`. -/
theorem J2_closed_step (hinit : InitialMatch ex S) :
    J2 m pm ex S r ≤ -(HmacroNext m pm ex S r - j2Lag (HmacroNext m pm ex S) r)/m.dt +
      (ε * Tdiss m ex S r + J2StepCH hyp ex reg ε * HmacroNext m pm ex S r) +
      j2Lag (fun k => ε * Tdiss m ex S k + J2ShiftCH hyp reg ε * HmacroNext m pm ex S k) r := by
  obtain ⟨row, shift⟩ := j2_ledger_inputs hyp tb ex S reg hrange hquad hE hc hdx hr ih hε
  have hf := row r le_rfl
  cases r with
  | zero => simpa [j2Lag, HmacroPrevCur_zero_of_initialMatch hinit] using hf
  | succ n =>
    have hs := shift n (Nat.lt_succ_self n)
    simp only [j2Lag]
    simp only [neg_sub, sub_div] at hf hs ⊢
    linarith only [hf, hs]

/-- Tested prefix through `r`. There is no assumed box or H¹ control at `r+1`:
the second sum stops strictly before `r`, while the terminal signed energy remains on the left. -/
theorem sum_J2_closed (hinit : InitialMatch ex S) :
    m.dt * (∑ k ∈ Finset.range (r+1), J2 m pm ex S k) + HmacroNext m pm ex S r ≤
      m.dt * (∑ k ∈ Finset.range (r+1),
        (ε * Tdiss m ex S k + J2StepCH hyp ex reg ε * HmacroNext m pm ex S k)) +
      m.dt * ∑ k ∈ Finset.range r,
        (ε * Tdiss m ex S k + J2ShiftCH hyp reg ε * HmacroNext m pm ex S k) := by
  obtain ⟨row, shift⟩ := j2_ledger_inputs hyp tb ex S reg hrange hquad hE hc hdx hr ih hε
  exact j2_prefix_ledger _ _ _ _ _ _ m.dt_pos r (HmacroPrevCur_zero_of_initialMatch hinit) row shift

end
end FVMNew.E2E
