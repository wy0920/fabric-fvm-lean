import FVMNew.E2E.«10_LocalPrefix»
import FVMNew.E2E.«10_J7Closed»

/-! # Summing the tested master inequality, with a parameterized J6 budget
Only the strict history and terminal error from J6 are parameters here.  The
other inputs are applications of the actual local, J2 and J7 theorems. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

def masterHistoryBase (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) (ε : ℝ) :=
  localPrefixCE h tb reg d ε + localPrefixCH3 h reg ε + j4ClosedCoeff h ex reg ε + j7Hist h + J2StepCH h ex reg ε + J2ShiftCH h reg ε

def masterM2 (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) (ε : ℝ) :=
  localPrefixCR h tb reg d ε * m.Te + j7Rho h tb reg ε

theorem masterHistoryBase_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ masterHistoryBase h tb reg d ε := by
  unfold masterHistoryBase
  positivity [localPrefixCE_nonneg h tb reg d he, localPrefixCH3_nonneg h reg he,j4ClosedCoeff_nonneg h ex reg he,j7Hist_nonneg h,J2StepCH_nonneg h ex reg he,J2ShiftCH_nonneg h reg he]

theorem masterM2_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ masterM2 h tb reg d ε :=
  add_nonneg (mul_nonneg (localPrefixCR_nonneg h tb reg d he) m.hTe.le) (j7Rho_nonneg h tb reg he)

/-- Compare each history against the precise Gronwall history. H is needed
nonnegative only up through `r+1`, not at later grids outside the bootstrap. -/
private theorem histories (H M V : ℕ → ℝ) (r : ℕ) (hh : ∀ k ≤ r+1, 0 ≤ H k)
    (hv : ∀ k, 0 ≤ V k) (hm : ∀ k, M k ≤ H (k+1)) :
    let hist := ∑ k ∈ Finset.range (r+1), (H (k+1)+H k+V k)
    (∑ k ∈ Finset.range (r+1), V k) ≤ hist ∧
    (∑ k ∈ Finset.range (r+1), M k) ≤ hist ∧
    (∑ k ∈ Finset.range r, M k) ≤ hist ∧
    (∑ k ∈ Finset.range (r+1), (j2Lag M k + V k)) ≤ hist ∧
    (∑ k ∈ Finset.range r, (M k + V (k+1))) ≤ hist := by
  dsimp only
  let f := fun k => H (k+1)+H k+V k
  have hnn (k : ℕ) (hk : k ≤ r) : 0 ≤ f k := add_nonneg (add_nonneg (hh _ (by omega)) (hh _ (by omega))) (hv k)
  have hpre : (∑ k ∈ Finset.range r, f k) ≤ ∑ k ∈ Finset.range (r+1), f k := by
    rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hnn r le_rfl)
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Finset.sum_le_sum; intro k hk; have := Finset.mem_range.mp hk
    linarith only [hh (k+1) (by omega),hh k (by omega)]
  · apply Finset.sum_le_sum; intro k hk; have := Finset.mem_range.mp hk
    linarith only [hm k,hh k (by omega),hv k]
  · apply le_trans _ hpre; apply Finset.sum_le_sum; intro k hk; have := Finset.mem_range.mp hk
    dsimp [f]; linarith only [hm k,hh k (by omega),hv k]
  · apply Finset.sum_le_sum; intro k hk; have hk' := Finset.mem_range.mp hk
    have hl : j2Lag M k ≤ H k := by cases k with
                                     | zero => exact hh 0 (by omega)
                                     | succ k => exact hm k
    linarith only [hl,hh (k+1) (by omega)]
  · calc _ ≤ ∑ k ∈ Finset.range r, f (k+1) := by
           apply Finset.sum_le_sum; intro k hk; have := Finset.mem_range.mp hk
           dsimp [f]; linarith only [hm k,hh (k+1+1) (by omega)]
         _ ≤ _ := by rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (hnn 0 (by omega))

/-- Applies all channels except the J6 input. The ten units of dissipation
actually spent fit within the eleven units of the energy ledger. -/
theorem TestedPrefix.masterRow (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb) {ε : ℝ} (he : 0 < ε)
    (hdx : m.dx < 1) (hκ : j1TanLag h*m.dx ≤ (ε/2)^2) (hΓ : j5TanCGamma h*m.dt ≤ ε)
    {C6 L6 : ℝ} (hc6 : 0 ≤ C6) (hl6 : 0 ≤ L6)
    (hj6 : |m.dt*∑ k ∈ Finset.range (r+1), J6Master m pm ex S k| ≤ ε*HmacroNext m pm ex S r + L6*E0 m ex S r + 2*ε*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) + C6*m.dt*(∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k))) :
    (1-3*ε)*Hshift m pm ex S (r+1)+(c0E2E h-11*ε)*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      (L6+j7NeuL2 h ε)*(E0 m ex S (r+1)+E0 m ex S r) + (masterHistoryBase h tb reg d ε+C6)*m.dt*(∑ k ∈ Finset.range (r+1), (Hshift m pm ex S (k+1)+Hshift m pm ex S k+E0 m ex S k)) + masterM2 h tb reg d ε*(m.dx^2+m.dt+m.dr^2)^2 := by
  have ma := p.master_without_J2 reg he
  have loc := p.local_prefix reg d tr he hdx hκ hΓ
  have six := (le_abs_self _).trans hj6
  have seven := (le_abs_self _).trans (abs_sum_J7_closed h tb ex S reg tr p.initial p.ranges p.quad p.time_lt p.energy_nonneg p.mesh p.dx_le p.previous he)
  have hhs (k : ℕ) (hk : k ≤ r+1) : 0 ≤ Hshift m pm ex S k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact Hshift_succ_nonneg h ex S k (p.box (by omega)) (fun _ hi => (tested_node_x hi).1) (fun _ hi => (tested_node_x hi).2) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m ((show k ≤ r by omega).trans p.time_lt.le))
  have hmh (k : ℕ) : HmacroNext m pm ex S k ≤ Hshift m pm ex S (k+1) :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg h.df_pos.le (sq_nonneg _)) (normDrXRSq_nonneg m _))
  obtain ⟨hV,hM,hM',h6,h7⟩ := histories _ _ _ r hhs (E0_nonneg ex S) hmh
  have ww : normL2Sq m (errW ex S (r+1)) ≤ E0 m ex S (r+1) := by
    unfold E0; linarith only [normL2Sq_nonneg m (errT ex S (r+1)),normL2Sq_nonneg m (errCa ex S (r+1)),normXRSq_nonneg m (fun j => errEta ex S (r+1) j)]
  have sm : (m.dx^2+m.dt)^2 ≤ (m.dx^2+m.dt+m.dr^2)^2 :=
    pow_le_pow_left₀ (add_nonneg (sq_nonneg _) m.dt_pos.le) (le_add_of_nonneg_right (sq_nonneg _)) _
  have hd : (∑ k ∈ Finset.range r, Tdiss m ex S k) ≤ ∑ k ∈ Finset.range (r+1), Tdiss m ex S k := by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (Tdiss_nonneg ex S r)
  have wgt {a b c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) := mul_le_mul_of_nonneg_left hab (mul_nonneg hc m.dt_pos.le)
  have hs6 := wgt hc6 h6
  have hs7 := wgt (j7Hist_nonneg h) h7
  have hsl0 := wgt (localPrefixCE_nonneg h tb reg d he) hV
  have hsl3 := wgt (localPrefixCH3_nonneg h reg he) hM
  have hsl4 := wgt (j4ClosedCoeff_nonneg h ex reg he) hM'
  have hsj := wgt (J2StepCH_nonneg h ex reg he) hM
  have hsj' := wgt (J2ShiftCH_nonneg h reg he) hM'
  have hd' := wgt he.le hd
  have hE6 := mul_nonneg hl6 (E0_nonneg ex S (r+1))
  have hE7 := mul_nonneg (j7NeuL2_nonneg h he) (E0_nonneg ex S r)
  have hw := mul_le_mul_of_nonneg_left ww (j7NeuL2_nonneg h he)
  have hh := mul_le_mul_of_nonneg_left (hmh r) he.le
  have hsm := mul_le_mul_of_nonneg_left sm (j7Rho_nonneg h tb reg he)
  have hslack := mul_nonneg (mul_nonneg he.le m.dt_pos.le) (Finset.sum_nonneg (s := Finset.range (r+1)) (fun k _ => Tdiss_nonneg ex S k))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ma loc
  change Hshift m pm ex S (r+1) + _ ≤ _ at ma
  unfold masterHistoryBase masterM2
  linarith only [ma,loc,six,seven,hs6,hs7,hsl0,hsl3,hsl4,hsj,hsj',hd',hE6,hE7,hw,hh,hsm,hslack]

end FVMNew.E2E
