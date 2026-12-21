import FVMNew.E2E.«11_LocalSchemeJ1»
import FVMNew.E2E.«11_LocalSchemeMaster»
import FVMNew.E2E.«10_MasterSummed»

/-! Local-time form of the tested scheme. All constants and time steps refer
to the original mesh; no equations on unconstructed future layers are assumed. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {r : ℕ}
variable {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ}

structure LocalTestedPrefix (h : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (E : ℝ) (r : ℕ) : Prop where
  scheme : SchemeOnPrefix m pm S r
  initial : InitialMatch ex S
  ranges : ExactInRanges m pm h ex
  quad : ExactCfQuad m pm ex tb
  energy_nonneg : 0 ≤ E
  mesh : AprioriStepCond m pm h tb E
  dx_le : m.dx ≤ 1
  time_lt : r < m.N
  previous : IndHyp m pm ex S E r

theorem LocalTestedPrefix.box (p : LocalTestedPrefix h tb ex S E r) {k : ℕ} (hk : k ≤ r) :
    LayerInExpanded m pm h S k :=
  layerInExpanded_of_main h tb ex S p.ranges p.quad p.energy_nonneg p.mesh p.dx_le
    (hk.trans p.time_lt.le) (p.previous k hk)

theorem LocalTestedPrefix.master_lower (p : LocalTestedPrefix h tb ex S E r) :
    (pm.df/m.Rf^2)*normDrXRSq m (fun j => errEta ex S (r+1) j) +
      c0E2E h*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      m.dt*(∑ k ∈ Finset.range (r+1), masterLHS m pm ex S k) := by
  have row (k : ℕ) (hk : k ≤ r) : c0E2E h * Tdiss m ex S k ≤
      storageLhs m pm ex S k + (2/m.Rf^2)*normXRSq m (fun j => dtErrEta m ex S k j) := by
    have hh := storageLhs_ge h ex S k (p.box hk) (fun _ hj => (tested_node_x hj).1)
      (fun _ hj => (tested_node_x hj).2) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le)
      (node_t_le m (hk.trans p.time_lt.le))
    have ha : c0E2E h ≤ cmac h := min_le_left _ _
    have hmacro := mul_le_mul_of_nonneg_right ha (add_nonneg (add_nonneg
      (normL2Sq_nonneg m (dtErrT m ex S k)) (normL2Sq_nonneg m (dtErrCa m ex S k))) (normL2Sq_nonneg m (dtErrW m ex S k)))
    have hrad := mul_le_mul_of_nonneg_right (c0E2E_le_one h)
      (mul_nonneg (by positivity : 0 ≤ 2/m.Rf^2) (normXRSq_nonneg m (fun j => dtErrEta m ex S k j)))
    unfold Tdiss
    linarith only [hh,hmacro,hrad]
  have hs := Finset.sum_le_sum (s := Finset.range (r+1)) (fun k hk => row k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hh := mul_le_mul_of_nonneg_left hs m.dt_pos.le
  rw [sum_masterLHS, normDrXRSq_zero_of_match p.initial, sub_zero]
  have hd : m.dt*(pm.df/(m.Rf^2*m.dt)) = pm.df/m.Rf^2 := by field_simp [m.dt_pos.ne']
  simp only [mul_add, ← mul_assoc] at hh ⊢
  rw [hd]
  linarith only [hh]

theorem LocalTestedPrefix.master_without_J2 (p : LocalTestedPrefix h tb ex S E r)
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) :
    Hnext m pm ex S r + c0E2E h*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      m.dt*(∑ k ∈ Finset.range (r+1), (J1 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k + J5 m pm ex S k)) +
      m.dt*(∑ k ∈ Finset.range (r+1), J6Master m pm ex S k) + m.dt*(∑ k ∈ Finset.range (r+1), J7 m pm ex S k) +
      m.dt*(∑ k ∈ Finset.range (r+1), (ε*Tdiss m ex S k + J2StepCH h ex reg ε*HmacroNext m pm ex S k)) +
      m.dt*(∑ k ∈ Finset.range r, (ε*Tdiss m ex S k + J2ShiftCH h reg ε*HmacroNext m pm ex S k)) := by
  have hj := sum_J2_closed h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh p.dx_le p.time_lt p.previous hε p.initial
  have hm : m.dt*(∑ k ∈ Finset.range (r+1), masterLHS m pm ex S k) ≤ m.dt*(∑ k ∈ Finset.range (r+1), Jsum7 m pm ex S k) := by
    apply mul_le_mul_of_nonneg_left _ m.dt_pos.le
    exact Finset.sum_le_sum fun k hk => PrefixRows.master_tested_ineq (hkr := Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h ex S p.scheme ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans_lt p.time_lt)
  have hl := p.master_lower.trans hm
  simp only [Hnext, Jsum7, Finset.sum_add_distrib, mul_add] at hl hj ⊢
  linarith only [hl,hj]

private theorem localPrefixRow (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb) {ε : ℝ} (he : 0 < ε)
    (hdx : m.dx < 1) (hκ : j1TanLag h * m.dx ≤ (ε/2)^2) (hΓ : j5TanCGamma h * m.dt ≤ ε)
    {k : ℕ} (hk : k ≤ r) :
    J1 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k + J5 m pm ex S k ≤
      (9*ε/2)*Tdiss m ex S k + (ε/2)*j1LagDiss ex S k + localPrefixCE h tb reg d ε * E0 m ex S k +
      localPrefixCH3 h reg ε * HmacroNext m pm ex S k + j4ClosedCoeff h ex reg ε * j2Lag (HmacroNext m pm ex S) k +
      localPrefixCR h tb reg d ε * (m.dx^2 + m.dt + m.dr^2)^2 := by
  have hkN := hk.trans_lt p.time_lt
  have hpk : k-1 ≤ r := by omega
  have ih : IndHyp m pm ex S E k := fun i hi => p.previous i (hi.trans hk)
  have a := (le_abs_self _).trans (PrefixRows.abs_J1_le_closed h tb ex d S p.scheme reg p.ranges p.initial hkN p.energy_nonneg (half_pos he)
    (p.previous k hk) (p.previous (k-1) hpk) p.mesh (p.box hk) (p.box hpk) hκ)
  have hs := slopeEc_nonneg m pm h ex reg
  have hs' : 0 < 1+slopeEc m pm h ex reg := by linarith
  have hδ := div_pos he hs'
  have b := (le_abs_self _).trans (abs_J3_clean_eps h tb ex S reg p.ranges p.energy_nonneg (p.previous k hk) p.mesh p.dx_le hkN (p.box hk)
    (fun _ hj => (tested_node_x hj).1) (fun _ hj => (tested_node_x hj).2) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hkN.le) hδ)
  have hsδ : slopeEc m pm h ex reg * (ε / (1 + slopeEc m pm h ex reg)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hs']
    linarith
  have b' := mul_le_mul_of_nonneg_right hsδ (Tdiss_nonneg ex S k)
  have c := (le_abs_self _).trans (abs_J4Master_closed h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh hdx hkN ih p.initial he)
  have f := (le_abs_self _).trans (abs_J5_closed h tb ex S reg p.ranges p.quad tr p.energy_nonneg p.mesh p.dx_le hkN (p.previous k hk) he hΓ)
  have hsq : (m.dr^2 + m.dt)^2 ≤ (m.dx^2 + m.dt + m.dr^2)^2 := by
    apply pow_le_pow_left₀ (add_nonneg (sq_nonneg _) m.dt_pos.le)
    linarith only [sq_nonneg m.dx]
  have a' := mul_le_mul_of_nonneg_left hsq (j1ClosedCoeff_nonneg h d reg (half_pos he))
  change J3 _ _ _ _ _ ≤ _ + localPrefixCH3 h reg ε * _ at b
  unfold localPrefixCE localPrefixCR
  linarith only [a,a',b,b',c,f]

theorem LocalTestedPrefix.local_prefix (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb) {ε : ℝ} (he : 0 < ε)
    (hdx : m.dx < 1) (hκ : j1TanLag h * m.dx ≤ (ε/2)^2) (hΓ : j5TanCGamma h * m.dt ≤ ε) :
    m.dt*(∑ k ∈ Finset.range (r+1), (J1 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k + J5 m pm ex S k)) ≤
      5*ε*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) +
      localPrefixCE h tb reg d ε*m.dt*(∑ k ∈ Finset.range (r+1), E0 m ex S k) +
      localPrefixCH3 h reg ε*m.dt*(∑ k ∈ Finset.range (r+1), HmacroNext m pm ex S k) +
      j4ClosedCoeff h ex reg ε*m.dt*(∑ k ∈ Finset.range r, HmacroNext m pm ex S k) +
      localPrefixCR h tb reg d ε*m.Te*(m.dx^2 + m.dt + m.dr^2)^2 := by
  have hs := Finset.sum_le_sum (s := Finset.range (r+1)) (fun k hk => localPrefixRow p reg d tr he hdx hκ hΓ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hshift : (∑ k ∈ Finset.range (r+1), j2Lag (HmacroNext m pm ex S) k) = ∑ k ∈ Finset.range r, HmacroNext m pm ex S k := by
    rw [Finset.sum_range_succ']; simp [j2Lag]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_j1LagDiss, hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hpre : (∑ k ∈ Finset.range r, Tdiss m ex S k) ≤ ∑ k ∈ Finset.range (r+1), Tdiss m ex S k := by
    rw [Finset.sum_range_succ]; linarith only [Tdiss_nonneg ex S r]
  have hk := node_t_le m (Nat.succ_le_of_lt p.time_lt)
  have hR : 0 ≤ localPrefixCR h tb reg d ε := add_nonneg (j1ClosedCoeff_nonneg h d reg (half_pos he)) (j5ClosedCoeff_nonneg h tb reg he)
  have hh := mul_le_mul_of_nonneg_right hk (mul_nonneg hR (sq_nonneg (m.dx^2 + m.dt + m.dr^2)))
  have hl := mul_le_mul_of_nonneg_left hpre (mul_nonneg m.dt_pos.le (half_pos he).le)
  have hsdt := mul_le_mul_of_nonneg_left hs m.dt_pos.le
  simp only [Finset.sum_add_distrib]
  linarith only [hsdt,hl,hh]

theorem LocalTestedPrefix.macro_nonneg (p : LocalTestedPrefix h tb ex S E r) {k : ℕ} (hk : k ≤ r) :
    0 ≤ HmacroNext m pm ex S k :=
  HmacroNext_nonneg h ex S k (p.box hk) (fun _ hj => (tested_node_x hj).1)
    (fun _ hj => (tested_node_x hj).2) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le)
    (node_t_le m (hk.trans p.time_lt.le))

theorem LocalTestedPrefix.lag_nonneg (p : LocalTestedPrefix h tb ex S E r) {k : ℕ} (hk : k ≤ r) :
    0 ≤ j2Lag (HmacroNext m pm ex S) k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact p.macro_nonneg (by omega : k ≤ r)

theorem local_abs_j6Corr_prefix (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {ε : ℝ} (hε : 0 < ε) :
    |m.dt*∑ k ∈ Finset.range (r+1), (j6SpatialCorr m pm ex S k - J6bnd m pm ex S k)| ≤
      ε*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) + j6CorrCE h reg ε*m.dt*
      (∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k)) := by
  have half : 0 < ε/2 := by positivity
  have hs : 0 ≤ j6SpatialCE h reg (ε/2) := by unfold j6SpatialCE; positivity
  have hz := j2VolCmin_pos h
  have hb : 0 ≤ j6BndCoef h reg ^ 2 / (2*(ε/2))*(2/j2VolCmin h) := by positivity
  have row (k : ℕ) (hk : k ≤ r) : |j6SpatialCorr m pm ex S k - J6bnd m pm ex S k| ≤
      ε*Tdiss m ex S k + j6CorrCE h reg ε*(j2Lag (HmacroNext m pm ex S) k + E0 m ex S k) := by
    have a := abs_j6SpatialCorr_le h tb ex S reg p.ranges p.quad p.energy_nonneg (hk.trans_lt p.time_lt)
      (p.previous k hk) p.mesh p.dx_le hmesh (p.box hk) half
    have b := abs_J6bnd_le_j2Lag h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh p.dx_le
      (hk.trans_lt p.time_lt) (fun i hi => p.previous i (hi.trans hk)) p.initial half
    have s := mul_le_mul_of_nonneg_left (j6FaceOld_le_E0 ex S k) hs
    have z := mul_nonneg hs (p.lag_nonneg hk)
    have u := mul_nonneg hb (E0_nonneg ex S k)
    refine (abs_sub _ _).trans ?_
    unfold j6CorrCE
    linarith only [a,b,s,z,u]
  rw [abs_mul, abs_of_pos m.dt_pos]
  have sum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.range (r+1))
    (fun k hk => row k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sum ⊢
  linarith only [mul_le_mul_of_nonneg_left sum m.dt_pos.le]

theorem local_abs_j6History_prefix_closed {h : H1H2H3 m pm} {tb : TruncationBounds} {ex : ExactSolutionData m pm}
    {S : FourVarSolution m pm} {E : ℝ} {r : ℕ} (p : LocalTestedPrefix h tb ex S E r)
    (reg : ExactRegularity m pm ex) (hdx : m.dx < 1) {ε : ℝ} (he : 0 < ε) :
    |m.dt * ∑ k ∈ Finset.range r, (j6History m (j6GT m pm ex S) (errT ex S) k + j6History m (j6GC m pm ex S) (errCa ex S) k
      + j6History m (j6GW m pm ex S) (errW ex S) k)| ≤ ε * (m.dt * ∑ k ∈ Finset.range r, Tdiss m ex S k)
      + j6HistoryCE h reg ε * (m.dt * ∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k)) := by
  apply j6History_sum_reindex m.dt_pos.le he.le (j6HistoryH_nonneg h _ _ _ he) _ _ _ _ r (E0_nonneg ex S)
  · intro k hk
    exact HmacroNext_nonneg h ex S k (p.box hk.le) (fun _ hi => (tested_node_x hi).1) (fun _ hi => (tested_node_x hi).2)
      (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m (hk.trans p.time_lt).le)
  · intro k hk
    exact abs_j6History_three_of_rates h ex S reg (hk.trans p.time_lt).le (p.box hk.le) he
      (j6GT_rate_sq h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh hdx.le p.time_lt hk p.previous)
      (j6GC_rate_sq h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh hdx.le p.time_lt hk p.previous)
      (j6GW_rate_sq h tb ex S reg p.ranges p.energy_nonneg p.mesh hdx p.time_lt hk p.previous)

theorem local_abs_sum_J6_closed (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (hdx : m.dx < 1) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {ε : ℝ} (hε : 0 < ε) :
    |m.dt*∑ k ∈ Finset.range (r+1), J6Master m pm ex S k| ≤
      ε*HmacroNext m pm ex S r + j6TerminalCE h reg ε*E0 m ex S r +
      2*ε*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) + j6PrefixHist h reg ε*m.dt*
      (∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k)) := by
  have terminal := abs_j6Terminal_sum_le h tb ex S reg p.ranges p.quad hmesh p.time_lt (p.box le_rfl) hε
  have old := mul_le_mul_of_nonneg_left (j6FaceOld_le_E0 ex S r) (j6TerminalCE_nonneg h reg hε)
  have hist := local_abs_j6History_prefix_closed p reg hdx hε
  have corr := local_abs_j6Corr_prefix p reg hmesh hε
  have last := mul_nonneg (mul_nonneg hε.le m.dt_pos.le) (Tdiss_nonneg ex S r)
  rw [J6Master_prefix_sbp m pm ex S p.initial r]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  unfold j6PrefixHist
  rw [Finset.sum_range_succ (f := Tdiss m ex S)] at corr ⊢
  linarith only [terminal,old,hist,corr,last]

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

theorem LocalTestedPrefix.masterRow (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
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

theorem LocalTestedPrefix.masterSummed (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb) {ε : ℝ} (hdx : m.dx < 1) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF)
    (hκ : j1TanLag h*m.dx ≤ (ε/2)^2) (hΓ : j5TanCGamma h*m.dt ≤ ε) (he : 0 < ε) :
    FVMNew.MasterSummed (Hshift m pm ex S) (E0 m ex S) (Tdiss m ex S) (c0E2E h) (masterCE h reg ε) (masterCsum h tb reg d ε) (masterM2 h tb reg d ε) ((m.dx^2+m.dt+m.dr^2)^2) ε m.dt r := by
  intro i hi
  have q : LocalTestedPrefix h tb ex S E i := { p with scheme := fun k hk => p.scheme k (hk.trans hi), time_lt := hi.trans_lt p.time_lt, previous := fun k hk => p.previous k (hk.trans hi) }
  exact q.masterRow reg d tr he hdx hκ hΓ (j6PrefixHist_nonneg h reg he) (j6TerminalCE_nonneg h reg he) (local_abs_sum_J6_closed q reg hdx hmesh he)
end FVMNew.E2E
