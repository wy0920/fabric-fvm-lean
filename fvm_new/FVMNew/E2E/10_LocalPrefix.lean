import FVMNew.E2E.«10_TestedPrefix»
import FVMNew.E2E.«09c_J1Closed»
import FVMNew.E2E.«09a_CleanJ3»

/-! Actual local J1+J3+J4+J5 budget. The lagged J4 macro energy stops
strictly before the endpoint. The J1 lag charges no more than the full
prefix dissipation, and hence only five epsilon units are spent. -/
noncomputable section
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {h : H1H2H3 m pm} {tb : TruncationBounds}
variable {ex : ExactSolutionData m pm} {S : FourVarSolution m pm} {E : ℝ} {r : ℕ}

def localPrefixCH3 (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  slopeEc m pm h ex reg * j3CH h * j3CT h / (ε / (1 + slopeEc m pm h ex reg))

def localPrefixCR (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (ε : ℝ) : ℝ :=
  j1ClosedCoeff h d reg (ε/2) + j5ClosedCoeff h tb reg ε

def localPrefixCE (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (ε : ℝ) : ℝ :=
  localPrefixCR h tb reg d ε + j4ClosedCoeff h ex reg ε

theorem localPrefixCH3_nonneg (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ localPrefixCH3 h reg ε := by
  unfold localPrefixCH3
  positivity [slopeEc_nonneg m pm h ex reg, j3CH_nonneg h, j3CT_pos h]

theorem localPrefixCR_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ localPrefixCR h tb reg d ε :=
  add_nonneg (j1ClosedCoeff_nonneg h d reg (half_pos he)) (j5ClosedCoeff_nonneg h tb reg he)

theorem localPrefixCE_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ localPrefixCE h tb reg d ε :=
  add_nonneg (localPrefixCR_nonneg h tb reg d he) (j4ClosedCoeff_nonneg h ex reg he)

private theorem localPrefixRow (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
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
  have a := (le_abs_self _).trans (abs_J1_le_closed h tb ex d S p.scheme reg p.ranges p.initial hkN p.energy_nonneg (half_pos he)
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

/-- Sum over the genuine prefix, replacing the number of steps times `dt` by
`Te` in the mesh forcing. No hypothesis at `r+1` is used. -/
theorem TestedPrefix.local_prefix (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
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

end FVMNew.E2E
