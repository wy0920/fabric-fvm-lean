import FVMNew.E2E.«10_MasterSummed»
import FVMNew.E2E.«10_ZeroInitEndpoint»

/-! # Grönwall for the actual tested energies
The positive part of `Hshift` extends the known nonnegative prefix to all
natural indices for use in the scalar library. It agrees with the actual
energy everywhere the master inequality or conclusion reads it. -/
noncomputable section
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

def actualM0 (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) := masterCsum h tb reg d (epsE2E h) +
      endpointPairCoeff m.Rf (c0E2E h) (1/2 + masterCE h reg (epsE2E h))

def actualGronwallC (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) := 4 * masterM2 h tb reg d (epsE2E h) * Real.exp (8 * actualM0 h tb reg d * m.Te)

private theorem actual_endpoint_pos (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) :
    0 < endpointPairCoeff m.Rf (c0E2E h) (1/2 + masterCE h reg (epsE2E h)) := by
  have he := masterCE_nonneg h reg (epsE2E_pos h)
  have hc := c0E2E_pos h
  have hr : 0 < endpointMassRatio m.Rf := zero_lt_one.trans_le (le_max_left _ _)
  unfold endpointPairCoeff zeroInitEndpointCoeff endpointPairParam
  positivity

theorem actualM0_pos (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) : 0 < actualM0 h tb reg d :=
  add_pos_of_nonneg_of_pos (masterCsum_nonneg h tb reg d (epsE2E_pos h)) (actual_endpoint_pos h reg)

theorem actualGronwallC_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) : 0 ≤ actualGronwallC h tb reg d :=
  mul_nonneg (mul_nonneg (by norm_num) (masterM2_nonneg h tb reg d (epsE2E_pos h))) (Real.exp_pos _).le

/-- The observed endpoint plus the integrated dissipation satisfy the same
blueprint estimate for every tested prefix, without invoking any later box. -/
theorem actualGronwall_of_rows (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex)
    (hi : InitialMatch ex S) (hr : r < m.N) (box : ∀ {k}, k ≤ r → LayerInExpanded m pm h S k)
    (hm : FVMNew.MasterSummed (Hshift m pm ex S) (E0 m ex S) (Tdiss m ex S) (c0E2E h)
      (masterCE h reg (epsE2E h)) (masterCsum h tb reg d (epsE2E h)) (masterM2 h tb reg d (epsE2E h))
      ((m.dx^2+m.dt+m.dr^2)^2) (epsE2E h) m.dt r)
    (hsmall : actualM0 h tb reg d * m.dt ≤ 1/4) :
    Y m pm ex S (r+1) + c0E2E h*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      actualGronwallC h tb reg d * (m.dx^2+m.dt+m.dr^2)^2 := by
  let H := Hshift m pm ex S
  let H' := fun k => max 0 (H k)
  let V := E0 m ex S
  let D := Tdiss m ex S
  have hn k : 0 ≤ H' k := le_max_left _ _
  have eqH (k : ℕ) (hk : k ≤ r+1) : H' k = H k := by
    apply max_eq_right
    cases k with
    | zero => exact le_rfl
    | succ k =>
      exact Hshift_succ_nonneg h ex S k (box (by omega)) (fun _ hj => (tested_node_x hj).1)
        (fun _ hj => (tested_node_x hj).2) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le)
        (node_t_le m ((show k ≤ r by omega).trans hr.le))
  have he := epsE2E_pos h
  have hp : FVMNew.MasterSummed H' V D (c0E2E h) (masterCE h reg (epsE2E h))
      (masterCsum h tb reg d (epsE2E h)) (masterM2 h tb reg d (epsE2E h)) ((m.dx^2+m.dt+m.dr^2)^2) (epsE2E h) m.dt r := by
    intro i hi
    rw [eqH (i+1) (by omega)]
    have hh : (∑ k ∈ Finset.range (i+1), (H' (k+1) + H' k + V k)) =
        ∑ k ∈ Finset.range (i+1), (H (k+1) + H k + V k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      rw [eqH (k+1) (by omega), eqH k (by omega)]
    rw [hh]
    exact hm i hi
  have pre := preAbsorb_e2e h hn (Tdiss_nonneg ex S) hp
  have pair : FVMNew.H2Absorb V D (c0E2E h) (masterCE h reg (epsE2E h))
      (endpointPairCoeff m.Rf (c0E2E h) (1/2+masterCE h reg (epsE2E h))) m.dt r := by
    intro i _
    simpa only [add_comm (V (i+1)) (V i)] using
      E0_endpoint_pair_budget ex S hi i (Cend := 1/2+masterCE h reg (epsE2E h))
        (add_nonneg (by norm_num) (masterCE_nonneg h reg he)) (c0E2E_pos h)
  have hs := FVMNew.sumStep_of_preAbsorb (c0E2E_pos h).le m.dt_pos.le (masterCsum_nonneg h tb reg d he)
    (actual_endpoint_pos h reg).le hn (E0_nonneg ex S) (Tdiss_nonneg ex S) pre pair
  have hV0 : V 0 = 0 := le_antisymm
    (by simpa only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using E0_zero_init_endpoint ex S hi 0 zero_lt_one) (E0_nonneg ex S _)
  have hZ : H' 0 + V 0 = 0 := by rw [eqH 0 (by omega),hV0,add_zero]; rfl
  have hYnn k := add_nonneg (hn k) (E0_nonneg ex S k)
  have hm0 := actualM0_pos h tb reg d
  have hper := FVMNew.perStep_of_sumStep hZ hYnn hm0 m.dt_pos hsmall hs
  have hf := FVMNew.theorem1_of_perStep hm0 (c0E2E_pos h) m.dt_pos (masterM2_nonneg h tb reg d he)
    (sq_nonneg _) (Tdiss_nonneg ex S) hYnn hZ (node_t_le m hr.le) hper
  rw [Y_eq_Hshift_add_E0]
  simpa only [eqH (r+1) le_rfl,H,actualGronwallC] using hf

/-- Actual prefix estimate; both the master inequality and the zero-initial
endpoint absorption are derived from scheme, compatibility and physical data. -/
theorem TestedPrefix.actualGronwall (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb)
    (hdx : m.dx < 1) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF)
    (hκ : j1TanLag h*m.dx ≤ (epsE2E h/2)^2) (hΓ : j5TanCGamma h*m.dt ≤ epsE2E h)
    (hsmall : actualM0 h tb reg d * m.dt ≤ 1/4) :
    Y m pm ex S (r+1) + c0E2E h*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      actualGronwallC h tb reg d * (m.dx^2+m.dt+m.dr^2)^2 :=
  actualGronwall_of_rows reg d p.initial p.time_lt p.box
    (p.masterSummed reg d tr hdx hmesh hκ hΓ (epsE2E_pos h)) hsmall

end FVMNew.E2E
