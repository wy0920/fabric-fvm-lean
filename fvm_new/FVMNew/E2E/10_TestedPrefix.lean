import FVMNew.E2E.«09c_EstJ4_J5»
import FVMNew.E2E.«11_GronwallStep»

/-! The tested prefix with the genuine (radial plus macro) terminal energy.
The `J2` weight change is charged only on the strict prefix. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}

structure TestedPrefix (h : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (E : ℝ) (r : ℕ) : Prop where
  scheme : FourVarSchemeEqs m pm S
  initial : InitialMatch ex S
  ranges : ExactInRanges m pm h ex
  quad : ExactCfQuad m pm ex tb
  energy_nonneg : 0 ≤ E
  mesh : AprioriStepCond m pm h tb E
  dx_le : m.dx ≤ 1
  time_lt : r < m.N
  previous : IndHyp m pm ex S E r

variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

theorem tested_node_x {j : ℕ} (hj : j ≤ m.M) :
    0 ≤ (j : ℝ)*m.dx ∧ (j : ℝ)*m.dx ≤ m.L := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
  cases j with
  | zero => simpa using m.hL.le
  | succ j => exact node_x_succ_le m (by omega)

theorem TestedPrefix.box (p : TestedPrefix h tb ex S E r) {k : ℕ} (hk : k ≤ r) :
    LayerInExpanded m pm h S k :=
  layerInExpanded_of_main h tb ex S p.ranges p.quad p.energy_nonneg p.mesh p.dx_le
    (hk.trans p.time_lt.le) (p.previous k hk)

theorem normDrXRSq_zero_of_match (hi : InitialMatch ex S) :
    normDrXRSq m (fun j => errEta ex S 0 j) = 0 := by
  unfold normDrXRSq
  suffices hs : (∑ j ∈ Finset.range (m.M+1), trapW m.M j * normDrRadSq m (errEta ex S 0 j)) = 0 by rw [hs, mul_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j ≤ m.M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  suffices hs : normDrRadSq m (errEta ex S 0 j) = 0 by simp [hs]
  unfold normDrRadSq
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi'
  have hi'' := Finset.mem_range.mp hi'
  simp [radDiff, errEta, hi.2 j hj' i hi''.le, hi.2 j hj' (i+1) hi'']

/-- Prefix lower bound for the actual master left side: the endpoint radial
gradient is retained, not bounded using a hypothesis at `r+1`. -/
theorem TestedPrefix.master_lower (p : TestedPrefix h tb ex S E r) :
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

/-- After eliminating `J2`, three unabsorbed groups remain: the local terms,
the signed J6/J7 prefixes, and the two explicit `J2` budgets. -/
theorem TestedPrefix.master_without_J2 (p : TestedPrefix h tb ex S E r)
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) :
    Hnext m pm ex S r + c0E2E h*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      m.dt*(∑ k ∈ Finset.range (r+1), (J1 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k + J5 m pm ex S k)) +
      m.dt*(∑ k ∈ Finset.range (r+1), J6Master m pm ex S k) + m.dt*(∑ k ∈ Finset.range (r+1), J7 m pm ex S k) +
      m.dt*(∑ k ∈ Finset.range (r+1), (ε*Tdiss m ex S k + J2StepCH h ex reg ε*HmacroNext m pm ex S k)) +
      m.dt*(∑ k ∈ Finset.range r, (ε*Tdiss m ex S k + J2ShiftCH h reg ε*HmacroNext m pm ex S k)) := by
  have hj := sum_J2_closed h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh p.dx_le p.time_lt p.previous hε p.initial
  have hm : m.dt*(∑ k ∈ Finset.range (r+1), masterLHS m pm ex S k) ≤ m.dt*(∑ k ∈ Finset.range (r+1), Jsum7 m pm ex S k) := by
    apply mul_le_mul_of_nonneg_left _ m.dt_pos.le
    exact Finset.sum_le_sum fun k hk => master_tested_ineq h ex S p.scheme ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans_lt p.time_lt)
  have hl := p.master_lower.trans hm
  simp only [Hnext, Jsum7, Finset.sum_add_distrib, mul_add] at hl hj ⊢
  linarith only [hl,hj]

end FVMNew.E2E
