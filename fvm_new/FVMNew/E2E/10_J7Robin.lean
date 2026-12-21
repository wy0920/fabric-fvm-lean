import FVMNew.E2E.«10_J7RobinRate»
import FVMNew.E2E.«10_J7RobinScalar»
import FVMNew.E2E.«10_J7Neumann»
import FVMNew.E2E.«09b_EstJ2_Closed»

/-! # The four Robin channels (paper, boundary time SBP)
`T` selects temperature instead of vapor, `R` selects right instead of left.
The derivative estimate is applied only after multiplication by the old error. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}
namespace J7End

def index (m : MeshSpec) (R : Bool) := if R then m.M else 0
def bd (T R : Bool) : MacroBoundary := if T then (if R then .TR else .TL) else (if R then .CR else .CL)
def res (pm : PhysModel) (T R : Bool) := if T then (if R then pm.Rt1+1/pm.ht else pm.Rt0) else (if R then pm.Rd1+1/pm.hc else pm.Rd0)
def lo (h : H1H2H3 m pm) (T : Bool) := if T then h.alphaTMin/h.lamMax else h.alphaCaMin
def hi (h : H1H2H3 m pm) (T : Bool) := if T then h.alphaTMax/(h.lamMin*(1-pm.eps0)) else h.alphaCaMax/(1-pm.eps0)
def A0 (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) (T : Bool) := if T then muTTimeA0 h reg else muCTimeA0 h reg
def A1 (h : H1H2H3 m pm) (T : Bool) := if T then muTTimeAT h else muCTimeACT h
def A2 (h : H1H2H3 m pm) (T : Bool) := if T then muTTimeAW h else muCTimeACW h

def w (S : FourVarSolution m pm) (T R : Bool) (k : ℕ) := if T then muT m pm S k (index m R) else muC m pm S k (index m R)
def v (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (T R : Bool) (k : ℕ) := if T then errT ex S k (index m R) else errCa ex S k (index m R)
def row (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (T R : Bool) (k : ℕ) :=
  w S T R k * (bd T R).residual m pm ex k * ((v ex S T R (k+1)-v ex S T R k)/m.dt)
def H (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (T R : Bool) (k : ℕ) :=
  w S T R k / (2*res pm T R) * (v ex S T R (k+1))^2

def C (h : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) (ε : ℝ) (T R : Bool) :=
  robinSBPC (lo h T/(2*res pm T R)) (hi h T) (abs (A0 h reg T)) (robinRateK (A1 h T) (A2 h T) h.delta) m.Te ε * ((bd T R).coeff tb)^2

private theorem res_pos (h : H1H2H3 m pm) (T R : Bool) : 0 < res pm T R := by
  cases T <;> cases R
  · exact h.Rd0_pos
  · exact add_pos h.Rd1_pos (div_pos one_pos h.hc_pos)
  · exact h.Rt0_pos
  · exact add_pos h.Rt1_pos (div_pos one_pos h.ht_pos)

private theorem lo_pos (h : H1H2H3 m pm) (T : Bool) : 0 < lo h T := by
  cases T
  · exact h.alphaCaMin_pos
  · exact div_pos h.alphaTMin_pos (h.lamMin_pos.trans_le h.lamMin_le)

private theorem CS_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) (T R : Bool) : 0 ≤ C h tb reg ε T R := by
  unfold C robinSBPC
  have := lo_pos h T; have := res_pos h T R; have := m.hTe
  positivity

private theorem channel (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (ht : TruncationHyp m pm ex tb)
    (hm : InitialMatch ex S) {r : ℕ} (hr : r < m.N) {E : ℝ} (hE : 0 ≤ E)
    (hc : AprioriStepCond m pm h tb E) (ih : IndHyp m pm ex S E r)
    (box : ∀ k ≤ r, LayerInExpanded m pm h S k) {ε : ℝ} (hε : 0 < ε) (T R : Bool) :
    |m.dt*∑ k ∈ Finset.range (r+1), row ex S T R k| ≤ ε*H ex S T R r +
      m.dt*(∑ k ∈ Finset.range r, (H ex S T R k + ε/4*Tdiss m ex S k)) + C h tb reg ε T R*(m.dx^2+m.dt)^2 := by
  let j := index m R
  have hj : j ≤ m.M := by cases R <;> simp [j,index]
  have hx : (j:ℝ)*m.dx ≤ m.L := by
    generalize heq : j = i at *
    cases i with
    | zero => simpa using m.hL.le
    | succ n => exact node_x_succ_le m hj
  have hx0 : 0 ≤ (j:ℝ)*m.dx := mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le
  have bounds (k : ℕ) (hk : k ≤ r) : lo h T ≤ w S T R k ∧ |w S T R k| ≤ hi h T := by
    have hb := box k hk
    have htm := node_t_le m (hk.trans hr.le)
    have ht0 := mul_nonneg (Nat.cast_nonneg k) m.dt_pos.le
    cases T
    · exact ⟨muC_ge_alphaCaMin h S k j (hb.T_low _ hj) (hb.T_high _ hj) (hb.Ca_low _ hj) (hb.Ca_high _ hj) (hb.W_low _ hj) (hb.W_high _ hj),
        abs_muC_le h S k j (hb.T_low _ hj) (hb.T_high _ hj) (hb.Ca_low _ hj) (hb.Ca_high _ hj) (hb.W_low _ hj) (hb.W_high _ hj)⟩
    · exact ⟨muT_ge_alphaTMin_div_lamMax h S k j (hb.T_low _ hj) (hb.T_high _ hj) (hb.Ca_low _ hj) (hb.Ca_high _ hj) (hb.W_low _ hj) (hb.W_high _ hj) hx0 hx ht0 htm,
        abs_muT_le h S k j (hb.T_low _ hj) (hb.T_high _ hj) (hb.Ca_low _ hj) (hb.Ca_high _ hj) (hb.W_low _ hj) (hb.W_high _ hj) hx0 hx ht0 htm⟩
  have hsbp := robin_weighted_sbp (w := w S T R) (b := (bd T R).residual m pm ex) (v := v ex S T R)
    (D := Tdiss m ex S) (P := fun k => w S T R k/(2*res pm T R)) (p := lo h T/(2*res pm T R))
    (K := robinRateK (A1 h T) (A2 h T) h.delta) (A := abs (A0 h reg T))
    m.dt_pos (node_t_le m hr.le)
    (show 0 ≤ (bd T R).coeff tb * (m.dx^2+m.dt) from (abs_nonneg _).trans (ht.boundary _ r hr))
    ((abs_nonneg _).trans (bounds r le_rfl).2) (div_pos (lo_pos h T) (mul_pos two_pos (res_pos h T R)))
    (abs_nonneg _) (by unfold robinRateK; have := h.delta_pos; positivity) hε
    (by cases T <;> first | exact errCa_zero_of_initialMatch hm hj | exact errT_zero_of_initialMatch hm hj)
    (fun k hk => (bounds k hk).2) (fun k hk => ht.boundary _ _ (hk.trans_lt hr))
    (by
      intro k hk
      rw [abs_div,abs_of_pos m.dt_pos,div_le_iff₀ m.dt_pos]
      exact (ht.boundaryDiff (bd T R) k (by omega)).trans_eq (by ring))
    (by
      intro k hk
      have hb0 := box k hk.le
      have hb1 := box (k+1) hk
      cases T
      · apply robinRate_retain (j := j) hj h.delta_pos.le (abs_errCa_le_delta h tb ex S hE (ih _ hk) hj hc)
        have hh := abs_muC_time_step_le h ex S reg (hk.trans hr) hj hb0 hb1
        exact hh.trans_eq (muCTimeBound_eq_dt_affine h ex S reg k j)
      · apply robinRate_retain (j := j) hj h.delta_pos.le (abs_errT_le_delta h tb ex S hE (ih _ hk) hj hc)
        have hh := abs_muT_time_step_le h ex S reg (hk.trans hr) hj hb0 hb1 hx0 hx
        exact hh.trans_eq (muTTimeBound_eq_dt_affine h ex S reg k j))
    (fun k hk => div_le_div_of_nonneg_right (bounds k hk).1 (mul_nonneg two_pos.le (res_pos h T R).le)) (Tdiss_nonneg ex S)
  apply hsbp.trans_eq
  unfold C H
  ring
end J7End

private def j7four (f : Bool → Bool → ℝ) := f true false + f true true + f false false + f false true

def J7Robin (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) := j7four (fun T R => J7End.row ex S T R k)

theorem J7_eq_robin_add_neumann (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : J7 m pm ex S k = J7Robin m pm ex S k + J7Neumann m pm ex S k := by
  exact add_assoc _ _ _

def j7RobinRho (h : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) (ε : ℝ) := j7four (J7End.C h tb reg ε)

theorem j7RobinRho_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j7RobinRho h tb reg ε := by
  unfold j7RobinRho j7four
  exact add_nonneg (add_nonneg (add_nonneg (J7End.CS_nonneg h tb reg hε _ _) (J7End.CS_nonneg h tb reg hε _ _)) (J7End.CS_nonneg h tb reg hε _ _)) (J7End.CS_nonneg h tb reg hε _ _)

/-- Actual four-channel estimate; the induction hypothesis stops at `r`. -/
theorem abs_sum_J7Robin_le (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (ht : TruncationHyp m pm ex tb)
    (hm : InitialMatch ex S) (hrange : ExactInRanges m pm h ex) (hquad : ExactCfQuad m pm ex tb)
    {r : ℕ} (hr : r < m.N) {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx ≤ 1)
    (ih : IndHyp m pm ex S E r) {ε : ℝ} (hε : 0 < ε) :
    |m.dt * ∑ k ∈ Finset.range (r+1), J7Robin m pm ex S k| ≤ ε*HmacroBndNext m pm ex S r +
      m.dt*(∑ k ∈ Finset.range r, (HmacroBndNext m pm ex S k + ε*Tdiss m ex S k)) + j7RobinRho h tb reg ε * (m.dx^2+m.dt)^2 := by
  have box (k : ℕ) (hk : k ≤ r) := layerInExpanded_of_main h tb ex S hrange hquad hE hc hdx (hk.trans hr.le) (ih _ hk)
  have hh := J7End.channel h tb ex S reg ht hm hr hE hc ih box hε
  have ha := add_le_add (add_le_add (add_le_add (hh true false) (hh true true)) (hh false false)) (hh false true)
  unfold J7Robin j7four
  simp only [Finset.sum_add_distrib,mul_add]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  apply ha.trans_eq
  have hH (k : ℕ) : HmacroBndNext m pm ex S k = j7four (fun T R => J7End.H ex S T R k) := rfl
  simp only [hH,j7four,Finset.sum_add_distrib,mul_add,j7RobinRho,← Finset.mul_sum]
  ring

end FVMNew.E2E
