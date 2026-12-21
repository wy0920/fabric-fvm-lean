import FVMNew.E2E.«10_J7Robin»

/-! # Prefix estimate for the six actual boundary truncation terms
The terminal energy appears only with an adjustable absorption coefficient;
all history sums omit the terminal time step. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- The difference of the full and the Robin energies is a nonnegative weighted
sum of squared face slopes; its weights are evaluated at the known layer. -/
theorem j7_boundary_le_next (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hk : k ≤ m.N) (hb : LayerInExpanded m pm hyp S k) :
    HmacroBndNext m pm ex S k ≤ HmacroNext m pm ex S k := by
  rw [HmacroNext_eq_vol_add_bnd]
  apply le_add_of_nonneg_left
  unfold HmacroVolNext
  have hx (j : ℕ) (hj : j ≤ m.M) : (j : ℝ) * m.dx ≤ m.L := by
    cases j with
    | zero => simpa using m.hL.le
    | succ j => exact node_x_succ_le m hj
  have hw := J2main_weight_nonneg hyp ex S k hb (fun j _ => mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le)
    hx (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hk)
  apply mul_nonneg (div_nonneg m.dx_pos.le two_pos.le)
  apply Finset.sum_nonneg
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact add_nonneg (add_nonneg (mul_nonneg (hw.1 j hj') (sq_nonneg _))
    (mul_nonneg (hw.2.1 j hj') (sq_nonneg _))) (mul_nonneg (hw.2.2 j hj') (sq_nonneg _))

/-- Scalar assembly keeps the strict history range unchanged in both channels. -/
private theorem pair_sum {r : ℕ} {ε dt C A B L R N : ℝ} (hd : 0 ≤ dt) (hε : 0 ≤ ε)
    (HB H E D : ℕ → ℝ) (hb : ∀ k ≤ r, HB k ≤ H k) (he : ∀ k, 0 ≤ E k)
    (hA : |A| ≤ ε * HB r + dt * (∑ k ∈ Finset.range r, (HB k + ε * D k)) + R)
    (hB : |B| ≤ ε * H r + L + C * dt * (∑ k ∈ Finset.range r, (H k + E k)) + N) :
    |A+B| ≤ 2*ε*H r + L + (1+C)*dt*(∑ k ∈ Finset.range r, (H k+E k)) +
      ε*dt*(∑ k ∈ Finset.range r, D k) + (R+N) := by
  have hEnd := mul_le_mul_of_nonneg_left (hb r le_rfl) hε
  have hOld := Finset.sum_le_sum (s := Finset.range r) (fun k hk =>
    ((hb k (Nat.le_of_lt (Finset.mem_range.mp hk))).trans (le_add_of_nonneg_right (he k))))
  have hPast := mul_le_mul_of_nonneg_left hOld hd
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hA
  refine (abs_add_le A B).trans ?_
  linarith only [hA, hB, hEnd, hPast]

/-- Mesh-independent coefficient of the energy history. -/
def j7Hist (h : H1H2H3 m pm) : ℝ := 1 + j7NeuHist h

/-- Mesh-independent coefficient of the squared truncation rate. -/
def j7Rho (h : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) (ε : ℝ) := j7RobinRho h tb reg ε + j7NeuRho m tb

theorem j7Hist_nonneg (h : H1H2H3 m pm) : 0 ≤ j7Hist h := add_nonneg zero_le_one (j7NeuHist_nonneg h)

theorem j7Rho_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j7Rho h tb reg ε :=
  add_nonneg (j7RobinRho_nonneg h tb reg hε) (j7NeuRho_nonneg m tb)

/-- Closed prefix estimate for `J7` itself. No weighted residual growth assumption:
the truncation data concern exact samples and the old-layer induction stops at `r`. -/
theorem abs_sum_J7_closed (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (ht : TruncationHyp m pm ex tb)
    (hm : InitialMatch ex S) (hrange : ExactInRanges m pm h ex) (hquad : ExactCfQuad m pm ex tb)
    {r : ℕ} (hr : r < m.N) {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx ≤ 1)
    (ih : IndHyp m pm ex S E r) {ε : ℝ} (hε : 0 < ε) :
    |m.dt * ∑ k ∈ Finset.range (r+1), J7 m pm ex S k| ≤
      2*ε*HmacroNext m pm ex S r + j7NeuL2 h ε * normL2Sq m (errW ex S (r+1)) +
      j7Hist h * m.dt * (∑ k ∈ Finset.range r, (HmacroNext m pm ex S k + E0 m ex S (k+1))) +
      ε*m.dt*(∑ k ∈ Finset.range r, Tdiss m ex S k) + j7Rho h tb reg ε * (m.dx^2+m.dt)^2 := by
  have hb (k : ℕ) (hk : k ≤ r) := layerInExpanded_of_main h tb ex S hrange hquad hE hc hdx (hk.trans hr.le) (ih _ hk)
  have hR := abs_sum_J7Robin_le h tb ex S reg ht hm hrange hquad hr hE hc hdx ih hε
  have hN := abs_sum_J7Neumann_le h tb ex S ht hm hr hb hε
  have h0 (k : ℕ) : 0 ≤ E0 m ex S (k+1) := add_nonneg (add_nonneg (add_nonneg
    (normL2Sq_nonneg m _) (normL2Sq_nonneg m _)) (normL2Sq_nonneg m _)) (normXRSq_nonneg m _)
  have hp := pair_sum m.dt_pos.le hε.le (HmacroBndNext m pm ex S) (HmacroNext m pm ex S)
    (fun k => E0 m ex S (k+1)) (Tdiss m ex S) (fun k hk => j7_boundary_le_next h ex S (hk.trans hr.le) (hb k hk))
    h0 hR hN
  conv_lhs => simp only [J7_eq_robin_add_neumann, Finset.sum_add_distrib, mul_add]
  simpa only [j7Hist, j7Rho, add_mul (j7RobinRho h tb reg ε)] using hp

end FVMNew.E2E
