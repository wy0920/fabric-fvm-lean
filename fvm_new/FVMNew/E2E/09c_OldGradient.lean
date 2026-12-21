import FVMNew.E2E.«09b_EstJ2_Closed»

/-! # Converting old-time unweighted gradients to the lagged energy

At index zero, initial matching on the physical nodes suffices. At a positive
index the energy already uses the preceding layer's coefficients; there is no
weight-shift term and no need for a box at the tested or future layer.
-/

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def oldGrad (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  normDxSq m (errT ex S k) + normDxSq m (errCa ex S k) + normDxSq m (errW ex S k)

theorem oldGrad_zero_of_initialMatch {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
    (hinit : InitialMatch ex S) : oldGrad ex S 0 = 0 := by
  have h (v : Grid) (hv : ∀ j ≤ m.M, v j = 0) : normDxSq m v = 0 := by
    unfold normDxSq ipGrad
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [dxDiff, hv j hj'.le, hv (j+1) hj']
  unfold oldGrad
  rw [h _ (fun _ hj => errT_zero_of_initialMatch hinit hj),
    h _ (fun _ hj => errCa_zero_of_initialMatch hinit hj), h _ (fun _ hj => errW_zero_of_initialMatch hinit hj)]
  norm_num

theorem oldGrad_succ_le_Hmacro (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {n : ℕ} (hn : n ≤ m.N)
    (hbox : LayerInExpanded m pm hyp S n) :
    oldGrad ex S (n+1) ≤ (2 / j2VolCmin hyp) * HmacroNext m pm ex S n := by
  have hx (i : ℕ) (hi : i ≤ m.M) : 0 ≤ (i:ℝ)*m.dx ∧ (i:ℝ)*m.dx ≤ m.L := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
    cases i with
    | zero => simpa using m.hL.le
    | succ _ => exact node_x_succ_le m hi
  have hc := j2VolGradSum_le_Hmacro hyp ex S reg hbox hx
    (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hn)
  have heq : oldGrad ex S (n+1) = 2 * j2VolGradSum ex S n := by
    simp only [oldGrad, normDxSq, ipGrad, j2VolGradSum, pow_two, Finset.sum_add_distrib]
    ring
  rw [heq]
  linear_combination 2 * hc

theorem normH1Sq_errW_le_E0_add_oldGrad (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    normH1Sq m (errW ex S k) ≤ E0 m ex S k + oldGrad ex S k := by
  unfold normH1Sq E0 oldGrad
  linarith only [normL2Sq_nonneg m (errT ex S k), normL2Sq_nonneg m (errCa ex S k),
    normXRSq_nonneg m (fun j => errEta ex S k j), normDxSq_nonneg m (errT ex S k),
    normDxSq_nonneg m (errCa ex S k)]

section
variable (hyp : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) (hquad : ExactCfQuad m pm ex tb)
    {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm hyp tb E) (hdx : m.dx ≤ 1)
    {k : ℕ} (hk : k ≤ m.N) (ih : IndHyp m pm ex S E k) (hinit : InitialMatch ex S)
include hk ih hinit hrange hquad hE hc hdx reg

theorem oldGrad_le_j2Lag : oldGrad ex S k ≤ (2 / j2VolCmin hyp) * j2Lag (HmacroNext m pm ex S) k := by
  cases k with
  | zero => simp [oldGrad_zero_of_initialMatch hinit, j2Lag]
  | succ n =>
    have hn : n ≤ m.N := by omega
    exact oldGrad_succ_le_Hmacro hyp ex S reg hn (layerInExpanded_of_main hyp tb ex S hrange hquad
      hE hc hdx hn (ih n (by omega)))

theorem normH1Sq_errW_le_E0_add_j2Lag : normH1Sq m (errW ex S k) ≤
    E0 m ex S k + (2 / j2VolCmin hyp) * j2Lag (HmacroNext m pm ex S) k :=
  (normH1Sq_errW_le_E0_add_oldGrad ex S k).trans (add_le_add le_rfl
    (oldGrad_le_j2Lag hyp tb ex S reg hrange hquad hE hc hdx hk ih hinit))

end
end FVMNew.E2E
