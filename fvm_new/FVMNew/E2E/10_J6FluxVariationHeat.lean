import FVMNew.E2E.«10_J6FluxVariation»
import FVMNew.E2E.«10_J6FluxVariationVapor»
import FVMNew.E2E.«10_J6KeNode»

noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j6HeatRate (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  let U := j6KeNodeSize h
  let V := 2*h.KeMax
  let W := h.alphaTMax / (h.lamMin*(1-pm.eps0))
  j6KeNodeRate h reg*reg.ET*W+U*reg.ETxt*W+(U*|muTTimeA0 h reg|+V*j6WeightSlope (muTTimeAT h) (muTTimeAW h))*reg.ET

theorem j6GT_rate_sq (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    (hq : ExactCfQuad m pm ex tb) {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx ≤ 1)
    {r k : ℕ} (hrN : r < m.N) (hkr : k < r) (ih : IndHyp m pm ex S E r) :
    m.dx * ∑ j ∈ Finset.range m.M, ((j6GT m pm ex S (k+1) j-j6GT m pm ex S k j)/m.dt)^2 ≤
      2*j6HeatRate h reg ^2 * (E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k) := by
  apply j6RateSq_of_amp
  intro j hj
  have box (n : ℕ) (hn : n ≤ r) := layerInExpanded_of_main h tb ex S hr hq hE hc hdx (by omega : n ≤ m.N) (ih n hn)
  let A := j6Amp ex S k
  let f := fun n i => keN m pm S.W S.Cfp n i - keN m pm ex.Wex ex.Cfex n i
  have hA : 0 ≤ avg A j := by unfold avg; exact div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have b₀ := box k (by omega)
  have b₁ := box (k+1) (by omega)
  have hmesh : tb.cavg*m.dr^2 ≤ h.deltaF := by
    have hh : tb.cavg*m.dr^2 ≤ h.deltaF/2 := hc.2
    linarith [h.deltaF_pos]
  have node (i : ℕ) (hi : i ≤ m.M) := j6KeNode_bounds h tb ex S reg hr hq hmesh (by omega : k < m.N) hi b₀ b₁
  have eqD (n : ℕ) : DeltaKeFace m pm ex S n j = avg (f n) j := by
    unfold DeltaKeFace keFaceEx keFace avg; dsimp only [f]; ring
  have h0 := j6_avg_bound (f k) (fun i => j6KeNodeSize h*A i) (j := j) (node j hj.le).1 (node (j+1) hj).1
  have hd := j6_avg_bound (fun i => f (k+1) i-f k i) (fun i => m.dt*(j6KeNodeRate h reg*A i)) (j := j) (node j hj.le).2.2 (node (j+1) hj).2.2
  have hc' := j6_avg_bound (f k) (fun _ => 2*h.KeMax) (j := j) (node j hj.le).2.1 (node (j+1) hj).2.1
  have hd0 : |DeltaKeFace m pm ex S k j| ≤ j6KeNodeSize h * avg A j := by rw [eqD]; apply h0.trans_eq; unfold avg; ring
  have hcap : |DeltaKeFace m pm ex S k j| ≤ 2*h.KeMax := by rw [eqD]; apply hc'.trans_eq; unfold avg; ring
  have hδ : |DeltaKeFace m pm ex S (k+1) j-DeltaKeFace m pm ex S k j| ≤ m.dt*(j6KeNodeRate h reg*avg A j) := by
    rw [eqD,eqD]; have hrewrite : avg (f (k+1)) j-avg (f k) j = avg (fun i => f (k+1) i-f k i) j := by unfold avg; ring
    rw [hrewrite]; apply hd.trans_eq; unfold avg; ring
  exact j6_product_increment m.dt_pos.le hA (abs_nonneg _) (by unfold j6WeightSlope; positivity) hd0 hcap hδ
    (reg.T_slope (k+1) (by omega) j hj) (reg.T_slope (k+1+1) (by omega) j hj)
    (reg.T_slope_time (k+1) (by omega) j hj)
    (abs_avg_muT_le_max h S (k+1) b₁ hj (fun i _ => mul_nonneg (Nat.cast_nonneg i) m.dx_pos.le)
      (j6_node_x_le m) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m (by omega)))
    (j6MuT_inc h ex S reg (by omega) hj b₀ b₁)

end FVMNew.E2E
