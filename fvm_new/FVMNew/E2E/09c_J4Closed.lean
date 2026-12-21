import FVMNew.E2E.«09c_J4ConvClosed»
import FVMNew.E2E.«09c_J4DiffClosed»
import FVMNew.E2E.«09c_OldGradient»

/-! # The paper-sign J4 estimate at one time step

Split the available dissipation budget equally between convection and diffusion.
Both remainders use the same old gradient, so a single conversion to the lagged
energy suffices, including the initially matched layer and the final step.
-/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- One coefficient for both old-layer quantities. -/
def j4ClosedCoeff (h : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (r : ExactRegularity m pm ex) (ε : ℝ) :=
  (J4ConvCH h ex r (ε/2) + j4DiffCoeff h r (ε/2)) * max (2 / j2VolCmin h) 1

theorem j4ClosedCoeff_nonneg (h : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (r : ExactRegularity m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ j4ClosedCoeff h ex r ε :=
  mul_nonneg (add_nonneg (J4ConvCH_nonneg h ex r (half_pos he))
    (j4DiffCoeff_nonneg h r (half_pos he))) ((zero_le_one' ℝ).trans (le_max_right _ _))

private theorem convOld_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J4ConvOld m ex S k ≤ E0 m ex S k + oldGrad ex S k := by
  unfold J4ConvOld E0 oldGrad
  linarith only [normDxSq_nonneg m (errW ex S k), normXRSq_nonneg m (fun j => errEta ex S k j)]

/-- The true `J4Master`, with neither a free mesh remainder nor future-layer energy. -/
theorem abs_J4Master_closed (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    (hq : ExactCfQuad m pm ex tb) {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E)
    (hdx : m.dx < 1) {k : ℕ} (hk : k < m.N) (ih : IndHyp m pm ex S E k) (hi : InitialMatch ex S)
    {ε : ℝ} (he : 0 < ε) :
    |J4Master m pm ex S k| ≤ ε * Tdiss m ex S k + j4ClosedCoeff h ex r ε *
      (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k) := by
  let L := j2Lag (HmacroNext m pm ex S) k
  let g := 2 / j2VolCmin h
  let c := J4ConvCH h ex r (ε/2)
  let d := j4DiffCoeff h r (ε/2)
  have hg : 0 < g := div_pos (by norm_num) (j2VolCmin_pos h)
  have hgrad : oldGrad ex S k ≤ g * L := oldGrad_le_j2Lag h tb ex S r hr hq hE hc hdx.le hk.le ih hi
  have hgrad0 : 0 ≤ oldGrad ex S k := add_nonneg (add_nonneg (normDxSq_nonneg m _) (normDxSq_nonneg m _)) (normDxSq_nonneg m _)
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right (hgrad0.trans hgrad) hg
  have h0 : 0 ≤ E0 m ex S k := add_nonneg (add_nonneg (add_nonneg (normL2Sq_nonneg m _)
    (normL2Sq_nonneg m _)) (normL2Sq_nonneg m _)) (normXRSq_nonneg m _)
  have hsum : E0 m ex S k + oldGrad ex S k ≤ max g 1 * (L + E0 m ex S k) := by
    rw [mul_add]; linarith only [hgrad, mul_le_mul_of_nonneg_right (le_max_left g 1) hL,
      mul_le_mul_of_nonneg_right (le_max_right g 1) h0]
  have hh := half_pos he
  have hbox := layerInExpanded_of_main h tb ex S hr hq hE hc hdx.le hk.le (ih k le_rfl)
  have hx (j : ℕ) (hj : j ≤ m.M) : 0 ≤ (j:ℝ)*m.dx ∧ (j:ℝ)*m.dx ≤ m.L := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
    cases j with
    | zero => simpa using m.hL.le
    | succ j => exact node_x_succ_le m hj
  have ht := abs_J4conv_closed h ex S r hr hk hbox hx (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hk.le) hh
  have hd := abs_J4diff_closed h tb ex S r hr hE (ih k le_rfl) hc hdx hk hbox hh
  have pc := mul_le_mul_of_nonneg_left ((convOld_le ex S k).trans hsum) (J4ConvCH_nonneg h ex r hh)
  have pd := mul_le_mul_of_nonneg_left ((normH1Sq_errW_le_E0_add_oldGrad ex S k).trans hsum) (j4DiffCoeff_nonneg h r hh)
  rw [J4Master,abs_neg,J4_eq_sub]
  refine (abs_sub _ _).trans ?_
  change _ ≤ ε * _ + ((c + d) * max g 1) * (L + E0 m ex S k)
  change _ ≤ ε/2 * _ + c * _ at ht
  change _ ≤ ε/2 * _ + d * _ at hd
  change c * _ ≤ c * _ at pc
  change d * _ ≤ d * _ at pd
  linarith only [ht,hd,pc,pd]

end FVMNew.E2E
