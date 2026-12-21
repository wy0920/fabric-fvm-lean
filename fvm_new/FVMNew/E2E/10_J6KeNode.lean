import FVMNew.E2E.«10_J6FluxVariationNorm»
import FVMNew.E2E.«10_J6KeFourPoint»

/-! # The actual nodal conductivity error and its old-layer time increment

The exact coefficient is evaluated at the *discrete* average of the exact radial samples.
Quadrature controls box membership only; it creates no independent residual in the rate.
-/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j6KeNodeSize (h : H1H2H3 m pm) := h.KeLip * (1 + Real.sqrt 2 / m.Rf)
def j6KeNodeRate {ex : ExactSolutionData m pm} (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) :=
  keGradMax h + keHessMax h * (2 * (1 + Real.sqrt 2 / m.Rf)) * (reg.EWt + reg.ECradt)

private theorem exact_cf_edge (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex)
    {k i : ℕ} (hk : k < m.N) (hi : i ≤ m.M) :
    |cfAvg m ex.Cfex (k+1) i - cfAvg m ex.Cfex k i| ≤ m.dt * reg.ECradt := by
  let w := e2eRadW m
  have heq : cfAvg m ex.Cfex (k+1) i - cfAvg m ex.Cfex k i =
      (2 / m.Rf^2) * ∑ r ∈ Finset.range (m.Mr+1), w r * (ex.Cfex (k+1) i r-ex.Cfex k i r) := by
    simp only [cfAvg, w, mul_sub, Finset.sum_sub_distrib]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / m.Rf^2)]
  calc _ ≤ (2 / m.Rf^2) * ∑ r ∈ Finset.range (m.Mr+1), w r * (m.dt * reg.ECradt) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum _)
            intro r hr
            have hr' : r ≤ m.Mr := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
            have hw := e2eRadW_nonneg m hr'
            rw [abs_mul, abs_of_nonneg hw]
            exact mul_le_mul_of_nonneg_left (reg.Cf_rad_time k hk i hi r hr') hw
       _ = _ := by rw [← Finset.sum_mul, show ∑ r ∈ Finset.range (m.Mr+1), w r = m.Rf^2/2 from e2eRadW_sum m]; field_simp [m.hRf.ne']

private theorem cf_error_edge (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :
    (cfAvg m S.Cfp (k+1) i - cfAvg m ex.Cfex (k+1) i) - (cfAvg m S.Cfp k i - cfAvg m ex.Cfex k i) =
      -(m.dt * radAvgGrid m (dtErrEta m ex S k i)) := by
  have hd (r : ℕ) : m.dt * dtErrEta m ex S k i r = errEta ex S (k+1) i r - errEta ex S k i r := by
    unfold dtErrEta; field_simp [m.dt_pos.ne']
  have h := calc
    m.dt * radAvgGrid m (dtErrEta m ex S k i) = (2 / m.Rf ^2) * ∑ r ∈ Finset.range (m.Mr+1), e2eRadW m r * (m.dt * dtErrEta m ex S k i r) := by
      unfold radAvgGrid; rw [mul_left_comm, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intros; ring
    _ = (cfAvg m ex.Cfex (k+1) i - cfAvg m S.Cfp (k+1) i) - (cfAvg m ex.Cfex k i - cfAvg m S.Cfp k i) := by
      simp only [hd, errEta, mul_sub, Finset.sum_sub_distrib, cfAvg]
  rw [h]; ring

private theorem two_coord_le {a b : ℝ × ℝ} {w c : ℝ} (hw : |a.1-b.1| ≤ w) (hc : |a.2-b.2| ≤ c) :
    ‖a-b‖ ≤ w+c := by
  rw [Prod.norm_def, max_le_iff]; change |a.1-b.1| ≤ w+c ∧ |a.2-b.2| ≤ w+c
  constructor <;> linarith [abs_nonneg (a.1-b.1),abs_nonneg (a.2-b.2)]

/-- The edge `k → k+1` is entirely in the controlled prefix. -/
theorem j6KeNode_bounds (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    (hq : ExactCfQuad m pm ex tb) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {k i : ℕ} (hk : k < m.N)
    (hi : i ≤ m.M) (box0 : LayerInExpanded m pm h S k) (box1 : LayerInExpanded m pm h S (k+1)) :
    |keN m pm S.W S.Cfp k i - keN m pm ex.Wex ex.Cfex k i| ≤ j6KeNodeSize h * j6Amp ex S k i ∧
    |keN m pm S.W S.Cfp k i - keN m pm ex.Wex ex.Cfex k i| ≤ 2*h.KeMax ∧
    |(keN m pm S.W S.Cfp (k+1) i - keN m pm ex.Wex ex.Cfex (k+1) i) -
      (keN m pm S.W S.Cfp k i - keN m pm ex.Wex ex.Cfex k i)| ≤ m.dt*(j6KeNodeRate h reg * j6Amp ex S k i) := by
  let u (n : ℕ) := (S.W n i, cfAvg m S.Cfp n i)
  let x (n : ℕ) := (ex.Wex n i, cfAvg m ex.Cfex n i)
  let A := j6Amp ex S k i
  let R := Real.sqrt 2 / m.Rf
  have hR : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) m.hRf.le
  have numBox (n : ℕ) (b : LayerInExpanded m pm h S n) : u n ∈ keStateBox h :=
    ⟨⟨b.W_low i hi,b.W_high i hi⟩, b.Cf_low i hi,b.Cf_high i hi⟩
  have exBox (n : ℕ) (hn : n ≤ m.N) : x n ∈ keStateBox h := by
    have hw := hr.W_mem n hn i hi
    have hc := hr.Cf_mem n hn i hi
    have hq' := abs_le.mp ((hq n hn i hi).trans hmesh)
    change (_ ≤ ex.Wex n i ∧ _ ≤ _) ∧ (_ ≤ cfAvg m ex.Cfex n i ∧ _ ≤ _)
    constructor <;> constructor <;> linarith [hw.1,hw.2,hc.1,hc.2,hq'.1,hq'.2,h.delta_pos]
  obtain ⟨hw0,hw1,_,_,hdw,he0,he1,hde⟩ := j6Amp_bounds ex S k i
  have eCf (n : ℕ) (he : Real.sqrt (normRadSq m (errEta ex S n i)) ≤ A) : |(u n).2-(x n).2| ≤ R*A := by
    change |cfAvg m S.Cfp n i-cfAvg m ex.Cfex n i| ≤ _
    rw [abs_sub_comm, ← cfAvg_sub ex S]
    exact (radAvgGrid_abs_le m _).trans (mul_le_mul_of_nonneg_left he hR)
  have eW (n : ℕ) : |(u n).1-(x n).1| = |errW ex S n i| := abs_sub_comm _ _
  have e0W := (eW k).le.trans hw0
  have e1W := (eW (k+1)).le.trans hw1
  have e0C := eCf k he0
  have e1C := eCf (k+1) he1
  have u0 := numBox k box0
  have x0 := exBox k hk.le
  have size := h.Ke_lip _ _ _ _ u0.1.1 u0.1.2 u0.2.1 u0.2.2 x0.1.1 x0.1.2 x0.2.1 x0.2.2
  have keAbs (z : ℝ × ℝ) (hz : z ∈ keStateBox h) : |pm.Ke z.1 z.2| ≤ h.KeMax := by
    rw [abs_of_nonneg (h.KeMin_pos.le.trans (h.Ke_ge _ _ hz.1.1 hz.1.2 hz.2.1 hz.2.2))]
    exact h.Ke_le _ _ hz.1.1 hz.1.2 hz.2.1 hz.2.2
  refine ⟨size.trans ((mul_le_mul_of_nonneg_left (add_le_add e0W e0C) h.KeLip_nonneg).trans_eq (by unfold j6KeNodeSize; dsimp only [R,A]; ring)),
    (abs_sub _ _).trans ((add_le_add (keAbs _ u0) (keAbs _ x0)).trans_eq (by ring)), ?_⟩
  have gradEdge : ‖(u (k+1)-x (k+1))-(u k-x k)‖ ≤ m.dt*A := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · change |(S.W (k+1) i-ex.Wex (k+1) i)-(S.W k i-ex.Wex k i)| ≤ _
      have hd : (S.W (k+1) i-ex.Wex (k+1) i)-(S.W k i-ex.Wex k i) = -(m.dt*dtErrW m ex S k i) := by
        unfold dtErrW errW; field_simp [m.dt_pos.ne']; ring
      rw [hd,abs_neg,abs_mul,abs_of_pos m.dt_pos]; exact mul_le_mul_of_nonneg_left hdw m.dt_pos.le
    · change |(cfAvg m S.Cfp (k+1) i-cfAvg m ex.Cfex (k+1) i)-(cfAvg m S.Cfp k i-cfAvg m ex.Cfex k i)| ≤ _
      rw [cf_error_edge, abs_neg, abs_mul, abs_of_pos m.dt_pos]; apply mul_le_mul_of_nonneg_left _ m.dt_pos.le
      apply (radAvgGrid_abs_le m _).trans (_root_.le_trans _ hde)
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2/m.Rf^2), Real.sqrt_div (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_sq m.hRf.le]
  have exactEdge : ‖x (k+1)-x k‖ ≤ m.dt*(reg.EWt+reg.ECradt) :=
    (two_coord_le (a := x (k+1)) (b := x k) (reg.W_time k hk i hi) (exact_cf_edge ex reg hk hi)).trans_eq (by ring)
  have hF := ke_four_point h (numBox (k+1) box1) (exBox (k+1) hk) u0 x0
  have esum := add_le_add (two_coord_le e1W e1C) (two_coord_le e0W e0C)
  apply hF.trans
  calc _ ≤ keGradMax h * (m.dt*A) + keHessMax h * ((A+R*A)+(A+R*A)) * (m.dt*(reg.EWt+reg.ECradt)) := by
            apply add_le_add (mul_le_mul_of_nonneg_left gradEdge (keGradMax_nonneg h))
            exact mul_le_mul (mul_le_mul_of_nonneg_left esum (keHessMax_nonneg h)) exactEdge (norm_nonneg _) (mul_nonneg (keHessMax_nonneg h) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans esum))
       _ = _ := by unfold j6KeNodeRate; dsimp only [R,A]; ring

end FVMNew.E2E
