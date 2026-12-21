import FVMNew.E2E.«09c_J4Closed»
import FVMNew.E2E.«09c_J5ResClosed»
import FVMNew.E2E.«09c_J5TanClosed»
import FVMNew.E2E.«09c_J5LagClosed»

/-! The old numerical layer suffices for J4 and J5. The only consistency
fields used in the J5 proof are the three *interior* fields of `TruncationHyp`. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j5ClosedCoeff (hyp : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  j5TanCE hyp reg (ε/3) + j5LagCoeff hyp reg (ε/3) + j5ResCE hyp tb (ε/3)

theorem j5ClosedCoeff_nonneg (hyp : H1H2H3 m pm) (tb : TruncationBounds) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j5ClosedCoeff hyp tb reg ε := by
  have hp := j5TanCE_nonneg hyp reg (show 0 < ε/3 by positivity)
  have hL := m.hL
  unfold j5ClosedCoeff j5LagCoeff j5ResCE
  positivity

/-- Conditional on the sampled interior truncation rates. The old numerical box
is derived, not assumed at the layer being solved for. -/
theorem abs_J5_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) (tr : TruncationHyp m pm ex tb) {E : ℝ} (hE : 0 ≤ E)
    (hc : AprioriStepCond m pm hyp tb E) (hdx : m.dx ≤ 1) {k : ℕ} (hk : k < m.N)
    (hmain : MainH1Bound m pm ex S E k) {ε : ℝ} (hε : 0 < ε) (hΓ : j5TanCGamma hyp * m.dt ≤ ε) :
    |J5 m pm ex S k| ≤ 2 * ε * Tdiss m ex S k +
      j5ClosedCoeff hyp tb reg ε * (E0 m ex S k + (m.dx^2 + m.dt + m.dr^2)^2) := by
  have box := layerInExpanded_of_main hyp tb ex S hrange hquad hE hc hdx hk.le hmain
  have hp : 0 < ε/3 := by positivity
  have hmesh := hc.2
  change tb.cavg * m.dr ^ 2 ≤ hyp.deltaF / 2 at hmesh
  have hmesh' : tb.cavg * m.dr ^ 2 ≤ hyp.deltaF := by linarith [mul_nonneg tb.cavg_nonneg (sq_nonneg m.dr)]
  have ht := abs_J5tan_le_closed hyp ex S reg hrange hk box hp
  have hl := abs_J5lag_le_closed hyp ex S reg hrange hk box tb hquad hmesh' hp
  have hr := abs_J5res_le_closed hyp tb ex S tr hk box hp
  let K := j5ClosedCoeff hyp tb reg ε
  have hK : 0 ≤ K := j5ClosedCoeff_nonneg hyp tb reg hε
  have hL := m.hL
  have hat := j5TanCE_nonneg hyp reg hp
  have hal : 0 ≤ j5LagCoeff hyp reg (ε/3) := by unfold j5LagCoeff; positivity
  have har : 0 ≤ j5ResCE hyp tb (ε/3) := by unfold j5ResCE; positivity
  have hx := normL2Sq_nonneg m (errT ex S k)
  have hy := normL2Sq_nonneg m (errCa ex S k)
  have hz := normL2Sq_nonneg m (errW ex S k)
  have he := normXRSq_nonneg m (errEta ex S k)
  have htotal : 0 ≤ E0 m ex S k := by unfold E0; linarith only [hx,hy,hz,he]
  have hmacro := mul_le_mul_of_nonneg_left (show normL2Sq m (errT ex S k) + normL2Sq m (errCa ex S k) + normL2Sq m (errW ex S k) ≤ E0 m ex S k by unfold E0; linarith only [he]) hat
  have hlag := mul_le_mul_of_nonneg_left (show normL2Sq m (errW ex S k) + normXRSq m (errEta ex S k) ≤ E0 m ex S k by unfold E0; linarith only [hx, hy]) hal
  have hcoef : j5TanCE hyp reg (ε/3) + j5LagCoeff hyp reg (ε/3) ≤ K := by dsimp only [K,j5ClosedCoeff]; linarith only [har]
  have hcoef' : j5ResCE hyp tb (ε/3) ≤ K := by dsimp only [K,j5ClosedCoeff]; linarith only [hat,hal]
  have hsq : (m.dx^2 + m.dt)^2 ≤ (m.dx^2 + m.dt + m.dr^2)^2 := pow_le_pow_left₀ (add_nonneg (sq_nonneg _) m.dt_pos.le) (le_add_of_nonneg_right (sq_nonneg _)) _
  have hf := (mul_le_mul_of_nonneg_left hsq har).trans (mul_le_mul_of_nonneg_right hcoef' (sq_nonneg _))
  have hsrc := mul_le_mul_of_nonneg_right hcoef htotal
  have htime := mul_le_mul_of_nonneg_right hΓ (Tdiss_nonneg ex S k)
  change _ ≤ _ + K * _
  unfold J5
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  linarith only [ht,hl,hr,hmacro,hlag,hf,hsrc,htime]

end FVMNew.E2E
