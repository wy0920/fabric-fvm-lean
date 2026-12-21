import FVMNew.E2E.«08b_MasterAssembly»
import FVMNew.E2E.«09a_CleanJ3»

/-! # Closed tangent phase-change estimate at one tested time step

The two terms containing numerical time differences cost `CGamma * dt` in
front of dissipation. All other terms cost only old-layer macro error after Young.
-/
noncomputable section
set_option maxHeartbeats 1000000
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j5TanA (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) : ℝ :=
  hyp.GamLip + m.Te * (hyp.dTGamLip * reg.ETt + hyp.HGamLip * reg.ECat)

def j5TanB (hyp : H1H2H3 m pm) : ℝ := hyp.dTGamMaxAbs + |hyp.HGamMax|

def j5TanM (hyp : H1H2H3 m pm) : ℝ := |hyp.lamMax * j3AT hyp| + |j3AC hyp| + 1

def j5TanCGamma (hyp : H1H2H3 m pm) : ℝ := 3 * j5TanB hyp * j5TanM hyp

def j5TanCE (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  3 * (j5TanA hyp reg * j5TanM hyp)^2 / (4 * (ε / 3))

theorem j5TanCGamma_nonneg (hyp : H1H2H3 m pm) : 0 ≤ j5TanCGamma hyp := by
  unfold j5TanCGamma j5TanM j5TanB
  have := hyp.dTGamMaxAbs_nonneg
  positivity

theorem j5TanCE_nonneg (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j5TanCE hyp reg ε := by
  unfold j5TanCE
  positivity

private def mag3 (a b c : ℝ) := |a| + |b| + |c|

private theorem abs_add5 (a b c d e : ℝ) : |a+b+c+d+e| ≤ |a|+|b|+|c|+|d|+|e| := by
  grind only [abs_add_le]

private theorem gam_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hr : ExactInRanges m pm hyp ex) {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M)
    (hb : LayerInExpanded m pm hyp S k) :
    |gamResidual m pm ex S k j| ≤ j5TanA hyp reg * mag3 (errT ex S k j) (errCa ex S k j) (errW ex S k j)
      + m.dt * j5TanB hyp * mag3 (dtErrT m ex S k j) (dtErrCa m ex S k j) (dtErrW m ex S k j) := by
  let X := mag3 (errT ex S k j) (errCa ex S k j) (errW ex S k j)
  have hX : 0 ≤ X := by dsimp only [X, mag3]; positivity
  have dtTe : m.dt ≤ m.Te := by simpa using node_t_le m (k := 1) (by omega)
  have hdt := m.dt_pos.le
  have ht := hr.T_mem k hk.le j hj
  have hc := hr.Ca_mem k hk.le j hj
  have hw := hr.W_mem k hk.le j hj
  have hd := hyp.delta_pos.le
  have zt := hb.T_low j hj; have zT := hb.T_high j hj
  have zc := hb.Ca_low j hj; have zC := hb.Ca_high j hj
  have zw := hb.W_low j hj; have zW := hb.W_high j hj
  have h1 := sub_le_self hyp.Tmin hd |>.trans ht.1
  have h2 := ht.2.trans (le_add_of_nonneg_right hd)
  have h3 := sub_le_self hyp.Camin hd |>.trans hc.1
  have h4 := hc.2.trans (le_add_of_nonneg_right hd)
  have h5 := sub_le_self hyp.Wmin hd |>.trans hw.1
  have h6 := hw.2.trans (le_add_of_nonneg_right hd)
  have hg : |gamN pm ex.Tex ex.Caex ex.Wex k j - gamN pm S.T S.Ca S.W k j| ≤ hyp.GamLip * X :=
    hyp.Gam_lip _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 zt zT zc zC zw zW
  have hgt : |dTGamN pm ex.Tex ex.Caex ex.Wex k j - dTGamN pm S.T S.Ca S.W k j| ≤ hyp.dTGamLip * X :=
    hyp.dTGam_lip _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 zt zT zc zC zw zW
  have hgc : |HGamN pm ex.Tex ex.Caex ex.Wex k j - HGamN pm S.T S.Ca S.W k j| ≤ hyp.HGamLip * X :=
    hyp.HGam_lip _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 zt zT zc zC zw zW
  have ht' : |dTGamN pm S.T S.Ca S.W k j| ≤ hyp.dTGamMaxAbs := hyp.dTGam_abs _ _ _ zt zT zc zC zw zW
  have hc' : |HGamN pm S.T S.Ca S.W k j| ≤ |hyp.HGamMax| := by
    rw [abs_of_nonneg (hyp.HGamMin_pos.le.trans (hyp.HGam_ge _ _ _ zt zT zc zC zw zW) : 0 ≤ HGamN pm S.T S.Ca S.W k j)]
    exact (hyp.HGam_le _ _ _ zt zT zc zC zw zW).trans (le_abs_self _)
  have htInc := (reg.T_time k hk j hj).trans (mul_le_mul_of_nonneg_right dtTe reg.ETt_nonneg)
  have hcInc := (reg.Ca_time k hk j hj).trans (mul_le_mul_of_nonneg_right dtTe reg.ECat_nonneg)
  have htCoef := hyp.dTGamMaxAbs_nonneg
  have htL := hyp.dTGamLip_nonneg; have hcL := hyp.HGamLip_nonneg
  unfold gamResidual
  calc
    _ ≤ _ := abs_add5 _ _ _ _ _
    _ ≤ hyp.GamLip * X + m.dt * hyp.dTGamMaxAbs * |dtErrT m ex S k j| + m.dt * |hyp.HGamMax| * |dtErrCa m ex S k j| + hyp.dTGamLip * X * (m.Te * reg.ETt) + hyp.HGamLip * X * (m.Te * reg.ECat) := by
      simp only [abs_mul, abs_of_nonneg hdt]
      gcongr
    _ ≤ _ := by
      change _ ≤ j5TanA hyp reg * X + _
      unfold j5TanA j5TanB mag3
      have hp := mul_nonneg hdt htCoef
      have hq := mul_nonneg hdt (abs_nonneg hyp.HGamMax)
      nlinarith only [mul_nonneg hp (abs_nonneg (dtErrCa m ex S k j)),
        mul_nonneg hp (abs_nonneg (dtErrW m ex S k j)), mul_nonneg hq (abs_nonneg (dtErrT m ex S k j)),
        mul_nonneg hq (abs_nonneg (dtErrW m ex S k j))]

private def test (S : FourVarSolution m pm) (k j : ℕ) (u v w : ℝ) :=
  pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * muT m pm S k j * u - muC m pm S k j * v + w

private theorem test_bound (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) (hb : LayerInExpanded m pm hyp S k)
    (u v w : ℝ) : |test S k j u v w| ≤ j5TanM hyp * mag3 u v w := by
  have hx := mul_nonneg (Nat.cast_nonneg j) m.dx_pos.le
  have hxL : (j : ℝ) * m.dx ≤ m.L := by
    cases j with
    | zero => simpa using m.hL.le
    | succ i => exact node_x_succ_le m hj
  have ht := mul_nonneg (Nat.cast_nonneg k) m.dt_pos.le
  have htN := node_t_le m hk.le
  have zt := hb.T_low j hj; have zT := hb.T_high j hj
  have zc := hb.Ca_low j hj; have zC := hb.Ca_high j hj
  have zw := hb.W_low j hj; have zW := hb.W_high j hj
  have hT : |muT m pm S k j| ≤ j3AT hyp := abs_muT_le hyp S k j zt zT zc zC zw zW hx hxL ht htN
  have hC := (abs_muC_le hyp S k j zt zT zc zC zw zW).trans (le_abs_self (j3AC hyp))
  have hl : |pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)| ≤ hyp.lamMax := by
    rw [abs_of_nonneg (hyp.lamMin_pos.le.trans (hyp.lam_ge _ _ hx hxL ht htN))]
    exact hyp.lam_le _ _ hx hxL ht htN
  have hLT := (mul_le_mul hl hT (abs_nonneg _) ((abs_nonneg _).trans hl)).trans (le_abs_self _)
  have hM1 : |hyp.lamMax * j3AT hyp| ≤ j5TanM hyp := by unfold j5TanM; linarith [abs_nonneg (j3AC hyp)]
  have hM2 : |j3AC hyp| ≤ j5TanM hyp := by unfold j5TanM; linarith [abs_nonneg (hyp.lamMax * j3AT hyp)]
  have hM3 : 1 ≤ j5TanM hyp := by unfold j5TanM; linarith [abs_nonneg (j3AC hyp), abs_nonneg (hyp.lamMax * j3AT hyp)]
  unfold test
  calc
    |pm.lam ((j : ℝ)*m.dx) ((k : ℝ)*m.dt) * muT m pm S k j * u - muC m pm S k j * v + w| ≤
        |pm.lam ((j : ℝ)*m.dx) ((k : ℝ)*m.dt) * muT m pm S k j * u| + |muC m pm S k j * v| + |w| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ j5TanM hyp * |u| + j5TanM hyp * |v| + 1 * |w| := by
      simp only [abs_mul, one_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hLT.trans hM1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hC.trans hM2) (abs_nonneg _))) le_rfl
    _ ≤ j5TanM hyp * mag3 u v w := by unfold mag3; rw [mul_add, mul_add]; gcongr

private theorem mag3_sq (a b c : ℝ) : (mag3 a b c)^2 ≤ 3 * (a^2 + b^2 + c^2) := by
  unfold mag3
  nlinarith only [sq_nonneg (|a|-|b|), sq_nonneg (|b|-|c|), sq_nonneg (|c|-|a|),
    sq_abs a, sq_abs b, sq_abs c]

private theorem tan_young {A B M dt ε G P x y z u v w : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hG : |G| ≤ A * mag3 x y z + dt * B * mag3 u v w)
    (hP : |P| ≤ M * mag3 u v w) :
    |G * P| ≤ (ε + (3 * B * M) * dt) * (u^2+v^2+w^2)
      + (3 * (A*M)^2 / (4 * (ε/3))) * (x^2+y^2+z^2) := by
  let X := mag3 x y z; let D := mag3 u v w
  have hD : 0 ≤ D := by dsimp [D,mag3]; positivity
  have h := mul_le_mul hG hP (abs_nonneg _) ((abs_nonneg _).trans hG)
  have hy : D * (A*M*X) ≤ (ε/3)*D^2 + (A*M*X)^2 / (4*(ε/3)) :=
    (le_abs_self _).trans (young_abs_le (by positivity))
  rw [abs_mul]
  calc
    _ ≤ (A*X + dt*B*D)*(M*D) := h
    _ = D*(A*M*X) + dt*B*M*D^2 := by ring
    _ ≤ _ := add_le_add_left hy _
    _ = (ε/3 + dt*B*M)*D^2 + ((A*M)^2 / (4*(ε/3)))*X^2 := by ring
    _ ≤ (ε/3 + dt*B*M)*(3*(u^2+v^2+w^2)) + ((A*M)^2 / (4*(ε/3)))*(3*(x^2+y^2+z^2)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mag3_sq u v w) (by positivity))
        (mul_le_mul_of_nonneg_left (mag3_sq x y z) (by positivity))
    _ = _ := by ring

private def trap (m : MeshSpec) (v : Grid) := m.dx * ∑ j ∈ Finset.range (m.M+1), trapW m.M j * v j

private theorem trap_add (v w : Grid) : trap m (fun j => v j + w j) = trap m v + trap m w := by
  simp only [trap, mul_add, Finset.sum_add_distrib]

private theorem trap_mul (s : ℝ) (v : Grid) : trap m (fun j => s * v j) = s * trap m v := by
  unfold trap
  rw [← mul_assoc]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem trap_sq (v : Grid) : trap m (fun j => (v j)^2) = normL2Sq m v := by
  simp only [normL2Sq, FVM.ip, trap, pow_two, mul_assoc]

private theorem abs_trap_le (v w : Grid) (hw : ∀ j ≤ m.M, |v j| ≤ w j) : |trap m v| ≤ trap m w := by
  unfold trap
  rw [abs_mul, abs_of_pos m.dx_pos]
  apply mul_le_mul_of_nonneg_left _ m.dx_pos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [abs_mul, abs_of_nonneg (trapW_nonneg m.M j)]
  exact mul_le_mul_of_nonneg_left (hw j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (trapW_nonneg m.M j)

/-- The tangent residual uses only a known numerical layer and exact sample increments.
The caller can choose `ε` independently of the budgets for `J5lag` and `J5res`. -/
theorem abs_J5tan_le_closed (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε) :
    |J5tan m pm ex S k| ≤ (ε + j5TanCGamma hyp * m.dt) * Tdiss m ex S k +
      j5TanCE hyp reg ε * (normL2Sq m (errT ex S k) + normL2Sq m (errCa ex S k) + normL2Sq m (errW ex S k)) := by
  let d := ε + j5TanCGamma hyp * m.dt
  let e := j5TanCE hyp reg ε
  let u := dtErrT m ex S k; let v := dtErrCa m ex S k; let w := dtErrW m ex S k
  let x := errT ex S k; let y := errCa ex S k; let z := errW ex S k
  have h := abs_trap_le (m := m) (fun j => gamResidual m pm ex S k j * test S k j (u j) (v j) (w j))
    (fun j => d * ((u j)^2 + (v j)^2 + (w j)^2) + e * ((x j)^2 + (y j)^2 + (z j)^2)) (by
      intro j hj
      have hB : 0 ≤ j5TanB hyp := add_nonneg hyp.dTGamMaxAbs_nonneg (abs_nonneg _)
      have hM : 0 ≤ j5TanM hyp := by unfold j5TanM; positivity
      exact tan_young hε m.dt_pos.le hB hM (gam_bound hyp ex S reg hrange hk hj hbox)
        (test_bound hyp S hk hj hbox (u j) (v j) (w j)))
  simp only [trap_add, trap_mul, trap_sq] at h
  have hd : 0 ≤ d := add_nonneg hε.le (mul_nonneg (j5TanCGamma_nonneg hyp) m.dt_pos.le)
  have hrad : 0 ≤ (2 / m.Rf^2) * normXRSq m (fun j => dtErrEta m ex S k j) :=
    mul_nonneg (by positivity) (normXRSq_nonneg _ _)
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrad) hd) _)

end FVMNew.E2E
