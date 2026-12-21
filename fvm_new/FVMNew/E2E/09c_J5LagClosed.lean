import FVMNew.E2E.«08b_MasterAssembly»

/-! # Lagged storage coefficients: old-layer closure for J5
The two radial means in Cv are both sampled. Exact quadrature is needed only
for admissibility of the exact sampled coefficient, never as a forcing term. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Three mesh-independent gradient-free coefficient factors. -/
def j5LagT (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex) :=
  h.CvLip * r.ETt * (h.alphaTMax / (h.lamMin * (1-pm.eps0)))
def j5LagCa (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex) :=
  h.epsLip * r.ECat * (h.alphaCaMax / (1-pm.eps0))
def j5LagW (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex) :=
  |pm.rho| * h.epsLip * r.EWt

def j5LagCoeff (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex) (ε : ℝ) :=
  (j5LagT h r ^ 2 + j5LagCa h r ^ 2 + j5LagW h r ^ 2) *
    (1 + (Real.sqrt 2 / m.Rf)^2) / (4*ε)

private theorem lag_squares {b K w R s : ℝ} (_hK : 0 ≤ K) (hR : 0 ≤ R)
    (hb : |b| ≤ K * (|w| + s * Real.sqrt R)) :
    b^2 ≤ K^2 * ((1+s^2)*(w^2+R)) := by
  have h := sq_le_sq' (by linarith only [neg_le_abs b, hb] : -(K*(|w|+s*Real.sqrt R)) ≤ b)
    ((le_abs_self b).trans hb)
  have hcs : (|w| + s * Real.sqrt R)^2 ≤ (1+s^2)*(w^2+R) := by
    have he : (|w| + s * Real.sqrt R)^2 + (s * |w| - Real.sqrt R)^2 =
        (1+s^2)*(w^2+R) := by
      calc _ = (1+s^2)*(|w|^2+(Real.sqrt R)^2) := by ring
           _ = _ := by rw [sq_abs, Real.sq_sqrt hR]
    linarith only [he, sq_nonneg (s*|w| - Real.sqrt R)]
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg K))

private theorem lag_three {b c d t a v w R s K L M ε : ℝ} (hε : 0 < ε)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hb : |b| ≤ K * (|w|+s*Real.sqrt R)) (hc : |c| ≤ L * (|w|+s*Real.sqrt R))
    (hd : |d| ≤ M * (|w|+s*Real.sqrt R)) :
    |b*t+c*a+d*v| ≤ ε*(t^2+a^2+v^2) + ((K^2+L^2+M^2)*(1+s^2)/(4*ε))*(w^2+R) := by
  have hy (b t : ℝ) := young_abs_le (a := t) (b := b) hε
  have htri := (abs_add_le (b*t+c*a) (d*v)).trans (add_le_add_left (abs_add_le (b*t) (c*a)) _)
  have hsum := add_le_add (add_le_add (hy b t) (hy c a)) (hy d v)
  rw [mul_comm t b, mul_comm a c, mul_comm v d] at hsum
  have h := htri.trans hsum
  have h4 : 0 < 4*ε := by positivity
  have hh := add_le_add (add_le_add (lag_squares hK hR hb) (lag_squares hL hR hc)) (lag_squares hM hR hd)
  have hdv := div_le_div_of_nonneg_right hh h4.le
  ring_nf at h hdv ⊢
  linarith only [h, hdv]

private def lagTrap (m : MeshSpec) (f : Grid) := m.dx * ∑ j ∈ Finset.range (m.M+1), trapW m.M j * f j
private theorem lagTrap_add (f g : Grid) : lagTrap m (fun i => f i + g i) = lagTrap m f + lagTrap m g := by
  simp only [lagTrap, mul_add, Finset.sum_add_distrib]
private theorem lagTrap_mul (c : ℝ) (f : Grid) : lagTrap m (fun i => c*f i) = c*lagTrap m f := by
  unfold lagTrap
  rw [mul_left_comm c]
  apply congrArg (m.dx * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem lagTrap_sq (f : Grid) : lagTrap m (fun i => f i ^ 2) = normL2Sq m f := by
  simp only [lagTrap, normL2Sq, FVM.ip, sq, mul_assoc]
private theorem lagTrap_bound (f g : Grid) (hb : ∀ j ≤ m.M, |f j| ≤ g j) : |lagTrap m f| ≤ lagTrap m g := by
  unfold lagTrap
  rw [abs_mul, abs_of_pos m.dx_pos]
  apply mul_le_mul_of_nonneg_left _ m.dx_pos.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (trapW_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (trapW_nonneg _ _)

/-- Absorb the actual J5 lag, with no truncation or new-layer coefficient errors. -/
theorem abs_J5lag_le_closed (h : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    {k : ℕ} (hk : k < m.N) (box : LayerInExpanded m pm h S k)
    (tb : TruncationBounds) (hq : ExactCfQuad m pm ex tb) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF)
    {ε : ℝ} (hε : 0 < ε) :
    |J5lag m pm ex S k| ≤ ε * Tdiss m ex S k + j5LagCoeff h r ε *
      (normL2Sq m (errW ex S k) + normXRSq m (errEta ex S k)) := by
  let b : Grid := fun j => (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j) * dtDiff m.dt ex.Tex k j * muT m pm S k j
  let c : Grid := fun j => (epsN pm S.W k j - epsN pm ex.Wex k j) * dtDiff m.dt ex.Caex k j * muC m pm S k j
  let d : Grid := fun j => (rhoSN pm S.W k j - rhoSN pm ex.Wex k j) * dtDiff m.dt ex.Wex k j
  let T := dtErrT m ex S k
  let A := dtErrCa m ex S k
  let V := dtErrW m ex S k
  let w := errW ex S k
  let R : Grid := fun j => normRadSq m (errEta ex S k j)
  let s := Real.sqrt 2 / m.Rf
  have hdt (u : ℕ → Grid) (E : ℝ) (j : ℕ) (hh : |u (k+1) j-u k j| ≤ m.dt*E) :
      |dtDiff m.dt u k j| ≤ E := by
    rw [dtDiff, abs_div, abs_of_pos m.dt_pos, div_le_iff₀ m.dt_pos]
    simpa only [mul_comm E] using hh
  have hnode (j : ℕ) (hj : j ≤ m.M) :
      |b j*T j+c j*A j+d j*V j| ≤ ε*((T j)^2+(A j)^2+(V j)^2) + j5LagCoeff h r ε*((w j)^2+R j) := by
    have hxe : (j : ℝ)*m.dx ≤ m.L := by
      cases j with
      | zero => simpa using m.hL.le
      | succ j => exact node_x_succ_le m hj
    have hmt := abs_muT_le h S k j (box.T_low j hj) (box.T_high j hj) (box.Ca_low j hj) (box.Ca_high j hj)
      (box.W_low j hj) (box.W_high j hj) (mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le) hxe
      (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hk.le)
    have hmc := abs_muC_le h S k j (box.T_low j hj) (box.T_high j hj) (box.Ca_low j hj) (box.Ca_high j hj)
      (box.W_low j hj) (box.W_high j hj)
    have hw := hr.W_mem k hk.le j hj
    have hw1 : h.Wmin-h.delta ≤ ex.Wex k j := by linarith [hw.1,h.delta_pos]
    have hw2 : ex.Wex k j ≤ h.Wmax+h.delta := by linarith [hw.2,h.delta_pos]
    have hf := hr.Cf_mem k hk.le j hj
    have hquad := abs_le.mp ((hq k hk.le j hj).trans hmesh)
    have hcv := h.Cv_lip _ _ _ _ (box.W_low j hj) (box.W_high j hj) (box.Cf_low j hj) (box.Cf_high j hj)
      hw1 hw2 (by linarith [hf.1,hquad.2] : h.Cfmin-h.deltaF ≤ cfAvg m ex.Cfex k j)
      (by linarith [hf.2,hquad.1])
    have heps := h.eps_lip _ _ (box.W_low j hj) (box.W_high j hj) hw1 hw2
    have hew : |S.W k j-ex.Wex k j| = |w j| := abs_sub_comm _ _
    rw [hew] at hcv heps
    have hrad : |cfAvg m S.Cfp k j-cfAvg m ex.Cfex k j| ≤ s*Real.sqrt (R j) := by
      rw [abs_sub_comm, ← cfAvg_sub ex S]
      exact radAvgGrid_abs_le m _
    let X := |w j| + s*Real.sqrt (R j)
    have hX : |w j| ≤ X := le_add_of_nonneg_right ((abs_nonneg _).trans hrad)
    have hx0 := (abs_nonneg _).trans hX
    have hb0 := hcv.trans (mul_le_mul_of_nonneg_left (add_le_add_right hrad _) h.CvLip_nonneg)
    change |cvN m pm S.W S.Cfp k j-cvN m pm ex.Wex ex.Cfex k j| ≤ h.CvLip*X at hb0
    change |epsN pm S.W k j - epsN pm ex.Wex k j| ≤ h.epsLip*|w j| at heps
    have hc0 := heps.trans (mul_le_mul_of_nonneg_left hX h.epsLip_nonneg)
    have hρ : rhoSN pm S.W k j - rhoSN pm ex.Wex k j = -pm.rho * (epsN pm S.W k j - epsN pm ex.Wex k j) := by unfold rhoSN; ring
    have hT := hdt _ _ j (r.T_time k hk j hj)
    have hA := hdt _ _ j (r.Ca_time k hk j hj)
    have hV := hdt _ _ j (r.W_time k hk j hj)
    have _ := h.CvLip_nonneg
    have _ := h.epsLip_nonneg
    have _ := r.ETt_nonneg
    have _ := r.ECat_nonneg
    have hβ : |b j| ≤ j5LagT h r * X := by
      dsimp only [b]; rw [abs_mul, abs_mul]
      calc _ ≤ ((h.CvLip*X)*r.ETt)*(h.alphaTMax/(h.lamMin*(1-pm.eps0))) := by gcongr
           _ = _ := by unfold j5LagT; ring
    have hγ : |c j| ≤ j5LagCa h r * X := by
      dsimp only [c]; rw [abs_mul, abs_mul]
      calc _ ≤ ((h.epsLip*X)*r.ECat)*(h.alphaCaMax/(1-pm.eps0)) := by gcongr
           _ = _ := by unfold j5LagCa; ring
    have hδ : |d j| ≤ j5LagW h r * X := by
      dsimp only [d]; rw [hρ,abs_mul,abs_mul,abs_neg]
      calc _ ≤ (|pm.rho| * (h.epsLip*X))*r.EWt := by gcongr
           _ = _ := by unfold j5LagW; ring
    have hmT := (abs_nonneg _).trans hmt
    have hmC := (abs_nonneg _).trans hmc
    exact lag_three hε (mul_nonneg (mul_nonneg h.CvLip_nonneg r.ETt_nonneg) hmT)
      (mul_nonneg (mul_nonneg h.epsLip_nonneg r.ECat_nonneg) hmC)
      (mul_nonneg (mul_nonneg (abs_nonneg _) h.epsLip_nonneg) r.EWt_nonneg)
      (normRadSq_nonneg _ _) hβ hγ hδ
  have hh := lagTrap_bound _ _ hnode
  conv_rhs at hh => simp only [lagTrap_add, lagTrap_mul, lagTrap_sq]
  change |J5lag m pm ex S k| ≤ ε * (normL2Sq m T + normL2Sq m A + normL2Sq m V) + _ at hh
  apply hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left _ hε.le) _)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (normXRSq_nonneg _ _))

end FVMNew.E2E
