import FVMNew.E2E.«09a_CleanJ3»
import FVMNew.E2E.«07b_HomVaporBounds»

/-! Young bounds on the convection, weight-gradient and linearized phase terms in the
homogeneous one-step test.  All rows have been multiplied by Δt relative to TeX (706).
Only the old numerical layer enters the constants. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

private theorem face_young (m : MeshSpec) (u d F : Grid) {C η : ℝ} (hη : 0 < η)
    (heq : ∀ j, |F j| = |dxDiff m.dx u j| * |d j|)
    (hD : ∀ j < m.M, |d j| ≤ C * ((|u j|+|u (j+1)|)/2)) :
    |m.dx * ∑ j ∈ Finset.range m.M, F j| ≤ η * normDxSq m u + C^2/(2*η)*normL2Sq m u := by
  have hsq (j : ℕ) (hj : j < m.M) := pow_le_pow_left₀ (abs_nonneg _) (hD j hj) 2
  have hy := weighted_face_young m (w := fun _ => 1) (E := dxDiff m.dx u) (D := d) (v := u)
    (δ := 2*η) (κ := 1) (a := C) (by positivity) (by norm_num) (fun _ _ => le_rfl) (by
      intro j hj
      have hs := hsq j hj
      rw [sq_abs,mul_pow] at hs
      exact hs.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (sq_half_sum_abs_le (u j) (u (j+1))) (sq_nonneg C)))
  rw [abs_mul,abs_of_pos m.dx_pos]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) m.dx_pos.le).trans
  simp_rw [heq]; apply hy.trans_eq
  simp only [normDxSq,ipGrad,one_mul,mul_one,pow_two]; ring

private theorem adv_young (m : MeshSpec) (u a μ : Grid) {C B η : ℝ} (hη : 0 < η)
    (ha : ∀ j < m.M, |a j| ≤ C) (hb : ∀ i ≤ m.M, |μ i| ≤ B) :
    |m.dx * ∑ j ∈ Finset.range m.M, a j * dxDiff m.dx u j * avg (fun i => μ i*u i) j| ≤
      η*normDxSq m u + (C*B)^2/(2*η)*normL2Sq m u := by
  apply face_young m u (fun j => a j * avg (fun i => μ i*u i) j) _ hη
  · intro j; simp only [abs_mul]; ring
  intro j hj; rw [abs_mul]
  have hv : |avg (fun i => μ i*u i) j| ≤ B*((|u j|+|u (j+1)|)/2) := by
    apply (abs_avg_le _ _).trans
    simp only [abs_mul]
    calc _ ≤ (B*|u j|+B*|u (j+1)|)/2 := by gcongr <;> first | exact hb j hj.le | exact hb (j+1) hj
         _ = _ := by ring
  simpa only [mul_assoc] using mul_le_mul (ha j hj) hv (abs_nonneg _) ((abs_nonneg _).trans (ha j hj))

private theorem weight_young (m : MeshSpec) (u K μ : Grid) {C B η : ℝ} (hη : 0 < η)
    (hK : ∀ j < m.M, |K j| ≤ B) (hs : ∀ j < m.M, |dxDiff m.dx μ j| ≤ C) :
    |m.dx * ∑ j ∈ Finset.range m.M, K j*dxDiff m.dx u j*dxDiff m.dx μ j*avg u j| ≤
      η*normDxSq m u + (C*B)^2/(2*η)*normL2Sq m u := by
  apply face_young m u (fun j => dxDiff m.dx μ j*K j*avg u j) _ hη
  · intro j; simp only [abs_mul]; ring
  intro j hj; simp only [abs_mul]
  have h := mul_le_mul (hs j hj) (hK j hj) (abs_nonneg _) ((abs_nonneg _).trans (hs j hj))
  exact mul_le_mul h (abs_avg_le _ _) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h)

def homMuTMax (h : H1H2H3 m pm) := h.alphaTMax/(h.lamMin*(1-pm.eps0))
def homMuCMax (h : H1H2H3 m pm) := h.alphaCaMax/(1-pm.eps0)
def homDMax (h : H1H2H3 m pm) := pm.Da/pm.tau*h.epsMax

def homYoungCoeff (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex)
    (B η : ℝ) := (slopeEc m pm h ex reg*B)^2/(2*η)

private theorem hxL (m : MeshSpec) (i : ℕ) (hi : i ≤ m.M) : (i : ℝ)*m.dx ≤ m.L := by
  cases i with
  | zero => simpa using m.hL.le
  | succ i => exact node_x_succ_le m hi

private theorem muT_max (h : H1H2H3 m pm) (S : FourVarSolution m pm) {k i : ℕ}
    (hb : LayerInExpanded m pm h S k) (hk : k ≤ m.N) (hi : i ≤ m.M) : |muT m pm S k i| ≤ homMuTMax h :=
  abs_muT_le h S k i (hb.T_low i hi) (hb.T_high i hi) (hb.Ca_low i hi) (hb.Ca_high i hi)
    (hb.W_low i hi) (hb.W_high i hi) (mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le) (hxL m i hi)
    (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hk)

private theorem muC_max (h : H1H2H3 m pm) (S : FourVarSolution m pm) {k i : ℕ}
    (hb : LayerInExpanded m pm h S k) (hi : i ≤ m.M) : |muC m pm S k i| ≤ homMuCMax h :=
  abs_muC_le h S k i (hb.T_low i hi) (hb.T_high i hi) (hb.Ca_low i hi) (hb.Ca_high i hi)
    (hb.W_low i hi) (hb.W_high i hi)

/-- The four face estimates in (TeX 696--700), with a freely chosen gradient budget per term. -/
theorem hom_macro_face_bounds (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    {E : ℝ} (hE : 0 ≤ E) {k : ℕ} (hm : MainH1Bound m pm ex S E k) (hc : AprioriStepCond m pm h tb E)
    (hdx : m.dx ≤ 1) (hk : k ≤ m.N) (hb : LayerInExpanded m pm h S k) (u v : Grid) {η : ℝ} (hη : 0 < η) :
    |m.dx * ∑ j ∈ Finset.range m.M, Acoef m pm S.T S.Ca S.W S.Cfp k j * dxDiff m.dx u j * avg (fun i => muT m pm S k i*u i) j| ≤
      η*normDxSq m u + homYoungCoeff h reg (homMuTMax h) η*normL2Sq m u ∧
    |m.dx * ∑ j ∈ Finset.range m.M, Bcoef m pm S.T S.Ca S.W k j * dxDiff m.dx v j * avg (fun i => muC m pm S k i*v i) j| ≤
      η*normDxSq m v + homYoungCoeff h reg (homMuCMax h) η*normL2Sq m v ∧
    |m.dx * ∑ j ∈ Finset.range m.M, keFace m pm S.W S.Cfp k j*dxDiff m.dx u j*dxDiff m.dx (muT m pm S k) j*avg u j| ≤
      η*normDxSq m u + homYoungCoeff h reg h.KeMax η*normL2Sq m u ∧
    |m.dx * ∑ j ∈ Finset.range m.M, Dface pm S.W k j*dxDiff m.dx v j*dxDiff m.dx (muC m pm S k) j*avg v j| ≤
      η*normDxSq m v + homYoungCoeff h reg (homDMax h) η*normL2Sq m v := by
  have hs := apriori_slope_bounds h tb ex S reg hr hE hm hc hdx hk
  exact ⟨adv_young m u _ _ hη (fun j hj => (hs j hj).2.1) (fun _ hi => muT_max h S hb hk hi),
    adv_young m v _ _ hη (fun j hj => (hs j hj).2.2.1) (fun _ hi => muC_max h S hb hi),
    weight_young m u _ _ hη (fun _ hj => abs_keFace_le_KeMax h S k hb hj) (fun j hj => (hs j hj).2.2.2.1),
    weight_young m v _ _ hη (fun j hj => abs_Dface_le h S k j (hb.W_low _ hj.le) (hb.W_high _ hj.le) (hb.W_low _ hj) (hb.W_high _ hj)) (fun j hj => (hs j hj).2.2.2.2.1)⟩

def homPhaseCoeff (h : H1H2H3 m pm) := 2*(h.dTGamMaxAbs+|h.HGamMax|)*(h.lamMax*homMuTMax h+homMuCMax h)

private theorem lin_abs (a b u v A B : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*u+b*v| ≤ (A+B)*(|u|+|v|) := by
  apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul]
  have hA := (abs_nonneg _).trans ha; have hB := (abs_nonneg _).trans hb
  calc _ ≤ A*|u|+B*|v| := add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
       _ ≤ _ := by nlinarith only [mul_nonneg hA (abs_nonneg v), mul_nonneg hB (abs_nonneg u)]

/-- The phase term in (704) needs no gradient budget. -/
theorem hom_phase_bound (h : H1H2H3 m pm) (S : FourVarSolution m pm) {k : ℕ}
    (hb : LayerInExpanded m pm h S k) (hk : k ≤ m.N) (u v : Grid) :
    |FVM.ip m.M m.dx (fun j => hatGam pm S k j u v) (fun j => pm.lam ((j:ℝ)*m.dx) ((k:ℝ)*m.dt)*muT m pm S k j*u j - muC m pm S k j*v j)| ≤
      homPhaseCoeff h*(normL2Sq m u+normL2Sq m v) := by
  let P := h.dTGamMaxAbs+|h.HGamMax|
  let Q := h.lamMax*homMuTMax h + homMuCMax h
  have hp : 0 ≤ P := add_nonneg h.dTGamMaxAbs_nonneg (abs_nonneg _)
  have pt (j : ℕ) (hj : j ≤ m.M) := h.dTGam_abs _ _ _ (hb.T_low j hj) (hb.T_high j hj) (hb.Ca_low j hj) (hb.Ca_high j hj) (hb.W_low j hj) (hb.W_high j hj)
  have pc (j : ℕ) (hj : j ≤ m.M) : |pm.HGamCE (S.T k j) (S.Ca k j) (S.W k j)| ≤ |h.HGamMax| := by
    have lb := h.HGam_ge _ _ _ (hb.T_low j hj) (hb.T_high j hj) (hb.Ca_low j hj) (hb.Ca_high j hj) (hb.W_low j hj) (hb.W_high j hj)
    rw [abs_of_nonneg (h.HGamMin_pos.le.trans lb)]
    exact (h.HGam_le _ _ _ (hb.T_low j hj) (hb.T_high j hj) (hb.Ca_low j hj) (hb.Ca_high j hj) (hb.W_low j hj) (hb.W_high j hj)).trans (le_abs_self _)
  let L := fun j : ℕ => pm.lam ((j:ℝ)*m.dx) ((k:ℝ)*m.dt)
  have hl (j : ℕ) (hj : j ≤ m.M) : |L j*muT m pm S k j| ≤ h.lamMax*homMuTMax h := by
    have hx := mul_nonneg (Nat.cast_nonneg j) m.dx_pos.le
    have ht := mul_nonneg (Nat.cast_nonneg k) m.dt_pos.le
    have ll := h.lam_ge _ _ hx (hxL m j hj) ht (node_t_le m hk)
    have lu := h.lam_le _ _ hx (hxL m j hj) ht (node_t_le m hk)
    rw [abs_mul,abs_of_nonneg (h.lamMin_pos.le.trans ll : 0 ≤ L j)]
    exact mul_le_mul lu (muT_max h S hb hk hj) (abs_nonneg _) (h.lamMin_pos.le.trans h.lamMin_le)
  have hq : 0 ≤ Q := add_nonneg ((abs_nonneg _).trans (hl 0 (Nat.zero_le _))) ((abs_nonneg _).trans (muC_max h S hb (Nat.zero_le _)))
  have node (j : ℕ) (hj : j ≤ m.M) : |hatGam pm S k j u v| * |L j*muT m pm S k j*u j-muC m pm S k j*v j| ≤ homPhaseCoeff h*(u j^2+v j^2) := by
    have h1 := lin_abs _ _ (u j) (v j) _ _ (pt j hj) (pc j hj)
    have h2 := lin_abs _ (-(muC m pm S k j)) (u j) (v j) _ _ (hl j hj) (by simpa only [abs_neg] using muC_max h S hb hj)
    simp only [neg_mul,← sub_eq_add_neg] at h2
    apply (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hp (add_nonneg (abs_nonneg _) (abs_nonneg _)))).trans
    change (P*_)*(Q*_) ≤ 2*P*Q*(u j^2+v j^2)
    have hs : (|u j|+|v j|)^2 ≤ 2*(u j^2+v j^2) := by nlinarith only [sq_half_sum_abs_le (u j) (v j)]
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hp hq)]
  unfold FVM.ip; rw [abs_mul,abs_of_pos m.dx_pos]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) m.dx_pos.le).trans
  calc _ ≤ m.dx*∑ j ∈ Finset.range (m.M+1), trapW m.M j * (homPhaseCoeff h*(u j^2+v j^2)) := by
             apply mul_le_mul_of_nonneg_left _ m.dx_pos.le; apply Finset.sum_le_sum; intro j hj
             have hw : 0 ≤ trapW m.M j := by unfold trapW; split <;> norm_num
             simp only [abs_mul,abs_of_nonneg hw]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (node j (by simpa using hj)) hw
       _ = _ := by
         unfold normL2Sq FVM.ip
         rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm (homPhaseCoeff h) m.dx, Finset.mul_sum _ _ (homPhaseCoeff h)]
         apply congrArg (m.dx * ·); apply Finset.sum_congr rfl; intro j _; ring

def homMacroCoeff (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) (η : ℝ) :=
  |homPhaseCoeff h| + max (homYoungCoeff h reg (homMuTMax h) η + homYoungCoeff h reg h.KeMax η)
    (homYoungCoeff h reg (homMuCMax h) η + homYoungCoeff h reg (homDMax h) η + homVaporCoeff h ex reg η)

theorem homMacroCoeff_nonneg (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) {η : ℝ} (hη : 0 < η) :
    0 ≤ homMacroCoeff h reg η := by
  apply add_nonneg (abs_nonneg _); apply le_trans _ (le_max_left _ _); unfold homYoungCoeff; positivity

/-- Combined signed seven-term remainder after exact sorption cancellation. -/
theorem hom_macro_RHS_bound (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    {E : ℝ} (hE : 0 ≤ E) {k : ℕ} (hm : MainH1Bound m pm ex S E k) (hc : AprioriStepCond m pm h tb E)
    (hdx : m.dx ≤ 1) (hk : k ≤ m.N) (hb : LayerInExpanded m pm h S k) (Z : HomogeneousMacro m pm S k) {η : ℝ} (hη : 0 < η) :
    let u := Z.dT; let v := Z.dCa; let t := muT m pm S k; let c := muC m pm S k
    let K := keFace m pm S.W S.Cfp k; let D := Dface pm S.W k
    homAdv m (Acoef m pm S.T S.Ca S.W S.Cfp k) t u + homAdv m (Bcoef m pm S.T S.Ca S.W k) c v -
      homWeight m K t u - homWeight m D c v + homDBnd m D (Dnode pm S.W k) c v - homDInt m D c v + homPhase m pm S k Z ≤
      (3*η)*(normDxSq m u+normDxSq m v) + homMacroCoeff h reg η*(normL2Sq m u+normL2Sq m v) := by
  dsimp only
  obtain ⟨ha,hb',hw,hz⟩ := hom_macro_face_bounds h tb ex S reg hr hE hm hc hdx hk hb Z.dT Z.dCa hη
  have hi := homVaporBounds_of_main h tb ex reg S hk hb hE hm hc Z.dCa hη
  have hp := (le_abs_self _).trans (hom_phase_bound h S hb hk Z.dT Z.dCa)
  let T := homYoungCoeff h reg (homMuTMax h) η + homYoungCoeff h reg h.KeMax η
  let C := homYoungCoeff h reg (homMuCMax h) η + homYoungCoeff h reg (homDMax h) η + homVaporCoeff h ex reg η
  have hu := mul_le_mul_of_nonneg_right (le_max_left T C) (normL2Sq_nonneg m Z.dT)
  have hv := mul_le_mul_of_nonneg_right (le_max_right T C) (normL2Sq_nonneg m Z.dCa)
  have hp' := mul_le_mul_of_nonneg_right (le_abs_self (homPhaseCoeff h)) (add_nonneg (normL2Sq_nonneg m Z.dT) (normL2Sq_nonneg m Z.dCa))
  dsimp only [T,C] at hu hv
  unfold homAdv homWeight homPhase homTestGap homMacroCoeff
  nlinarith only [(le_abs_self _).trans ha,(le_abs_self _).trans hb',(neg_le_abs _).trans hw,(neg_le_abs _).trans hz,hi,hp,hp',hu,hv,mul_nonneg hη.le (normDxSq_nonneg m Z.dT)]

end FVMNew.E2E
