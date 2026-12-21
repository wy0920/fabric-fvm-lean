import FVMNew.E2E.«09e_CleanJ2corr»
import FVMNew.E2E.«09a_CleanJ3»
import FVMNew.E2E.«07b_HomMacroTest»

/-! Two non-divergence vapor corrections in the homogeneous tested equation.
Both are controlled by the same affine old-layer coefficient, including at the
half cells. The gradient budget is split equally between interior and boundary. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

private theorem vaporInteriorYoung (D μ u : Grid) {G U η : ℝ} (hη : 0 < η) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hD : ∀ j ∈ Finset.Icc 1 (m.M-1), |divX m.dx D j| ≤ G) (hμ : ∀ j ≤ m.M, |μ j| ≤ U) :
    |m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), divX m.dx D j * DeltaX m.dx u j * (μ j * u j))| ≤
      η/2 * normDxSq m u + (G*U)^2/η * normL2Sq m u := by
  let w := fun j => divX m.dx D j * (μ j * u j)
  have hu (j) (hj : j ∈ Finset.Icc 1 (m.M-1)) : |w j| ≤ (G*U) * |u j| := by
    have hj' := (Finset.mem_Icc.mp hj).2
    dsimp only [w]; simp only [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hD j hj) (hμ j (by omega)) (abs_nonneg _) hG) (abs_nonneg _)
  have hg : m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), (DeltaX m.dx u j)^2) ≤ (2/(2:ℝ)) * normDxSq m u := by
    simpa [normDxSq, ipGrad, pow_two] using mul_le_mul_of_nonneg_left (sum_center_sq_le_grad m u) m.dx_pos.le
  have h := center_diff_young m (v := u) (w := u) (u := w) hη (mul_nonneg hG hU) (by norm_num : 0 < (2:ℝ)) hu hg
  refine le_trans ?_ h
  rw [abs_mul,abs_of_pos m.dx_pos]; apply mul_le_mul_of_nonneg_left _ m.dx_pos.le
  refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_; apply Finset.sum_congr rfl; intro j _
  simp only [w,abs_mul]; ring

private theorem vaporEndpointYoung (D Dn μ u : Grid) {G U η : ℝ} (hη : 0 < η) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hL : |Dn 0 - D 0| ≤ G*(m.dx/2)) (hR : |Dn m.M - D (m.M-1)| ≤ G*(m.dx/2)) (hμ : ∀ j ≤ m.M, |μ j| ≤ U) :
    |(Dn 0-D 0)*dxDiff m.dx u 0*(μ 0*u 0) - (Dn m.M-D (m.M-1))*dxDiff m.dx u (m.M-1)*(μ m.M*u m.M)| ≤
       η/2 * normDxSq m u + (G*U)^2/η * normL2Sq m u := by
  have hm := m.hM
  have ht (i f) (hi : i ≤ m.M) (hf : f < m.M) (hgap : |Dn i - D f| ≤ G*(m.dx/2)) :
      |(Dn i - D f)*dxDiff m.dx u f*(μ i*u i)| ≤ η/4*normDxSq m u + (G*U)^2/(2*η)*normL2Sq m u := by
    have hg := (le_div_iff₀ m.dx_pos).mp (dxDiff_sq_of_normDxSq_le m (v := u) le_rfl hf)
    have hg' : m.dx * (dxDiff m.dx u f)^2 ≤ (2/(2:ℝ)) * normDxSq m u := by simpa [mul_comm m.dx] using hg
    have he := endpoint_grad_young m (δ := η/4) (by positivity) (mul_nonneg hG hU) (by norm_num : 0 < (2:ℝ)) hg'
      (dx_mul_endpoint_sq_le_two_norm m u hi)
    simp only [abs_mul]
    calc
      _ ≤ G * (m.dx/2) * |dxDiff m.dx u f| * (U * |u i|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hgap (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hμ i hi) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (mul_nonneg hG (half_pos m.dx_pos).le) (abs_nonneg _))
      _ = G*U * (m.dx/2) * |dxDiff m.dx u f| * |u i| := by ring
      _ ≤ _ := he
      _ = _ := by ring
  have h := (abs_sub _ _).trans (add_le_add (ht 0 0 (by omega) (by omega) hL) (ht m.M (m.M-1) le_rfl (by omega) hR))
  exact h.trans_eq (by ring)

/-- Physical coefficient multiplying the old vapor perturbation mass. -/
def homVaporCoeff (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex) (η : ℝ) :=
  2 * (((pm.Da / pm.tau) * h.epsSlope * (reg.EW+1)) * (h.alphaCaMax/(1-pm.eps0)))^2 / η

theorem homVaporCoeff_nonneg (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex) {η : ℝ} (hη : 0 < η) : 0 ≤ homVaporCoeff h ex reg η := by
  unfold homVaporCoeff; positivity

/-- Absolute values separately bound the two corrections, hence also the tested signed sum. -/
theorem homVaporBounds_raw (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex)
    (S : FourVarSolution m pm) {k : ℕ} (box : LayerInExpanded m pm h S k)
    (hslope : ∀ j < m.M, |dxDiff m.dx (S.W k) j| ≤ reg.EW+1) (u : Grid) {η : ℝ} (hη : 0 < η) :
    let D := Dface pm S.W k; let Dn := Dnode pm S.W k; let μ := muC m pm S k
    |(Dn 0-D 0)*dxDiff m.dx u 0*(μ 0*u 0) - (Dn m.M-D (m.M-1))*dxDiff m.dx u (m.M-1)*(μ m.M*u m.M)| +
      |m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), divX m.dx D j * DeltaX m.dx u j * (μ j * u j))| ≤
      η * normDxSq m u + homVaporCoeff h ex reg η * normL2Sq m u := by
  dsimp only
  let A := (pm.Da / pm.tau) * h.epsSlope
  let G := A * (reg.EW+1)
  let D := Dface pm S.W k
  let Dn := Dnode pm S.W k
  let U := h.alphaCaMax/(1-pm.eps0)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg h.Da_pos.le h.tau_pos.le) h.epsSlope_nonneg
  have hG : 0 ≤ G := mul_nonneg hA (by linarith only [reg.EW_nonneg])
  have hU : 0 ≤ U := div_nonneg (h.alphaCaMin_pos.le.trans h.alphaCaMin_le) (sub_nonneg.mpr h.eps0_lt_one.le)
  have hμ (j) (hj : j ≤ m.M) : |muC m pm S k j| ≤ U := abs_muC_le h S k j (box.T_low j hj) (box.T_high j hj)
    (box.Ca_low j hj) (box.Ca_high j hj) (box.W_low j hj) (box.W_high j hj)
  have hp : 0 ≤ A*(m.dx/2) := mul_nonneg hA (half_pos m.dx_pos).le
  have gap (j) (hj : j < m.M) : |Dn j-D j| ≤ G*(m.dx/2) ∧ |Dn (j+1)-D j| ≤ G*(m.dx/2) := by
    have hx := mul_le_mul_of_nonneg_left (hslope j hj) hp
    change |Dnode pm S.W k j-Dface pm S.W k j| ≤ _ ∧ |Dnode pm S.W k (j+1)-Dface pm S.W k j| ≤ _
    rw [Dnode_sub_Dface_eq h S k box hj, Dnode_succ_sub_Dface_eq h S k box hj, abs_neg,abs_mul,abs_of_nonneg hp]
    have hh : A*(m.dx/2)*|dxDiff m.dx (S.W k) j| ≤ G*(m.dx/2) := hx.trans_eq (by dsimp only [G]; ring)
    exact ⟨hh, hh⟩
  have hm := m.hM
  have hr := (gap (m.M-1) (by omega)).2
  rw [show m.M-1+1 = m.M by omega] at hr
  have hd (j) (hj : j ∈ Finset.Icc 1 (m.M-1)) : |divX m.dx D j| ≤ G := by
    have ⟨hj1,hjM⟩ := Finset.mem_Icc.mp hj
    have p := (gap j (by omega)).1
    have q := (gap (j-1) (by omega)).2
    rw [show j-1+1=j by omega] at q
    rw [divX,abs_div,abs_of_pos m.dx_pos,div_le_iff₀ m.dx_pos]
    rw [show D j-D (j-1) = (Dn j-D (j-1))-(Dn j-D j) by ring]
    exact ((abs_sub _ _).trans (add_le_add q p)).trans_eq (by ring)
  have hI := vaporInteriorYoung D (muC m pm S k) u hη hG hU hd hμ
  have hB := vaporEndpointYoung D Dn (muC m pm S k) u hη hG hU (gap 0 (by omega)).1 hr hμ
  refine (add_le_add hB hI).trans_eq ?_; dsimp only [G,A,U,homVaporCoeff]; ring

/-- Signed correction in the tested identity at an arbitrary positive budget;
only the frozen base state (not the perturbation) needs a slope bound. -/
theorem homVaporBounds (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex)
    (S : FourVarSolution m pm) {k : ℕ} (box : LayerInExpanded m pm h S k)
    (hslope : ∀ j < m.M, |dxDiff m.dx (S.W k) j| ≤ reg.EW+1) (u : Grid) {η : ℝ} (hη : 0 < η) :
    homDBnd m (Dface pm S.W k) (Dnode pm S.W k) (muC m pm S k) u -
      homDInt m (Dface pm S.W k) (muC m pm S k) u ≤
      η * normDxSq m u + homVaporCoeff h ex reg η * normL2Sq m u :=
  ((le_abs_self _).trans (abs_sub _ _)).trans (homVaporBounds_raw h ex reg S box hslope u hη)

/-- Direct current-layer a priori version used in the coercivity assembly. -/
theorem homVaporBounds_of_main (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) (S : FourVarSolution m pm) {k : ℕ} (hk : k ≤ m.N)
    (box : LayerInExpanded m pm h S k) {E : ℝ} (hE : 0 ≤ E) (hm : MainH1Bound m pm ex S E k)
    (hc : AprioriStepCond m pm h tb E) (u : Grid) {η : ℝ} (hη : 0 < η) :
    homDBnd m (Dface pm S.W k) (Dnode pm S.W k) (muC m pm S k) u -
      homDInt m (Dface pm S.W k) (muC m pm S k) u ≤
      η * normDxSq m u + homVaporCoeff h ex reg η * normL2Sq m u :=
  homVaporBounds h ex reg S box (fun _ hj => abs_dxDiff_S_W_le ex S reg hk hj
    (abs_dxDiff_errW_le_one h tb ex S hE hm hc hj)) u hη

end FVMNew.E2E
