import FVMNew.E2E.«10_J6TimeSBP»
import FVMNew.E2E.«09a_CleanJ3»
import FVMNew.AvgBound

/-! Quantitative J6 face budgets. The exact coefficient uses the same radial
quadrature as the numerical one: quadrature accuracy enters only to place
that coefficient in the physical Lipschitz box. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j6FaceOld (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :=
  normL2Sq m (errW ex S k) + normXRSq m (errEta ex S k)

def j6OldAmp (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :=
  Real.sqrt ((errW ex S k i)^2 + normRadSq m (errEta ex S k i))

private theorem oldAmp_norm (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    normL2Sq m (j6OldAmp ex S k) = j6FaceOld ex S k := by
  have hsq (i : ℕ) : j6OldAmp ex S k i ^ 2 = _ := Real.sq_sqrt (add_nonneg (sq_nonneg _) (normRadSq_nonneg m (errEta ex S k i)))
  unfold j6FaceOld normL2Sq normXRSq FVM.ip
  simp only [mul_assoc, ← sq, hsq, mul_add, Finset.sum_add_distrib]

def j6KeCap (h : H1H2H3 m pm) := h.KeLip * (1 + Real.sqrt 2 / m.Rf)
def j6DCap (h : H1H2H3 m pm) := (pm.Da / pm.tau) * h.epsSlope

private theorem avgBound {f g : Grid} {j : ℕ} {K : ℝ} (h0 : |f j| ≤ K*g j) (h1 : |f (j+1)| ≤ K*g (j+1)) :
    |avg f j| ≤ K*avg g j := by
  have h := abs_avg_le f j
  unfold avg at *; linarith only [h,h0,h1]

/-- The three actual old-layer face coefficient errors share a nodal amplitude. -/
theorem j6Face_coeff_bounds (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {k j : ℕ} (hk : k ≤ m.N) (box : LayerInExpanded m pm h S k) (hj : j < m.M) :
    |DeltaKeFace m pm ex S k j| ≤ j6KeCap h * avg (j6OldAmp ex S k) j ∧
    |DeltaDface m pm ex S k j| ≤ j6DCap h * avg (j6OldAmp ex S k) j ∧
    |DeltaDwFace m pm ex S k j| ≤ h.DwLip * avg (j6OldAmp ex S k) j := by
  let A := j6OldAmp ex S k
  let w := errW ex S k
  have node (i : ℕ) (hi : i ≤ m.M) :
      |keN m pm S.W S.Cfp k i - keN m pm ex.Wex ex.Cfex k i| ≤ j6KeCap h * A i ∧
      |w i| ≤ A i ∧ |dwN pm S.W k i - dwN pm ex.Wex k i| ≤ h.DwLip*A i := by
    have hr0 := normRadSq_nonneg m (errEta ex S k i)
    have hw : |w i| ≤ A i := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right hr0)
    have hf0 : Real.sqrt (normRadSq m (errEta ex S k i)) ≤ A i := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hf := hr.Cf_mem k hk i hi
    have hquad := abs_le.mp ((hq k hk i hi).trans hmesh)
    have hwe := hr.W_mem k hk i hi
    have hl : h.Wmin-h.delta ≤ ex.Wex k i := by linarith [hwe.1,h.delta_pos]
    have hu : ex.Wex k i ≤ h.Wmax+h.delta := by linarith [hwe.2,h.delta_pos]
    have hke := h.Ke_lip _ _ _ _ (box.W_low i hi) (box.W_high i hi) (box.Cf_low i hi) (box.Cf_high i hi) hl hu
      (by linarith [hf.1,hquad.2] : h.Cfmin-h.deltaF ≤ cfAvg m ex.Cfex k i) (by linarith [hf.2,hquad.1])
    have hdw := h.Dw_lip _ _ (box.W_low i hi) (box.W_high i hi) hl hu
    have heq : |S.W k i-ex.Wex k i| = |w i| := abs_sub_comm _ _
    rw [heq] at hke hdw
    have hrad : |cfAvg m S.Cfp k i-cfAvg m ex.Cfex k i| ≤ (Real.sqrt 2 / m.Rf)*A i := by
      rw [abs_sub_comm, ← cfAvg_sub ex S]; exact (radAvgGrid_abs_le m _).trans (mul_le_mul_of_nonneg_left hf0 (div_nonneg (Real.sqrt_nonneg _) m.hRf.le))
    refine ⟨?_, hw, hdw.trans (mul_le_mul_of_nonneg_left hw h.DwLip_nonneg)⟩
    exact hke.trans ((mul_le_mul_of_nonneg_left (add_le_add hw hrad) h.KeLip_nonneg).trans_eq (by unfold j6KeCap; ring))
  have n0 := node j hj.le
  have n1 := node (j+1) hj
  have heq : DeltaKeFace m pm ex S k j = avg (fun i => keN m pm S.W S.Cfp k i - keN m pm ex.Wex ex.Cfex k i) j := by unfold DeltaKeFace keFaceEx keFace avg; ring
  rw [heq, DeltaDwFace_eq_avg, DeltaDface_eq_avg_errW h ex S hr hk box hj, abs_mul,
    abs_of_nonneg (mul_nonneg (div_nonneg h.Da_pos.le h.tau_pos.le) h.epsSlope_nonneg)]
  refine ⟨avgBound n0.1 n1.1, ?_, avgBound n0.2.2 n1.2.2⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg h.Da_pos.le h.tau_pos.le) h.epsSlope_nonneg)
  simpa using avgBound (K := 1) (f := w) (g := A) (by simpa using n0.2.1) (by simpa using n1.2.1)

private def pairing (m : MeshSpec) (f v : Grid) := m.dx * ∑ j ∈ Finset.range m.M, f j * v j

private theorem pairing_young (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (f v : Grid) {K η : ℝ} (hη : 0 < η) (hb : ∀ j < m.M, |f j| ≤ K * avg (j6OldAmp ex S k) j) :
    |pairing m f v| ≤ η * (m.dx * ∑ j ∈ Finset.range m.M, v j ^ 2) + (2*K^2/(4*η)) * j6FaceOld ex S k := by
  let A := avg (j6OldAmp ex S k)
  have hh (j : ℕ) (hj : j < m.M) : |f j * v j| ≤ η*(v j)^2 + (K^2/(4*η))*(A j)^2 := by
    have hy := young_abs_le (a := v j) (b := f j) hη
    rw [mul_comm (v j)] at hy
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hb j hj) 2
    rw [sq_abs, mul_pow] at hsq
    have hd := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 4*η)
    exact hy.trans (add_le_add (le_refl _) (hd.trans_eq (by dsimp only [A]; ring)))
  have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.range m.M) (fun j hj => hh j (Finset.mem_range.mp hj)))
  have ha := dx_avg_sq_le_two_l2sq (M := m.M) m.dx_pos (j6OldAmp ex S k)
  rw [← normL2Sq_eq_l2sq, oldAmp_norm] at ha
  rw [pairing, abs_mul, abs_of_pos m.dx_pos]
  apply (mul_le_mul_of_nonneg_left h m.dx_pos.le).trans
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have h' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ K^2/(4*η))
  change K^2/(4*η)*(m.dx*∑ j ∈ Finset.range m.M, A j ^ 2) ≤ _ at h'
  convert add_le_add (le_refl (η*(m.dx*∑ j ∈ Finset.range m.M, v j ^ 2))) h' using 1 <;> ring

private theorem pair_budget (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (f v : Grid) {K B V ε : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (hb : ∀ j < m.M, |f j| ≤ K * avg (j6OldAmp ex S k) j)
    (hv : m.dx * ∑ j ∈ Finset.range m.M, v j ^ 2 ≤ B * V) :
    |pairing m f v| ≤ ε * V + K^2*B/(2*ε) * j6FaceOld ex S k := by
  have h := pairing_young ex S k f v (div_pos hε hB) hb
  apply h.trans
  calc _ ≤ (ε/B)*(B*V) + (2*K^2/(4*(ε/B)))*j6FaceOld ex S k := by gcongr
       _ = _ := by field_simp [hB.ne',hε.ne']; ring

private theorem prod3 {a b c K A L M : ℝ} (ha : |a| ≤ K*A) (hb : |b| ≤ L) (hc : |c| ≤ M) :
    |a*b*c| ≤ (K*L*M)*A := by
  have hKA := (abs_nonneg _).trans ha
  have hL := (abs_nonneg _).trans hb
  rw [abs_mul, abs_mul]; calc _ ≤ (K*A)*L*M := by gcongr
                             _ = _ := by ring

private theorem physX (m : MeshSpec) (j : ℕ) (hj : j ≤ m.M) : 0 ≤ (j:ℝ)*m.dx ∧ (j:ℝ)*m.dx ≤ m.L := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le,?_⟩
  cases j with
  | zero => simpa using m.hL.le
  | succ j => exact node_x_succ_le m hj

def j6TerminalCE (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex) (ε : ℝ) :=
  ((j6KeCap h*r.ET*j3AT h)^2 * (2/j3KappaT h) + (j6DCap h*r.ECa*j3AC h)^2 * (2/j3KappaC h) +
    (h.DwLip*r.EW)^2 * (2/h.DwMin)) / (2*(ε/3))

/-- All terminal pairings together cost one fraction of the terminal energy.
Only the old numerical layer is needed for coefficients and coercivity. -/
theorem abs_j6Terminal_sum_le (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    (hq : ExactCfQuad m pm ex tb) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {k : ℕ} (hk : k < m.N)
    (box : LayerInExpanded m pm h S k) {ε : ℝ} (hε : 0 < ε) :
    |j6Terminal m (j6GT m pm ex S) (errT ex S) k + j6Terminal m (j6GC m pm ex S) (errCa ex S) k +
      j6Terminal m (j6GW m pm ex S) (errW ex S) k| ≤ ε * HmacroNext m pm ex S k + j6TerminalCE h r ε * j6FaceOld ex S k := by
  have coeff {j : ℕ} (hj : j < m.M) := j6Face_coeff_bounds h tb ex S hr hq hmesh hk.le box hj
  have ht := mul_nonneg (Nat.cast_nonneg k (α := ℝ)) m.dt_pos.le
  have htTe := node_t_le m hk.le
  have hthird : 0 < ε/3 := by positivity
  have t := pair_budget ex S k (j6GT m pm ex S k) (dxDiff m.dx (errT ex S (k+1))) hthird (div_pos (by norm_num) (j3KappaT_pos h))
    (fun j hj => prod3 (coeff hj).1 (r.T_slope _ hk j hj) (abs_avg_muT_le_max h S k box hj (fun i hi => (physX m i hi).1) (fun i hi => (physX m i hi).2) ht htTe))
    (dx_gradT_sq_le_HmacroNext h ex S box (physX m) ht htTe)
  have c := pair_budget ex S k (j6GC m pm ex S k) (dxDiff m.dx (errCa ex S (k+1))) hthird (div_pos (by norm_num) (j3KappaC_pos h))
    (fun j hj => prod3 (coeff hj).2.1 (r.Ca_slope _ hk j hj) (abs_avg_muC_le_max h S k box hj))
    (dx_gradC_sq_le_HmacroNext h ex S box (physX m) ht htTe)
  have w := pair_budget ex S k (j6GW m pm ex S k) (dxDiff m.dx (errW ex S (k+1))) hthird (div_pos (by norm_num) h.DwMin_pos)
    (K := h.DwLip*r.EW) (fun j hj => by
      unfold j6GW; rw [abs_mul]
      exact (mul_le_mul (coeff hj).2.2 (r.W_slope _ hk j hj) (abs_nonneg _) ((abs_nonneg _).trans (coeff hj).2.2)).trans_eq (by ring))
    (dx_gradW_sq_le_HmacroNext h ex S box (physX m) ht htTe)
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add t c) w).trans_eq
  unfold j6TerminalCE j3AT j3AC; ring

def j6SpatialCE (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex) (ε : ℝ) :=
  ((j6KeCap h*r.ET*slopeEc m pm h ex r)^2 + (j6DCap h*r.ECa*slopeEc m pm h ex r)^2)/ε

/-- Spatial weight-gradient correction: no future numerical slope enters. -/
theorem abs_j6SpatialCorr_le (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    (hq : ExactCfQuad m pm ex tb) {D : ℝ} (hD : 0 ≤ D) {k : ℕ} (hk : k < m.N)
    (hm : MainH1Bound m pm ex S D k) (hc : AprioriStepCond m pm h tb D) (hdx : m.dx ≤ 1)
    (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) (box : LayerInExpanded m pm h S k) {ε : ℝ} (hε : 0 < ε) :
    |j6SpatialCorr m pm ex S k| ≤ ε * Tdiss m ex S k + j6SpatialCE h r ε * j6FaceOld ex S k := by
  let f := fun j => DeltaKeFace m pm ex S k j * dxDiff m.dx (ex.Tex (k+1)) j * dxDiff m.dx (muT m pm S k) j
  let g := fun j => DeltaDface m pm ex S k j * dxDiff m.dx (ex.Caex (k+1)) j * dxDiff m.dx (muC m pm S k) j
  have coeff {j : ℕ} (hj : j < m.M) := j6Face_coeff_bounds h tb ex S hr hq hmesh hk.le box hj
  have av (v : Grid) : m.dx * ∑ j ∈ Finset.range m.M, avg v j ^ 2 ≤ 2 * normL2Sq m v := by
    rw [normL2Sq_eq_l2sq]; exact dx_avg_sq_le_two_l2sq m.dx_pos v
  have t := pair_budget ex S k f (avg (dtErrT m ex S k)) hε (by norm_num : (0:ℝ)<2)
    (fun j hj => prod3 (coeff hj).1 (r.T_slope _ hk j hj) (abs_dxDiff_muT_le_slopeEc h tb ex S r hr hD hm hc hdx hk.le hj)) (av _)
  have c := pair_budget ex S k g (avg (dtErrCa m ex S k)) hε (by norm_num : (0:ℝ)<2)
    (fun j hj => prod3 (coeff hj).2.1 (r.Ca_slope _ hk j hj) (abs_dxDiff_muC_le_slopeEc h tb ex S r hr hD hm hc hdx hk.le hj)) (av _)
  have eq : j6SpatialCorr m pm ex S k = pairing m f (avg (dtErrT m ex S k)) + pairing m g (avg (dtErrCa m ex S k)) := by
    unfold j6SpatialCorr pairing; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; apply Finset.sum_congr rfl; intro j _; dsimp only [f,g]; ring
  rw [eq]; apply (abs_add_le _ _).trans; apply (add_le_add t c).trans
  have rest := mul_nonneg hε.le (add_nonneg (normL2Sq_nonneg m (dtErrW m ex S k)) (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg m.Rf)) (normXRSq_nonneg m (dtErrEta m ex S k))))
  unfold Tdiss j6SpatialCE; ring_nf at rest ⊢; linarith only [rest]

theorem j6FaceOld_le_E0 (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    j6FaceOld ex S k ≤ E0 m ex S k := by
  unfold j6FaceOld E0; linarith only [normL2Sq_nonneg m (errT ex S k), normL2Sq_nonneg m (errCa ex S k)]

theorem j6TerminalCE_nonneg (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ j6TerminalCE h r ε := by
  have ht := j3KappaT_pos h
  have hc := j3KappaC_pos h
  have hw := h.DwMin_pos
  unfold j6TerminalCE; positivity

theorem j6SpatialCE_nonneg (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (r : ExactRegularity m pm ex)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ j6SpatialCE h r ε := by unfold j6SpatialCE; positivity

end FVMNew.E2E
