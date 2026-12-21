import FVMNew.E2E.«09c_OldGradient»
import FVMNew.E2E.«09e_CleanJ2corr»
import FVMNew.E2E.«10_J6TimeSBP»

set_option maxHeartbeats 1000000

/-! The endpoint correction of `J6MasterDirect` involves a difference of
node/face coefficient errors, not an independent consistency defect. With
the sampled affine diffusivity this is exactly a one-face difference of the
old water error. The half-cell factor cancels both local inverse estimates. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Uniform pointwise coefficient for the two endpoint products. -/
def j6BndCoef (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) : ℝ :=
  (pm.Da / pm.tau) * hyp.epsSlope * reg.ECa * (hyp.alphaCaMax / (1 - pm.eps0))

private theorem halfcell_abs_le {d c K g v N G η : ℝ} (hd : 0 ≤ d) (hη : 0 < η)
    (hc : |c| ≤ K) (hv : d * v^2 ≤ 2*N) (hg : d * g^2 ≤ G) :
    |d/2 * c * g * v| ≤ η / 2 * N + K^2 / (4*η) * G := by
  have hd2 : 0 ≤ d/2 := by positivity
  have h : |d/2 * c * g * v| ≤ d/2 * |v * (K*g)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd2, abs_mul, abs_mul,
      abs_of_nonneg ((abs_nonneg _).trans hc)]
    calc
      _ ≤ d/2 * K * |g| * |v| := by gcongr
      _ = _ := by ring
  have hy := young_abs_le (eps := η/2) (by positivity : 0 < η/2) (a := v) (b := K*g)
  calc
    _ ≤ d/2 * (η/2 * v^2 + (K*g)^2 / (4*(η/2))) := h.trans (mul_le_mul_of_nonneg_left hy hd2)
    _ = η/4 * (d * v^2) + K^2/(4*η) * (d*g^2) := by ring
    _ ≤ η/4 * (2*N) + K^2/(4*η) * G := by gcongr
    _ = _ := by ring

/-- No future numerical gradient is used; the only slope at `k+1` is the
sampled exact vapor slope supplied by `reg`. -/
theorem abs_J6bnd_le_errW_grad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k) {η : ℝ} (hη : 0 < η) :
    |J6bnd m pm ex S k| ≤ η * Tdiss m ex S k +
        j6BndCoef hyp reg ^ 2 / (2*η) * normDxSq m (errW ex S k) := by
  let A := (pm.Da / pm.tau) * hyp.epsSlope
  let g := dxDiff m.dx (errW ex S k)
  let v := dtErrCa m ex S k
  let c : ℕ → ℕ → ℝ := fun f i => A * dxDiff m.dx (ex.Caex (k+1)) f * muC m pm S k i
  let K := j6BndCoef hyp reg
  let N := normL2Sq m v
  let G := normDxSq m (errW ex S k)
  have ha : 0 ≤ A := mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsSlope_nonneg
  have hterm (f i : ℕ) (hf : f < m.M) (hi : i ≤ m.M) :
      |m.dx / 2 * c f i * g f * v i| ≤ η / 2 * N + K^2 / (4*η) * G := by
    apply halfcell_abs_le m.dx_pos.le hη
    · dsimp only [c,K,j6BndCoef]; rw [abs_mul, abs_mul, abs_of_nonneg ha]
      have hc := reg.Ca_slope (k+1) hk f hf
      have hu := abs_muC_le hyp S k i (hbox.T_low i hi) (hbox.T_high i hi)
        (hbox.Ca_low i hi) (hbox.Ca_high i hi) (hbox.W_low i hi) (hbox.W_high i hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc ha) hu (abs_nonneg _) (mul_nonneg ha reg.ECa_nonneg)
    · exact dx_mul_endpoint_sq_le_two_norm m v hi
    · have hh := (le_div_iff₀ m.dx_pos).mp (dxDiff_sq_of_normDxSq_le m (v := errW ex S k) le_rfl hf)
      simpa only [mul_comm m.dx] using hh
  have hm := m.hM
  let q : ℕ → ℕ → ℝ := fun f i => m.dx/2 * c f i * g f * v i
  have heq : J6bnd m pm ex S k = -(q 0 0 + q (m.M-1) m.M) := by
    rw [J6bnd_eq_endpoint_grad hyp ex S hrange hk.le hbox]; dsimp only [q,c,g,v,A]; ring
  have hv : N ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hn : 0 ≤ 2 / m.Rf ^ 2 * normXRSq m (fun j => dtErrEta m ex S k j) :=
      mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (normXRSq_nonneg _ _)
    dsimp only [N,v]; linarith only [hn, normL2Sq_nonneg m (dtErrT m ex S k),normL2Sq_nonneg m (dtErrW m ex S k)]
  rw [heq,abs_neg]
  calc
    _ ≤ |q 0 0| + |q (m.M-1) m.M| := abs_add_le _ _
    _ ≤ (η/2 * N + K^2/(4*η)*G) + (η/2 * N + K^2/(4*η)*G) := add_le_add
      (hterm 0 0 (by omega) (by omega)) (hterm (m.M-1) m.M (by omega) le_rfl)
    _ = η*N + K^2/(2*η)*G := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hv hη.le) le_rfl

theorem abs_J6bnd_le_oldGrad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {η : ℝ} (hη : 0 < η) :
    |J6bnd m pm ex S k| ≤ η * Tdiss m ex S k + j6BndCoef hyp reg ^ 2 / (2*η) * oldGrad ex S k := by
  have h := abs_J6bnd_le_errW_grad hyp ex S reg hrange hk hbox hη
  have hg : normDxSq m (errW ex S k) ≤ oldGrad ex S k := by
    unfold oldGrad
    linarith only [normDxSq_nonneg m (errT ex S k), normDxSq_nonneg m (errCa ex S k)]
  have hc : 0 ≤ j6BndCoef hyp reg ^ 2 / (2*η) := by positivity
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hc))

theorem abs_J6bnd_le_j2Lag (hyp : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm hyp tb E)
    (hdx : m.dx ≤ 1) {k : ℕ} (hk : k < m.N) (ih : IndHyp m pm ex S E k)
    (hinit : InitialMatch ex S) {η : ℝ} (hη : 0 < η) :
    |J6bnd m pm ex S k| ≤ η * Tdiss m ex S k +
      j6BndCoef hyp reg ^ 2 / (2*η) * (2 / j2VolCmin hyp * j2Lag (HmacroNext m pm ex S) k) := by
  have hb := layerInExpanded_of_main hyp tb ex S hrange hquad hE hc hdx hk.le (ih k le_rfl)
  have hg := oldGrad_le_j2Lag hyp tb ex S reg hrange hquad hE hc hdx hk.le ih hinit
  have hp : 0 ≤ j6BndCoef hyp reg ^ 2 / (2*η) := by positivity
  exact (abs_J6bnd_le_oldGrad hyp ex S reg hrange hk hb hη).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg hp))

end FVMNew.E2E
