import FVMNew.E2E.«09af_DwC2LocalConstruction»

/-! # Diffusivity commutator on the old layer

Take the two mean derivatives along the *spatial* edges. Their difference
multiplies the exact spatial gradient, and is proportional to the actual
errors at the edge's two nodes. No mesh-size forcing term is needed.
-/

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

private theorem water_strict_box (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {E : ℝ} (hE : 0 ≤ E) {k : ℕ} (hmain : MainH1Bound m pm ex S E k)
    (hcond : AprioriStepCond m pm hyp tb E) (hdx : m.dx < 1) (hk : k ≤ m.N)
    {i : ℕ} (hi : i ≤ m.M) :
    S.W k i ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) ∧
    ex.Wex k i ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) := by
  have he := (apriori_Linf_all hyp tb ex S hE hmain hcond).2.2 i hi
  have hs : Real.sqrt m.dx < 1 := by nlinarith [Real.sq_sqrt m.dx_pos.le]
  have hlt : hyp.delta * Real.sqrt m.dx < hyp.delta := by
    simpa using mul_lt_mul_of_pos_left hs hyp.delta_pos
  change |ex.Wex k i - S.W k i| ≤ hyp.delta * Real.sqrt m.dx at he
  have hx := hrange.W_mem k hk i hi
  have := abs_le.mp he
  exact ⟨⟨by linarith [hx.1, this.2], by linarith [hx.2, this.1]⟩,
    ⟨by linarith [hx.1, hyp.delta_pos], by linarith [hx.2, hyp.delta_pos]⟩⟩

/-- Edge estimate before applying either Sobolev or Young: the zeroth-order
factor consists of the two actual old-time nodal errors. -/
theorem abs_dxDiff_Dw_error_edge (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k i : ℕ}
    (hk : k ≤ m.N) (hi : i < m.M)
    (hbox : ∀ j ≤ m.M, S.W k j ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) ∧
      ex.Wex k j ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) :
    |dxDiff m.dx (fun j => dwN pm S.W k j - dwN pm ex.Wex k j) i| ≤
      dwMeanUpper hyp * |dxDiff m.dx (errW ex S k) i| +
      dwDerivLip hyp * (|errW ex S k (i+1)| + |errW ex S k i|) * reg.EW := by
  let a := dwMean pm (S.W k (i+1)) (S.W k i)
  let b := dwMean pm (ex.Wex k (i+1)) (ex.Wex k i)
  have h0 := hbox i hi.le
  have h1 := hbox (i+1) hi
  have hs := dwMean_mul_sub hyp (Set.Ioo_subset_Icc_self h1.1) (Set.Ioo_subset_Icc_self h0.1)
  have he := dwMean_mul_sub hyp (Set.Ioo_subset_Icc_self h1.2) (Set.Ioo_subset_Icc_self h0.2)
  have hid : dxDiff m.dx (fun j => dwN pm S.W k j - dwN pm ex.Wex k j) i =
      -(a * dxDiff m.dx (errW ex S k) i) + (a-b) * dxDiff m.dx (ex.Wex k) i := by
    unfold dxDiff dwN errW
    dsimp only [a,b]
    field_simp [ne_of_gt m.dx_pos]
    linarith only [hs, he]
  have hab : |a-b| ≤ dwDerivLip hyp * (|errW ex S k (i+1)| + |errW ex S k i|) := by
    dsimp only [a,b,errW]
    simpa only [abs_sub_comm (S.W k (i+1)) (ex.Wex k (i+1)), abs_sub_comm (S.W k i) (ex.Wex k i)] using
      dwMean_lipschitz_Ioo hyp h1.1 h0.1 h1.2 h0.2
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_dwMean_le hyp h1.1 h0.1) (abs_nonneg _))
    (mul_le_mul hab (reg.W_slope k hk i hi) (abs_nonneg _)
      (mul_nonneg (dwDerivLip_nonneg hyp) (add_nonneg (abs_nonneg _) (abs_nonneg _))))

/-- Three coefficient factors of (vapor gradient, water gradient, water value). -/
def j4DiffVapor (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  (pm.Da / pm.tau * hyp.epsSlope) * reg.ECa * (hyp.alphaCaMax / (1 - pm.eps0))
def j4DiffGrad (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  dwMeanUpper hyp * reg.EW
def j4DiffValue (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  2 * dwDerivLip hyp * reg.EW ^ 2

def j4DiffCoeff (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) (ε : ℝ) :=
  (j4DiffVapor hyp reg ^ 2 + j4DiffGrad hyp reg ^ 2) / (2*ε) +
    (j4DiffValue hyp reg ^ 2 / (2*ε)) * m.L * (1 + 1 / m.L)

theorem j4DiffCoeff_nonneg (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j4DiffCoeff hyp reg ε := by
  have := m.hL
  unfold j4DiffCoeff
  positivity

private theorem young_step (a b c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    c * a * |b| ≤ ε / 2 * b^2 + c^2 / (2*ε) * a^2 := by
  have hs := sq_nonneg (ε * |b| - c * a)
  rw [sub_sq, mul_pow, sq_abs] at hs
  field_simp [ne_of_gt hε]
  linarith only [hs]

/-- Old-layer-only closure of the actual tested diffusion term. -/
theorem abs_J4diff_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k) (hcond : AprioriStepCond m pm hyp tb E0)
    (hdxlt : m.dx < 1) (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    {ε : ℝ} (hε : 0 < ε) :
    |J4diff m pm ex S k| ≤ ε * Tdiss m ex S k + j4DiffCoeff hyp reg ε * normH1Sq m (errW ex S k) := by
  let e := errW ex S k
  let G := fun j => (|dxDiff m.dx e j| + |dxDiff m.dx e (j-1)|) / 2
  let H := normH1Sq m e
  let U := Real.sqrt ((1 + 1 / m.L) * H)
  let A := j4DiffVapor hyp reg
  let B := j4DiffGrad hyp reg
  let D := j4DiffValue hyp reg
  let V := dtErrCa m ex S k
  let W := dtErrW m ex S k
  let I := Finset.Icc 1 (m.M-1)
  have hU (j : ℕ) (hj : j ≤ m.M) : |e j| ≤ U := by
    have hs := linf_sq_of_normH1Sq_le m (v := e) le_rfl hj
    exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hs)
  have hK := dwDerivLip_nonneg hyp
  have hM := dwMeanUpper_nonneg hyp
  have hE := reg.EW_nonneg
  have hC := reg.ECa_nonneg
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hG (j : ℕ) : 0 ≤ G j := by dsimp [G]; positivity
  let Y := fun i => dwN pm S.W k i - dwN pm ex.Wex k i
  have hY (i : ℕ) (hi : i < m.M) : |dxDiff m.dx Y i| ≤ dwMeanUpper hyp * |dxDiff m.dx e i| +
      dwDerivLip hyp * (U + U) * reg.EW := by
    refine (abs_dxDiff_Dw_error_edge hyp ex S reg hk.le hi
      (fun _ hj => water_strict_box hyp tb ex S hrange hE0 hmain hcond hdxlt hk.le hj)).trans ?_
    gcongr <;> first | exact hU _ hi | exact hU _ hi.le
  have hrow (j : ℕ) (hj : j ∈ I) :
      |divX m.dx (fun i => DeltaDface m pm ex S k i) j * DeltaX m.dx (ex.Caex (k+1)) j *
          muC m pm S k j * V j + divX m.dx (fun i => DeltaDwFace m pm ex S k i) j *
          DeltaX m.dx (ex.Wex (k+1)) j * W j| ≤
        ε * (V j ^ 2 + W j ^ 2) + (A^2+B^2)/(2*ε) * G j ^ 2 + D^2/(2*ε) * U^2 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    have hM0 := m.hM
    have hm : j < m.M := by omega
    have hpm : j-1 < m.M := by omega
    have hdiv := divX_DeltaDface_eq_DeltaX_errW hyp ex S hrange hk.le hbox hj
    have hCa := abs_DeltaX_ex_Ca_le m pm ex reg hk hl hm
    have hWa := abs_DeltaX_ex_W_le m pm ex reg hk hl hm
    have hmu := abs_muC_le hyp S k j (hbox.T_low j hm.le) (hbox.T_high j hm.le)
      (hbox.Ca_low j hm.le) (hbox.Ca_high j hm.le) (hbox.W_low j hm.le) (hbox.W_high j hm.le)
    have hcv : 0 ≤ pm.Da / pm.tau * hyp.epsSlope := mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsSlope_nonneg
    have hDv : |divX m.dx (fun i => DeltaDface m pm ex S k i) j| ≤
        (pm.Da / pm.tau * hyp.epsSlope) * G j := by
      rw [hdiv, abs_mul, abs_of_nonneg hcv]
      exact mul_le_mul_of_nonneg_left (abs_DeltaX_le m e hl) hcv
    have hDw : |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j| ≤
        dwMeanUpper hyp * G j + dwDerivLip hyp * (U+U) * reg.EW := by
      rw [divX_DeltaDwFace_eq_DeltaX m pm ex S hj]
      refine (abs_DeltaX_le m Y hl).trans ?_
      dsimp only [G]
      linarith only [hY j hm, hY (j-1) hpm]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ (pm.Da / pm.tau * hyp.epsSlope * G j) * reg.ECa * (hyp.alphaCaMax / (1-pm.eps0)) * |V j| +
          (dwMeanUpper hyp * G j + dwDerivLip hyp * (U+U) * reg.EW) * reg.EW * |W j| := by
        gcongr
      _ = A * G j * |V j| + B * G j * |W j| + D * U * |W j| := by
        dsimp only [A,B,D,j4DiffVapor,j4DiffGrad,j4DiffValue]; ring
      _ ≤ _ := by
        have ha := young_step (G j) (V j) A hε
        have hb := young_step (G j) (W j) B hε
        have hd := young_step U (W j) D hε
        rw [add_div, add_mul]
        linarith [mul_nonneg hε.le (sq_nonneg (V j))]
  have hraw : |J4diff m pm ex S k| ≤ m.dx * ∑ j ∈ I,
      (ε * (V j^2 + W j^2) + ((A^2+B^2)/(2*ε)) * G j^2 + D^2/(2*ε) * U^2) := by
    unfold J4diff
    rw [abs_mul, abs_of_nonneg m.dx_pos.le]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow)) m.dx_pos.le
  have hnorm : m.dx * (∑ j ∈ I, V j^2) + m.dx * (∑ j ∈ I, W j^2) ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hrad := mul_nonneg (by positivity : 0 ≤ 2 / m.Rf^2) (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith only [dx_sum_Icc_sq_le_normL2Sq m V, dx_sum_Icc_sq_le_normL2Sq m W,
      normL2Sq_nonneg m (dtErrT m ex S k), hrad]
  have hgrad : m.dx * (∑ j ∈ I, G j^2) ≤ H := by
    refine (mul_le_mul_of_nonneg_left (sum_absEdgeAvg_sq_le_grad m (dxDiff m.dx e)) m.dx_pos.le).trans ?_
    have heq : m.dx * (∑ i ∈ Finset.range m.M, dxDiff m.dx e i ^ 2) = normDxSq m e := by
      simp [normDxSq, ipGrad, pow_two]
    rw [heq]; exact le_add_of_nonneg_left (normL2Sq_nonneg m e)
  have hL := m.hL
  have hH := normH1Sq_nonneg m e
  have hUsq : U^2 = (1+1/m.L)*H := Real.sq_sqrt (mul_nonneg (by positivity) hH)
  have hcard : m.dx * (I.card : ℝ) ≤ m.L := dx_card_Icc_le_L m
  let p := (A^2+B^2)/(2*ε)
  let q := D^2/(2*ε)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  change _ ≤ m.dx * ∑ j ∈ I, (ε * (V j^2 + W j^2) + p * G j^2 + q * U^2) at hraw
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hraw
  calc
    _ ≤ _ := hraw
    _ = ε * (m.dx * (∑ j ∈ I, V j^2) + m.dx * (∑ j ∈ I, W j^2)) +
        p * (m.dx * ∑ j ∈ I, G j^2) + (m.dx * (I.card : ℝ)) * (q * U^2) := by
      ring
    _ ≤ ε * Tdiss m ex S k + p * H + m.L * (q * U^2) := by gcongr
    _ = _ := by rw [hUsq]; dsimp only [j4DiffCoeff,p,q,A,B,D,H,e]; ring

end FVMNew.E2E
