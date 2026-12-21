import FVMNew.E2E.«09c_CleanJ4»

/-! # Error-proportional convection coefficient estimate

The numerical averages multiply *error gradients*, while the differences of
averages multiply *exact gradients*. Thus no numerical slope bootstrap is
needed. Trapezoidal endpoint weights are retained when summing over faces.
-/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

private def adj (v : Grid) (j : ℕ) := (v j ^ 2 + v (j+1) ^ 2) / 2
private theorem adj_nn (v : Grid) (j : ℕ) : 0 ≤ adj v j := by unfold adj; positivity
private theorem adj_sum (m : MeshSpec) (v : Grid) :
    m.dx * ∑ j ∈ Finset.range m.M, adj v j = normL2Sq m v := by
  have h := adj_sq_sum_eq m.M (by have := m.hM; omega) m.dx v
  rw [normL2Sq_eq_l2sq]
  simp only [adj, ← Finset.sum_div]
  linarith only [h]

/-- Old gradients and trapezoidal nodal errors that enter the Darcy flux. -/
def J4ConvOld (m : MeshSpec) {pm : PhysModel} (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :=
  normDxSq m (errT ex S k) + normDxSq m (errCa ex S k) + normL2Sq m (errT ex S k)
    + normL2Sq m (errCa ex S k) + normL2Sq m (errW ex S k)

private def old (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) :=
  dxDiff m.dx (errT ex S k) j ^ 2 + dxDiff m.dx (errCa ex S k) j ^ 2
    + adj (errT ex S k) j + adj (errCa ex S k) j + adj (errW ex S k) j
private def capT (h : H1H2H3 m pm) := |h.Tmin - deltaA m pm h| + |h.Tmax + deltaA m pm h|
private def capC (h : H1H2H3 m pm) := |h.Camin - deltaA m pm h| + |h.Camax + deltaA m pm h|
private def bCap (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (r : ExactRegularity m pm ex) :=
  h.epsMax * (|pm.Kx_mu * pm.Rv| * (capT h + capC h + r.ECa + r.ET)) +
    h.epsSlope * (|pm.Kx_mu * pm.Rv| * (capT h * r.ECa + capC h * r.ET))
private def fluxCap (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (r : ExactRegularity m pm ex) :=
  bCap h ex r * (|pm.Cva| * r.ET * |j3AT h| + r.ECa * |j3AC h|)
/-- Mesh-step-independent Young coefficient (no inverse mesh size). -/
def J4ConvCH (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (r : ExactRegularity m pm ex) (ε : ℝ) :=
  fluxCap h ex r ^ 2 / (4 * ε)

theorem J4ConvCH_nonneg (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (r : ExactRegularity m pm ex)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ J4ConvCH h ex r ε := by unfold J4ConvCH; positivity

private theorem cap_avg {f : Grid} {l u : ℝ} {j : ℕ} (hl : l ≤ f j) (hu : f j ≤ u)
    (hl' : l ≤ f (j+1)) (hu' : f (j+1) ≤ u) : |avg f j| ≤ |l| + |u| := by
  unfold avg
  rw [abs_le]
  constructor <;> linarith [neg_abs_le l, le_abs_self u, abs_nonneg l, abs_nonneg u]

private theorem prodBound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
private theorem addBound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)
private theorem rootBound {a E : ℝ} (h : a^2 ≤ E) : |a| ≤ Real.sqrt E := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h

private theorem bBound (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (r : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex) {k j : ℕ} (hk : k ≤ m.N)
    (box : LayerInExpanded m pm h S k) (hj : j < m.M) :
    |DeltaBcoef m pm ex S k j| ≤ bCap h ex r * Real.sqrt (old ex S k j) := by
  let R := Real.sqrt (old ex S k j)
  have ht := adj_nn (errT ex S k) j
  have hc := adj_nn (errCa ex S k) j
  have hw := adj_nn (errW ex S k) j
  have hdt := sq_nonneg (dxDiff m.dx (errT ex S k) j)
  have hdc := sq_nonneg (dxDiff m.dx (errCa ex S k) j)
  have et : |dxDiff m.dx (errT ex S k) j| ≤ R := rootBound (by unfold old; linarith)
  have ec : |dxDiff m.dx (errCa ex S k) j| ≤ R := rootBound (by unfold old; linarith)
  have avgErr (v : Grid) (hv : adj v j ≤ old ex S k j) : |avg v j| ≤ R :=
    rootBound ((sq_avg_le v j).trans hv)
  have at' := avgErr (errT ex S k) (by unfold old; linarith)
  have ac := avgErr (errCa ex S k) (by unfold old; linarith)
  have aw := avgErr (errW ex S k) (by unfold old; linarith)
  have h0 := hj.le
  have h1 := Nat.succ_le_of_lt hj
  have st : |avg (S.T k) j| ≤ capT h := cap_avg (box.T_low j h0) (box.T_high j h0)
    (box.T_low _ h1) (box.T_high _ h1)
  have sc : |avg (S.Ca k) j| ≤ capC h := cap_avg (box.Ca_low j h0) (box.Ca_high j h0)
    (box.Ca_low _ h1) (box.Ca_high _ h1)
  have hd : 0 < deltaA m pm h := h.delta_pos
  have xt : |avg (ex.Tex k) j| ≤ capT h := by
    apply cap_avg <;> linarith [(hr.T_mem k hk j h0).1, (hr.T_mem k hk j h0).2,
      (hr.T_mem k hk _ h1).1, (hr.T_mem k hk _ h1).2, h.delta_pos]
  have xc : |avg (ex.Caex k) j| ≤ capC h := by
    apply cap_avg <;> linarith [(hr.Ca_mem k hk j h0).1, (hr.Ca_mem k hk j h0).2,
      (hr.Ca_mem k hk _ h1).1, (hr.Ca_mem k hk _ h1).2, h.delta_pos]
  have gt := r.T_slope k hk j hj
  have gc := r.Ca_slope k hk j hj
  have eProd : uDisc m pm ex.Tex ex.Caex k j = -(pm.Kx_mu * pm.Rv) *
      (avg (ex.Tex k) j * dxDiff m.dx (ex.Caex k) j + avg (ex.Caex k) j * dxDiff m.dx (ex.Tex k) j) := by
    unfold uDisc; rw [dxDiff_mul_eq]
  have eu : |uDisc m pm ex.Tex ex.Caex k j| ≤ |pm.Kx_mu * pm.Rv| * (capT h * r.ECa + capC h * r.ET) := by
    rw [eProd, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (addBound (prodBound xt gc) (prodBound xc gt)) (abs_nonneg _)
  have dProd : uDisc m pm S.T S.Ca k j - uDisc m pm ex.Tex ex.Caex k j = (pm.Kx_mu * pm.Rv) *
      (avg (S.T k) j * dxDiff m.dx (errCa ex S k) j + avg (S.Ca k) j * dxDiff m.dx (errT ex S k) j
        + avg (errT ex S k) j * dxDiff m.dx (ex.Caex k) j + avg (errCa ex S k) j * dxDiff m.dx (ex.Tex k) j) := by
    unfold uDisc dxDiff avg errT errCa; dsimp only; ring
  have du : |uDisc m pm S.T S.Ca k j - uDisc m pm ex.Tex ex.Caex k j| ≤
      (|pm.Kx_mu * pm.Rv| * (capT h + capC h + r.ECa + r.ET)) * R := by
    rw [dProd, abs_mul]
    have q := addBound (addBound (addBound (prodBound st ec) (prodBound sc et)) (prodBound at' gc)) (prodBound ac gt)
    exact (mul_le_mul_of_nonneg_left q (abs_nonneg _)).trans (le_of_eq (by ring))
  have de : epsFace pm S.W k j - epsFace pm ex.Wex k j = h.epsSlope * avg (errW ex S k) j := by
    have p := epsN_sub_ex_eq h ex S hr hk box h0
    have q := epsN_sub_ex_eq h ex S hr hk box h1
    unfold epsFace avg; dsimp only; linarith only [p,q]
  have de' : |epsFace pm S.W k j - epsFace pm ex.Wex k j| ≤ h.epsSlope * R := by
    rw [de, abs_mul, abs_of_nonneg h.epsSlope_nonneg]; exact mul_le_mul_of_nonneg_left aw h.epsSlope_nonneg
  have por : |epsFace pm S.W k j| ≤ h.epsMax := by
    have p := abs_epsN_le h S k j (box.W_low _ h0) (box.W_high _ h0)
    have q := abs_epsN_le h S k (j+1) (box.W_low _ h1) (box.W_high _ h1)
    apply (abs_avg_le _ _).trans; linarith
  have dB : DeltaBcoef m pm ex S k j = - (epsFace pm S.W k j * (uDisc m pm S.T S.Ca k j - uDisc m pm ex.Tex ex.Caex k j)
      + (epsFace pm S.W k j - epsFace pm ex.Wex k j) * uDisc m pm ex.Tex ex.Caex k j) := by
    unfold DeltaBcoef BcoefEx Bcoef; ring
  rw [dB, abs_neg]
  exact (addBound (prodBound por du) (prodBound de' eu)).trans (le_of_eq (by unfold bCap; dsimp only [R]; ring))

private def timeFace (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) :=
  adj (dtErrT m ex S k) j + adj (dtErrCa m ex S k) j

private theorem weightedRoot {a c p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : a ^ 2 ≤ c ^ 2 * p) : |a| ≤ |c| * Real.sqrt (p + q) := by
  have hs := Real.sq_sqrt (add_nonneg hp hq)
  have hb : 0 ≤ |c| * Real.sqrt (p + q) := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hb).mp
  rw [sq_abs, mul_pow, sq_abs, hs]
  nlinarith only [h, mul_nonneg (sq_nonneg c) hq]

private theorem youngRoot {a o t ε : ℝ} (ho : 0 ≤ o) (ht : 0 ≤ t) (he : 0 < ε) :
    a * Real.sqrt o * Real.sqrt t ≤ ε * t + a ^ 2 / (4 * ε) * o := by
  apply sub_nonneg.mp
  calc 0 ≤ (2 * ε * Real.sqrt t - a * Real.sqrt o)^2 / (4*ε) := by positivity
       _ = _ := by
         field_simp
         ring_nf
         rw [Real.sq_sqrt ht, Real.sq_sqrt ho]

/-- Closed estimate on the original convection term, valid also for `k+1=N`.
Only the numerical ranges at `k` are used. -/
theorem abs_J4conv_closed (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (r : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex) {k : ℕ} (hk : k < m.N)
    (box : LayerInExpanded m pm h S k)
    (hx : ∀ j ≤ m.M, 0 ≤ (j : ℝ)*m.dx ∧ (j : ℝ)*m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ)*m.dt) (htTe : (k : ℝ)*m.dt ≤ m.Te) {ε : ℝ} (he : 0 < ε) :
    |J4conv m pm ex S k| ≤ ε * Tdiss m ex S k + J4ConvCH h ex r ε * J4ConvOld m ex S k := by
  let f : ℕ → ℝ := fun j => DeltaAcoef m pm ex S k j * dxDiff m.dx (ex.Tex (k+1)) j *
      avg (fun i => muT m pm S k i * dtErrT m ex S k i) j + DeltaBcoef m pm ex S k j *
      dxDiff m.dx (ex.Caex (k+1)) j * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j
  have hf (j : ℕ) (hj : j < m.M) : |f j| ≤ ε * timeFace ex S k j + J4ConvCH h ex r ε * old ex S k j := by
    have hb := bBound h ex S r hr hk.le box hj
    have haEq : DeltaAcoef m pm ex S k j = pm.Cva * DeltaBcoef m pm ex S k j := by
      unfold DeltaAcoef AcoefEx Acoef DeltaBcoef BcoefEx Bcoef; ring
    have ha := prodBound (le_refl |pm.Cva|) hb
    rw [← haEq] at ha
    have t := avg_muT_dtErrT_sq_le h ex S k j box hj hx ht htTe
    have c := avg_muC_dtErrCa_sq_le h ex S k j box hj
    have htj := adj_nn (dtErrT m ex S k) j
    have hcj := adj_nn (dtErrCa m ex S k) j
    have ut := weightedRoot (c := j3AT h) htj hcj (by simpa only [adj,j3AT,mul_div_assoc] using t)
    have uc := weightedRoot (c := j3AC h) hcj htj (by simpa only [adj,j3AC,mul_div_assoc] using c)
    rw [add_comm (adj (dtErrCa m ex S k) j)] at uc
    have p := addBound (prodBound (prodBound ha (r.T_slope (k+1) hk j hj)) ut)
      (prodBound (prodBound hb (r.Ca_slope (k+1) hk j hj)) uc)
    have ho : 0 ≤ old ex S k j := by
      unfold old
      linarith only [adj_nn (errT ex S k) j, adj_nn (errCa ex S k) j, adj_nn (errW ex S k) j,
        sq_nonneg (dxDiff m.dx (errT ex S k) j), sq_nonneg (dxDiff m.dx (errCa ex S k) j)]
    have pf : |f j| ≤ fluxCap h ex r * Real.sqrt (old ex S k j) * Real.sqrt (timeFace ex S k j) := by
      refine p.trans (le_of_eq ?_)
      unfold fluxCap timeFace
      ring
    refine pf.trans ?_
    exact youngRoot ho (add_nonneg htj hcj) he
  have oldEq : m.dx * (∑ j ∈ Finset.range m.M, old ex S k j) = J4ConvOld m ex S k := by
    simp only [old,J4ConvOld,Finset.sum_add_distrib,mul_add,adj_sum,normDxSq,ipGrad,pow_two]
  have td : m.dx * (∑ j ∈ Finset.range m.M, timeFace ex S k j) ≤ Tdiss m ex S k := by
    simp only [timeFace, Finset.sum_add_distrib, mul_add, adj_sum, Tdiss]
    have hw := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr' := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hp : 0 ≤ 2 / m.Rf^2 := by positivity
    linarith [mul_nonneg hp hr']
  change |m.dx * (∑ j ∈ Finset.range m.M, f j)| ≤ _
  rw [abs_mul, abs_of_pos m.dx_pos]
  have hsum := (Finset.abs_sum_le_sum_abs f (Finset.range m.M)).trans
    (Finset.sum_le_sum (fun j hj => hf j (Finset.mem_range.mp hj)))
  refine (mul_le_mul_of_nonneg_left hsum m.dx_pos.le).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  rw [mul_left_comm m.dx ε, mul_left_comm m.dx (J4ConvCH h ex r ε), oldEq]
  exact add_le_add (mul_le_mul_of_nonneg_left td he.le) le_rfl

end FVMNew.E2E
