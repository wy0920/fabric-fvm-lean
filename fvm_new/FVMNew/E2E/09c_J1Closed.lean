import FVMNew.E2E.«08b_MasterAssembly»

/-! A closed per-step J1 ledger. The initial step has no fictitious previous
step. The small spatial mesh condition is sufficient for the tangent estimate
proved in 06a (the increment is bounded there by `2 δ √dx`). -/
noncomputable section
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}

def j1TanTime (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  m.L * ((hyp.Cg2 * (reg.ETt + reg.ECat)^2)^2 + 3 * (3*hyp.Cg2*(reg.ETt^2 + reg.ECat^2))^2)
def j1TanState (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  6 * (hyp.Cg3 * (reg.ETt + reg.ECat))^2
def j1TanLag (hyp : H1H2H3 m pm) : ℝ := 6 * (4 * hyp.Cg2 * deltaA m pm hyp)^2

def j1LagDiss (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  if k = 0 then 0 else Tdiss m ex S (k-1)

private theorem j1_energy_parts (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    0 ≤ E0 m ex S k ∧ normL2Sq m (errT ex S k) + normL2Sq m (errCa ex S k) ≤ E0 m ex S k ∧
    normL2Sq m (errW ex S k) ≤ E0 m ex S k := by
  have hT := normL2Sq_nonneg m (errT ex S k)
  have hC := normL2Sq_nonneg m (errCa ex S k)
  have hW := normL2Sq_nonneg m (errW ex S k)
  have he := normXRSq_nonneg m (fun j => errEta ex S k j)
  unfold E0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Initial matching at k=0, and a genuine estimate on the previous tested
step at k>0, are combined without assuming any bound at the new layer. -/
theorem normL2Sq_Rtan_le_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) (hmatch : InitialMatch ex S)
    {E : ℝ} {k : ℕ} (hk : k < m.N) (hE : 0 ≤ E)
    (hmain : MainH1Bound m pm ex S E k) (hprev : MainH1Bound m pm ex S E (k-1))
    (hcond : AprioriStepCond m pm hyp tb E) (hbox : LayerInExpanded m pm hyp S k)
    (hboxPrev : LayerInExpanded m pm hyp S (k-1)) :
    normL2Sq m (Rtan m pm ex S k) ≤ j1TanTime hyp reg * m.dt^2 + j1TanState hyp reg * E0 m ex S k
        + (j1TanLag hyp * m.dx) * j1LagDiss ex S k := by
  obtain ⟨he, he', _⟩ := j1_energy_parts ex S k
  have hB : 0 ≤ j1TanState hyp reg := by unfold j1TanState; positivity
  have hK : 0 ≤ j1TanLag hyp * m.dx := by unfold j1TanLag; positivity [m.dx_pos]
  have hL := m.hL.le
  by_cases hz : k = 0
  · subst k
    have h := normL2Sq_Rtan_zero_le hyp ex S hs reg hrange hmatch hbox
    simp only [j1LagDiss, ite_true, mul_zero, add_zero]
    have hc := mul_nonneg hB he
    unfold j1TanTime
    have hp := mul_nonneg (mul_nonneg hL (sq_nonneg (3*hyp.Cg2*(reg.ETt^2+reg.ECat^2)))) (sq_nonneg m.dt)
    linarith only [h, hc, hp]
  · have h := normL2Sq_Rtan_pos_le hyp tb ex S hs reg hrange hk (by omega) hE hmain hprev hcond hbox hboxPrev
    have hpart : normL2Sq m (dtErrT m ex S (k-1)) + normL2Sq m (dtErrCa m ex S (k-1)) ≤ Tdiss m ex S (k-1) := by
      have hw := normL2Sq_nonneg m (dtErrW m ex S (k-1))
      have hr := mul_nonneg (show 0 ≤ 2 / m.Rf^2 by positivity) (normXRSq_nonneg m (fun j => dtErrEta m ex S (k-1) j))
      unfold Tdiss
      linarith
    have hs1 := mul_le_mul_of_nonneg_left he' hB
    have hs2 := mul_le_mul_of_nonneg_left hpart hK
    simp only [j1LagDiss, ite_eq_right hz]
    unfold j1TanState at hs1 ⊢
    unfold j1TanLag at hs2 ⊢
    unfold j1TanTime
    have hp := mul_nonneg (mul_nonneg hL (sq_nonneg (hyp.Cg2 * (reg.ETt+reg.ECat)^2))) (sq_nonneg m.dt)
    linarith only [h, hp, hs1, hs2]

def j1WaterCoeff (hyp : H1H2H3 m pm) (d : ExactRadialPDEData m pm ex)
    (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  ((hyp.alphaTMax^2 + hyp.alphaCaMax^2) *
    (hyp.epsLip * (reg.ECradt + d.c4 * (m.Rf^2 + m.Te)) / (1-pm.eps0))^2 / (4*(ε/2)))

/-- Sum rather than max for a simple manifestly nonnegative constant. -/
def j1ClosedCoeff (hyp : H1H2H3 m pm) (d : ExactRadialPDEData m pm ex)
    (reg : ExactRegularity m pm ex) (ε : ℝ) : ℝ :=
  (ε/2 + 1/(4*(ε/2))) * m.L * d.c4^2 + (1/ε)*j1TanTime hyp reg +
    (1/ε)*j1TanState hyp reg + j1WaterCoeff hyp d reg ε

/-- Closed J1 estimate: only current state energy, consistency, and a small
multiple of current and (except k=0) preceding dissipation survive. -/
theorem abs_J1_le_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (d : ExactRadialPDEData m pm ex)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) (hmatch : InitialMatch ex S)
    {E ε : ℝ} {k : ℕ} (hk : k < m.N) (hE : 0 ≤ E) (hε : 0 < ε)
    (hmain : MainH1Bound m pm ex S E k) (hprev : MainH1Bound m pm ex S E (k-1))
    (hcond : AprioriStepCond m pm hyp tb E) (hbox : LayerInExpanded m pm hyp S k)
    (hboxPrev : LayerInExpanded m pm hyp S (k-1)) (hsmall : j1TanLag hyp * m.dx ≤ ε^2) :
    |J1 m pm ex S k| ≤ ε * (Tdiss m ex S k + j1LagDiss ex S k) +
      j1ClosedCoeff hyp d reg ε * (E0 m ex S k + (m.dr^2 + m.dt)^2) := by
  have hbase := abs_J1_le_of_radialPDE hyp ex d S hs reg hrange hk hbox (show 0 < ε/2 by positivity)
  have ht := normL2Sq_Rtan_le_closed hyp tb ex S hs reg hrange hmatch hk hE hmain hprev hcond hbox hboxPrev
  have hi : 0 ≤ 1/ε := by positivity
  have lag0 : 0 ≤ j1LagDiss ex S k := by unfold j1LagDiss; split <;> simp [Tdiss_nonneg]
  have hlag : 1/ε * ((j1TanLag hyp * m.dx) * j1LagDiss ex S k) ≤ ε * j1LagDiss ex S k := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ lag0
    calc (1/ε)*(j1TanLag hyp * m.dx) ≤ (1/ε)*ε^2 := mul_le_mul_of_nonneg_left hsmall hi
         _ = ε := by field_simp
  obtain ⟨he, _, hw⟩ := j1_energy_parts ex S k
  let H := (m.dr^2 + m.dt)^2
  have hd : m.dt^2 ≤ H := pow_le_pow_left₀ m.dt_pos.le (le_add_of_nonneg_left (sq_nonneg _)) 2
  have hH : 0 ≤ H := sq_nonneg _
  let a := (ε/2 + 1/(4*(ε/2))) * m.L * d.c4^2
  let b := (1/ε)*j1TanTime hyp reg
  let c := (1/ε)*j1TanState hyp reg
  let p := j1WaterCoeff hyp d reg ε
  have hL := m.hL
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b,j1TanTime]; positivity
  have hc : 0 ≤ c := by dsimp [c,j1TanState]; positivity
  have hp : 0 ≤ p := by dsimp [p,j1WaterCoeff]; positivity
  have h1 := mul_le_mul_of_nonneg_left (show H ≤ E0 m ex S k + H by linarith) ha
  have h2 := mul_le_mul_of_nonneg_left (show m.dt^2 ≤ E0 m ex S k + H by linarith) hb
  have h3 := mul_le_mul_of_nonneg_left (show E0 m ex S k ≤ E0 m ex S k + H by linarith) hc
  have h4 := mul_le_mul_of_nonneg_left (hw.trans (show E0 m ex S k ≤ E0 m ex S k + H by linarith)) hp
  have htan := mul_le_mul_of_nonneg_left ht hi
  change _ ≤ ε * _ + (a+b+c+p)*(E0 m ex S k + H)
  have hbase' : |J1 m pm ex S k| ≤ ε * Tdiss m ex S k + a*H + (1/ε)*normL2Sq m (Rtan m pm ex S k) + p * normL2Sq m (errW ex S k) := by
    convert hbase using 1
    dsimp only [a,H,p,j1WaterCoeff]
    ring
  dsimp only [b,c] at h2 h3 ⊢
  linarith only [hbase', htan, hlag, h1, h2, h3, h4]

/-- Exact lag shift used when summing the per-step estimate; the first
summand is zero, not another copy of `Tdiss 0`. -/
theorem sum_j1LagDiss (S : FourVarSolution m pm) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), j1LagDiss ex S k = ∑ k ∈ Finset.range n, Tdiss m ex S k := by
  rw [Finset.sum_range_succ']
  simp [j1LagDiss]

theorem j1ClosedCoeff_nonneg (hyp : H1H2H3 m pm) (d : ExactRadialPDEData m pm ex)
    (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j1ClosedCoeff hyp d reg ε := by
  unfold j1ClosedCoeff j1TanTime j1TanState j1WaterCoeff
  positivity [m.hL]

/-- The paper's `dx ≤ κ^(2/3)` covers the auxiliary tangent mesh condition
after decreasing the data-dependent constant `κ`, even when `j1TanLag = 0`. -/
def j1KappaCap (hyp : H1H2H3 m pm) (ε : ℝ) : ℝ :=
  (ε^2 / (1+j1TanLag hyp)) ^ (3/2 : ℝ)

theorem j1KappaCap_pos (hyp : H1H2H3 m pm) {ε : ℝ} (hε : 0 < ε) :
    0 < j1KappaCap hyp ε := by unfold j1KappaCap j1TanLag; positivity

theorem j1TanLag_small_of_kappa (hyp : H1H2H3 m pm) {ε κ : ℝ} (hκ : 0 ≤ κ)
    (hcap : κ ≤ j1KappaCap hyp ε) (hdx : m.dx ≤ κ^(2/3 : ℝ)) : j1TanLag hyp * m.dx ≤ ε^2 := by
  have hK : 0 ≤ j1TanLag hyp := by unfold j1TanLag; positivity
  have hden : 0 < 1+j1TanLag hyp := by linarith
  have hb : 0 ≤ ε^2 / (1+j1TanLag hyp) := by positivity
  have h := hdx.trans (Real.rpow_le_rpow hκ hcap (by norm_num : (0:ℝ) ≤ 2/3))
  unfold j1KappaCap at h
  rw [← Real.rpow_mul hb, show (3/2:ℝ)*(2/3)=1 by norm_num, Real.rpow_one] at h
  have hz := (le_div_iff₀ hden).mp h
  linarith [m.dx_pos]
end FVMNew.E2E
