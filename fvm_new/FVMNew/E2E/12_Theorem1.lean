import FVMNew.E2E.«07b_StepSolvability»
import FVMNew.E2E.«11_LocalActualGronwall»
import FVMNew.E2E.«11_MainH1Conversion»
import FVMNew.E2E.«11_PaperMesh»
import FVMNew.E2E.«12_Trajectory»

/-! # Theorem 1: end-to-end induction and error bounds

The macroscopic truncation interface is explicit (`TruncationHyp`) and the
exact samples satisfy the stated regularity, range and quadrature interfaces.
No future time layer, and no a priori bound at the unknown layer, is a premise
of the step construction. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}

/-- Final positive energy coefficient. The outer `max 1` only makes the
paper's positivity requirement explicit; the induction uses the same value. -/
def theorem1E (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) : ℝ :=
  max 1 (mainH1EStar h d (actualGronwallC h tb reg d) (c0E2E h))

theorem theorem1E_pos (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) :
    0 < theorem1E h tb reg d :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem theorem1E_ge_mainH1EStar (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) :
    mainH1EStar h d (actualGronwallC h tb reg d) (c0E2E h) ≤ theorem1E h tb reg d :=
  le_max_right _ _

/-- The spatial mesh parameter of the printed theorem. -/
def theorem1Kappa (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) : ℝ :=
  paperKappa h (theorem1E h tb reg d) (epsE2E h)

/-- The time cutoff of the printed theorem, including the actual solvability
and Gronwall thresholds. -/
def theorem1Dt0 (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) : ℝ :=
  paperDt0 h (epsE2E h) (actualM0 h tb reg d) (stepDtSol h reg)

theorem theorem1Kappa_pos (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) :
    0 < theorem1Kappa h tb reg d :=
  paperKappa_pos h _ (epsE2E_pos h)

theorem theorem1Dt0_pos (h : H1H2H3 m pm) (tb : TruncationBounds)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) :
    0 < theorem1Dt0 h tb reg d :=
  paperDt0_pos h (epsE2E_pos h) (stepDtSol_pos h reg)

/-- Increasing the energy coefficient can only weaken the right-hand side. -/
theorem mainH1Bound_mono {E E' : ℝ} (hEE : E ≤ E') {S : FourVarSolution m pm} {n : ℕ}
    (h : MainH1Bound m pm ex S E n) : MainH1Bound m pm ex S E' n := by
  unfold MainH1Bound mainRHS at *
  exact h.trans (mul_le_mul_of_nonneg_right hEE (sq_nonneg _))

/-- Monotonicity of the printed unweighted-radial-dissipation bound in `E`. -/
theorem PaperMainH1Bound_mono {E E' : ℝ} (hEE : E ≤ E') {S : FourVarSolution m pm} {n : ℕ}
    (h : PaperMainH1Bound m pm ex S E n) : PaperMainH1Bound m pm ex S E' n := by
  unfold PaperMainH1Bound mainRHS at *
  exact h.trans (mul_le_mul_of_nonneg_right hEE (sq_nonneg _))

/-- Pointwise form of the squared `L^infty` bound for one field. -/
theorem abs_le_mainH1_linf {E : ℝ} (hE : 0 ≤ E) {v : Grid}
    (hv : normH1Sq m v ≤ mainRHS m E) {j : ℕ} (hj : j ≤ m.M) :
    |v j| ≤ Real.sqrt ((1 + 1 / m.L) * E) * (m.dx ^ 2 + m.dt + m.dr ^ 2) := by
  have hL : 0 ≤ 1 / m.L := div_nonneg zero_le_one m.hL.le
  have hc : 0 ≤ 1 + 1 / m.L := by linarith
  have h := abs_le_sqrt_mul_of_sq_le hc (s0_nonneg m hE) (linf_sq_of_mainH1Sq_le m hE hv hj)
  calc
    |v j| ≤ Real.sqrt (1 + 1 / m.L) * s0 m E := h
    _ = Real.sqrt (1 + 1 / m.L) * (Real.sqrt E * (m.dx ^ 2 + m.dt + m.dr ^ 2)) := by rfl
    _ = Real.sqrt ((1 + 1 / m.L) * E) * (m.dx ^ 2 + m.dt + m.dr ^ 2) := by
      rw [← mul_assoc, ← Real.sqrt_mul hc E]

/-- One extension of a constructed prefix. The new layer is obtained from
the actual twelve-row scheme; the new error bound is proved from the already
available prefix box and the homogeneous-prefix Grönwall estimate. -/
theorem theorem1_step
    (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb)
    (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    (pc : PaperMeshConsequences h tb (theorem1E h tb reg d) (epsE2E h)
      (actualM0 h tb reg d) (stepDtSol h reg))
    {l : ℕ} {S : FourVarSolution m pm} (hl : l < m.N) (hi : InitialMatch ex S)
    (hS : IndHyp m pm ex S (theorem1E h tb reg d) l)
    (he : ∀ k < l, SchemeAt m pm S k) :
    ∃ x : StepNodes m, SchemeAt m pm (stepInstall S l x) l ∧
      MainH1Bound m pm ex (stepInstall S l x) (theorem1E h tb reg d) (l + 1) := by
  have hEpos : 0 < theorem1E h tb reg d := theorem1E_pos h tb reg d
  have hmesh : tb.cavg * m.dr ^ 2 ≤ h.deltaF := by
    have hh := pc.apriori.2
    change tb.cavg * m.dr ^ 2 ≤ h.deltaF / 2 at hh
    have hpos := h.deltaF_pos
    linarith
  obtain ⟨x, hx, _⟩ := step_existsUnique h tb reg S hr hq hEpos.le pc.apriori
    pc.dx_lt_one.le hl (hS l le_rfl) pc.solvability_small
  let S' : FourVarSolution m pm := stepInstall S l x
  have hscheme' : SchemeOnPrefix m pm S' l := by
    intro k hk
    by_cases hkl : k = l
    · subst k
      exact hx
    · exact (stepInstall_schemeAt_iff S l x (by omega)).mpr (he k (by omega))
  have hprev' : IndHyp m pm ex S' (theorem1E h tb reg d) l :=
    (stepInstall_indHyp_iff ex S l x (B := theorem1E h tb reg d) (n := l) le_rfl).mpr hS
  have hbox : LayerInExpanded m pm h S' l :=
    layerInExpanded_of_main h tb ex S' hr hq hEpos.le pc.apriori pc.dx_lt_one.le
      hl.le (hprev' l le_rfl)
  let p : LocalTestedPrefix h tb ex S' (theorem1E h tb reg d) l :=
    { scheme := hscheme'
      initial := (stepInstall_initialMatch_iff ex S l x).mpr hi
      ranges := hr
      quad := hq
      energy_nonneg := hEpos.le
      mesh := pc.apriori
      dx_le := pc.dx_lt_one.le
      time_lt := hl
      previous := hprev' }
  have hgr := p.actualGronwall reg d tr pc.dx_lt_one hmesh pc.j1_small pc.j5_small pc.gronwall_small
  have hconv := mainH1Bounds_of_gronwall h ex S' reg d hl hscheme' hbox (c0E2E_pos h) hgr
  exact ⟨x, hx, mainH1Bound_mono (theorem1E_ge_mainH1EStar h tb reg d) hconv.1⟩

/-- A complete discrete solution is constructed by prefix induction. -/
theorem theorem1_exists_trajectory
    (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb)
    (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    (pc : PaperMeshConsequences h tb (theorem1E h tb reg d) (epsE2E h)
      (actualM0 h tb reg d) (stepDtSol h reg)) :
    ∃ S : FourVarSolution m pm, InitialMatch ex S ∧ FourVarSchemeEqs m pm S ∧
      IndHyp m pm ex S (theorem1E h tb reg d) m.N := by
  refine trajectory_exists_of_step ex (theorem1E_pos h tb reg d).le ?_
  intro l hl S hi hS he
  exact theorem1_step h tb reg d tr hr hq pc hl hi hS he

/-- The printed unweighted-radial-dissipation form of the `H^1` bound. -/
theorem theorem1_paper_bound
    (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb)
    (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    (pc : PaperMeshConsequences h tb (theorem1E h tb reg d) (epsE2E h)
      (actualM0 h tb reg d) (stepDtSol h reg))
    {S : FourVarSolution m pm} (hi : InitialMatch ex S)
    (hs : FourVarSchemeEqs m pm S)
    (hI : IndHyp m pm ex S (theorem1E h tb reg d) m.N)
    {n : ℕ} (hn : n ≤ m.N) :
    PaperMainH1Bound m pm ex S (theorem1E h tb reg d) n := by
  have hEpos : 0 < theorem1E h tb reg d := theorem1E_pos h tb reg d
  by_cases hn0 : n = 0
  · subst n
    exact (mainH1Bounds_zero_of_initial ex S hi hEpos.le).2
  · let r := n - 1
    have hrN : r < m.N := by omega
    have hrn : r + 1 = n := by omega
    have hrows : SchemeOnPrefix m pm S r := by
      intro k hk
      exact (fourVarSchemeEqs_iff_forall_schemeAt S).mp hs k (by omega)
    have hprev : IndHyp m pm ex S (theorem1E h tb reg d) r := fun k hk => hI k (by omega)
    have hbox : LayerInExpanded m pm h S r :=
      layerInExpanded_of_main h tb ex S hr hq hEpos.le pc.apriori pc.dx_lt_one.le
        hrN.le (hI r (by omega))
    have hmesh : tb.cavg * m.dr ^ 2 ≤ h.deltaF := by
      have hh := pc.apriori.2
      change tb.cavg * m.dr ^ 2 ≤ h.deltaF / 2 at hh
      have hpos := h.deltaF_pos
      linarith
    let p : LocalTestedPrefix h tb ex S (theorem1E h tb reg d) r :=
      { scheme := hrows
        initial := hi
        ranges := hr
        quad := hq
        energy_nonneg := hEpos.le
        mesh := pc.apriori
        dx_le := pc.dx_lt_one.le
        time_lt := hrN
        previous := hprev }
    have hgr := p.actualGronwall reg d tr pc.dx_lt_one hmesh pc.j1_small pc.j5_small pc.gronwall_small
    have hconv := mainH1Bounds_of_gronwall h ex S reg d hrN hrows hbox (c0E2E_pos h) hgr
    have hp := PaperMainH1Bound_mono (theorem1E_ge_mainH1EStar h tb reg d) hconv.2
    simpa only [hrn] using hp

/-- **End-to-end conditional Theorem 1.** Under the paper's mesh restriction
with the explicit constants defined above and the stated exact-solution
regularity/truncation interfaces, the actual four-field scheme admits a
physical-node trajectory, is uniquely solvable from every constructed step,
and satisfies both printed energy estimates for all `0 ≤ n ≤ N`. -/
theorem theorem1_e2e
    (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb)
    (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    (Hmesh : PaperMesh h tb (theorem1Kappa h tb reg d) (theorem1Dt0 h tb reg d)) :
    let E := theorem1E h tb reg d
    ∃ S : FourVarSolution m pm,
      InitialMatch ex S ∧ FourVarSchemeEqs m pm S ∧
      (∀ l < m.N, ∃! x : StepNodes m, SchemeAt m pm (stepInstall S l x) l) ∧
      (∀ n ≤ m.N, MainH1Bound m pm ex S E n) ∧
      (∀ n ≤ m.N, PaperMainH1Bound m pm ex S E n) ∧
      (∀ n ≤ m.N, ∀ j ≤ m.M,
        |errT ex S n j| ≤ Real.sqrt ((1 + 1 / m.L) * E) * (m.dx ^ 2 + m.dt + m.dr ^ 2) ∧
        |errCa ex S n j| ≤ Real.sqrt ((1 + 1 / m.L) * E) * (m.dx ^ 2 + m.dt + m.dr ^ 2) ∧
        |errW ex S n j| ≤ Real.sqrt ((1 + 1 / m.L) * E) * (m.dx ^ 2 + m.dt + m.dr ^ 2)) := by
  let E := theorem1E h tb reg d
  have hEpos : 0 < E := theorem1E_pos h tb reg d
  have hpc : PaperMeshConsequences h tb E (epsE2E h)
      (actualM0 h tb reg d) (stepDtSol h reg) :=
    paperMesh_consequences h tb hEpos.le (epsE2E_pos h) Hmesh
  obtain ⟨S, hi, hs, hI⟩ := theorem1_exists_trajectory h tb reg d tr hr hq hpc
  refine ⟨S, hi, hs, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact step_existsUnique h tb reg S hr hq hEpos.le hpc.apriori hpc.dx_lt_one.le
      hl (hI l hl.le) hpc.solvability_small
  · intro n hn
    exact hI n hn
  · intro n hn
    exact theorem1_paper_bound h tb reg d tr hr hq hpc hi hs hI hn
  · intro n hn j hj
    have hm := hI n hn
    refine ⟨abs_le_mainH1_linf hEpos.le (MainH1Bound_errT ex S hm) hj,
      abs_le_mainH1_linf hEpos.le (MainH1Bound_errCa ex S hm) hj,
      abs_le_mainH1_linf hEpos.le (MainH1Bound_errW ex S hm) hj⟩

theorem theorem1_constants_pos
    (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) :
    0 < theorem1E h tb reg d ∧ 0 < theorem1Kappa h tb reg d ∧ 0 < theorem1Dt0 h tb reg d :=
  ⟨theorem1E_pos h tb reg d, theorem1Kappa_pos h tb reg d, theorem1Dt0_pos h tb reg d⟩

end FVMNew.E2E
