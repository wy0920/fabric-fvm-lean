import FVMNew.E2E.«07b_StepRHS»

/-! Prefix induction for a four-field discrete trajectory. The input to each
extension is only the already constructed prefix; no future equations, or
estimates on the proposed new layer, are assumed as part of its input. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Installing layer `l+1` does not change initial matching. -/
theorem stepInstall_initialMatch_iff (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m) :
    InitialMatch ex (stepInstall S l x) ↔ InitialMatch ex S := by simp [InitialMatch, stepInstall]

/-- A bound through layer `l` is unchanged by installing layer `l+1`. -/
theorem stepInstall_mainH1Bound_iff (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m)
    {B : ℝ} {n : ℕ} (hn : n ≤ l) : MainH1Bound m pm ex (stepInstall S l x) B n ↔ MainH1Bound m pm ex S B n := by
  have hn' : n ≠ l+1 := by omega
  have hs : (∑ k ∈ Finset.range n, (Tdiss m ex (stepInstall S l x) k + normL2Sq m (fun j => qEta m pm ex (stepInstall S l x) k j))) =
      ∑ k ∈ Finset.range n, (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply Finset.sum_congr rfl; intro k hk; have := Finset.mem_range.mp hk
    have h0 : k ≠ l+1 := by omega
    have h1 : k+1 ≠ l+1 := by omega
    have ht : dtErrT m ex (stepInstall S l x) k = dtErrT m ex S k := by funext j; simp only [dtErrT, errT, stepInstall, ite_eq_right h0, ite_eq_right h1]
    have hc : dtErrCa m ex (stepInstall S l x) k = dtErrCa m ex S k := by funext j; simp only [dtErrCa, errCa, stepInstall, ite_eq_right h0, ite_eq_right h1]
    have hw : dtErrW m ex (stepInstall S l x) k = dtErrW m ex S k := by funext j; simp only [dtErrW, errW, stepInstall, ite_eq_right h0, ite_eq_right h1]
    have hf : dtErrEta m ex (stepInstall S l x) k = dtErrEta m ex S k := by funext j i; simp only [dtErrEta, errEta, stepInstall, ite_eq_right h0, ite_eq_right h1]
    unfold Tdiss; rw [ht, hc, hw, hf]; simp only [qEta, qHat, stepInstall, ite_eq_right h0, ite_eq_right h1]
  have ht : errT ex (stepInstall S l x) n = errT ex S n := by funext j; simp only [errT, stepInstall, ite_eq_right hn']
  have hc : errCa ex (stepInstall S l x) n = errCa ex S n := by funext j; simp only [errCa, stepInstall, ite_eq_right hn']
  have hw : errW ex (stepInstall S l x) n = errW ex S n := by funext j; simp only [errW, stepInstall, ite_eq_right hn']
  have hf : errEta ex (stepInstall S l x) n = errEta ex S n := by funext j i; simp only [errEta, stepInstall, ite_eq_right hn']
  unfold MainH1Bound; rw [hs, ht, hc, hw, hf]

/-- The induction hypothesis through `l` is unchanged by installing layer `l+1`. -/
theorem stepInstall_indHyp_iff (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m)
    {B : ℝ} {n : ℕ} (hn : n ≤ l) : IndHyp m pm ex (stepInstall S l x) B n ↔ IndHyp m pm ex S B n := by
  constructor
  · intro h k hk; exact (stepInstall_mainH1Bound_iff ex S l x (hk.trans hn)).mp (h k hk)
  · intro h k hk; exact (stepInstall_mainH1Bound_iff ex S l x (hk.trans hn)).mpr (h k hk)

local macro "prefix_rows" : tactic => `(tactic|
  simp only [StepActual.energy_interior,StepActual.vapor_interior,StepActual.free_interior,StepActual.energy_left,StepActual.energy_right,
    StepActual.vapor_left,StepActual.vapor_right,StepActual.free_left,StepActual.free_right,StepActual.radial_center,StepActual.radial_interior,StepActual.radial_surface,
    stepInstall,dtDiff,gamLin,gamS,qHat,gamN,dTGamN,HGamN,cvN,cfAvg,Acoef,Bcoef,epsFace,uDisc,keFace,keN,Dface,Dnode,dwFace,dwN,rhoSN,epsN, *])

/-- Earlier scheme rows are independent of the proposed layer `l+1`. -/
theorem stepInstall_schemeAt_iff (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m) {k : ℕ} (hk : k < l) :
    SchemeAt m pm (stepInstall S l x) k ↔ SchemeAt m pm S k := by
  have h0 : k ≠ l+1 := by omega
  have h1 : k+1 ≠ l+1 := by omega
  constructor <;> intro h <;>
    (constructor
     · have hh := h.energy_interior
       revert hh
       prefix_rows
       exact id
     · have hh := h.vapor_interior
       revert hh
       prefix_rows
       exact id
     · have hh := h.free_interior
       revert hh
       prefix_rows
       exact id
     · have hh := h.energy_left
       revert hh
       prefix_rows
       exact id
     · have hh := h.energy_right
       revert hh
       prefix_rows
       exact id
     · have hh := h.vapor_left
       revert hh
       prefix_rows
       exact id
     · have hh := h.vapor_right
       revert hh
       prefix_rows
       exact id
     · have hh := h.free_left
       revert hh
       prefix_rows
       exact id
     · have hh := h.free_right
       revert hh
       prefix_rows
       exact id
     · have hh := h.radial_center
       revert hh
       prefix_rows
       exact id
     · have hh := h.radial_interior
       revert hh
       prefix_rows
       exact id
     · have hh := h.radial_surface
       revert hh
       prefix_rows
       exact id)

/-- A finite-horizon induction with a freely chosen matching seed. No equations
are imposed on a time level before its update has been installed. -/
theorem trajectory_exists_of_seed_step (ex : ExactSolutionData m pm) {B : ℝ}
    (seed : FourVarSolution m pm) (ini : InitialMatch ex seed) (base : MainH1Bound m pm ex seed B 0)
    (step : ∀ l < m.N, ∀ S : FourVarSolution m pm, InitialMatch ex S → IndHyp m pm ex S B l →
      (∀ k < l, SchemeAt m pm S k) → ∃ x : StepNodes m, SchemeAt m pm (stepInstall S l x) l ∧ MainH1Bound m pm ex (stepInstall S l x) B (l+1)) :
    ∃ S : FourVarSolution m pm, InitialMatch ex S ∧ FourVarSchemeEqs m pm S ∧ IndHyp m pm ex S B m.N := by
  have assemble : ∀ l ≤ m.N, ∃ S : FourVarSolution m pm, InitialMatch ex S ∧ IndHyp m pm ex S B l ∧ ∀ k < l, SchemeAt m pm S k := by
    intro l; induction l with
    | zero => intro _; exact ⟨seed, ini, fun n hn => by simpa [show n=0 by omega] using base, fun k hk => by omega⟩
    | succ l ih =>
      intro hl; obtain ⟨S, h0, hB, he⟩ := ih (by omega)
      obtain ⟨x,hx,h1⟩ := step l (by omega) S h0 hB he
      refine ⟨stepInstall S l x, (stepInstall_initialMatch_iff ex S l x).mpr h0, ?_, ?_⟩
      · intro n hn; by_cases h : n = l+1
        · simpa [h] using h1
        · exact (stepInstall_mainH1Bound_iff ex S l x (by omega : n ≤ l)).mpr (hB n (by omega))
      · intro k hk; by_cases h : k = l
        · simpa [h] using hx
        · exact (stepInstall_schemeAt_iff S l x (by omega : k < l)).mpr (he k (by omega))
  obtain ⟨S, h0, hB, he⟩ := assemble m.N le_rfl
  exact ⟨S, h0, (fourVarSchemeEqs_iff_forall_schemeAt S).mpr he, hB⟩

/-- A matching seed always exists: use the initial samples, ignoring all later
exact layers. This seed incurs no initial error in any of the four fields. -/
theorem trajectory_exists_of_step (ex : ExactSolutionData m pm) {B : ℝ} (hB : 0 ≤ B)
    (step : ∀ l < m.N, ∀ S : FourVarSolution m pm, InitialMatch ex S → IndHyp m pm ex S B l →
      (∀ k < l, SchemeAt m pm S k) → ∃ x : StepNodes m, SchemeAt m pm (stepInstall S l x) l ∧ MainH1Bound m pm ex (stepInstall S l x) B (l+1)) :
    ∃ S : FourVarSolution m pm, InitialMatch ex S ∧ FourVarSchemeEqs m pm S ∧ IndHyp m pm ex S B m.N := by
  let seed : FourVarSolution m pm := ⟨fun _ => ex.Tex 0, fun _ => ex.Caex 0, fun _ => ex.Wex 0, fun _ => ex.Cfex 0⟩
  apply trajectory_exists_of_seed_step ex seed (by simp [InitialMatch,seed]) _ step
  simp [MainH1Bound, normH1Sq, normDxSq, normL2Sq, normXRSq, normDrXRSq, normDrRadSq, normRadSq, FVM.ip, FVM.ipGrad, errT, errCa, errW, errEta, seed, FVM.dxDiff, FVM.radDiff, mainRHS, mul_nonneg hB (sq_nonneg _)]

end FVMNew.E2E
