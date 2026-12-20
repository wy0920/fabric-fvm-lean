import FVMNew.E2E.«08a_SBPAndEnergy»

set_option maxHeartbeats 1000000

/-!
# E2E master tested inequality: assembly interface

This file begins the post-audit rebuild of the master assembly.  The
`J5` contribution is written directly in the E2E variables, with no
legacy `Params` or extra unknown functions.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Macroscopic weighted surface-flux term in `J1`. -/
def J1flux (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr)

/-- Radial truncation-residual part of `J1`, including the centre equation. -/
def J1rad (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (2 / m.Rf ^ 2) * m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (e2eRadW m 0 * R4exCenter m pm ex k j * dtErrEta m ex S k j 0
      + ∑ i ∈ Finset.Icc 1 (m.Mr - 1),
          e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)

/-- Sampled exact-minus-discrete surface sorption rate entering `J1`.
The exact side is the sampled `qHat` data, not a separately declared
continuous `Γ_s(t)` field; any identification with the paper's continuous
surface flux still has to be checked in the analytic bridge. -/
def gamSErr (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  gamS m pm ex.Wex ex.Cfex k j - gamS m pm S.W S.Cfp k j

/-- Surface-sorption/phase-change part of `J1`. -/
def J1gam (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * ((pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * muT m pm S k j
          * dtErrT m ex S k j
        - muC m pm S k j * dtErrCa m ex S k j)
      * gamSErr m pm ex S k j)

/-- `J_1^k` of `eq:master_tested`, in E2E notation. -/
def J1 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J1flux m pm ex S k + J1rad m pm ex S k + J1gam m pm ex S k

theorem J1_eq_components (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J1 m pm ex S k = J1flux m pm ex S k + J1rad m pm ex S k + J1gam m pm ex S k :=
  rfl

/-- Tangent phase-change error of `eq:Gce_err_def`.  It is the exact-sample
linearization residual, not the difference between two numerical
linearizations. -/
def gamResidual (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  (gamN pm ex.Tex ex.Caex ex.Wex k j - gamN pm S.T S.Ca S.W k j)
    + m.dt * dTGamN pm S.T S.Ca S.W k j * dtErrT m ex S k j
    + m.dt * HGamN pm S.T S.Ca S.W k j * dtErrCa m ex S k j
    + (dTGamN pm ex.Tex ex.Caex ex.Wex k j
        - dTGamN pm S.T S.Ca S.W k j)
      * (ex.Tex (k + 1) j - ex.Tex k j)
    + (HGamN pm ex.Tex ex.Caex ex.Wex k j
        - HGamN pm S.T S.Ca S.W k j)
      * (ex.Caex (k + 1) j - ex.Caex k j)

/-- Tangent-linearization part of `J5`. -/
def J5tan (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (gamResidual m pm ex S k j
        * (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
              * muT m pm S k j * dtErrT m ex S k j
          - muC m pm S k j * dtErrCa m ex S k j
          + dtErrW m ex S k j))

/-- Lagged-coefficient part of `J5`. -/
def J5lag (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * ((cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
          * dtDiff m.dt ex.Tex k j * muT m pm S k j * dtErrT m ex S k j
        + (epsN pm S.W k j - epsN pm ex.Wex k j)
          * dtDiff m.dt ex.Caex k j * muC m pm S k j * dtErrCa m ex S k j
        + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
          * dtDiff m.dt ex.Wex k j * dtErrW m ex S k j)

/-- Interior truncation-residual part of `J5` (no trapezoid at interior nodes). -/
def J5res (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1),
    (R1ex m pm ex k j * muT m pm S k j * dtErrT m ex S k j
      + R2ex m pm ex k j * muC m pm S k j * dtErrCa m ex S k j
      + R3ex m pm ex k j * dtErrW m ex S k j)

/-- `J_5^k` of `eq:master_tested`, in E2E notation. -/
def J5 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J5tan m pm ex S k + J5lag m pm ex S k + J5res m pm ex S k

theorem J5_eq_components (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J5 m pm ex S k = J5tan m pm ex S k + J5lag m pm ex S k + J5res m pm ex S k :=
  rfl

/-! ## Weighted interior error equations -/

/-- Weighted interior temperature storage identity. -/
theorem weighted_energy_interior_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * muT m pm S k j * dtErrT m ex S k j
        * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
            + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                * dtDiff m.dt ex.Tex k j
            + R1ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (muT m pm S k j * dtErrT m ex S k j
              * (cvN m pm S.W S.Cfp k j * dtErrT m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * muT m pm S k j * dtErrT m ex S k j
          * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
              - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
              + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                  * dtDiff m.dt ex.Tex k j
              + R1ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [energy_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

/-- Weighted interior vapor storage identity. -/
theorem weighted_vapor_interior_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * muC m pm S k j * dtErrCa m ex S k j
        * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
            + (epsN pm S.W k j - epsN pm ex.Wex k j)
                * dtDiff m.dt ex.Caex k j
            + R2ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (muC m pm S k j * dtErrCa m ex S k j
              * (epsN pm S.W k j * dtErrCa m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * muC m pm S k j * dtErrCa m ex S k j
          * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
              - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
              + (epsN pm S.W k j - epsN pm ex.Wex k j)
                  * dtDiff m.dt ex.Caex k j
              + R2ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [vapor_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

/-- Weighted interior free-water storage identity. -/
theorem weighted_water_interior_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * dtErrW m ex S k j
        * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
            - rhsWInt m pm S.T S.Ca S.W k j
            + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                * dtDiff m.dt ex.Wex k j
            + R3ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (dtErrW m ex S k j
              * (rhoSN pm S.W k j * dtErrW m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * dtErrW m ex S k j
          * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
              - rhsWInt m pm S.T S.Ca S.W k j
              + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                  * dtDiff m.dt ex.Wex k j
              + R3ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [free_water_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

/-! ## Weighted boundary error equations -/

theorem weighted_energy_left_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0
        * (dtErrT m ex S k 0) ^ 2)
      = m.dx / 2 * muT m pm S k 0 * dtErrT m ex S k 0
        * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                * dtDiff m.dt ex.Tex k 0
            + R1Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0 * x)
    (energy_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0
        * (dtErrT m ex S k 0) ^ 2)
        = (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0
            * (cvN m pm S.W S.Cfp k 0 * dtErrT m ex S k 0) := by ring
    _ = (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0
          * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
              + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                  * dtDiff m.dt ex.Tex k 0
              + R1Lex m pm ex k) := h

theorem weighted_energy_right_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M
        * (dtErrT m ex S k m.M) ^ 2)
      = m.dx / 2 * muT m pm S k m.M * dtErrT m ex S k m.M
        * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTRight m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                * dtDiff m.dt ex.Tex k m.M
            + R1Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M * x)
    (energy_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M
        * (dtErrT m ex S k m.M) ^ 2)
        = (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M
            * (cvN m pm S.W S.Cfp k m.M * dtErrT m ex S k m.M) := by ring
    _ = (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M
          * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsTRight m pm S.T S.Ca S.W S.Cfp k
              + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                  * dtDiff m.dt ex.Tex k m.M
              + R1Rex m pm ex k) := h

theorem weighted_vapor_left_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (epsN pm S.W k 0 * muC m pm S k 0
        * (dtErrCa m ex S k 0) ^ 2)
      = m.dx / 2 * muC m pm S k 0 * dtErrCa m ex S k 0
        * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                * dtDiff m.dt ex.Caex k 0
            + R2Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0 * x)
    (vapor_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (epsN pm S.W k 0 * muC m pm S k 0
        * (dtErrCa m ex S k 0) ^ 2)
        = (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0
            * (epsN pm S.W k 0 * dtErrCa m ex S k 0) := by ring
    _ = (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0
          * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
              + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                  * dtDiff m.dt ex.Caex k 0
              + R2Lex m pm ex k) := h

theorem weighted_vapor_right_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (epsN pm S.W k m.M * muC m pm S k m.M
        * (dtErrCa m ex S k m.M) ^ 2)
      = m.dx / 2 * muC m pm S k m.M * dtErrCa m ex S k m.M
        * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Caex k m.M
            + R2Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M * x)
    (vapor_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (epsN pm S.W k m.M * muC m pm S k m.M
        * (dtErrCa m ex S k m.M) ^ 2)
        = (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M
            * (epsN pm S.W k m.M * dtErrCa m ex S k m.M) := by ring
    _ = (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M
          * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
              + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                  * dtDiff m.dt ex.Caex k m.M
              + R2Rex m pm ex k) := h

theorem weighted_water_left_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2)
      = m.dx / 2 * dtErrW m ex S k 0
        * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
            - rhsWLeft m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                * dtDiff m.dt ex.Wex k 0
            + R3Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * dtErrW m ex S k 0 * x)
    (free_water_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2)
        = (m.dx / 2) * dtErrW m ex S k 0
            * (rhoSN pm S.W k 0 * dtErrW m ex S k 0) := by ring
    _ = (m.dx / 2) * dtErrW m ex S k 0
          * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
              - rhsWLeft m pm S.T S.Ca S.W k
              + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                  * dtDiff m.dt ex.Wex k 0
              + R3Lex m pm ex k) := h

theorem weighted_water_right_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)
      = m.dx / 2 * dtErrW m ex S k m.M
        * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
            - rhsWRight m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Wex k m.M
            + R3Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * dtErrW m ex S k m.M * x)
    (free_water_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)
        = (m.dx / 2) * dtErrW m ex S k m.M
            * (rhoSN pm S.W k m.M * dtErrW m ex S k m.M) := by ring
    _ = (m.dx / 2) * dtErrW m ex S k m.M
          * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
              - rhsWRight m pm S.T S.Ca S.W k
              + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                  * dtDiff m.dt ex.Wex k m.M
              + R3Rex m pm ex k) := h

/-! ## Splitting the trapezoidal storage functional -/

/-- Interior-node part of the tested macro storage. -/
def storageInterior (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1),
    (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
      + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
      + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)

/-- Endpoint part of the tested macro storage (the two half trapezoid cells). -/
def storageBoundary (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx / 2 *
    (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0 * (dtErrT m ex S k 0) ^ 2
      + epsN pm S.W k 0 * muC m pm S k 0 * (dtErrCa m ex S k 0) ^ 2
      + rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2
      + cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M * (dtErrT m ex S k m.M) ^ 2
      + epsN pm S.W k m.M * muC m pm S k m.M * (dtErrCa m ex S k m.M) ^ 2
      + rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)

theorem storageLhs_eq_interior_add_boundary (S : FourVarSolution m pm)
    (ex : ExactSolutionData m pm) (k : ℕ) :
    storageLhs m pm ex S k
      = storageInterior m pm ex S k + storageBoundary m pm ex S k := by
  let F : ℕ → ℝ := fun j =>
    cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
    + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
    + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2
  have hMtwo : 2 ≤ m.M := m.hM
  have h0 : FVM.trapW m.M 0 * F 0 = (1 / 2 : ℝ) * F 0 := by
    simp [FVM.trapW]
  have hM : FVM.trapW m.M m.M * F m.M = (1 / 2 : ℝ) * F m.M := by
    simp [FVM.trapW]
  have hsplit : (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * F j)
      = (1 / 2 : ℝ) * F 0
        + (∑ x ∈ Finset.range (m.M - 1),
            FVM.trapW m.M (x + 1) * F (x + 1))
        + (1 / 2 : ℝ) * F m.M := by
    have hMsub : m.M - 1 + 1 = m.M := Nat.sub_add_cancel (by omega)
    have hlast := Finset.sum_range_succ
      (fun x => FVM.trapW m.M (x + 1) * F (x + 1)) (m.M - 1)
    rw [hMsub] at hlast
    calc
      ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * F j
          = (∑ x ∈ Finset.range m.M,
                FVM.trapW m.M (x + 1) * F (x + 1))
              + FVM.trapW m.M 0 * F 0 :=
            Finset.sum_range_succ' (fun j => FVM.trapW m.M j * F j) m.M
      _ = ((∑ x ∈ Finset.range (m.M - 1),
                FVM.trapW m.M (x + 1) * F (x + 1))
              + FVM.trapW m.M m.M * F m.M)
            + FVM.trapW m.M 0 * F 0 := by
            rw [hlast]
      _ = (1 / 2 : ℝ) * F 0
            + (∑ x ∈ Finset.range (m.M - 1),
                FVM.trapW m.M (x + 1) * F (x + 1))
            + (1 / 2 : ℝ) * F m.M := by
            rw [h0, hM]
            ring
  have hinter : (∑ x ∈ Finset.range (m.M - 1), FVM.trapW m.M (x + 1) * F (x + 1))
      = ∑ j ∈ Finset.Icc 1 (m.M - 1), F j := by
    rw [show Finset.Icc 1 (m.M - 1) = Finset.Ico 1 m.M by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega]
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [Nat.add_comm 1]
    apply Finset.sum_congr rfl
    intro x hx
    have hxr := Finset.mem_range.mp hx
    have hne : ¬ (x + 1 = 0 ∨ x + 1 = m.M) := by omega
    unfold FVM.trapW
    rw [if_neg hne]
    ring
  have hboundary : storageBoundary m pm ex S k = m.dx / 2 * (F 0 + F m.M) := by
    unfold storageBoundary
    dsimp only [F]
    ring
  unfold storageLhs storageInterior
  rw [hboundary]
  change m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * F j)
    = m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), F j)
      + m.dx / 2 * (F 0 + F m.M)
  rw [hsplit, ← hinter]
  ring

/-- Raw weighted right-hand side at interior macro nodes. -/
def storageInteriorRaw (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
    * (muT m pm S k j * dtErrT m ex S k j
        * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
            + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                * dtDiff m.dt ex.Tex k j
            + R1ex m pm ex k j)
      + muC m pm S k j * dtErrCa m ex S k j
        * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
            + (epsN pm S.W k j - epsN pm ex.Wex k j)
                * dtDiff m.dt ex.Caex k j
            + R2ex m pm ex k j)
      + dtErrW m ex S k j
        * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
            - rhsWInt m pm S.T S.Ca S.W k j
            + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                * dtDiff m.dt ex.Wex k j
            + R3ex m pm ex k j))

/-- Raw weighted right-hand side at the two macro endpoints. -/
def storageBoundaryRaw (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx / 2 *
    (muT m pm S k 0 * dtErrT m ex S k 0
        * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                * dtDiff m.dt ex.Tex k 0
            + R1Lex m pm ex k)
      + muT m pm S k m.M * dtErrT m ex S k m.M
        * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTRight m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                * dtDiff m.dt ex.Tex k m.M
            + R1Rex m pm ex k)
      + muC m pm S k 0 * dtErrCa m ex S k 0
        * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                * dtDiff m.dt ex.Caex k 0
            + R2Lex m pm ex k)
      + muC m pm S k m.M * dtErrCa m ex S k m.M
        * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Caex k m.M
            + R2Rex m pm ex k)
      + dtErrW m ex S k 0
        * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
            - rhsWLeft m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                * dtDiff m.dt ex.Wex k 0
            + R3Lex m pm ex k)
      + dtErrW m ex S k m.M
        * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
            - rhsWRight m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Wex k m.M
            + R3Rex m pm ex k))

/-- Exact aggregation of all nine weighted error equations. -/
theorem storage_raw_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    storageInterior m pm ex S k + storageBoundary m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k := by
  have htw : ∀ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j = 1 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hne : ¬ (j = 0 ∨ j = m.M) := by omega
    unfold FVM.trapW
    rw [if_neg hne]
  have hI : storageInterior m pm ex S k
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
        + m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
        + m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
    unfold storageInterior
    have hsum : (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
            + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
            + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2))
        = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
      conv_lhs => rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hA : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      have hB : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      have hC : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      rw [hA, hB, hC]
    rw [hsum]
    ring
  have hE := weighted_energy_interior_eq (m := m) (pm := pm) S hs ex hk
  have hC := weighted_vapor_interior_eq (m := m) (pm := pm) S hs ex hk
  have hW := weighted_water_interior_eq (m := m) (pm := pm) S hs ex hk
  have hIraw : storageInterior m pm ex S k = storageInteriorRaw m pm ex S k := by
    rw [hI, hE, hC, hW]
    unfold storageInteriorRaw
    simp_rw [Finset.mul_sum]
    simp_rw [mul_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hB : storageBoundary m pm ex S k = storageBoundaryRaw m pm ex S k := by
    have hEL := weighted_energy_left_eq (m := m) (pm := pm) S hs ex hk
    have hER := weighted_energy_right_eq (m := m) (pm := pm) S hs ex hk
    have hCL := weighted_vapor_left_eq (m := m) (pm := pm) S hs ex hk
    have hCR := weighted_vapor_right_eq (m := m) (pm := pm) S hs ex hk
    have hWL := weighted_water_left_eq (m := m) (pm := pm) S hs ex hk
    have hWR := weighted_water_right_eq (m := m) (pm := pm) S hs ex hk
    unfold storageBoundary storageBoundaryRaw
    linear_combination hEL + hER + hCL + hCR + hWL + hWR
  rw [hIraw, hB]

theorem storageLhs_eq_raw (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    storageLhs m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k := by
  rw [storageLhs_eq_interior_add_boundary S ex k]
  exact storage_raw_eq S hs ex hk

/-- Paper-sign coefficient-error part of `J4`.

The existing `DeltaAcoef`, `DeltaBcoef`, `DeltaDface`, `DeltaDwFace` are
defined numerical-minus-exact, whereas the paper writes
`Delta f = f(exact) - f(numerical)`.  Hence the paper-sign `J4` is the
negative of the old compact definition. -/
def J4Master (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  -J4 m pm ex S k

/-- Paper-sign diffusivity-error part of `J6`; see `J4Master` for the sign
convention. -/
def J6Master (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  -J6 m pm ex S k

/-- The seven right-hand-side contributions, with the active E2E definitions
and the paper signs restored for `J4` and `J6`. -/
def Jsum7 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J1 m pm ex S k + J2 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k
    + J5 m pm ex S k + J6Master m pm ex S k + J7 m pm ex S k

/-- Precise target proposition for the still-unproved master assembly. -/
def MasterInequalityTarget (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : Prop :=
  masterLHS m pm ex S k ≤ Jsum7 m pm ex S k

end E2E
end FVMNew
