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

/-- Pointwise linearization residual of the phase-change rate. -/
def gamResidual (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  gamN pm S.T S.Ca S.W (k + 1) j - gamLin pm S.T S.Ca S.W k j

/-- Tangent-linearization part of `J5`. -/
def J5tan (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (gamResidual pm S k j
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

/-- The seven right-hand-side contributions, with the active E2E definitions. -/
def Jsum7 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J1 m pm ex S k + J2 m pm ex S k + J3 m pm ex S k + J4 m pm ex S k
    + J5 m pm ex S k + J6 m pm ex S k + J7 m pm ex S k

/-- Precise target proposition for the still-unproved master assembly. -/
def MasterInequalityTarget (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : Prop :=
  masterLHS m pm ex S k ≤ Jsum7 m pm ex S k

end E2E
end FVMNew
