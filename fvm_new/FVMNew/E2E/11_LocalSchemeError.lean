import FVMNew.E2E.«07b_StepRHS»
import FVMNew.E2E.«04_ErrorEquations»

/-! Local-time form of the tested scheme. All constants and time steps refer
to the original mesh; no equations on unconstructed future layers are assumed. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E

/-- The rows needed to propagate the scheme through time layer `r`. No equation
is imposed on an unconstructed later layer. -/
abbrev SchemeOnPrefix (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (r : ℕ) :=
  ∀ k ≤ r, SchemeAt m pm S k
namespace PrefixRows
variable {m : MeshSpec} {pm : PhysModel} {r : ℕ}
variable {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}

/- Fixed-mesh prefix version of 04_ErrorEquations.energy_error_interior. -/
theorem energy_error_interior (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (_hk : k < m.N) (hj1 : 1 ≤ j) (hjM : j ≤ m.M - 1) (hkr : k ≤ r := by omega) :
    cvN m pm S.W S.Cfp k j * dtErrT m ex S k j =
      rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
        - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
        + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
            * dtDiff m.dt ex.Tex k j
        + R1ex m pm ex k j := by
  have hnum := (hs k hkr).energy_interior j hj1 hjM
  unfold StepActual.energy_interior at hnum
  have hdt : dtErrT m ex S k j =
      dtDiff m.dt ex.Tex k j - dtDiff m.dt S.T k j := by
    simp [dtErrT, errT, dtDiff]
    ring
  have hnum' : cvN m pm S.W S.Cfp k j * dtDiff m.dt S.T k j =
      rhsTInt m pm S.T S.Ca S.W S.Cfp k j := by
    simpa [rhsTInt, rhsTIntWithSorption] using hnum
  have hex' : rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j =
      cvN m pm ex.Wex ex.Cfex k j * dtDiff m.dt ex.Tex k j
        - R1ex m pm ex k j := by
    unfold R1ex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem vapor_error_interior (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (_hk : k < m.N) (hj1 : 1 ≤ j) (hjM : j ≤ m.M - 1) (hkr : k ≤ r := by omega) :
    epsN pm S.W k j * dtErrCa m ex S k j =
      rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
        - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
        + (epsN pm S.W k j - epsN pm ex.Wex k j)
            * dtDiff m.dt ex.Caex k j
        + R2ex m pm ex k j := by
  have hnum := (hs k hkr).vapor_interior j hj1 hjM
  unfold StepActual.vapor_interior at hnum
  have hdt : dtErrCa m ex S k j =
      dtDiff m.dt ex.Caex k j - dtDiff m.dt S.Ca k j := by
    simp [dtErrCa, errCa, dtDiff]
    ring
  have hnum' : epsN pm S.W k j * dtDiff m.dt S.Ca k j =
      rhsCaInt m pm S.T S.Ca S.W S.Cfp k j := by
    simpa [rhsCaInt, rhsCaIntWithSorption] using hnum
  have hex' : rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j =
      epsN pm ex.Wex k j * dtDiff m.dt ex.Caex k j
        - R2ex m pm ex k j := by
    unfold R2ex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem free_water_error_interior
    (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (_hk : k < m.N) (hj1 : 1 ≤ j) (hjM : j ≤ m.M - 1) (hkr : k ≤ r := by omega) :
    rhoSN pm S.W k j * dtErrW m ex S k j =
      rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
        - rhsWInt m pm S.T S.Ca S.W k j
        + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
            * dtDiff m.dt ex.Wex k j
        + R3ex m pm ex k j := by
  have hnum := (hs k hkr).free_interior j hj1 hjM
  unfold StepActual.free_interior at hnum
  have hdt : dtErrW m ex S k j =
      dtDiff m.dt ex.Wex k j - dtDiff m.dt S.W k j := by
    simp [dtErrW, errW, dtDiff]
    ring
  have hnum' : rhoSN pm S.W k j * dtDiff m.dt S.W k j =
      rhsWInt m pm S.T S.Ca S.W k j := by
    simpa [rhsWInt] using hnum
  have hex' : rhsWInt m pm ex.Tex ex.Caex ex.Wex k j =
      rhoSN pm ex.Wex k j * dtDiff m.dt ex.Wex k j
        - R3ex m pm ex k j := by
    unfold R3ex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem energy_error_left (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k : ℕ} (_hk : k < m.N) (hkr : k ≤ r := by omega) :
    cvN m pm S.W S.Cfp k 0 * dtErrT m ex S k 0 =
      rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
        + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
            * dtDiff m.dt ex.Tex k 0
        + R1Lex m pm ex k := by
  have hnum := (hs k hkr).energy_left
  unfold StepActual.energy_left at hnum
  have hdt : dtErrT m ex S k 0 =
      dtDiff m.dt ex.Tex k 0 - dtDiff m.dt S.T k 0 := by
    simp [dtErrT, errT, dtDiff]
    ring
  have hnum' : cvN m pm S.W S.Cfp k 0 * dtDiff m.dt S.T k 0 =
      rhsTLeft m pm S.T S.Ca S.W S.Cfp k := by
    simpa [rhsTLeft, rhsTLeftWithSorption] using hnum
  have hex' : rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k =
      cvN m pm ex.Wex ex.Cfex k 0 * dtDiff m.dt ex.Tex k 0
        - R1Lex m pm ex k := by
    unfold R1Lex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem energy_error_right (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k : ℕ} (_hk : k < m.N) (hkr : k ≤ r := by omega) :
    cvN m pm S.W S.Cfp k m.M * dtErrT m ex S k m.M =
      rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsTRight m pm S.T S.Ca S.W S.Cfp k
        + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
            * dtDiff m.dt ex.Tex k m.M
        + R1Rex m pm ex k := by
  have hnum := (hs k hkr).energy_right
  unfold StepActual.energy_right at hnum
  have hdt : dtErrT m ex S k m.M =
      dtDiff m.dt ex.Tex k m.M - dtDiff m.dt S.T k m.M := by
    simp [dtErrT, errT, dtDiff]
    ring
  have hnum' : cvN m pm S.W S.Cfp k m.M * dtDiff m.dt S.T k m.M =
      rhsTRight m pm S.T S.Ca S.W S.Cfp k := by
    simpa [rhsTRight, rhsTRightWithSorption] using hnum
  have hex' : rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k =
      cvN m pm ex.Wex ex.Cfex k m.M * dtDiff m.dt ex.Tex k m.M
        - R1Rex m pm ex k := by
    unfold R1Rex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem vapor_error_left (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k : ℕ} (_hk : k < m.N) (hkr : k ≤ r := by omega) :
    epsN pm S.W k 0 * dtErrCa m ex S k 0 =
      rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
        + (epsN pm S.W k 0 - epsN pm ex.Wex k 0) * dtDiff m.dt ex.Caex k 0
        + R2Lex m pm ex k := by
  have hnum := (hs k hkr).vapor_left
  unfold StepActual.vapor_left at hnum
  have hdt : dtErrCa m ex S k 0 =
      dtDiff m.dt ex.Caex k 0 - dtDiff m.dt S.Ca k 0 := by
    simp [dtErrCa, errCa, dtDiff]
    ring
  have hnum' : epsN pm S.W k 0 * dtDiff m.dt S.Ca k 0 =
      rhsCaLeft m pm S.T S.Ca S.W S.Cfp k := by
    simpa [rhsCaLeft, rhsCaLeftWithSorption] using hnum
  have hex' : rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k =
      epsN pm ex.Wex k 0 * dtDiff m.dt ex.Caex k 0
        - R2Lex m pm ex k := by
    unfold R2Lex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem vapor_error_right (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k : ℕ} (_hk : k < m.N) (hkr : k ≤ r := by omega) :
    epsN pm S.W k m.M * dtErrCa m ex S k m.M =
      rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
        + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
            * dtDiff m.dt ex.Caex k m.M
        + R2Rex m pm ex k := by
  have hnum := (hs k hkr).vapor_right
  unfold StepActual.vapor_right at hnum
  have hdt : dtErrCa m ex S k m.M =
      dtDiff m.dt ex.Caex k m.M - dtDiff m.dt S.Ca k m.M := by
    simp [dtErrCa, errCa, dtDiff]
    ring
  have hnum' : epsN pm S.W k m.M * dtDiff m.dt S.Ca k m.M =
      rhsCaRight m pm S.T S.Ca S.W S.Cfp k := by
    simpa [rhsCaRight, rhsCaRightWithSorption] using hnum
  have hex' : rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k =
      epsN pm ex.Wex k m.M * dtDiff m.dt ex.Caex k m.M
        - R2Rex m pm ex k := by
    unfold R2Rex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem free_water_error_left (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k : ℕ} (_hk : k < m.N) (hkr : k ≤ r := by omega) :
    rhoSN pm S.W k 0 * dtErrW m ex S k 0 =
      rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
        - rhsWLeft m pm S.T S.Ca S.W k
        + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0) * dtDiff m.dt ex.Wex k 0
        + R3Lex m pm ex k := by
  have hnum := (hs k hkr).free_left
  unfold StepActual.free_left at hnum
  have hdt : dtErrW m ex S k 0 =
      dtDiff m.dt ex.Wex k 0 - dtDiff m.dt S.W k 0 := by
    simp [dtErrW, errW, dtDiff]
    ring
  have hnum' : rhoSN pm S.W k 0 * dtDiff m.dt S.W k 0 =
      rhsWLeft m pm S.T S.Ca S.W k := by
    simpa [rhsWLeft] using hnum
  have hex' : rhsWLeft m pm ex.Tex ex.Caex ex.Wex k =
      rhoSN pm ex.Wex k 0 * dtDiff m.dt ex.Wex k 0
        - R3Lex m pm ex k := by
    unfold R3Lex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem free_water_error_right (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k : ℕ} (_hk : k < m.N) (hkr : k ≤ r := by omega) :
    rhoSN pm S.W k m.M * dtErrW m ex S k m.M =
      rhsWRight m pm ex.Tex ex.Caex ex.Wex k
        - rhsWRight m pm S.T S.Ca S.W k
        + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
            * dtDiff m.dt ex.Wex k m.M
        + R3Rex m pm ex k := by
  have hnum := (hs k hkr).free_right
  unfold StepActual.free_right at hnum
  have hdt : dtErrW m ex S k m.M =
      dtDiff m.dt ex.Wex k m.M - dtDiff m.dt S.W k m.M := by
    simp [dtErrW, errW, dtDiff]
    ring
  have hnum' : rhoSN pm S.W k m.M * dtDiff m.dt S.W k m.M =
      rhsWRight m pm S.T S.Ca S.W k := by
    simpa [rhsWRight] using hnum
  have hex' : rhsWRight m pm ex.Tex ex.Caex ex.Wex k =
      rhoSN pm ex.Wex k m.M * dtDiff m.dt ex.Wex k m.M
        - R3Rex m pm ex k := by
    unfold R3Rex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

theorem radial_center_error (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ} (_hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    dtErrEta m ex S k j 0 =
      radOp0 pm.df m.dr (errEta ex S (k + 1) j) + R4exCenter m pm ex k j := by
  have hnum := (hs k hkr).radial_center j hj
  unfold StepActual.radial_center at hnum
  have hlin : radOp0 pm.df m.dr (errEta ex S (k + 1) j) =
      radOp0 pm.df m.dr (ex.Cfex (k + 1) j)
        - radOp0 pm.df m.dr (S.Cfp (k + 1) j) := by
    simp [radOp0, radDiff, errEta]
    ring
  have hdt : dtErrEta m ex S k j 0 =
      (ex.Cfex (k + 1) j 0 - ex.Cfex k j 0) / m.dt
        - (S.Cfp (k + 1) j 0 - S.Cfp k j 0) / m.dt := by
    simp [dtErrEta, errEta]
    ring
  rw [hlin, hdt, hnum]
  unfold R4exCenter
  ring

theorem radial_interior_error (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j i : ℕ}
    (_hk : k < m.N) (hj : j ≤ m.M) (hi1 : 1 ≤ i) (hiM : i ≤ m.Mr - 1) (hkr : k ≤ r := by omega) :
    dtErrEta m ex S k j i =
      radLap pm.df m.dr (errEta ex S (k + 1) j) i + R4exInt m pm ex k j i := by
  have hnum := (hs k hkr).radial_interior j i hj hi1 hiM
  unfold StepActual.radial_interior at hnum
  have hi0 : i ≠ 0 := by omega
  have hlin : radLap pm.df m.dr (errEta ex S (k + 1) j) i =
      radLap pm.df m.dr (ex.Cfex (k + 1) j) i
        - radLap pm.df m.dr (S.Cfp (k + 1) j) i := by
    simp [radLap, hi0, radDiv, radDiff, errEta]
    ring
  have hdt : dtErrEta m ex S k j i =
      (ex.Cfex (k + 1) j i - ex.Cfex k j i) / m.dt
        - (S.Cfp (k + 1) j i - S.Cfp k j i) / m.dt := by
    simp [dtErrEta, errEta]
    ring
  rw [hlin, hdt, hnum]
  unfold R4exInt
  ring
end PrefixRows
end FVMNew.E2E
