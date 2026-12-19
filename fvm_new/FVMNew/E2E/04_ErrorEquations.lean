import FVMNew.E2E.«03_ErrorNorms»

/-!
# E2E 04: exact defects and error equations

Blueprint module 4.  The exact samples are inserted into the same discrete
operators; their defect is an ordinary real number.  Subtracting the numerical
scheme from the exact defect identity is pure algebra and yields the compact
error equations below.  The estimates in later modules split these compact
identities into the source terms of the manuscript.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Right-hand side of the interior temperature equation. -/
def rhsTInt (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  fluxDiv m.dx (fun i => Acoef m pm T Ca W Cfp k i) (T (k + 1)) j
    - T (k + 1) j * divX m.dx (fun i => Acoef m pm T Ca W Cfp k i) j
    + diffDiv m.dx (fun i => keFace m pm W Cfp k i) (T (k + 1)) j
    + pm.lam (j * m.dx) (k * m.dt) *
        (gamLin pm T Ca W k j + gamS m pm W Cfp k j)

/-- Interior exact defect for the temperature equation. -/
def R1ex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  cvN m pm ex.Wex ex.Cfex k j * dtDiff m.dt ex.Tex k j
    - rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j

/-- Compact interior temperature error equation. -/
theorem energy_error_interior (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj1 : 1 ≤ j) (hjM : j ≤ m.M - 1) :
    cvN m pm S.W S.Cfp k j * dtErrT m ex S k j =
      rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
        - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
        + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
            * dtDiff m.dt ex.Tex k j
        + R1ex m pm ex k j := by
  have hnum := hs.energy_interior k j hk hj1 hjM
  have hdt : dtErrT m ex S k j =
      dtDiff m.dt ex.Tex k j - dtDiff m.dt S.T k j := by
    simp [dtErrT, errT, dtDiff]
    ring
  have hnum' : cvN m pm S.W S.Cfp k j * dtDiff m.dt S.T k j =
      rhsTInt m pm S.T S.Ca S.W S.Cfp k j := by
    simpa [rhsTInt] using hnum
  have hex' : rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j =
      cvN m pm ex.Wex ex.Cfex k j * dtDiff m.dt ex.Tex k j
        - R1ex m pm ex k j := by
    unfold R1ex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

/-- Right-hand side of the interior vapor equation. -/
def rhsCaInt (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  fluxDiv m.dx (fun i => Bcoef m pm T Ca W k i) (Ca (k + 1)) j
    - Ca (k + 1) j * divX m.dx (fun i => Bcoef m pm T Ca W k i) j
    + diffDiv m.dx (fun i => Dface pm W k i) (Ca (k + 1)) j
    - divX m.dx (fun i => Dface pm W k i) j * DeltaX m.dx (Ca (k + 1)) j
    - (gamLin pm T Ca W k j + gamS m pm W Cfp k j)

def R2ex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  epsN pm ex.Wex k j * dtDiff m.dt ex.Caex k j
    - rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j

theorem vapor_error_interior (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj1 : 1 ≤ j) (hjM : j ≤ m.M - 1) :
    epsN pm S.W k j * dtErrCa m ex S k j =
      rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
        - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
        + (epsN pm S.W k j - epsN pm ex.Wex k j)
            * dtDiff m.dt ex.Caex k j
        + R2ex m pm ex k j := by
  have hnum := hs.vapor_interior k j hk hj1 hjM
  have hdt : dtErrCa m ex S k j =
      dtDiff m.dt ex.Caex k j - dtDiff m.dt S.Ca k j := by
    simp [dtErrCa, errCa, dtDiff]
    ring
  have hnum' : epsN pm S.W k j * dtDiff m.dt S.Ca k j =
      rhsCaInt m pm S.T S.Ca S.W S.Cfp k j := by
    simpa [rhsCaInt] using hnum
  have hex' : rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j =
      epsN pm ex.Wex k j * dtDiff m.dt ex.Caex k j
        - R2ex m pm ex k j := by
    unfold R2ex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

/-- Right-hand side of the interior free-water equation. -/
def rhsWInt (m : MeshSpec) (pm : PhysModel) (T Ca : ℕ → ℕ → ℝ)
    (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  diffDiv m.dx (fun i => dwFace pm W k i) (W (k + 1)) j
    - divX m.dx (fun i => dwFace pm W k i) j * DeltaX m.dx (W (k + 1)) j
    + gamLin pm T Ca W k j

def R3ex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  rhoSN pm ex.Wex k j * dtDiff m.dt ex.Wex k j
    - rhsWInt m pm ex.Tex ex.Caex ex.Wex k j

theorem free_water_error_interior
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj1 : 1 ≤ j) (hjM : j ≤ m.M - 1) :
    rhoSN pm S.W k j * dtErrW m ex S k j =
      rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
        - rhsWInt m pm S.T S.Ca S.W k j
        + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
            * dtDiff m.dt ex.Wex k j
        + R3ex m pm ex k j := by
  have hnum := hs.free_interior k j hk hj1 hjM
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

end E2E
end FVMNew
