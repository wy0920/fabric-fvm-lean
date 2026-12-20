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

/-- Interior temperature stencil, with its sorption source supplied separately. -/
def rhsTIntWithSorption (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) (sorption : ℝ) : ℝ :=
  fluxDiv m.dx (fun i => Acoef m pm T Ca W Cfp k i) (T (k + 1)) j
    - T (k + 1) j * divX m.dx (fun i => Acoef m pm T Ca W Cfp k i) j
    + diffDiv m.dx (fun i => keFace m pm W Cfp k i) (T (k + 1)) j
    + pm.lam (j * m.dx) (k * m.dt) *
        (gamLin pm T Ca W k j + sorption)

def rhsTInt (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  rhsTIntWithSorption m pm T Ca W Cfp k j (gamS m pm W Cfp k j)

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
    simpa [rhsTInt, rhsTIntWithSorption] using hnum
  have hex' : rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j =
      cvN m pm ex.Wex ex.Cfex k j * dtDiff m.dt ex.Tex k j
        - R1ex m pm ex k j := by
    unfold R1ex
    ring
  rw [hdt, mul_sub, hnum', hex']
  ring

/-- Interior vapor stencil, with its sorption source supplied separately. -/
def rhsCaIntWithSorption (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (k j : ℕ) (sorption : ℝ) : ℝ :=
  fluxDiv m.dx (fun i => Bcoef m pm T Ca W k i) (Ca (k + 1)) j
    - Ca (k + 1) j * divX m.dx (fun i => Bcoef m pm T Ca W k i) j
    + diffDiv m.dx (fun i => Dface pm W k i) (Ca (k + 1)) j
    - divX m.dx (fun i => Dface pm W k i) j * DeltaX m.dx (Ca (k + 1)) j
    - (gamLin pm T Ca W k j + sorption)

def rhsCaInt (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  rhsCaIntWithSorption m pm T Ca W k j (gamS m pm W Cfp k j)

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
    simpa [rhsCaInt, rhsCaIntWithSorption] using hnum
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

/-! ## Boundary macro equations -/

def rhsTLeftWithSorption (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (sorption : ℝ) : ℝ :=
  Acoef m pm T Ca W Cfp k 0 * dxDiff m.dx (T (k + 1)) 0
    + (2 / m.dx) *
        (keFace m pm W Cfp k 0 * dxDiff m.dx (T (k + 1)) 0
          - (T (k + 1) 0 - pm.Tin (k + 1)) / pm.Rt0)
    + pm.lam 0 (k * m.dt) *
        (gamLin pm T Ca W k 0 + sorption)

def rhsTLeft (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  rhsTLeftWithSorption m pm T Ca W Cfp k (gamS m pm W Cfp k 0)

def rhsTRightWithSorption (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (sorption : ℝ) : ℝ :=
  Acoef m pm T Ca W Cfp k (m.M - 1) * dxDiff m.dx (T (k + 1)) (m.M - 1)
    + (2 / m.dx) *
        ((pm.Tenv (k + 1) - T (k + 1) m.M) / (pm.Rt1 + 1 / pm.ht)
          - keFace m pm W Cfp k (m.M - 1) *
              dxDiff m.dx (T (k + 1)) (m.M - 1))
    + pm.lam (m.M * m.dx) (k * m.dt) *
        (gamLin pm T Ca W k m.M + sorption)

def rhsTRight (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  rhsTRightWithSorption m pm T Ca W Cfp k (gamS m pm W Cfp k m.M)

def R1Lex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  cvN m pm ex.Wex ex.Cfex k 0 * dtDiff m.dt ex.Tex k 0
    - rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k

def R1Rex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  cvN m pm ex.Wex ex.Cfex k m.M * dtDiff m.dt ex.Tex k m.M
    - rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k

theorem energy_error_left (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k : ℕ} (hk : k < m.N) :
    cvN m pm S.W S.Cfp k 0 * dtErrT m ex S k 0 =
      rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
        + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
            * dtDiff m.dt ex.Tex k 0
        + R1Lex m pm ex k := by
  have hnum := hs.energy_left k hk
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

theorem energy_error_right (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k : ℕ} (hk : k < m.N) :
    cvN m pm S.W S.Cfp k m.M * dtErrT m ex S k m.M =
      rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsTRight m pm S.T S.Ca S.W S.Cfp k
        + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
            * dtDiff m.dt ex.Tex k m.M
        + R1Rex m pm ex k := by
  have hnum := hs.energy_right k hk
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

def rhsCaLeftWithSorption (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (k : ℕ) (sorption : ℝ) : ℝ :=
  Bcoef m pm T Ca W k 0 * dxDiff m.dx (Ca (k + 1)) 0
    + (2 / m.dx) *
        (Dnode pm W k 0 * dxDiff m.dx (Ca (k + 1)) 0
          - (Ca (k + 1) 0 - pm.Cain (k + 1)) / pm.Rd0)
    - (gamLin pm T Ca W k 0 + sorption)

def rhsCaLeft (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  rhsCaLeftWithSorption m pm T Ca W k (gamS m pm W Cfp k 0)

def rhsCaRightWithSorption (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (k : ℕ) (sorption : ℝ) : ℝ :=
  Bcoef m pm T Ca W k (m.M - 1) * dxDiff m.dx (Ca (k + 1)) (m.M - 1)
    + (2 / m.dx) *
        ((pm.Caenv (k + 1) - Ca (k + 1) m.M) / (pm.Rd1 + 1 / pm.hc)
          - Dnode pm W k m.M * dxDiff m.dx (Ca (k + 1)) (m.M - 1))
    - (gamLin pm T Ca W k m.M + sorption)

def rhsCaRight (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  rhsCaRightWithSorption m pm T Ca W k (gamS m pm W Cfp k m.M)

def R2Lex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  epsN pm ex.Wex k 0 * dtDiff m.dt ex.Caex k 0
    - rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k

def R2Rex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  epsN pm ex.Wex k m.M * dtDiff m.dt ex.Caex k m.M
    - rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k

/-- Actual temperature residual at a macro node, including the two half-cells. -/
def R1exNode (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  if j = 0 then R1Lex m pm ex k
  else if j = m.M then R1Rex m pm ex k
  else R1ex m pm ex k j

/-- Actual vapor residual at a macro node, including the two half-cells. -/
def R2exNode (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  if j = 0 then R2Lex m pm ex k
  else if j = m.M then R2Rex m pm ex k
  else R2ex m pm ex k j

/-- Temperature residual with only its sorption source replaced. -/
def R1exNodeWithSorption (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) (s : ℝ) : ℝ :=
  cvN m pm ex.Wex ex.Cfex k j * dtDiff m.dt ex.Tex k j -
    (if j = 0 then rhsTLeftWithSorption m pm ex.Tex ex.Caex ex.Wex ex.Cfex k s
     else if j = m.M then rhsTRightWithSorption m pm ex.Tex ex.Caex ex.Wex ex.Cfex k s
     else rhsTIntWithSorption m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j s)

/-- Vapor residual with only its sorption source replaced. -/
def R2exNodeWithSorption (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) (s : ℝ) : ℝ :=
  epsN pm ex.Wex k j * dtDiff m.dt ex.Caex k j -
    (if j = 0 then rhsCaLeftWithSorption m pm ex.Tex ex.Caex ex.Wex k s
     else if j = m.M then rhsCaRightWithSorption m pm ex.Tex ex.Caex ex.Wex k s
     else rhsCaIntWithSorption m pm ex.Tex ex.Caex ex.Wex k j s)

/-- The sorption residual in the temperature equation has a minus sign
and is multiplied by the old-time latent heat. -/
theorem R1exNode_sub_withSorption (ex : ExactSolutionData m pm) (k j : ℕ) (s : ℝ) :
    R1exNode m pm ex k j - R1exNodeWithSorption m pm ex k j s =
      -(pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)) * (gamS m pm ex.Wex ex.Cfex k j - s) := by
  by_cases h0 : j = 0
  · subst j
    simp only [R1exNode, R1exNodeWithSorption, eq_self, if_true, R1Lex, rhsTLeft,
      rhsTLeftWithSorption, Nat.cast_zero, zero_mul]
    ring
  by_cases hM : j = m.M
  · subst j
    simp only [R1exNode, R1exNodeWithSorption, if_neg h0, eq_self, if_true, R1Rex, rhsTRight,
      rhsTRightWithSorption]
    ring
  · simp only [R1exNode, R1exNodeWithSorption, if_neg h0, if_neg hM, R1ex, rhsTInt,
      rhsTIntWithSorption]
    ring

/-- The vapor equation has the opposite sign for the sorption residual. -/
theorem R2exNode_sub_withSorption (ex : ExactSolutionData m pm) (k j : ℕ) (s : ℝ) :
    R2exNode m pm ex k j - R2exNodeWithSorption m pm ex k j s = gamS m pm ex.Wex ex.Cfex k j - s := by
  by_cases h0 : j = 0
  · subst j
    simp only [R2exNode, R2exNodeWithSorption, eq_self, if_true, R2Lex,
      rhsCaLeft, rhsCaLeftWithSorption]
    ring
  by_cases hM : j = m.M
  · subst j
    simp only [R2exNode, R2exNodeWithSorption, if_neg h0, eq_self, if_true, R2Rex, rhsCaRight,
      rhsCaRightWithSorption]
    ring
  · simp only [R2exNode, R2exNodeWithSorption, if_neg h0, if_neg hM, R2ex, rhsCaInt,
      rhsCaIntWithSorption]
    ring

theorem vapor_error_left (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k : ℕ} (hk : k < m.N) :
    epsN pm S.W k 0 * dtErrCa m ex S k 0 =
      rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
        + (epsN pm S.W k 0 - epsN pm ex.Wex k 0) * dtDiff m.dt ex.Caex k 0
        + R2Lex m pm ex k := by
  have hnum := hs.vapor_left k hk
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

theorem vapor_error_right (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k : ℕ} (hk : k < m.N) :
    epsN pm S.W k m.M * dtErrCa m ex S k m.M =
      rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
        - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
        + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
            * dtDiff m.dt ex.Caex k m.M
        + R2Rex m pm ex k := by
  have hnum := hs.vapor_right k hk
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

def rhsWLeft (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 / m.dx) * dwFace pm W k 0 * dxDiff m.dx (W (k + 1)) 0
    + gamLin pm T Ca W k 0

def rhsWRight (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  -(2 / m.dx) * dwFace pm W k (m.M - 1) * dxDiff m.dx (W (k + 1)) (m.M - 1)
    + gamLin pm T Ca W k m.M

def R3Lex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  rhoSN pm ex.Wex k 0 * dtDiff m.dt ex.Wex k 0
    - rhsWLeft m pm ex.Tex ex.Caex ex.Wex k

def R3Rex (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  rhoSN pm ex.Wex k m.M * dtDiff m.dt ex.Wex k m.M
    - rhsWRight m pm ex.Tex ex.Caex ex.Wex k

theorem free_water_error_left (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k : ℕ} (hk : k < m.N) :
    rhoSN pm S.W k 0 * dtErrW m ex S k 0 =
      rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
        - rhsWLeft m pm S.T S.Ca S.W k
        + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0) * dtDiff m.dt ex.Wex k 0
        + R3Lex m pm ex k := by
  have hnum := hs.free_left k hk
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

theorem free_water_error_right (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k : ℕ} (hk : k < m.N) :
    rhoSN pm S.W k m.M * dtErrW m ex S k m.M =
      rhsWRight m pm ex.Tex ex.Caex ex.Wex k
        - rhsWRight m pm S.T S.Ca S.W k
        + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
            * dtDiff m.dt ex.Wex k m.M
        + R3Rex m pm ex k := by
  have hnum := hs.free_right k hk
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

/-! ## Radial interior error equations -/

def R4exCenter (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  (ex.Cfex (k + 1) j 0 - ex.Cfex k j 0) / m.dt
    - radOp0 pm.df m.dr (ex.Cfex (k + 1) j)

def R4exInt (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j i : ℕ) : ℝ :=
  (ex.Cfex (k + 1) j i - ex.Cfex k j i) / m.dt
    - radLap pm.df m.dr (ex.Cfex (k + 1) j) i

theorem radial_center_error (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    dtErrEta m ex S k j 0 =
      radOp0 pm.df m.dr (errEta ex S (k + 1) j) + R4exCenter m pm ex k j := by
  have hnum := hs.radial_center k j hk hj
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

theorem radial_interior_error (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j i : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) (hi1 : 1 ≤ i) (hiM : i ≤ m.Mr - 1) :
    dtErrEta m ex S k j i =
      radLap pm.df m.dr (errEta ex S (k + 1) j) i + R4exInt m pm ex k j i := by
  have hnum := hs.radial_interior k j i hk hj hi1 hiM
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

end E2E
end FVMNew
