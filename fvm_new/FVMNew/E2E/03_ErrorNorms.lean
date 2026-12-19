import FVMNew.E2E.«02_FourVarScheme»

/-!
# E2E 03: error grids, discrete norms and energy functionals

Blueprint module 3.  All norms use the real physical mesh sizes `m.dx,m.dr`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Error grids. -/
def errT (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : Grid :=
  fun j => ex.Tex k j - S.T k j

def errCa (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : Grid :=
  fun j => ex.Caex k j - S.Ca k j

def errW (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : Grid :=
  fun j => ex.Wex k j - S.W k j

def errEta (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k j : ℕ) : Grid :=
  fun i => ex.Cfex k j i - S.Cfp k j i

/-- Conservative radial-flux error. -/
def qEta (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  qHat m pm ex.Cfex k j - qHat m pm S.Cfp k j

/-- Time-difference error grids at layer `k` (between `k` and `k+1`). -/
def dtErrT (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : Grid :=
  fun j => (errT ex S (k + 1) j - errT ex S k j) / m.dt

def dtErrCa (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : Grid :=
  fun j => (errCa ex S (k + 1) j - errCa ex S k j) / m.dt

def dtErrW (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : Grid :=
  fun j => (errW ex S (k + 1) j - errW ex S k j) / m.dt

def dtErrEta (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : Grid :=
  fun i => (errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt

/-- Macro discrete `L²` norm squared. -/
def normL2Sq (m : MeshSpec) (v : Grid) : ℝ := ip m.M m.dx v v

/-- Macro discrete `H¹` semi-norm squared. -/
def normDxSq (m : MeshSpec) (v : Grid) : ℝ := ipGrad m.M m.dx v v

def normH1Sq (m : MeshSpec) (v : Grid) : ℝ :=
  normL2Sq m v + normDxSq m v

def normLinf (m : MeshSpec) (v : Grid) : ℝ :=
  sSup {r : ℝ | ∃ j ≤ m.M, r = |v j|}

/-- Cylindrical weighted radial `L²` norm. -/
def normRadSq (m : MeshSpec) (u : Grid) : ℝ :=
  ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * (u i) ^ 2

/-- Weighted radial gradient norm squared. -/
def normDrRadSq (m : MeshSpec) (u : Grid) : ℝ :=
  m.dr * ∑ i ∈ Finset.range m.Mr,
    (((i : ℝ) + 1 / 2) * m.dr) * (radDiff m.dr u i) ^ 2

/-- Space-radius norm squared. -/
def normXRSq (m : MeshSpec) (U : ℕ → Grid) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), trapW m.M j * normRadSq m (U j)

def normDrXRSq (m : MeshSpec) (U : ℕ → Grid) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), trapW m.M j * normDrRadSq m (U j)

/-- `E_0^k` from equation `eq:E0_def`. -/
def E0 (m : MeshSpec) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k : ℕ) : ℝ :=
  normL2Sq m (errT ex S k) + normL2Sq m (errCa ex S k)
    + normL2Sq m (errW ex S k) + normXRSq m (fun j => errEta ex S k j)

/-- `T^{k+1/2}` dissipation functional. -/
def Tdiss (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  normL2Sq m (dtErrT m ex S k) + normL2Sq m (dtErrCa m ex S k)
    + normL2Sq m (dtErrW m ex S k)
    + (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)

/-- Numerical weights at layer `k`. -/
def muT (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm)
    (k j : ℕ) : ℝ :=
  pm.alphaT (S.T k j) (S.Ca k j) /
    (pm.lam (j * m.dx) (k * m.dt) * (1 - epsN pm S.W k j))

def muC (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm)
    (k j : ℕ) : ℝ :=
  pm.alphaCa (S.T k j) (S.Ca k j) / (1 - epsN pm S.W k j)

/-- Weighted macro gradient energy, with coefficients at layer `k` and errors
at layer `k+1` (the paper's `H_mac^{k+1}`). -/
def HmacroNext (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
      (avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
          * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        + avg (fun i => muC m pm S k i) j * Dface pm S.W k j
          * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        + dwFace pm S.W k j
          * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)
    + (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2
    + (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
        * (errT ex S (k + 1) m.M) ^ 2
    + (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2
    + (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
        * (errCa ex S (k + 1) m.M) ^ 2

/-- Full weighted energy `H^{k+1}` including the radial gradient. -/
def Hnext (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  HmacroNext m pm ex S k
    + (pm.df / m.Rf ^ 2) * normDrXRSq m (fun j => errEta ex S (k + 1) j)

/-- `Y^k = H^k + E_0^k` (with `H^0 := 0` at the initial layer). -/
def Y (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) : ℕ → ℝ
  | 0 => E0 m ex S 0
  | k + 1 => Hnext m pm ex S k + E0 m ex S (k + 1)

end E2E
end FVMNew
