import FVMNew.E2E.«08a_SBPAndEnergy»

/-! Face fluxes in the J6 time summation. These use the compact, numerical-minus-exact
coefficient convention; the paper-sign `J6Master` has the opposite outer sign. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)

def j6GT (k j : ℕ) : ℝ := DeltaKeFace m pm ex S k j * dxDiff m.dx (ex.Tex (k+1)) j * avg (muT m pm S k) j

def j6GC (k j : ℕ) : ℝ := DeltaDface m pm ex S k j * dxDiff m.dx (ex.Caex (k+1)) j * avg (muC m pm S k) j

def j6GW (k j : ℕ) : ℝ := DeltaDwFace m pm ex S k j * dxDiff m.dx (ex.Wex (k+1)) j

end FVMNew.E2E
