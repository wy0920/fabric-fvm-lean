import FVMNew.E2E.«08_MasterTested»

/-!
# E2E 09: estimates for J1–J5

First definitions of the flux/slope terms which enter the Master tested
inequality.  The global remainder-bound packaging is built on top of these.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- The convection/slope contribution `J_3^k` of the paper. -/
def J3 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.range m.M,
      (Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j))
  - m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
      (divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j))

end E2E
end FVMNew
