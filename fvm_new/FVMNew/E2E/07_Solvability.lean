import FVMNew.E2E.«06_RadialLemma3»

/-!
# E2E 07: homogeneous radial system for one-step solvability

Blueprint module 7.  This file starts the Section 4.3 candidate by defining
the homogeneous radial perturbation at a fixed layer `l` and proving that the
zero perturbation satisfies it.  The macro homogeneous equations and the
finite-dimensional injectivity/surjectivity step are the next part.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Homogeneous radial perturbation at layer `l` (for one time step). -/
structure HomogeneousRadial (m : MeshSpec) (pm : PhysModel)
    (S : FourVarSolution m pm) (l : ℕ) where
  dT : ℕ → ℝ
  dCa : ℕ → ℝ
  dW : ℕ → ℝ
  dCfp : ℕ → ℕ → ℝ
  center : ∀ j ≤ m.M,
    dCfp j 0 / m.dt = radOp0 pm.df m.dr (dCfp j)
  interior : ∀ j ≤ m.M, ∀ i, 1 ≤ i → i ≤ m.Mr - 1 →
    dCfp j i / m.dt = radLap pm.df m.dr (dCfp j) i
  surface : ∀ j ≤ m.M,
    dCfp j m.Mr
      = pm.alphaCa (S.T l j) (S.Ca l j) * dCa j
        - pm.alphaT (S.T l j) (S.Ca l j) * dT j

/-- The identically zero radial perturbation is a homogeneous solution. -/
def zeroHomogeneousRadial (S : FourVarSolution m pm) (l : ℕ) :
    HomogeneousRadial m pm S l where
  dT := fun _ => 0
  dCa := fun _ => 0
  dW := fun _ => 0
  dCfp := fun _ _ => 0
  center := by
    intro j hj
    simp [radOp0, radDiff]
  interior := by
    intro j hj i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    simp [radLap, hi0, radDiv, radDiff]
  surface := by
    intro j hj
    ring

/-- The homogeneous radial problem is at least consistent (zero solution). -/
theorem homogeneousRadial_zero_exists (S : FourVarSolution m pm) (l : ℕ) :
    ∃ Z : HomogeneousRadial m pm S l,
      (∀ j ≤ m.M, Z.dT j = 0 ∧ Z.dCa j = 0 ∧ Z.dW j = 0)
        ∧ (∀ j ≤ m.M, Z.dCfp j m.Mr = 0) := by
  refine ⟨zeroHomogeneousRadial S l, ?_, ?_⟩
  · intro j hj
    simp [zeroHomogeneousRadial]
  · intro j hj
    simp [zeroHomogeneousRadial]

end E2E
end FVMNew
