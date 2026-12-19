import FVMNew.E2E.«08_MasterStorage»

/-!
# E2E 08b: master tested inequality definitions

The left-hand side of `eq:master_tested` is assembled from the macro storage
term `storageLhs`, the radial time-difference term, and the radial-gradient
difference.  The boundary remainder contribution `J_7` is also defined here.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Left-hand side of the master tested inequality `eq:master_tested`. -/
def masterLHS (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  storageLhs m pm ex S k
    + (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
    + (pm.df / (m.Rf ^ 2 * m.dt)) *
        (normDrXRSq m (fun j => errEta ex S (k + 1) j)
          - normDrXRSq m (fun j => errEta ex S k j))

/-- Boundary truncation contribution `J_7^k` with the factor `Δx/2`. -/
def J7 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  muT m pm S k 0 * (m.dx / 2 * R1Lex m pm ex k) * dtErrT m ex S k 0
    + muT m pm S k m.M * (m.dx / 2 * R1Rex m pm ex k)
        * dtErrT m ex S k m.M
    + muC m pm S k 0 * (m.dx / 2 * R2Lex m pm ex k) * dtErrCa m ex S k 0
    + muC m pm S k m.M * (m.dx / 2 * R2Rex m pm ex k)
        * dtErrCa m ex S k m.M
    + (m.dx / 2 * R3Lex m pm ex k) * dtErrW m ex S k 0
    + (m.dx / 2 * R3Rex m pm ex k) * dtErrW m ex S k m.M

/-- The master left side is the storage lower-bound term plus the two radial
energy terms. -/
theorem masterLHS_eq (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    masterLHS m pm ex S k
      = storageLhs m pm ex S k
        + (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
        + (pm.df / (m.Rf ^ 2 * m.dt)) *
            (normDrXRSq m (fun j => errEta ex S (k + 1) j)
              - normDrXRSq m (fun j => errEta ex S k j)) := rfl

/-- Telescoping of the radial-gradient energy difference. -/
theorem sum_radial_gradient_difference (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) :
    (∑ k ∈ Finset.range (r + 1),
        (normDrXRSq m (fun j => errEta ex S (k + 1) j)
          - normDrXRSq m (fun j => errEta ex S k j)))
      = normDrXRSq m (fun j => errEta ex S (r + 1) j)
        - normDrXRSq m (fun j => errEta ex S 0 j) := by
  exact Finset.sum_range_sub (fun k => normDrXRSq m (fun j => errEta ex S k j)) (r + 1)

/-- Time sum of the master left-hand side. -/
theorem sum_masterLHS (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) :
    (∑ k ∈ Finset.range (r + 1), masterLHS m pm ex S k)
      = (∑ k ∈ Finset.range (r + 1), storageLhs m pm ex S k)
        + (2 / m.Rf ^ 2) *
            (∑ k ∈ Finset.range (r + 1),
              normXRSq m (fun j => dtErrEta m ex S k j))
        + (pm.df / (m.Rf ^ 2 * m.dt)) *
            (normDrXRSq m (fun j => errEta ex S (r + 1) j)
              - normDrXRSq m (fun j => errEta ex S 0 j)) := by
  unfold masterLHS
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.mul_sum, sum_radial_gradient_difference (m := m) ex S r]

/-- A lower version of the master left side in which only the nonnegative
next-layer radial gradient is kept. -/
theorem masterLHS_lower (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    storageLhs m pm ex S k
      + (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
      - (pm.df / (m.Rf ^ 2 * m.dt)) *
          normDrXRSq m (fun j => errEta ex S k j)
      ≤ masterLHS m pm ex S k := by
  have hnext := normDrXRSq_nonneg m (fun j => errEta ex S (k + 1) j)
  have hcoef : 0 ≤ pm.df / (m.Rf ^ 2 * m.dt) := by
    apply div_nonneg (le_of_lt hyp.df_pos)
    exact mul_nonneg (sq_nonneg _) (le_of_lt m.dt_pos)
  unfold masterLHS
  have hm := mul_le_mul_of_nonneg_left hnext hcoef
  nlinarith [hm]

end E2E
end FVMNew
