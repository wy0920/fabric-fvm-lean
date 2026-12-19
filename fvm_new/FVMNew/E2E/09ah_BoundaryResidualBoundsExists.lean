import FVMNew.E2E.«09_EstimateJ1_J5»

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

private theorem abs_le_sum_range_abs (f : ℕ → ℝ) {k : ℕ} (hk : k < m.N) :
    |f k| ≤ ∑ j ∈ Finset.range m.N, |f j| := by
  exact Finset.single_le_sum (fun j hj => abs_nonneg (f j))
    (Finset.mem_range.mpr hk)

/-- The six macro boundary residuals always have uniform truncation bounds,
chosen as the finite sums of their absolute values. -/
noncomputable def boundaryResidualBoundsOf (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) : BoundaryResidualBounds m pm ex where
  r1L := ∑ j ∈ Finset.range m.N, |R1Lex m pm ex j|
  r1R := ∑ j ∈ Finset.range m.N, |R1Rex m pm ex j|
  r2L := ∑ j ∈ Finset.range m.N, |R2Lex m pm ex j|
  r2R := ∑ j ∈ Finset.range m.N, |R2Rex m pm ex j|
  r3L := ∑ j ∈ Finset.range m.N, |R3Lex m pm ex j|
  r3R := ∑ j ∈ Finset.range m.N, |R3Rex m pm ex j|
  r1L_nonneg := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  r1R_nonneg := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  r2L_nonneg := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  r2R_nonneg := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  r3L_nonneg := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  r3R_nonneg := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  R1L_bound := fun k hk => abs_le_sum_range_abs (m := m) (fun j => R1Lex m pm ex j) hk
  R1R_bound := fun k hk => abs_le_sum_range_abs (m := m) (fun j => R1Rex m pm ex j) hk
  R2L_bound := fun k hk => abs_le_sum_range_abs (m := m) (fun j => R2Lex m pm ex j) hk
  R2R_bound := fun k hk => abs_le_sum_range_abs (m := m) (fun j => R2Rex m pm ex j) hk
  R3L_bound := fun k hk => abs_le_sum_range_abs (m := m) (fun j => R3Lex m pm ex j) hk
  R3R_bound := fun k hk => abs_le_sum_range_abs (m := m) (fun j => R3Rex m pm ex j) hk

theorem boundaryResidualBounds_exists (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) : Nonempty (BoundaryResidualBounds m pm ex) :=
  ⟨boundaryResidualBoundsOf m pm ex⟩

end E2E
end FVMNew
