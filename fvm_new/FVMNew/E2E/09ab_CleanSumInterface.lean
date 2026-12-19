import FVMNew.E2E.«09aa_CleanJ4convAbsorb»

set_option maxHeartbeats 500000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- If every `J4conv` layer satisfies a clean absorbed bound with common
coefficients, then the finite sum has the corresponding clean sum bound. -/
theorem sum_abs_J4conv_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (r : ℕ) {η C : ℝ}
    (h : ∀ k < r, |J4conv m pm ex S k|
      ≤ η * Tdiss m ex S k + C * E0 m ex S k) :
    (∑ k ∈ Finset.range r, |J4conv m pm ex S k|)
      ≤ η * (∑ k ∈ Finset.range r, Tdiss m ex S k)
        + C * (∑ k ∈ Finset.range r, E0 m ex S k) := by
  have hs := Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  calc (∑ k ∈ Finset.range r, |J4conv m pm ex S k|)
      ≤ ∑ k ∈ Finset.range r,
          (η * Tdiss m ex S k + C * E0 m ex S k) := hs
    _ = η * (∑ k ∈ Finset.range r, Tdiss m ex S k)
          + C * (∑ k ∈ Finset.range r, E0 m ex S k) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end E2E
end FVMNew
