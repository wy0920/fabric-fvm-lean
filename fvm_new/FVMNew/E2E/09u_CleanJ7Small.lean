import FVMNew.E2E.«09d_CleanJ7»

set_option maxHeartbeats 1000000

/-!
# Replace the boundary error squares in the clean `J7` bound

Using `apriori_Linf_all`, each of the six layer-`t` boundary errors is at
most `deltaA * sqrt(dx)`, so `boundaryErrSq t ≤ 6 * deltaA² * dx`.  Inserting
this into `sum_J7_sbp_le` removes all boundary-error variables from the final
right side; only `BoundarySBPData`, `alpha`, and the explicit `dx` remainder
remain.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem boundaryErrSq_le_small (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) {E0 : ℝ}
    (hE0 : 0 ≤ E0) {t : ℕ} (hmain : MainH1Bound m pm ex S E0 t)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    boundaryErrSq m pm ex S t
      ≤ 6 * (deltaA m pm hyp * Real.sqrt m.dx) ^ 2 := by
  let D : ℝ := deltaA m pm hyp * Real.sqrt m.dx
  have hlin := apriori_Linf_all (m := m) (pm := pm) hyp tb ex S hE0 hmain hcond
  have hT0 : |errT ex S t 0| ≤ D := by simpa only [D] using hlin.1 0 (Nat.zero_le _)
  have hTM : |errT ex S t m.M| ≤ D := by simpa only [D] using hlin.1 m.M le_rfl
  have hC0 : |errCa ex S t 0| ≤ D := by simpa only [D] using hlin.2.1 0 (Nat.zero_le _)
  have hCM : |errCa ex S t m.M| ≤ D := by simpa only [D] using hlin.2.1 m.M le_rfl
  have hW0 : |errW ex S t 0| ≤ D := by simpa only [D] using hlin.2.2 0 (Nat.zero_le _)
  have hWM : |errW ex S t m.M| ≤ D := by simpa only [D] using hlin.2.2 m.M le_rfl
  have hDnn : 0 ≤ D := mul_nonneg (deltaA_pos m pm hyp).le (Real.sqrt_nonneg _)
  have hsq : ∀ {x : ℝ}, |x| ≤ D → x ^ 2 ≤ D ^ 2 := by
    intro x hx
    exact (sq_le_sq).mpr (by simpa [abs_of_nonneg hDnn] using hx)
  have h1 := hsq hT0
  have h2 := hsq hTM
  have h3 := hsq hC0
  have h4 := hsq hCM
  have h5 := hsq hW0
  have h6 := hsq hWM
  unfold boundaryErrSq
  nlinarith [h1, h2, h3, h4, h5, h6]

theorem sum_J7_sbp_le_small (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} (hE0 : 0 ≤ E0) {r : ℕ}
    (hmatch : InitialMatch ex S) (data : BoundarySBPData m pm hyp ex S r)
    (hmain : ∀ t ≤ r + 1, MainH1Bound m pm ex S E0 t)
    (hcond : AprioriStepCond m pm hyp tb E0)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te) :
    m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
      ≤ alpha * (6 * (deltaA m pm hyp * Real.sqrt m.dx) ^ 2
          * (1 + (r : ℝ) * m.dt))
        + 6 * ((data.c * data.rho) ^ 2 * (1 + Te) / (4 * alpha)) := by
  let D2 : ℝ := (deltaA m pm hyp * Real.sqrt m.dx) ^ 2
  have hD2nn : 0 ≤ D2 := sq_nonneg _
  have h0 := sum_J7_sbp_le m pm hyp tb ex S hmatch data halpha hTe
  have hboundR : boundaryErrSq m pm ex S (r + 1) ≤ 6 * D2 := by
    simpa only [D2] using boundaryErrSq_le_small hyp tb ex S hE0
      (hmain (r + 1) le_rfl) hcond
  have hsumB : (∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
      ≤ (r : ℝ) * (6 * D2) := by
    calc (∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
        ≤ ∑ k ∈ Finset.range r, (6 * D2) := by
          apply Finset.sum_le_sum
          intro k hk
          have := boundaryErrSq_le_small hyp tb ex S hE0
            (hmain (k + 1) (by have := Finset.mem_range.mp hk; omega)) hcond
          simpa only [D2] using this
      _ = (r : ℝ) * (6 * D2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomb : boundaryErrSq m pm ex S (r + 1)
        + m.dt * (∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
      ≤ 6 * D2 * (1 + (r : ℝ) * m.dt) := by
    have hm := mul_le_mul_of_nonneg_left hsumB m.dt_pos.le
    nlinarith [hboundR, hm]
  have hcombMul := mul_le_mul_of_nonneg_left hcomb halpha.le
  calc m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
      ≤ alpha * (boundaryErrSq m pm ex S (r + 1)
            + m.dt * ∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
          + 6 * ((data.c * data.rho) ^ 2 * (1 + Te) / (4 * alpha)) := h0
    _ ≤ alpha * (6 * D2 * (1 + (r : ℝ) * m.dt))
          + 6 * ((data.c * data.rho) ^ 2 * (1 + Te) / (4 * alpha)) := by
          nlinarith [hcombMul]

end E2E
end FVMNew
