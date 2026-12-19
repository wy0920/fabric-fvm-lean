import FVMNew.E2E.«10_EstimateJ6_J7»
import FVMNew.GronwallFinal
import FVMNew.ZeroInitAbsorb

/-!
# E2E 11: Gronwall step

The E2E energy chains feed the same scalar discrete Gronwall lemma that was
verified for the one-scale model.  This module exposes that lemma under the
E2E namespace and will host the final `pre_absorb_step` /
`inductive_step_bound` wrappers.
-/

noncomputable section

namespace FVMNew
namespace E2E

/-- Scalar discrete Gronwall bound used at the end of the E2E induction. -/
theorem gronwall_step_bound {S : ℕ → ℝ} {M0 M2 D2 dt Te : ℝ}
    (hM0 : 0 < M0) (hdt : 0 ≤ dt) (hS : ∀ k, 0 ≤ S k) {l : ℕ}
    (hTe : (l : ℝ) * dt ≤ Te)
    (hS0 : S 0 = 4 * M2 * D2)
    (hrec : ∀ k, k ≤ l → S (k + 1) ≤ (1 + 8 * M0 * dt) * S k) :
    S l ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2 :=
  FVMNew.gronwall_final hM0 hdt hS hTe hS0 hrec

/-- Zero-initial quadratic endpoint absorption reused in the E2E induction. -/
theorem zero_init_L2_absorb_step {v : ℕ → ℝ} {dt eps : ℝ}
    (hdt : 0 < dt) (heps : 0 < eps) (hv0 : v 0 = 0) {m : ℕ} :
    (v m) ^ 2
      ≤ eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) - v k) / dt) ^ 2)
        + dt / (2 * eps) *
          (∑ k ∈ Finset.range m, ((v (k + 1)) ^ 2 + (v k) ^ 2)) :=
  FVMNew.zero_init_L2_absorb hdt heps hv0

end E2E
end FVMNew
