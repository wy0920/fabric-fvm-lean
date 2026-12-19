import FVMNew.E2E.«09c_CleanJ4»
import FVMNew.H3SBP

set_option maxHeartbeats 1000000

/-!
# Clean time-summation-by-parts kernel for `J7`

The audited E2E `J7` estimate bounded every boundary time difference by
`sqrt (2 / dx) * sqrt (Tdiss k)`, producing an `O(dt^2 / dx)` contribution.
The correct mechanism is the discrete time SBP identity `time_sbp_dt` from
`FVMNew.H3SBP`.

This file starts the E2E bridge by proving the channel-level absorbed SBP
bound.  If a boundary coefficient sequence `a k` and its time increment satisfy
`|a k| <= c*rho` and `|a(k+1)-a k| <= c*dt*rho`, with `rho = dx^2 + dt`, then
the time-SBP boundary term is absorbed into endpoint/time error squares plus
an `O(rho^2 / alpha)` remainder, with **no** `sqrt (2 / dx)` and no inverse
power of `dx` or `dt`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

/-- One boundary channel, after time SBP and Young absorption. -/
theorem sbp_channel_le {a v : ℕ → ℝ} {dt rho c alpha Te : ℝ} {r : ℕ}
    (hdt : 0 < dt) (hc : 0 ≤ c) (hrho : 0 ≤ rho) (halpha : 0 < alpha)
    (hv0 : v 0 = 0)
    (ha : ∀ k ≤ r, |a k| ≤ c * rho)
    (hda : ∀ k < r, |a (k + 1) - a k| ≤ c * dt * rho)
    (hTe : (r : ℝ) * dt ≤ Te) :
    dt * (∑ k ∈ Finset.range (r + 1), a k * ((v (k + 1) - v k) / dt))
      ≤ alpha * (v (r + 1) ^ 2
          + dt * ∑ k ∈ Finset.range r, v (k + 1) ^ 2)
        + (c * rho) ^ 2 * (1 + Te) / (4 * alpha) := by
  let S : ℝ := ∑ k ∈ Finset.range r,
    ((a (k + 1) - a k) / dt) * v (k + 1)
  have hEq0 := time_sbp_dt (w := a) (b := fun _ => 1) (v := v) (dt := dt)
    (ne_of_gt hdt) hv0 r
  have hEq : dt * (∑ k ∈ Finset.range (r + 1),
        a k * ((v (k + 1) - v k) / dt))
      = a r * v (r + 1) - dt * S := by
    simpa only [mul_one, sub_self, zero_div, zero_mul, mul_zero, add_zero, S] using hEq0
  have hbound : dt * (∑ k ∈ Finset.range (r + 1),
        a k * ((v (k + 1) - v k) / dt))
      ≤ |a r| * |v (r + 1)| + dt * (∑ k ∈ Finset.range r,
          |((a (k + 1) - a k) / dt)| * |v (k + 1)|) := by
    rw [hEq]
    have htri : a r * v (r + 1) - dt * S
        ≤ |a r * v (r + 1)| + dt * |S| := by
      have h1 : a r * v (r + 1) ≤ |a r * v (r + 1)| := le_abs_self _
      have h2 : -dt * S ≤ dt * |S| := by
        have h := le_abs_self (-dt * S)
        have h' : |-dt * S| = dt * |S| := by
          rw [abs_mul, abs_neg, abs_of_pos hdt]
        rw [h'] at h
        exact h
      linarith
    refine htri.trans ?_
    rw [abs_mul]
    rw [show |a r| * |v (r + 1)| + dt * |S|
        = |a r| * |v (r + 1)|
          + dt * |∑ k ∈ Finset.range r,
              ((a (k + 1) - a k) / dt) * v (k + 1)| by rfl]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k hk
    rw [abs_mul]
  have hpt_end : |a r| * |v (r + 1)| ≤ (c * rho) * |v (r + 1)| :=
    mul_le_mul_of_nonneg_right (ha r le_rfl) (abs_nonneg _)
  have hpt_sum : dt * (∑ k ∈ Finset.range r,
        |((a (k + 1) - a k) / dt)| * |v (k + 1)|)
      ≤ dt * (∑ k ∈ Finset.range r, (c * rho) * |v (k + 1)|) := by
    apply mul_le_mul_of_nonneg_left _ hdt.le
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < r := Finset.mem_range.mp hk
    have hdiv : |((a (k + 1) - a k) / dt)| ≤ c * rho := by
      rw [abs_div, abs_of_pos hdt]
      have h := hda k hklt
      exact (div_le_iff₀ hdt).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using h)
    exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  have hYend := young_abs_le (eps := alpha) halpha (a := c * rho) (b := v (r + 1))
  -- `young_abs_le` is `|(c*rho)*v| ≤ alpha*(c*rho)^2 + v^2/(4*alpha)`;
  -- symmetrize to the form used here.
  have hYend' : (c * rho) * |v (r + 1)|
      ≤ alpha * v (r + 1) ^ 2 + (c * rho) ^ 2 / (4 * alpha) := by
    have hy := young_abs_le (eps := alpha) halpha (a := v (r + 1)) (b := c * rho)
    simpa only [abs_mul, abs_abs, abs_of_nonneg hc, abs_of_nonneg hrho,
      mul_comm, mul_left_comm, mul_assoc, pow_two] using hy
  have hYsum : ∀ k < r, (c * rho) * |v (k + 1)|
      ≤ alpha * v (k + 1) ^ 2 + (c * rho) ^ 2 / (4 * alpha) := by
    intro k hk
    have hy := young_abs_le (eps := alpha) halpha (a := v (k + 1)) (b := c * rho)
    simpa only [abs_mul, abs_abs, abs_of_nonneg hc, abs_of_nonneg hrho,
      mul_comm, mul_left_comm, mul_assoc, pow_two] using hy
  have hsumY := Finset.sum_le_sum (fun k hk => hYsum k (Finset.mem_range.mp hk))
  have hsumY' : dt * (∑ k ∈ Finset.range r, (c * rho) * |v (k + 1)|)
      ≤ alpha * (dt * ∑ k ∈ Finset.range r, v (k + 1) ^ 2)
        + dt * (((r : ℝ) * ((c * rho) ^ 2 / (4 * alpha)))) := by
    calc dt * (∑ k ∈ Finset.range r, (c * rho) * |v (k + 1)|)
        ≤ dt * (∑ k ∈ Finset.range r,
            (alpha * v (k + 1) ^ 2 + (c * rho) ^ 2 / (4 * alpha))) :=
          mul_le_mul_of_nonneg_left hsumY hdt.le
      _ = alpha * (dt * ∑ k ∈ Finset.range r, v (k + 1) ^ 2)
            + dt * ((r : ℝ) * ((c * rho) ^ 2 / (4 * alpha))) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl
            intro k hk
            ring
          · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hTeFactor : dt * ((r : ℝ) * ((c * rho) ^ 2 / (4 * alpha)))
      ≤ Te * ((c * rho) ^ 2 / (4 * alpha)) := by
    have hcoef : 0 ≤ (c * rho) ^ 2 / (4 * alpha) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right hTe hcoef
    calc dt * ((r : ℝ) * ((c * rho) ^ 2 / (4 * alpha)))
        = ((r : ℝ) * dt) * ((c * rho) ^ 2 / (4 * alpha)) := by ring
      _ ≤ Te * ((c * rho) ^ 2 / (4 * alpha)) := this
  calc dt * (∑ k ∈ Finset.range (r + 1),
        a k * ((v (k + 1) - v k) / dt))
      ≤ |a r| * |v (r + 1)| + dt * (∑ k ∈ Finset.range r,
          |((a (k + 1) - a k) / dt)| * |v (k + 1)|) := hbound
    _ ≤ (c * rho) * |v (r + 1)| + dt * (∑ k ∈ Finset.range r,
          (c * rho) * |v (k + 1)|) := add_le_add hpt_end hpt_sum
    _ ≤ (alpha * v (r + 1) ^ 2 + (c * rho) ^ 2 / (4 * alpha))
          + (alpha * (dt * ∑ k ∈ Finset.range r, v (k + 1) ^ 2)
            + Te * ((c * rho) ^ 2 / (4 * alpha))) := add_le_add hYend' (hsumY'.trans (by linarith))
    _ = alpha * (v (r + 1) ^ 2
          + dt * ∑ k ∈ Finset.range r, v (k + 1) ^ 2)
        + (c * rho) ^ 2 * (1 + Te) / (4 * alpha) := by
          field_simp [ne_of_gt halpha]
          ring

end E2E
end FVMNew
