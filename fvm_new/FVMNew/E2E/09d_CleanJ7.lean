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

/-- Sum of the six squared macro boundary errors at time layer `t`. -/
def boundaryErrSq (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (t : ℕ) : ℝ :=
  errT ex S t 0 ^ 2 + errT ex S t m.M ^ 2
    + errCa ex S t 0 ^ 2 + errCa ex S t m.M ^ 2
    + errW ex S t 0 ^ 2 + errW ex S t m.M ^ 2

/-- Explicit coefficient-growth hypotheses for the six boundary channels of
`J7`.  For actual half-cell residuals these follow from the residual and its
time-difference being `O(dx²+dt)` together with fixed bounds on `muT`, `muC`;
that analytic bridge is intentionally kept visible here. -/
structure BoundarySBPData (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (r : ℕ) where
  c : ℝ
  c_nonneg : 0 ≤ c
  aTL : ℕ → ℝ
  aTR : ℕ → ℝ
  aCL : ℕ → ℝ
  aCR : ℕ → ℝ
  aWL : ℕ → ℝ
  aWR : ℕ → ℝ
  aTL_eq : ∀ k ≤ r, aTL k = muT m pm S k 0 * (m.dx / 2 * R1Lex m pm ex k)
  aTR_eq : ∀ k ≤ r, aTR k = muT m pm S k m.M * (m.dx / 2 * R1Rex m pm ex k)
  aCL_eq : ∀ k ≤ r, aCL k = muC m pm S k 0 * (m.dx / 2 * R2Lex m pm ex k)
  aCR_eq : ∀ k ≤ r, aCR k = muC m pm S k m.M * (m.dx / 2 * R2Rex m pm ex k)
  aWL_eq : ∀ k ≤ r, aWL k = m.dx / 2 * R3Lex m pm ex k
  aWR_eq : ∀ k ≤ r, aWR k = m.dx / 2 * R3Rex m pm ex k
  rho : ℝ
  rho_def : rho = m.dx ^ 2 + m.dt
  rho_nonneg : 0 ≤ rho
  abs_TL : ∀ k ≤ r, |aTL k| ≤ c * rho
  abs_TR : ∀ k ≤ r, |aTR k| ≤ c * rho
  abs_CL : ∀ k ≤ r, |aCL k| ≤ c * rho
  abs_CR : ∀ k ≤ r, |aCR k| ≤ c * rho
  abs_WL : ∀ k ≤ r, |aWL k| ≤ c * rho
  abs_WR : ∀ k ≤ r, |aWR k| ≤ c * rho
  diff_TL : ∀ k < r, |aTL (k + 1) - aTL k| ≤ c * m.dt * rho
  diff_TR : ∀ k < r, |aTR (k + 1) - aTR k| ≤ c * m.dt * rho
  diff_CL : ∀ k < r, |aCL (k + 1) - aCL k| ≤ c * m.dt * rho
  diff_CR : ∀ k < r, |aCR (k + 1) - aCR k| ≤ c * m.dt * rho
  diff_WL : ∀ k < r, |aWL (k + 1) - aWL k| ≤ c * m.dt * rho
  diff_WR : ∀ k < r, |aWR (k + 1) - aWR k| ≤ c * m.dt * rho

/-- Restrict boundary SBP data to a shorter time prefix. -/
def BoundarySBPData.restrict {r r' : ℕ} (data : BoundarySBPData m pm hyp ex S r)
    (hr : r' ≤ r) : BoundarySBPData m pm hyp ex S r' where
  c := data.c
  c_nonneg := data.c_nonneg
  aTL := data.aTL
  aTR := data.aTR
  aCL := data.aCL
  aCR := data.aCR
  aWL := data.aWL
  aWR := data.aWR
  aTL_eq := fun k hk => data.aTL_eq k (le_trans hk hr)
  aTR_eq := fun k hk => data.aTR_eq k (le_trans hk hr)
  aCL_eq := fun k hk => data.aCL_eq k (le_trans hk hr)
  aCR_eq := fun k hk => data.aCR_eq k (le_trans hk hr)
  aWL_eq := fun k hk => data.aWL_eq k (le_trans hk hr)
  aWR_eq := fun k hk => data.aWR_eq k (le_trans hk hr)
  rho := data.rho
  rho_def := data.rho_def
  rho_nonneg := data.rho_nonneg
  abs_TL := fun k hk => data.abs_TL k (le_trans hk hr)
  abs_TR := fun k hk => data.abs_TR k (le_trans hk hr)
  abs_CL := fun k hk => data.abs_CL k (le_trans hk hr)
  abs_CR := fun k hk => data.abs_CR k (le_trans hk hr)
  abs_WL := fun k hk => data.abs_WL k (le_trans hk hr)
  abs_WR := fun k hk => data.abs_WR k (le_trans hk hr)
  diff_TL := fun k hk => data.diff_TL k (lt_of_lt_of_le hk hr)
  diff_TR := fun k hk => data.diff_TR k (lt_of_lt_of_le hk hr)
  diff_CL := fun k hk => data.diff_CL k (lt_of_lt_of_le hk hr)
  diff_CR := fun k hk => data.diff_CR k (lt_of_lt_of_le hk hr)
  diff_WL := fun k hk => data.diff_WL k (lt_of_lt_of_le hk hr)
  diff_WR := fun k hk => data.diff_WR k (lt_of_lt_of_le hk hr)

theorem errT_zero_of_initialMatch {ex : ExactSolutionData m pm}
    {S : FourVarSolution m pm} (hmatch : InitialMatch ex S) {j : ℕ} (hj : j ≤ m.M) :
    errT ex S 0 j = 0 := by
  unfold errT
  rw [(hmatch.1 j hj).1]
  ring

theorem errCa_zero_of_initialMatch {ex : ExactSolutionData m pm}
    {S : FourVarSolution m pm} (hmatch : InitialMatch ex S) {j : ℕ} (hj : j ≤ m.M) :
    errCa ex S 0 j = 0 := by
  unfold errCa
  rw [(hmatch.1 j hj).2.1]
  ring

theorem errW_zero_of_initialMatch {ex : ExactSolutionData m pm}
    {S : FourVarSolution m pm} (hmatch : InitialMatch ex S) {j : ℕ} (hj : j ≤ m.M) :
    errW ex S 0 j = 0 := by
  unfold errW
  rw [(hmatch.1 j hj).2.2]
  ring

/-- Six-channel time-SBP absorbed bound for the actual E2E boundary term `J7`.
Compared with the audited estimate, the `sqrt (2 / dx)` boundary loss is gone;
all terms are boundary error squares, their time sums, or the explicit
`O(rho²)` truncation remainder. -/
theorem sum_J7_sbp_le (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) {r : ℕ}
    (hmatch : InitialMatch ex S) (data : BoundarySBPData m pm hyp ex S r)
    {alpha Te : ℝ} (halpha : 0 < alpha)
    (hTe : (r : ℝ) * m.dt ≤ Te) :
    m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
      ≤ alpha * (boundaryErrSq m pm ex S (r + 1)
          + m.dt * ∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
        + 6 * ((data.c * data.rho) ^ 2 * (1 + Te) / (4 * alpha)) := by
  let vTL : ℕ → ℝ := fun k => errT ex S k 0
  let vTR : ℕ → ℝ := fun k => errT ex S k m.M
  let vCL : ℕ → ℝ := fun k => errCa ex S k 0
  let vCR : ℕ → ℝ := fun k => errCa ex S k m.M
  let vWL : ℕ → ℝ := fun k => errW ex S k 0
  let vWR : ℕ → ℝ := fun k => errW ex S k m.M
  have hTL := sbp_channel_le (a := data.aTL) (v := vTL) (dt := m.dt)
    (rho := data.rho) (c := data.c) (alpha := alpha) (Te := Te) (r := r)
    m.dt_pos data.c_nonneg data.rho_nonneg halpha
    (by simpa only [vTL] using errT_zero_of_initialMatch hmatch (Nat.zero_le _))
    data.abs_TL data.diff_TL hTe
  have hTR := sbp_channel_le (a := data.aTR) (v := vTR) (dt := m.dt)
    (rho := data.rho) (c := data.c) (alpha := alpha) (Te := Te) (r := r)
    m.dt_pos data.c_nonneg data.rho_nonneg halpha
    (by simpa only [vTR] using errT_zero_of_initialMatch hmatch le_rfl)
    data.abs_TR data.diff_TR hTe
  have hCL := sbp_channel_le (a := data.aCL) (v := vCL) (dt := m.dt)
    (rho := data.rho) (c := data.c) (alpha := alpha) (Te := Te) (r := r)
    m.dt_pos data.c_nonneg data.rho_nonneg halpha
    (by simpa only [vCL] using errCa_zero_of_initialMatch hmatch (Nat.zero_le _))
    data.abs_CL data.diff_CL hTe
  have hCR := sbp_channel_le (a := data.aCR) (v := vCR) (dt := m.dt)
    (rho := data.rho) (c := data.c) (alpha := alpha) (Te := Te) (r := r)
    m.dt_pos data.c_nonneg data.rho_nonneg halpha
    (by simpa only [vCR] using errCa_zero_of_initialMatch hmatch le_rfl)
    data.abs_CR data.diff_CR hTe
  have hWL := sbp_channel_le (a := data.aWL) (v := vWL) (dt := m.dt)
    (rho := data.rho) (c := data.c) (alpha := alpha) (Te := Te) (r := r)
    m.dt_pos data.c_nonneg data.rho_nonneg halpha
    (by simpa only [vWL] using errW_zero_of_initialMatch hmatch (Nat.zero_le _))
    data.abs_WL data.diff_WL hTe
  have hWR := sbp_channel_le (a := data.aWR) (v := vWR) (dt := m.dt)
    (rho := data.rho) (c := data.c) (alpha := alpha) (Te := Te) (r := r)
    m.dt_pos data.c_nonneg data.rho_nonneg halpha
    (by simpa only [vWR] using errW_zero_of_initialMatch hmatch le_rfl)
    data.abs_WR data.diff_WR hTe
  have hJ7 : m.dt * (∑ k ∈ Finset.range (r + 1), J7 m pm ex S k)
      = m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aTL k * ((vTL (k + 1) - vTL k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aTR k * ((vTR (k + 1) - vTR k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aCL k * ((vCL (k + 1) - vCL k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aCR k * ((vCR (k + 1) - vCR k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aWL k * ((vWL (k + 1) - vWL k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aWR k * ((vWR (k + 1) - vWR k) / m.dt)) := by
    unfold J7
    simp only [dtErrT, dtErrCa, dtErrW]
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (r + 1),
        m.dt * (muT m pm S k 0 * (m.dx / 2 * R1Lex m pm ex k)
                * ((errT ex S (k + 1) 0 - errT ex S k 0) / m.dt)
            + muT m pm S k m.M * (m.dx / 2 * R1Rex m pm ex k)
                * ((errT ex S (k + 1) m.M - errT ex S k m.M) / m.dt)
            + muC m pm S k 0 * (m.dx / 2 * R2Lex m pm ex k)
                * ((errCa ex S (k + 1) 0 - errCa ex S k 0) / m.dt)
            + muC m pm S k m.M * (m.dx / 2 * R2Rex m pm ex k)
                * ((errCa ex S (k + 1) m.M - errCa ex S k m.M) / m.dt)
            + (m.dx / 2 * R3Lex m pm ex k)
                * ((errW ex S (k + 1) 0 - errW ex S k 0) / m.dt)
            + (m.dx / 2 * R3Rex m pm ex k)
                * ((errW ex S (k + 1) m.M - errW ex S k m.M) / m.dt))
        = m.dt * (data.aTL k * ((vTL (k + 1) - vTL k) / m.dt)
            + data.aTR k * ((vTR (k + 1) - vTR k) / m.dt)
            + data.aCL k * ((vCL (k + 1) - vCL k) / m.dt)
            + data.aCR k * ((vCR (k + 1) - vCR k) / m.dt)
            + data.aWL k * ((vWL (k + 1) - vWL k) / m.dt)
            + data.aWR k * ((vWR (k + 1) - vWR k) / m.dt)) := by
      intro k hk
      have hkR : k ≤ r := by have := Finset.mem_range.mp hk; omega
      rw [data.aTL_eq k hkR, data.aTR_eq k hkR, data.aCL_eq k hkR,
        data.aCR_eq k hkR, data.aWL_eq k hkR, data.aWR_eq k hkR]
    rw [Finset.sum_congr rfl hterm]
    simp only [mul_add, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hTL hTR) hCL) hCR) hWL) hWR
  have hsum' : m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aTL k * ((vTL (k + 1) - vTL k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aTR k * ((vTR (k + 1) - vTR k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aCL k * ((vCL (k + 1) - vCL k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aCR k * ((vCR (k + 1) - vCR k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aWL k * ((vWL (k + 1) - vWL k) / m.dt))
        + m.dt * (∑ k ∈ Finset.range (r + 1),
            data.aWR k * ((vWR (k + 1) - vWR k) / m.dt))
      ≤ alpha * (boundaryErrSq m pm ex S (r + 1)
          + m.dt * ∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
        + 6 * ((data.c * data.rho) ^ 2 * (1 + Te) / (4 * alpha)) := by
    refine hsum.trans (le_of_eq ?_)
    have hBsum : (∑ k ∈ Finset.range r, boundaryErrSq m pm ex S (k + 1))
        = (∑ k ∈ Finset.range r, vTL (k + 1) ^ 2)
          + (∑ k ∈ Finset.range r, vTR (k + 1) ^ 2)
          + (∑ k ∈ Finset.range r, vCL (k + 1) ^ 2)
          + (∑ k ∈ Finset.range r, vCR (k + 1) ^ 2)
          + (∑ k ∈ Finset.range r, vWL (k + 1) ^ 2)
          + (∑ k ∈ Finset.range r, vWR (k + 1) ^ 2) := by
      dsimp only [boundaryErrSq, vTL, vTR, vCL, vCR, vWL, vWR]
      simp only [Finset.sum_add_distrib]
    rw [hBsum]
    dsimp only [boundaryErrSq, vTL, vTR, vCL, vCR, vWL, vWR]
    ring
  rw [hJ7]
  exact hsum'

end E2E
end FVMNew
