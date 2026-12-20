import FVMNew.E2E.«06k_PhaseSensitivity»

/-! # Robin flux cancellation for the actual heat and vapor half cells -/

noncomputable section

open FVM

namespace FVMNew.E2E

namespace WaterSide

def inwardSign : WaterSide → ℝ
  | left => 1
  | right => -1

theorem inward_sub (s : WaterSide) (m : MeshSpec) :
    s.inward m - s.point m = m.dx * s.inwardSign := by
  cases s <;> simp [inward, point, inwardSign]

end WaterSide

/-- The two Robin channels share the endpoint geometry but not the diffusion
coefficient: heat uses an old face average and vapor an old nodal value. -/
inductive RobinField where
  | heat | vapor

namespace RobinField

def trace {m : MeshSpec} {pm : PhysModel} (ex : ExactSolutionData m pm) :
    RobinField → ℕ → ℕ → ℝ
  | heat => ex.Tex
  | vapor => ex.Caex

def residual (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) :
    RobinField → WaterSide → ℕ → ℝ
  | heat, .left => R1Lex m pm ex
  | heat, .right => R1Rex m pm ex
  | vapor, .left => R2Lex m pm ex
  | vapor, .right => R2Rex m pm ex

def diffusion (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (s : WaterSide) (k : ℕ) : RobinField → ℝ
  | heat => keFace m pm ex.Wex ex.Cfex k (s.face m)
  | vapor => Dnode pm ex.Wex k (s.node m)

/-- Boundary transfer term with the sign of the physical `+x` flux,
as opposed to the sign of the inward flux. -/
def transfer (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) :
    RobinField → WaterSide → ℕ → ℝ
  | heat, .left, k => (ex.Tex k 0 - pm.Tin k) / pm.Rt0
  | heat, .right, k => (pm.Tenv k - ex.Tex k m.M) / (pm.Rt1 + 1 / pm.ht)
  | vapor, .left, k => (ex.Caex k 0 - pm.Cain k) / pm.Rd0
  | vapor, .right, k => (pm.Caenv k - ex.Caex k m.M) / (pm.Rd1 + 1 / pm.hc)

/-- Storage minus discrete transport and source, before subtracting
the diffusion term. This uses the exact sampled sorption of the scheme. -/
def bulk (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (s : WaterSide) (k : ℕ) : RobinField → ℝ
  | heat => cvN m pm ex.Wex ex.Cfex k (s.node m) * dtDiff m.dt ex.Tex k (s.node m)
      - Acoef m pm ex.Tex ex.Caex ex.Wex ex.Cfex k (s.face m) * dxDiff m.dx (ex.Tex (k + 1)) (s.face m)
      - pm.lam ((s.node m : ℝ) * m.dx) (k * m.dt) *
        (gamLin pm ex.Tex ex.Caex ex.Wex k (s.node m) + gamS m pm ex.Wex ex.Cfex k (s.node m))
  | vapor => epsN pm ex.Wex k (s.node m) * dtDiff m.dt ex.Caex k (s.node m)
      - Bcoef m pm ex.Tex ex.Caex ex.Wex k (s.face m) * dxDiff m.dx (ex.Caex (k + 1)) (s.face m)
      + (gamLin pm ex.Tex ex.Caex ex.Wex k (s.node m) + gamS m pm ex.Wex ex.Cfex k (s.node m))

theorem residual_eq (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (q : RobinField) (s : WaterSide) (k : ℕ) :
    q.residual m pm ex s k = q.bulk m pm ex s k - (2 / m.dx) * s.inwardSign *
      (diffusion m pm ex s k q * dxDiff m.dx (q.trace ex (k + 1)) (s.face m) -
        q.transfer m pm ex s (k + 1)) := by
  cases q <;> cases s <;>
    simp only [residual, bulk, diffusion, transfer, trace, WaterSide.node, WaterSide.face,
      WaterSide.inwardSign, R1Lex, R1Rex, R2Lex, R2Rex, rhsTLeft, rhsTRight, rhsCaLeft, rhsCaRight,
      rhsTLeftWithSorption, rhsTRightWithSorption, rhsCaLeftWithSorption, rhsCaRightWithSorption,
      Nat.cast_zero, zero_mul] <;> ring

end RobinField

private theorem signed_slope_eq (m : MeshSpec) (s : WaterSide) (u : ℕ → ℝ) :
    s.inwardSign * dxDiff m.dx u (s.face m) = (u (s.neighbor m) - u (s.node m)) / m.dx := by
  have hm : m.M - 1 + 1 = m.M := by have := m.hM; omega
  cases s
  · simp [WaterSide.inwardSign, WaterSide.neighbor, WaterSide.node, WaterSide.face, dxDiff]
  · simp [WaterSide.inwardSign, WaterSide.neighbor, WaterSide.node, WaterSide.face, dxDiff, hm]; ring

/-- Cancel the new-time Robin transfer with the linear part of the new-time
one-sided slope. The old discrete coefficient does not cancel: its
difference from the new Robin coefficient is an explicit residual term. -/
theorem scaled_robinResidual_eq {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}
    {q : RobinField} {s : WaterSide} {k : ℕ} {f : ℝ → ℝ} {Dnew : ℝ}
    (hn : q.trace ex (k + 1) (s.node m) = f (s.point m))
    (hi : q.trace ex (k + 1) (s.neighbor m) = f (s.inward m))
    (hRobin : q.transfer m pm ex s (k + 1) = Dnew * deriv f (s.point m)) :
    m.dx / 2 * q.residual m pm ex s k =
      m.dx / 2 * (q.bulk m pm ex s k - RobinField.diffusion m pm ex s k q *
        iteratedDeriv 2 f (s.point m)) -
      (RobinField.diffusion m pm ex s k q - Dnew) * (s.inwardSign * deriv f (s.point m)) -
      RobinField.diffusion m pm ex s k q * halfCellFluxDefect m.dx (s.point m) (s.inward m) f := by
  have hh : m.dx ≠ 0 := m.dx_pos.ne'
  have hs := signed_slope_eq m s (q.trace ex (k + 1))
  rw [hn, hi] at hs
  rw [q.residual_eq, hRobin, halfCellFluxDefect, s.inward_sub,
    mul_div_cancel_left₀ _ hh]
  have heq : m.dx / 2 * (2 / m.dx) = 1 := by field_simp
  calc
    _ = m.dx / 2 * q.bulk m pm ex s k -
        (RobinField.diffusion m pm ex s k q * (s.inwardSign * dxDiff m.dx (q.trace ex (k + 1)) (s.face m)) -
          s.inwardSign * (Dnew * deriv f (s.point m))) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, heq]; ring
    _ = _ := by rw [hs]; ring

/-- For heat, take `Dx` to be the old boundary conductivity derivative.
The leading inward half-step of the face average cancels the `Kₑₓ Tₓ`
part of the divergence-form PDE. For non-divergence vapor use `Dx = 0`.
This is an exact subtraction, not a bound on the corrected coefficient. -/
theorem scaled_robinResidual_eq_corrected {m : MeshSpec} {pm : PhysModel}
    {ex : ExactSolutionData m pm} {q : RobinField} {s : WaterSide} {k : ℕ}
    {f : ℝ → ℝ} {Dnew : ℝ} (Dx : ℝ)
    (hn : q.trace ex (k + 1) (s.node m) = f (s.point m))
    (hi : q.trace ex (k + 1) (s.neighbor m) = f (s.inward m))
    (hRobin : q.transfer m pm ex s (k + 1) = Dnew * deriv f (s.point m)) :
    let A := RobinField.diffusion m pm ex s k q
    let G := deriv f (s.point m)
    m.dx / 2 * q.residual m pm ex s k =
      m.dx / 2 * (q.bulk m pm ex s k - A * iteratedDeriv 2 f (s.point m) - Dx * G) -
      (A - Dnew - m.dx / 2 * s.inwardSign * Dx) * (s.inwardSign * G) -
      A * halfCellFluxDefect m.dx (s.point m) (s.inward m) f := by
  dsimp only
  rw [scaled_robinResidual_eq hn hi hRobin]
  cases s <;> simp only [WaterSide.inwardSign] <;> ring

/-- The geometric sampling hypotheses of the cancellation theorem follow
from global exact macro sampling, on both sides and for either field. -/
theorem MacroExactSamples.robinSlopeSamples {m : MeshSpec} {pm : PhysModel}
    {ex : ExactSolutionData m pm} {T V w : ℝ → ℝ → ℝ} (d : MacroExactSamples ex T V w)
    (q : RobinField) (s : WaterSide) {k : ℕ} (hk : k ≤ m.N) :
    let f := match q with | .heat => T (k * m.dt) | .vapor => V (k * m.dt)
    q.trace ex k (s.node m) = f (s.point m) ∧ q.trace ex k (s.neighbor m) = f (s.inward m) := by
  have hn : s.node m ≤ m.M := by cases s <;> simp [WaterSide.node]
  have hi : s.neighbor m ≤ m.M := by
    cases s
    · exact (by have := m.hM; omega : 1 ≤ m.M)
    · exact Nat.sub_le _ _
  cases q
  · exact ⟨by simpa only [RobinField.trace, waterBoundary_node_coord] using d.temperature k hk _ hn,
      by simpa only [RobinField.trace, waterBoundary_neighbor_coord] using d.temperature k hk _ hi⟩
  · exact ⟨by simpa only [RobinField.trace, waterBoundary_node_coord] using d.vapor k hk _ hn,
      by simpa only [RobinField.trace, waterBoundary_neighbor_coord] using d.vapor k hk _ hi⟩

/-- Combine bounds on the corrected physical terms to get the actual
residual rate. In particular only the *corrected* face mismatch needs
an `O(dx² + dt)` rate; the bulk difference needs `O(dx + dt)`. -/
theorem scaled_robinResidual_rate_of_corrected_terms {m : MeshSpec} {pm : PhysModel}
    {ex : ExactSolutionData m pm} {q : RobinField} {s : WaterSide} {r : ℕ}
    {f : ℕ → ℝ → ℝ} {Dnew Dx : ℕ → ℝ} {CB CA CJ CG CF : ℝ}
    (hmesh : m.dx ≤ 1)
    (hn : ∀ k ≤ r, q.trace ex (k + 1) (s.node m) = f k (s.point m))
    (hi : ∀ k ≤ r, q.trace ex (k + 1) (s.neighbor m) = f k (s.inward m))
    (hRobin : ∀ k ≤ r, q.transfer m pm ex s (k + 1) = Dnew k * deriv (f k) (s.point m))
    (hb : PrefixRate r m.dt (CB * (m.dx + m.dt)) (fun k =>
      q.bulk m pm ex s k - RobinField.diffusion m pm ex s k q * iteratedDeriv 2 (f k) (s.point m) -
        Dx k * deriv (f k) (s.point m)))
    (ha : PrefixRate r m.dt CA (fun k => RobinField.diffusion m pm ex s k q))
    (hj : PrefixRate r m.dt (CJ * (m.dx ^ 2 + m.dt)) (fun k =>
      RobinField.diffusion m pm ex s k q - Dnew k - m.dx / 2 * s.inwardSign * Dx k))
    (hg : PrefixRate r m.dt CG (fun k => s.inwardSign * deriv (f k) (s.point m)))
    (hf : PrefixRate r m.dt (CF * m.dx ^ 2) (fun k => halfCellFluxDefect m.dx (s.point m) (s.inward m) (f k))) :
    PrefixRate r m.dt ((CB / 2 + 2 * CG * CJ + 2 * CA * CF) * (m.dx ^ 2 + m.dt))
      (fun k => m.dx / 2 * q.residual m pm ex s k) := by
  have hB : 0 ≤ CB := nonneg_of_mul_nonneg_left hb.nonneg (add_pos m.dx_pos m.dt_pos)
  have hF : 0 ≤ CF := nonneg_of_mul_nonneg_left hf.nonneg (pow_pos m.dx_pos 2)
  have hb' : m.dx / 2 * (CB * (m.dx + m.dt)) ≤ CB / 2 * (m.dx ^ 2 + m.dt) := by
    calc
      _ = CB / 2 * (m.dx ^ 2 + m.dx * m.dt) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have h := mul_le_mul_of_nonneg_right hmesh m.dt_pos.le
        linarith) (by positivity)
  have hf' : 2 * CA * (CF * m.dx ^ 2) ≤ 2 * CA * CF * (m.dx ^ 2 + m.dt) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right m.dt_pos.le)
      (mul_nonneg (mul_nonneg (by norm_num) ha.nonneg) hF)
  have h := (((hb.const_mul (div_nonneg m.dx_pos.le (by norm_num : (0 : ℝ) ≤ 2))).sub (hj.mul hg)).sub (ha.mul hf))
  refine (h.mono m.dt_pos.le ?_).congr (fun k hk => (scaled_robinResidual_eq_corrected (Dx k)
    (hn k hk) (hi k hk) (hRobin k hk)).symm)
  calc
    _ ≤ CB / 2 * (m.dx ^ 2 + m.dt) + 2 * (CJ * (m.dx ^ 2 + m.dt)) * CG +
        2 * CA * CF * (m.dx ^ 2 + m.dt) := add_le_add (add_le_add hb' le_rfl) hf'
    _ = _ := by ring

end FVMNew.E2E
