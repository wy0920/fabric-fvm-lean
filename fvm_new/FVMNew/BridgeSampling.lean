import FVM.Model.Assumptions
import FVM.Discrete.Operators
import FVMNew.ErrorEq

/-!
# Sampling interface for the H1–H3 bridge (first definitions)

This file is the beginning of the bridge from the continuous model in
`FVM.Model.Assumptions` to the discrete arrays used by `FVMNew`.

* `sample2 u dx dt k j = u (j*dx) (k*dt)` samples a continuous space-time
  function on the grid.
* The first lemmas are purely definitional (differences of sampled arrays).
* The `FVM.H1.sample*` lemmas specialize H1's pointwise bounds to samples.

Nothing in `Theorem1Endpoint` depends on this file yet; it is the
first layer of the still-open H1–H3 bridge.
-/

namespace FVMNew

open FVM

/-- Sample a continuous space-time function `u : ℝ → ℝ → ℝ` on the grid. -/
noncomputable def sample2 (u : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => u (j * dx) (k * dt)

@[simp] theorem sample2_apply (u : ℝ → ℝ → ℝ) (dx dt : ℝ) (k j : ℕ) :
    sample2 u dx dt k j = u (j * dx) (k * dt) := rfl

/-- Difference of two sampled arrays is the sampling of the pointwise difference. -/
theorem sub2_sample2 (u v : ℝ → ℝ → ℝ) (dx dt : ℝ) (k j : ℕ) :
    sub2 (sample2 u dx dt) (sample2 v dx dt) k j
      = (u (j * dx) (k * dt) - v (j * dx) (k * dt)) := by
  simp [sub2, sample2]

/-- Time difference of a sampled array, evaluated at time layer `k`. -/
theorem dtDiff_sample2 (u : ℝ → ℝ → ℝ) (dx dt : ℝ) (k j : ℕ) :
    dtDiff dt (sample2 u dx dt) k j
      = (u (j * dx) ((k + 1) * dt) - u (j * dx) (k * dt)) / dt := by
  simp [dtDiff, sample2]

/-- H1 pointwise bounds transferred to sampled arrays. -/
theorem H1.sample_T_mem {p : Params} {R : PhysRange} {T Ca Wtilde : ℝ → ℝ → ℝ}
    (h1 : FVM.H1 p R T Ca Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hx0 : 0 ≤ (j : ℝ) * dx) (hxL : (j : ℝ) * dx ≤ p.L)
    (ht0 : 0 ≤ (k : ℝ) * dt) (htL : (k : ℝ) * dt ≤ p.Te) :
    R.T_min ≤ sample2 T dx dt k j ∧ sample2 T dx dt k j ≤ R.T_max :=
  h1.T_mem (j * dx) (k * dt) hx0 hxL ht0 htL

theorem H1.sample_Ca_mem {p : Params} {R : PhysRange} {T Ca Wtilde : ℝ → ℝ → ℝ}
    (h1 : FVM.H1 p R T Ca Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hx0 : 0 ≤ (j : ℝ) * dx) (hxL : (j : ℝ) * dx ≤ p.L)
    (ht0 : 0 ≤ (k : ℝ) * dt) (htL : (k : ℝ) * dt ≤ p.Te) :
    R.Ca_min ≤ sample2 Ca dx dt k j ∧ sample2 Ca dx dt k j ≤ R.Ca_max :=
  h1.Ca_mem (j * dx) (k * dt) hx0 hxL ht0 htL

theorem H1.sample_Wtilde_mem {p : Params} {R : PhysRange} {T Ca Wtilde : ℝ → ℝ → ℝ}
    (h1 : FVM.H1 p R T Ca Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hx0 : 0 ≤ (j : ℝ) * dx) (hxL : (j : ℝ) * dx ≤ p.L)
    (ht0 : 0 ≤ (k : ℝ) * dt) (htL : (k : ℝ) * dt ≤ p.Te) :
    R.W_min ≤ sample2 Wtilde dx dt k j ∧ sample2 Wtilde dx dt k j ≤ R.W_max :=
  h1.Wtilde_mem (j * dx) (k * dt) hx0 hxL ht0 htL

end FVMNew
