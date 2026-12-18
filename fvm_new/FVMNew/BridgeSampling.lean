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

/-- Sample a one-dimensional continuous coefficient (e.g. `p.Cv`) at the nodes. -/
noncomputable def sample1 (f : ℝ → ℝ) (dx : ℝ) : ℕ → ℝ :=
  fun j => f (j * dx)

/-- Sampled `C_v(Wtot)` coefficient array. -/
noncomputable def sampledCv (p : Params) (Wtot : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.Cv (sample2 Wtot dx dt k j)

/-- Sampled `K_e(Wtot)` coefficient array. -/
noncomputable def sampledKe (p : Params) (Wtot : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.Ke (sample2 Wtot dx dt k j)

/-- Sampled `D_w(Wtilde)` coefficient array. -/
noncomputable def sampledDw (p : Params) (Wtilde : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.Dw (sample2 Wtilde dx dt k j)

/-- Sampled `ε(Wtilde)` coefficient array. -/
noncomputable def sampledEps (p : Params) (Wtilde : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => FVM.eps p (sample2 Wtilde dx dt k j)

/-- Sampled `u` coefficient array. -/
noncomputable def sampledU (p : Params) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.u (j * dx) (k * dt)

/-- Sampled `λ` coefficient array. -/
noncomputable def sampledLam (p : Params) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.lam (j * dx) (k * dt)

/-- Sampled `Γ_ce(T,Ca)` array. -/
noncomputable def sampledGamma (p : Params) (T Ca : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.Gamma_ce (sample2 T dx dt k j) (sample2 Ca dx dt k j)

/-- Sampled `∂_T Γ_ce(T,Ca)` array. -/
noncomputable def sampledDTGamma (p : Params) (T Ca : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.dT_Gamma_ce (sample2 T dx dt k j) (sample2 Ca dx dt k j)

/-- Sampled `H(T)` array. -/
noncomputable def sampledH (p : Params) (T : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.H (sample2 T dx dt k j)

/-- Sampled `W_eq(T,Ca)` array. -/
noncomputable def sampledWeq (p : Params) (T Ca : ℝ → ℝ → ℝ) (dx dt : ℝ) : ℕ → ℕ → ℝ :=
  fun k j => p.Weq (sample2 T dx dt k j) (sample2 Ca dx dt k j)

@[simp] theorem sample2_apply (u : ℝ → ℝ → ℝ) (dx dt : ℝ) (k j : ℕ) :
    sample2 u dx dt k j = u (j * dx) (k * dt) := rfl

@[simp] theorem sample1_apply (f : ℝ → ℝ) (dx : ℝ) (j : ℕ) :
    sample1 f dx j = f (j * dx) := rfl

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

/-- H2 lower bound for the sampled `C_v(Wtot)` array. -/
theorem H2.sample_Cv_ge {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hw0 : 0 ≤ sample2 Wtot dx dt k j)
    (hwTop : sample2 Wtot dx dt k j ≤ h2.WtotTop) :
    h2.Cmin ≤ p.Cv (sample2 Wtot dx dt k j) :=
  h2.Cv_ge (sample2 Wtot dx dt k j) hw0 hwTop

/-- H2 lower bound for the sampled `K_e(Wtot)` array. -/
theorem H2.sample_Ke_ge {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hw0 : 0 ≤ sample2 Wtot dx dt k j)
    (hwTop : sample2 Wtot dx dt k j ≤ h2.WtotTop) :
    h2.Kmin ≤ p.Ke (sample2 Wtot dx dt k j) :=
  h2.Ke_ge (sample2 Wtot dx dt k j) hw0 hwTop

/-- H2 lower bound for the sampled `D_w(Wtilde)` array. -/
theorem H2.sample_Dw_ge {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hW : sample2 Wtilde dx dt k j ∈ FVM.OmegaW R) :
    h2.Dwmin ≤ p.Dw (sample2 Wtilde dx dt k j) :=
  h2.Dw_ge (sample2 Wtilde dx dt k j) hW

/-- H2 Lipschitz bound for two sampled `C_v` values. -/
theorem H2.sample_Cv_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k1 j1 k2 j2 : ℕ}
    (hw1 : 0 ≤ sample2 Wtot dx dt k1 j1) (hw1' : sample2 Wtot dx dt k1 j1 ≤ h2.WtotTop)
    (hw2 : 0 ≤ sample2 Wtot dx dt k2 j2) (hw2' : sample2 Wtot dx dt k2 j2 ≤ h2.WtotTop) :
    |p.Cv (sample2 Wtot dx dt k1 j1) - p.Cv (sample2 Wtot dx dt k2 j2)|
      ≤ h2.LCv * |sample2 Wtot dx dt k1 j1 - sample2 Wtot dx dt k2 j2| :=
  h2.Cv_lip _ _ hw1 hw1' hw2 hw2'

/-- H2 Lipschitz bound for two sampled `K_e` values. -/
theorem H2.sample_Ke_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k1 j1 k2 j2 : ℕ}
    (hw1 : 0 ≤ sample2 Wtot dx dt k1 j1) (hw1' : sample2 Wtot dx dt k1 j1 ≤ h2.WtotTop)
    (hw2 : 0 ≤ sample2 Wtot dx dt k2 j2) (hw2' : sample2 Wtot dx dt k2 j2 ≤ h2.WtotTop) :
    |p.Ke (sample2 Wtot dx dt k1 j1) - p.Ke (sample2 Wtot dx dt k2 j2)|
      ≤ h2.LK * |sample2 Wtot dx dt k1 j1 - sample2 Wtot dx dt k2 j2| :=
  h2.Ke_lip _ _ hw1 hw1' hw2 hw2'

/-- H2 Lipschitz bound for two sampled `D_w` values (membership in `Ω_W`). -/
theorem H2.sample_Dw_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k1 j1 k2 j2 : ℕ}
    (hw1 : sample2 Wtilde dx dt k1 j1 ∈ FVM.OmegaW R)
    (hw2 : sample2 Wtilde dx dt k2 j2 ∈ FVM.OmegaW R) :
    |p.Dw (sample2 Wtilde dx dt k1 j1) - p.Dw (sample2 Wtilde dx dt k2 j2)|
      ≤ h2.LDw * |sample2 Wtilde dx dt k1 j1 - sample2 Wtilde dx dt k2 j2| :=
  h2.Dw_lip _ _ hw1 hw2

/-- H2 lower bound on the sampled `ε(Wtilde)` array. -/
theorem H2.sample_eps_ge {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hw : sample2 Wtilde dx dt k j ≤ R.W_max + FVM.delta R) :
    FVM.epsMin p R ≤ FVM.eps p (sample2 Wtilde dx dt k j) :=
  h2.eps_ge hw

/-- H2 pointwise bound on the sampled `u` coefficient. -/
theorem H2.sample_u_bound {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L)
    (ht0 : 0 ≤ k * dt) (htL : k * dt ≤ p.Te) :
    |p.u (j * dx) (k * dt)| ≤ h2.u_max :=
  h2.u_bound (j * dx) (k * dt) hx0 hxL ht0 htL

/-- H2 pointwise bound on the sampled `λ` coefficient. -/
theorem H2.sample_lam_bound {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ}
    (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L)
    (ht0 : 0 ≤ k * dt) (htL : k * dt ≤ p.Te) :
    |p.lam (j * dx) (k * dt)| ≤ h2.lam_max :=
  h2.lam_bound (j * dx) (k * dt) hx0 hxL ht0 htL

/-- H2 time-Lipschitz bound for the sampled `C_v(Wtot)` array at one node. -/
theorem H2.sample_Cv_time_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k1 k2 j : ℕ}
    (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L)
    (ht10 : 0 ≤ k1 * dt) (ht1L : k1 * dt ≤ p.Te)
    (ht20 : 0 ≤ k2 * dt) (ht2L : k2 * dt ≤ p.Te) :
    |sampledCv p Wtot dx dt k1 j - sampledCv p Wtot dx dt k2 j|
      ≤ h2.LC * |(k1 : ℝ) * dt - (k2 : ℝ) * dt| :=
  h2.Cv_time_lip (j * dx) (k1 * dt) (k2 * dt) hx0 hxL ht10 ht1L ht20 ht2L

/-- H2 time-Lipschitz bound for the sampled `Wtilde` array at one node. -/
theorem H2.sample_Wtilde_time_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k1 k2 j : ℕ}
    (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L)
    (ht10 : 0 ≤ k1 * dt) (ht1L : k1 * dt ≤ p.Te)
    (ht20 : 0 ≤ k2 * dt) (ht2L : k2 * dt ≤ p.Te) :
    |sample2 Wtilde dx dt k1 j - sample2 Wtilde dx dt k2 j|
      ≤ h2.LW * |(k1 : ℝ) * dt - (k2 : ℝ) * dt| :=
  h2.Wtilde_time_lip (j * dx) (k1 * dt) (k2 * dt) hx0 hxL ht10 ht1L ht20 ht2L

/-- Time-Lipschitz bound for the sampled `ε(Wtilde)` array, derived from
`FVM.eps_sub` and the `Wtilde` time-Lipschitz bound. -/
theorem H2.sample_eps_time_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k1 k2 j : ℕ}
    (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L)
    (ht10 : 0 ≤ k1 * dt) (ht1L : k1 * dt ≤ p.Te)
    (ht20 : 0 ≤ k2 * dt) (ht2L : k2 * dt ≤ p.Te) :
    |sampledEps p Wtilde dx dt k1 j - sampledEps p Wtilde dx dt k2 j|
      ≤ (p.rho / p.rho_w) * (1 - p.eps0) * h2.LW
          * |(k1 : ℝ) * dt - (k2 : ℝ) * dt| := by
  have hc : 0 ≤ (p.rho / p.rho_w) * (1 - p.eps0) := FVM.eps_c_nonneg p
  have hw := h2.Wtilde_time_lip (j * dx) (k1 * dt) (k2 * dt) hx0 hxL ht10 ht1L ht20 ht2L
  have hsub :
      sampledEps p Wtilde dx dt k1 j - sampledEps p Wtilde dx dt k2 j
        = -((p.rho / p.rho_w) * (1 - p.eps0))
            * (sample2 Wtilde dx dt k1 j - sample2 Wtilde dx dt k2 j) := by
    simp only [sampledEps, sample2]
    rw [FVM.eps_sub p (Wtilde (j * dx) ((k1 : ℝ) * dt)) (Wtilde (j * dx) ((k2 : ℝ) * dt))]
    ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg hc]
  calc (p.rho / p.rho_w) * (1 - p.eps0)
        * |sample2 Wtilde dx dt k1 j - sample2 Wtilde dx dt k2 j|
      ≤ (p.rho / p.rho_w) * (1 - p.eps0)
          * (h2.LW * |(k1 : ℝ) * dt - (k2 : ℝ) * dt|) :=
        mul_le_mul_of_nonneg_left hw hc
    _ = (p.rho / p.rho_w) * (1 - p.eps0) * h2.LW
          * |(k1 : ℝ) * dt - (k2 : ℝ) * dt| := by ring

/-- One-step time variation of the sampled `C_v(Wtot)` array. -/
theorem H2.sample_Cv_step_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ} (hdt : 0 < dt)
    (hkTe : ((k + 1 : ℕ) : ℝ) * dt ≤ p.Te) (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L) :
    |sampledCv p Wtot dx dt (k + 1) j - sampledCv p Wtot dx dt k j| ≤ h2.LC * dt := by
  have ht10 : 0 ≤ ((k + 1 : ℕ) : ℝ) * dt := by positivity
  have ht20 : 0 ≤ (k : ℝ) * dt := by positivity
  have ht2L : (k : ℝ) * dt ≤ p.Te := by
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right hk hdt.le]
  have h := H2.sample_Cv_time_lip h2 (k1 := k + 1) (k2 := k) hx0 hxL ht10 hkTe ht20 ht2L
  have habs : |((k : ℝ) + 1) * dt - (k : ℝ) * dt| = dt := by
    have hcast : ((k : ℝ) + 1) * dt - (k : ℝ) * dt = dt := by ring
    rw [hcast, abs_of_pos hdt]
  simpa [habs] using h

/-- One-step time variation of the sampled `Wtilde` array. -/
theorem H2.sample_Wtilde_step_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ} (hdt : 0 < dt)
    (hkTe : ((k + 1 : ℕ) : ℝ) * dt ≤ p.Te) (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L) :
    |sample2 Wtilde dx dt (k + 1) j - sample2 Wtilde dx dt k j| ≤ h2.LW * dt := by
  have ht10 : 0 ≤ ((k + 1 : ℕ) : ℝ) * dt := by positivity
  have ht20 : 0 ≤ (k : ℝ) * dt := by positivity
  have ht2L : (k : ℝ) * dt ≤ p.Te := by
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right hk hdt.le]
  have h := H2.sample_Wtilde_time_lip h2 (k1 := k + 1) (k2 := k) hx0 hxL ht10 hkTe ht20 ht2L
  have habs : |((k : ℝ) + 1) * dt - (k : ℝ) * dt| = dt := by
    have hcast : ((k : ℝ) + 1) * dt - (k : ℝ) * dt = dt := by ring
    rw [hcast, abs_of_pos hdt]
  simpa [habs] using h

/-- One-step time variation of the sampled `ε(Wtilde)` array. -/
theorem H2.sample_eps_step_lip {p : Params} {R : PhysRange} {Wtot Wtilde : ℝ → ℝ → ℝ}
    (h2 : FVM.H2 p R Wtot Wtilde) {dx dt : ℝ} {k j : ℕ} (hdt : 0 < dt)
    (hkTe : ((k + 1 : ℕ) : ℝ) * dt ≤ p.Te) (hx0 : 0 ≤ j * dx) (hxL : j * dx ≤ p.L) :
    |sampledEps p Wtilde dx dt (k + 1) j - sampledEps p Wtilde dx dt k j|
      ≤ (p.rho / p.rho_w) * (1 - p.eps0) * h2.LW * dt := by
  have ht10 : 0 ≤ ((k + 1 : ℕ) : ℝ) * dt := by positivity
  have ht20 : 0 ≤ (k : ℝ) * dt := by positivity
  have ht2L : (k : ℝ) * dt ≤ p.Te := by
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right hk hdt.le]
  have h := H2.sample_eps_time_lip h2 (k1 := k + 1) (k2 := k) hx0 hxL ht10 hkTe ht20 ht2L
  have habs : |((k : ℝ) + 1) * dt - (k : ℝ) * dt| = dt := by
    have hcast : ((k : ℝ) + 1) * dt - (k : ℝ) * dt = dt := by ring
    rw [hcast, abs_of_pos hdt]
  simpa [habs] using h

/-- H3 Lipschitz bound for two sampled `W_eq` values. -/
theorem H3.sample_Weq_lip {p : Params} {R : PhysRange}
    (h3 : FVM.H3 p R) {T Ca : ℝ → ℝ → ℝ} {dx dt : ℝ} {k1 j1 k2 j2 : ℕ}
    (hmem1 : (sample2 T dx dt k1 j1, sample2 Ca dx dt k1 j1) ∈ FVM.OmegaTCa R)
    (hmem2 : (sample2 T dx dt k2 j2, sample2 Ca dx dt k2 j2) ∈ FVM.OmegaTCa R) :
    |p.Weq (sample2 T dx dt k1 j1) (sample2 Ca dx dt k1 j1)
        - p.Weq (sample2 T dx dt k2 j2) (sample2 Ca dx dt k2 j2)|
      ≤ h3.LWeqT * |sample2 T dx dt k1 j1 - sample2 T dx dt k2 j2|
        + h3.LWeqCa * |sample2 Ca dx dt k1 j1 - sample2 Ca dx dt k2 j2| :=
  h3.Weq_lip _ _ _ _ hmem1 hmem2

/-- H3 Lipschitz bound for two sampled `Γ_ce` values. -/
theorem H3.sample_Gamma_lip {p : Params} {R : PhysRange}
    (h3 : FVM.H3 p R) {T Ca : ℝ → ℝ → ℝ} {dx dt : ℝ} {k1 j1 k2 j2 : ℕ}
    (hmem1 : (sample2 T dx dt k1 j1, sample2 Ca dx dt k1 j1) ∈ FVM.OmegaTCa R)
    (hmem2 : (sample2 T dx dt k2 j2, sample2 Ca dx dt k2 j2) ∈ FVM.OmegaTCa R) :
    |p.Gamma_ce (sample2 T dx dt k1 j1) (sample2 Ca dx dt k1 j1)
        - p.Gamma_ce (sample2 T dx dt k2 j2) (sample2 Ca dx dt k2 j2)|
      ≤ h3.LceT * |sample2 T dx dt k1 j1 - sample2 T dx dt k2 j2|
        + h3.LceCa * |sample2 Ca dx dt k1 j1 - sample2 Ca dx dt k2 j2| :=
  h3.Gamma_lip _ _ _ _ hmem1 hmem2

/-- H3 bound `|W_eq| ≤ W_eq,max` at a sampled `(T,Ca)` pair. -/
theorem H3.sample_Weq_bound {p : Params} {R : PhysRange}
    (h3 : FVM.H3 p R) {T Ca : ℝ → ℝ → ℝ} {dx dt : ℝ} {k j : ℕ}
    (hmem : (sample2 T dx dt k j, sample2 Ca dx dt k j) ∈ FVM.OmegaTCa R) :
    |p.Weq (sample2 T dx dt k j) (sample2 Ca dx dt k j)| ≤ h3.Weq_max :=
  h3.Weq_bound _ _ hmem

/-- H3 lower bound `Hmin ≤ H(T)` at a sampled `T` value. -/
theorem H3.sample_H_ge {p : Params} {R : PhysRange}
    (h3 : FVM.H3 p R) {T : ℝ → ℝ → ℝ} {dx dt : ℝ} {k j : ℕ}
    (hlo : R.T_min - FVM.delta R ≤ sample2 T dx dt k j)
    (hhi : sample2 T dx dt k j ≤ R.T_max + FVM.delta R) :
    h3.Hmin ≤ p.H (sample2 T dx dt k j) :=
  h3.H_ge _ hlo hhi

/-- Affine decomposition of Γ_ce at a sampled `(T,Ca)` pair. -/
theorem H3.sample_Gamma_affine {p : Params} {R : PhysRange}
    (h3 : FVM.H3 p R) {T Ca : ℝ → ℝ → ℝ} {dx dt : ℝ} {k j : ℕ} :
    p.Gamma_ce (sample2 T dx dt k j) (sample2 Ca dx dt k j)
      = p.Gamma0 (sample2 T dx dt k j)
        + p.H (sample2 T dx dt k j) * sample2 Ca dx dt k j :=
  h3.Gamma_affine _ _

/-- H3 Lipschitz bound for `∂_T Γ_ce` at two sampled `(T,Ca)` pairs. -/
theorem H3.sample_dT_lip {p : Params} {R : PhysRange}
    (h3 : FVM.H3 p R) {T Ca : ℝ → ℝ → ℝ} {dx dt : ℝ} {k1 j1 k2 j2 : ℕ}
    (hmem1 : (sample2 T dx dt k1 j1, sample2 Ca dx dt k1 j1) ∈ FVM.OmegaTCa R)
    (hmem2 : (sample2 T dx dt k2 j2, sample2 Ca dx dt k2 j2) ∈ FVM.OmegaTCa R) :
    |p.dT_Gamma_ce (sample2 T dx dt k1 j1) (sample2 Ca dx dt k1 j1)
        - p.dT_Gamma_ce (sample2 T dx dt k2 j2) (sample2 Ca dx dt k2 j2)|
      ≤ h3.LceTT * |sample2 T dx dt k1 j1 - sample2 T dx dt k2 j2|
        + h3.LceTCa * |sample2 Ca dx dt k1 j1 - sample2 Ca dx dt k2 j2| :=
  h3.dT_lip _ _ _ _ hmem1 hmem2

end FVMNew
