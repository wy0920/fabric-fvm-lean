import FVMNew.PhiUpper
import FVMNew.KappaBounds
import FVMNew.Condensation
import FVMNew.MassConservation
import FVMNew.Model
import FVMNew.E2E.«06_RadialLemma3»

/-! # Proposition 1: discrete conservation and static condensation

This module collects all three clauses of Proposition 1 in one summary theorem,
`FVMNew.E2E.proposition1_e2e`.

* `Proposition1Radial`: the radial condensation profile is positive, strictly
  increasing and bounded above by `gamma_r / (1 + gamma_r) < 1`; hence the
  condensed stiffness `kappa_r` is positive.
* `Proposition1Coupling`: after left multiplication by
  `diag(mu_T, mu_C)`, the sorption block is the symmetric rank-one
  positive-semidefinite matrix `kappa_r (alpha_T, -alpha_C)^T
  (alpha_T, -alpha_C)`.
* `Proposition1Conservation`: for a four-field discrete solution, the radial
  mean satisfies `delta_t C_f = qhat`, `Gamma_s = (1 - eps) delta_t C_f`,
  the condensation terms cancel between the vapor and free-water equations,
  and the latent-heat source distributes over the total phase-exchange rate.
-/

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E

/-- The sorption matrix is weighted on the left by this temperature factor. -/
def sorptionMuT (eps lam aT : ℝ) : ℝ := aT / (lam * (1 - eps))

/-- The second diagonal weight of the symmetrized sorption block. -/
def sorptionMuC (eps aC : ℝ) : ℝ := aC / (1 - eps)

/-- Clause (i): positive, strictly monotone radial condensation profile with
the sharp upper bound, strict `< 1` bound and positive condensed stiffness. -/
structure Proposition1Radial (m : MeshSpec) (pm : PhysModel) (phi : Grid) : Prop where
  positive : ∀ i < m.Mr, 0 < phi i
  strictMono : ∀ i < m.Mr - 1, phi i < phi (i + 1)
  upper : ∀ i < m.Mr,
    phi i ≤ betaR pm.df m.dt m.dr (m.Mr - 1) /
      (1 + betaR pm.df m.dt m.dr (m.Mr - 1))
  gamma_lt_one : betaR pm.df m.dt m.dr (m.Mr - 1) /
      (1 + betaR pm.df m.dt m.dr (m.Mr - 1)) < 1
  kappa_pos : 0 < kappaR m.Mr pm.df m.dt m.dr phi

/-- Clause (ii): the weighted sorption block is symmetric and rank one. -/
structure Proposition1Coupling (eps kappa aT aC lam : ℝ) : Prop where
  entry_TT : sorptionMuT eps lam aT * (lam * FVMNew.sT eps kappa aT) =
    kappa * aT ^ 2
  entry_TCa : sorptionMuT eps lam aT * (-(lam * FVMNew.sC eps kappa aC)) =
    -kappa * aT * aC
  entry_CaT : sorptionMuC eps aC * (-(FVMNew.sT eps kappa aT)) =
    -kappa * aC * aT
  entry_CaCa : sorptionMuC eps aC * FVMNew.sC eps kappa aC =
    kappa * aC ^ 2
  quadratic : ∀ x y,
    sorptionMuT eps lam aT *
        (x * (lam * FVMNew.sT eps kappa aT * x -
          lam * FVMNew.sC eps kappa aC * y))
      + sorptionMuC eps aC *
        (y * (-(FVMNew.sT eps kappa aT) * x +
          FVMNew.sC eps kappa aC * y))
    = kappa * (aT * x - aC * y) ^ 2

/-- Clause (iii): discrete radial mass conservation and phase-exchange
consistency for every solution of the actual twelve-row scheme. -/
structure Proposition1Conservation (m : MeshSpec) (pm : PhysModel) : Prop where
  mass_step : ∀ (S : FourVarSolution m pm), FourVarSchemeEqs m pm S →
    ∀ k < m.N, ∀ j ≤ m.M,
      (cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j) / m.dt =
        qHat m pm S.Cfp k j
  sorption_step : ∀ (S : FourVarSolution m pm), FourVarSchemeEqs m pm S →
    ∀ k < m.N, ∀ j ≤ m.M,
      gamS m pm S.W S.Cfp k j =
        (1 - epsN pm S.W k j) *
          ((cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j) / m.dt)
  condensation_cancel : ∀ (S : FourVarSolution m pm), FourVarSchemeEqs m pm S →
    ∀ k < m.N, ∀ j ≤ m.M,
      -(gamLin pm S.T S.Ca S.W k j) + gamLin pm S.T S.Ca S.W k j = 0
  latent_heat_match : ∀ (S : FourVarSolution m pm), FourVarSchemeEqs m pm S →
    ∀ k < m.N, ∀ j ≤ m.M,
      pm.lam (j * m.dx) (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k j + gamS m pm S.W S.Cfp k j) =
        pm.lam (j * m.dx) (k * m.dt) * gamLin pm S.T S.Ca S.W k j +
          pm.lam (j * m.dx) (k * m.dt) * gamS m pm S.W S.Cfp k j

private theorem radial_flux_recursion (m : MeshSpec) (pm : PhysModel)
    (hdf : 0 < pm.df) {phi : Grid} (hphi : phi m.Mr = 1)
    (hrow0 : Ar m.Mr pm.df m.dt m.dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ m.Mr - 2 →
      Ar m.Mr pm.df m.dt m.dr phi i = 0)
    (hlast : Ar m.Mr pm.df m.dt m.dr phi (m.Mr - 1) =
      betaR pm.df m.dt m.dr (m.Mr - 1)) :
    ∀ i, i ≤ m.Mr - 1 →
      Fflux pm.df m.dt m.dr phi i =
        m.dr * ∑ l ∈ Finset.range (i + 1),
          radW m.Mr m.dr l * phi l := by
  have hlastFlux : FluxLastStep m.Mr pm.df m.dt m.dr phi :=
    flux_last_step m.hMr hdf m.dt_pos m.dr_pos hphi hlast
  exact flux_recursion_of_steps
    (flux_step_zero m.hMr hdf m.dt_pos m.dr_pos hrow0)
    (flux_step_all (Mr := m.Mr) m.hMr hdf m.dt_pos m.dr_pos hrow hlastFlux)

/-- Clause (i) of Proposition 1 in the form used by the final theorem. -/
theorem proposition1_radial (m : MeshSpec) (pm : PhysModel)
    (hdf : 0 < pm.df) {phi : Grid} (hphi : phi m.Mr = 1)
    (hrow0 : Ar m.Mr pm.df m.dt m.dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ m.Mr - 2 →
      Ar m.Mr pm.df m.dt m.dr phi i = 0)
    (hlast : Ar m.Mr pm.df m.dt m.dr phi (m.Mr - 1) =
      betaR pm.df m.dt m.dr (m.Mr - 1)) :
    Proposition1Radial m pm phi := by
  have hflux := radial_flux_recursion m pm hdf hphi hrow0 hrow hlast
  have hpos0 := phi_0_pos m.hMr m.dr_pos hdf m.dt_pos hphi hflux
  have hmono := phi_mono m.hMr m.dr_pos hdf m.dt_pos hflux hpos0
  have hle := phi_le_gamma m.hMr hdf m.dt_pos m.dr_pos hrow0 hrow hlast
  have hlt := phi_le_gamma_lt_one m.hMr hdf m.dt_pos m.dr_pos hrow0 hrow hlast
  have hb : 0 < betaR pm.df m.dt m.dr (m.Mr - 1) :=
    betaR_pos hdf m.dt_pos m.dr_pos (i := m.Mr - 1) (by have := m.hMr; omega)
  have hlastFlux : FluxLastStep m.Mr pm.df m.dt m.dr phi :=
    flux_last_step m.hMr hdf m.dt_pos m.dr_pos hphi hlast
  have hkb := kappaR_bounds (phi := phi) m.hMr hdf m.dt_pos m.dr_pos hphi
    hrow0 hrow hlastFlux
    (fun i hi => (hmono i hi).1)
    (fun i hi => hlt i (by have := m.hMr; omega))
  have hκ : 0 < kappaR m.Mr pm.df m.dt m.dr phi := by
    have hw : 0 < radW m.Mr m.dr m.Mr := radW_pos m.dr_pos (i := m.Mr) le_rfl
    have hlow : 0 < 2 * (m.dr * radW m.Mr m.dr m.Mr) /
        (((m.Mr : ℝ) * m.dr) ^ 2 * m.dt) := by
      have hMrR : (0 : ℝ) < (m.Mr : ℝ) := by
        exact_mod_cast (by have := m.hMr; omega : 0 < m.Mr)
      exact div_pos (mul_pos (by norm_num) (mul_pos m.dr_pos hw))
        (mul_pos (sq_pos_of_pos (mul_pos hMrR m.dr_pos)) m.dt_pos)
    linarith [hkb.1]
  exact
    { positive := fun i hi => (hmono i (by omega)).1
      strictMono := fun i hi => (hmono i (by omega)).2
      upper := hle
      gamma_lt_one := by
        rw [div_lt_one (by linarith : (0 : ℝ) < 1 + betaR pm.df m.dt m.dr (m.Mr - 1))]
        linarith
      kappa_pos := hκ }

/-- Clause (ii) of Proposition 1: the four matrix entries and the quadratic
form identify `D M_s = kappa_r (alpha_T, -alpha_C)^T (alpha_T, -alpha_C)`. -/
theorem proposition1_coupling {eps kappa aT aC lam : ℝ}
    (hlam : lam ≠ 0) (heps : 1 - eps ≠ 0) :
    Proposition1Coupling eps kappa aT aC lam := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [sorptionMuT, FVMNew.sT]
    field_simp [hlam, heps]
  · simp only [sorptionMuT, FVMNew.sC]
    field_simp [hlam, heps]
  · simp only [sorptionMuC, FVMNew.sT]
    field_simp [heps]
  · simp only [sorptionMuC, FVMNew.sC]
    field_simp [heps]
  · intro x y
    simpa only [sorptionMuT, sorptionMuC] using
      (FVMNew.coupling_psd_model (eps := eps) (kappa := kappa)
        (aT := aT) (aC := aC) (lam := lam) hlam heps (x := x) (y := y))

/-- Clause (iii) of Proposition 1 for the actual four-field discrete scheme. -/
theorem proposition1_conservation (m : MeshSpec) (pm : PhysModel) :
    Proposition1Conservation m pm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hs k hk j hj
    have h := cfAvg_step S hs hk hj
    rw [h]
    field_simp [m.dt_pos.ne']
  · intro S hs k hk j hj
    have hstep : (cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j) / m.dt =
        qHat m pm S.Cfp k j := by
      rw [cfAvg_step S hs hk hj]
      field_simp [m.dt_pos.ne']
    calc
      gamS m pm S.W S.Cfp k j = (1 - epsN pm S.W k j) * qHat m pm S.Cfp k j := rfl
      _ = (1 - epsN pm S.W k j) *
          ((cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j) / m.dt) := by rw [hstep]
  · intro S _ k _ j _
    ring
  · intro S _ k _ j _
    ring

/-- **Proposition 1, all clauses in one theorem.** The radial profile and its
condensed stiffness satisfy (i); the symmetrized sorption block is symmetric
positive semidefinite of rank one for every admissible coefficient tuple (ii);
and every solution of the twelve-row scheme satisfies radial mass conservation,
the sorption flux identity, exact condensation cancellation and latent-heat
consistency (iii). -/
theorem proposition1_e2e (m : MeshSpec) (pm : PhysModel)
    (hdf : 0 < pm.df) {phi : Grid} (hphi : phi m.Mr = 1)
    (hrow0 : Ar m.Mr pm.df m.dt m.dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ m.Mr - 2 →
      Ar m.Mr pm.df m.dt m.dr phi i = 0)
    (hlast : Ar m.Mr pm.df m.dt m.dr phi (m.Mr - 1) =
      betaR pm.df m.dt m.dr (m.Mr - 1)) :
    Proposition1Radial m pm phi ∧
      (∀ {eps kappa aT aC lam : ℝ}, lam ≠ 0 → 1 - eps ≠ 0 →
        Proposition1Coupling eps kappa aT aC lam) ∧
      Proposition1Conservation m pm :=
  ⟨proposition1_radial m pm hdf hphi hrow0 hrow hlast,
    fun hlam heps => proposition1_coupling hlam heps,
    proposition1_conservation m pm⟩

end FVMNew.E2E
