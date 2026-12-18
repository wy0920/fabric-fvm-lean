import FVMNew.Model
import FVM.Model.G1Uniform

/-!
# A degenerate bridge from `CoupledSchemeNew` to `CoupledScheme`

The endpoint in `Theorem1...Red36.lean` assumes `CoupledSchemeNew`, whose
phase-change and sorption terms are linearized in the new `T`, `C_a`
unknowns.  The G1 existence/uniqueness results in `FVM.Model` concern the
earlier `CoupledScheme`, where those source terms are frozen.

This file records the exact (and deliberately degenerate) case in which
the two schemes coincide: `kappa = 0` kills `sC`, `sT`, and leaves only
the constant part `− (1−ε) beta` of the sorption linearization, while
`dTGam = H = 0` freezes the phase-change linearization.  The boundary
diffusion factors must also match (`D_half = D_node` at `0` and `M`).
The first version assumes `Gam = Gam0` and a pre-matched `GamS`; the
stronger "frozenOldCoeffs" version constructs a frozen-source coefficient
record with `Gam0 := Gam` and `GamS := −(1−ε) beta`, and proves
equivalence/G1 transfer without those two preconditions.  In both cases
this is only a degenerate bridge, not the general new-scheme G1 theorem.

The general `CoupledSchemeNew` existence/uniqueness problem remains open;
this file is only the first exact bridge, not its solution.
-/

noncomputable section

namespace FVMNew

open FVM

lemma gamCE_eq_of_frozen_linearization {M N : ℕ} {co : DiscCoeffs M N}
    {k j : ℕ} {T Ca : ℕ → ℕ → ℝ}
    (hdT : co.dTGam k j = 0) (hH : co.H k j = 0)
    (hGam : co.Gam k j = co.Gam0 k j) :
    gamCE co k j T Ca = co.Gam0 k j := by
  unfold gamCE
  rw [hdT, hH, hGam]
  ring

lemma gamS_eq_of_kappa_zero {p : Params} {M N : ℕ} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {k j : ℕ} {T Ca : ℕ → ℕ → ℝ}
    (hKappa : nc.kappa k j = 0) :
    gamS p nc co k j T Ca = -(1 - co.eps k j) * nc.beta k j := by
  unfold gamS sC sT s0
  rw [hKappa]
  ring

/-- When `H = 0`, `Γ_ce` is linearized only in temperature; the moisture
difference term disappears. -/
theorem gamCE_eq_of_H_zero {M N : ℕ} {co : DiscCoeffs M N}
    {k j : ℕ} {T Ca : ℕ → ℕ → ℝ}
    (hH : co.H k j = 0) :
    gamCE co k j T Ca =
      co.Gam k j + co.dTGam k j * (T (k + 1) j - T k j) := by
  unfold gamCE
  rw [hH]
  ring

private lemma boundary_left_flux_eq (dx D x y : ℝ) (hD : D ≠ 0) :
    (2 * D / dx) * (x - (1 / D) * y) = (2 / dx) * (D * x - y) := by
  field_simp [hD]

private lemma boundary_right_flux_eq (dx D x y : ℝ) (hD : D ≠ 0) :
    (2 * D / dx) * ((1 / D) * y - x) = (2 / dx) * (y - D * x) := by
  field_simp [hD]

/-- The frozen-source coefficient record obtained by freezing the
linearized `Γ_ce/Γ_s` source terms at their old-layer values. -/
def frozenOldCoeffs {M N : ℕ} (co : DiscCoeffs M N) (nc : NewCoeffs M N) :
    DiscCoeffs M N :=
  { co with
    Gam0 := fun k j => co.Gam k j
    GamS := fun k j => -(1 - co.eps k j) * nc.beta k j }

theorem coupledSchemeNew_iff_coupledScheme_of_kappa_zero
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {T Ca W : ℕ → ℕ → ℝ}
    (hdT : ∀ k j, co.dTGam k j = 0)
    (hH : ∀ k j, co.H k j = 0)
    (hGam : ∀ k j, co.Gam k j = co.Gam0 k j)
    (hKappa : ∀ k j, nc.kappa k j = 0)
    (hGS : ∀ k j, co.GamS k j = -(1 - co.eps k j) * nc.beta k j)
    (hD0eq : ∀ k, co.D_half k 0 = co.D_node k 0)
    (hDMeq : ∀ k, co.D_half k (M - 1) = co.D_node k M)
    (hD0ne : ∀ k, co.D_node k 0 ≠ 0)
    (hDMne : ∀ k, co.D_node k M ≠ 0) :
    CoupledSchemeNew p M N dx dt co nc T Ca W ↔ CoupledScheme p M N dx dt co T Ca W := by
  constructor
  · intro h
    refine {
      T_int := ?_, Ca_int := ?_, W_int := ?_, T_b0 := ?_, T_bM := ?_,
      Ca_b0 := ?_, Ca_bM := ?_, W_b0 := ?_, W_bM := ?_ }
    · intro k j hk hj1 hjM
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k j) (hH k j) (hGam k j)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k j)
      have := h.T_int k j hk hj1 hjM
      rw [hce, hgs] at this
      simpa [hdT k j, hGam k j, hGS k j] using this
    · intro k j hk hj1 hjM
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k j) (hH k j) (hGam k j)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k j)
      have := h.Ca_int k j hk hj1 hjM
      rw [hce, hgs] at this
      simpa [hH k j, hGS k j] using this
    · intro k j hk hj1 hjM
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k j) (hH k j) (hGam k j)
      have := h.W_int k j hk hj1 hjM
      rw [hce] at this
      simpa [hGam k j] using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k 0) (hH k 0) (hGam k 0)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k 0)
      have := h.T_b0 k hk
      rw [hce, hgs] at this
      simpa [hdT k 0, hGam k 0, hGS k 0] using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k M) (hH k M) (hGam k M)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k M)
      have := h.T_bM k hk
      rw [hce, hgs] at this
      simpa [hdT k M, hGam k M, hGS k M] using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k 0) (hH k 0) (hGam k 0)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k 0)
      have := h.Ca_b0 k hk
      rw [hce, hgs] at this
      rw [hD0eq k]
      rw [boundary_left_flux_eq (dx := dx) (D := co.D_node k 0)
        (x := dxDiff dx (Ca (k + 1)) 0)
        (y := (Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0) (hD0ne k)]
      simpa [hH k 0, hGS k 0] using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k M) (hH k M) (hGam k M)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k M)
      have := h.Ca_bM k hk
      rw [hce, hgs] at this
      rw [hDMeq k]
      rw [boundary_right_flux_eq (dx := dx) (D := co.D_node k M)
        (x := dxDiff dx (Ca (k + 1)) (M - 1))
        (y := (co.Caenv (k + 1) - Ca (k + 1) M) / RdM p) (hDMne k)]
      simpa [hH k M, hGS k M] using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k 0) (hH k 0) (hGam k 0)
      have := h.W_b0 k hk
      rw [hce] at this
      simpa [hGam k 0] using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k M) (hH k M) (hGam k M)
      have := h.W_bM k hk
      rw [hce] at this
      simpa [hGam k M] using this
  · intro h
    refine {
      T_int := ?_, Ca_int := ?_, W_int := ?_, T_b0 := ?_, T_bM := ?_,
      Ca_b0 := ?_, Ca_bM := ?_, W_b0 := ?_, W_bM := ?_ }
    · intro k j hk hj1 hjM
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k j) (hH k j) (hGam k j)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k j)
      have := h.T_int k j hk hj1 hjM
      rw [hdT k j, hGam k j, hGS k j] at this
      rw [hce, hgs]
      simpa using this
    · intro k j hk hj1 hjM
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k j) (hH k j) (hGam k j)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k j)
      have := h.Ca_int k j hk hj1 hjM
      rw [hH k j, hGS k j] at this
      rw [hce, hgs]
      simpa using this
    · intro k j hk hj1 hjM
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k j) (hH k j) (hGam k j)
      have := h.W_int k j hk hj1 hjM
      rw [hGam k j] at this
      rw [hce]
      simpa using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k 0) (hH k 0) (hGam k 0)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k 0)
      have := h.T_b0 k hk
      rw [hdT k 0, hGam k 0, hGS k 0] at this
      rw [hce, hgs]
      simpa using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k M) (hH k M) (hGam k M)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k M)
      have := h.T_bM k hk
      rw [hdT k M, hGam k M, hGS k M] at this
      rw [hce, hgs]
      simpa using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k 0) (hH k 0) (hGam k 0)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k 0)
      have := h.Ca_b0 k hk
      rw [hce, hgs]
      rw [hH k 0, hGS k 0, hD0eq k] at this
      rw [boundary_left_flux_eq (dx := dx) (D := co.D_node k 0)
        (x := dxDiff dx (Ca (k + 1)) 0)
        (y := (Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0) (hD0ne k)] at this
      simpa using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k M) (hH k M) (hGam k M)
      have hgs := gamS_eq_of_kappa_zero (p := p) (co := co) (T := T) (Ca := Ca)
        (hKappa k M)
      have := h.Ca_bM k hk
      rw [hce, hgs]
      rw [hH k M, hGS k M, hDMeq k] at this
      rw [boundary_right_flux_eq (dx := dx) (D := co.D_node k M)
        (x := dxDiff dx (Ca (k + 1)) (M - 1))
        (y := (co.Caenv (k + 1) - Ca (k + 1) M) / RdM p) (hDMne k)] at this
      simpa using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k 0) (hH k 0) (hGam k 0)
      have := h.W_b0 k hk
      rw [hGam k 0] at this
      rw [hce]
      simpa using this
    · intro k hk
      have hce := gamCE_eq_of_frozen_linearization (T := T) (Ca := Ca)
        (hdT k M) (hH k M) (hGam k M)
      have := h.W_bM k hk
      rw [hGam k M] at this
      rw [hce]
      simpa using this

/-- Conditional existence and uniqueness for `CoupledSchemeNew` in the
degenerate frozen-linearization case. -/
theorem coupledSchemeNew_exists_and_unique_of_kappa_zero
    {p : Params} {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {dx dt : ℝ} {T0 Ca0 W0 : Grid}
    (hb : CoupledUniformBounds p dx dt co)
    (hdT : ∀ k j, co.dTGam k j = 0)
    (hH : ∀ k j, co.H k j = 0)
    (hGam : ∀ k j, co.Gam k j = co.Gam0 k j)
    (hKappa : ∀ k j, nc.kappa k j = 0)
    (hGS : ∀ k j, co.GamS k j = -(1 - co.eps k j) * nc.beta k j)
    (hD0eq : ∀ k, co.D_half k 0 = co.D_node k 0)
    (hDMeq : ∀ k, co.D_half k (M - 1) = co.D_node k M)
    (hD0ne : ∀ k, co.D_node k 0 ≠ 0)
    (hDMne : ∀ k, co.D_node k M ≠ 0) :
    (∃ T Ca W, CoupledSchemeNew p M N dx dt co nc T Ca W ∧
        CoupledInitial M T Ca W T0 Ca0 W0) ∧
      ∀ T1 Ca1 W1 T2 Ca2 W2,
        CoupledSchemeNew p M N dx dt co nc T1 Ca1 W1 →
        CoupledSchemeNew p M N dx dt co nc T2 Ca2 W2 →
        CoupledInitial M T1 Ca1 W1 T0 Ca0 W0 →
        CoupledInitial M T2 Ca2 W2 T0 Ca0 W0 →
        ∀ k, k ≤ N → ∀ j, j ≤ M →
          T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j := by
  have hiffAll : ∀ T Ca W,
      CoupledSchemeNew p M N dx dt co nc T Ca W ↔
        CoupledScheme p M N dx dt co T Ca W := by
    intro T Ca W
    exact coupledSchemeNew_iff_coupledScheme_of_kappa_zero
      (T := T) (Ca := Ca) (W := W) hdT hH hGam hKappa hGS
      hD0eq hDMeq hD0ne hDMne
  have hold := coupledScheme_exists_and_unique_of_uniform_bounds
    (T0 := T0) (Ca0 := Ca0) (W0 := W0) hb
  constructor
  · obtain ⟨T, Ca, W, hT, hinit⟩ := hold.1
    exact ⟨T, Ca, W, (hiffAll T Ca W).mpr hT, hinit⟩
  · intro T1 Ca1 W1 T2 Ca2 W2 h1 h2 hi1 hi2
    exact hold.2 T1 Ca1 W1 T2 Ca2 W2
      ((hiffAll T1 Ca1 W1).mp h1) ((hiffAll T2 Ca2 W2).mp h2) hi1 hi2

/-- Stronger form of the frozen-linearization bridge: the old scheme is
used with the coefficient record whose `Gam0` and `GamS` are frozen from
`Gam`, `eps`, and `beta`.  Thus the user need not assume `Gam=Gam0` or
`GamS=-(1-eps)beta` for the original record in advance. -/
theorem coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {T Ca W : ℕ → ℕ → ℝ}
    (hdT : ∀ k j, co.dTGam k j = 0)
    (hH : ∀ k j, co.H k j = 0)
    (hKappa : ∀ k j, nc.kappa k j = 0)
    (hD0eq : ∀ k, co.D_half k 0 = co.D_node k 0)
    (hDMeq : ∀ k, co.D_half k (M - 1) = co.D_node k M)
    (hD0ne : ∀ k, co.D_node k 0 ≠ 0)
    (hDMne : ∀ k, co.D_node k M ≠ 0) :
    CoupledSchemeNew p M N dx dt co nc T Ca W ↔
      CoupledScheme p M N dx dt (frozenOldCoeffs co nc) T Ca W := by
  have hbase := coupledSchemeNew_iff_coupledScheme_of_kappa_zero
    (p := p) (M := M) (N := N) (dx := dx) (dt := dt)
    (co := frozenOldCoeffs co nc) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (by intro k j; simpa [frozenOldCoeffs] using hdT k j)
    (by intro k j; simpa [frozenOldCoeffs] using hH k j)
    (by intro k j; rfl)
    hKappa
    (by intro k j; rfl)
    hD0eq hDMeq hD0ne hDMne
  have hnew : CoupledSchemeNew p M N dx dt (frozenOldCoeffs co nc) nc T Ca W ↔
      CoupledSchemeNew p M N dx dt co nc T Ca W := by
    constructor
    · intro h
      refine ⟨h.T_int, h.Ca_int, h.W_int, h.T_b0, h.T_bM,
        h.Ca_b0, h.Ca_bM, h.W_b0, h.W_bM⟩
    · intro h
      refine ⟨h.T_int, h.Ca_int, h.W_int, h.T_b0, h.T_bM,
        h.Ca_b0, h.Ca_bM, h.W_b0, h.W_bM⟩
  exact hnew.symm.trans hbase

/-- Conditional existence and uniqueness for `CoupledSchemeNew` under the
uniform bounds on `co` and the frozen-linearization hypotheses, without
requiring `Gam=Gam0` or a pre-matched `GamS`. -/
theorem coupledSchemeNew_exists_and_unique_frozenOldCoeffs
    {p : Params} {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {dx dt : ℝ} {T0 Ca0 W0 : Grid}
    (hb : CoupledUniformBounds p dx dt co)
    (hdT : ∀ k j, co.dTGam k j = 0)
    (hH : ∀ k j, co.H k j = 0)
    (hKappa : ∀ k j, nc.kappa k j = 0)
    (hD0eq : ∀ k, co.D_half k 0 = co.D_node k 0)
    (hDMeq : ∀ k, co.D_half k (M - 1) = co.D_node k M)
    (hD0ne : ∀ k, co.D_node k 0 ≠ 0)
    (hDMne : ∀ k, co.D_node k M ≠ 0) :
    (∃ T Ca W, CoupledSchemeNew p M N dx dt co nc T Ca W ∧
        CoupledInitial M T Ca W T0 Ca0 W0) ∧
      ∀ T1 Ca1 W1 T2 Ca2 W2,
        CoupledSchemeNew p M N dx dt co nc T1 Ca1 W1 →
        CoupledSchemeNew p M N dx dt co nc T2 Ca2 W2 →
        CoupledInitial M T1 Ca1 W1 T0 Ca0 W0 →
        CoupledInitial M T2 Ca2 W2 T0 Ca0 W0 →
        ∀ k, k ≤ N → ∀ j, j ≤ M →
          T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j := by
  have hbMod : CoupledUniformBounds p dx dt (frozenOldCoeffs co nc) :=
    { hM := hb.hM
      hdx := hb.hdx
      hdt := hb.hdt
      cMin := hb.cMin
      hcMin_pos := hb.hcMin_pos
      hCv_ge := by intro k j hk hj; simpa [frozenOldCoeffs] using hb.hCv_ge k j hk hj
      sigmaMax := hb.sigmaMax
      hSigma_le := by intro k j hk hj; simpa [frozenOldCoeffs] using hb.hSigma_le k j hk hj
      hdtSigma := hb.hdtSigma
      epsMin := hb.epsMin
      hepsMin_pos := hb.hepsMin_pos
      heps_ge := by intro k j hk hj; simpa [frozenOldCoeffs] using hb.heps_ge k j hk hj
      heps_lt_one := by intro k j hk hj; simpa [frozenOldCoeffs] using hb.heps_lt_one k j hk hj
      hH_nonneg := by intro k j hk hj; simpa [frozenOldCoeffs] using hb.hH_nonneg k j hk hj
      Kmin := hb.Kmin
      hKmin_pos := hb.hKmin_pos
      hKe_ge := by intro k i hk hi; simpa [frozenOldCoeffs] using hb.hKe_ge k i hk hi
      B_T := hb.B_T
      hBT_nonneg := hb.hBT_nonneg
      hTadv_bound := by intro k i hk hi; simpa [frozenOldCoeffs] using hb.hTadv_bound k i hk hi
      hTmesh := hb.hTmesh
      Dmin := hb.Dmin
      hDmin_pos := hb.hDmin_pos
      hDhalf_ge := by intro k i hk hi; simpa [frozenOldCoeffs] using hb.hDhalf_ge k i hk hi
      B_C := hb.B_C
      hBC_nonneg := hb.hBC_nonneg
      hCadv_bound := by intro k i hk hi; simpa [frozenOldCoeffs] using hb.hCadv_bound k i hk hi
      hCmesh := hb.hCmesh
      hDnode0 := by intro k hk; simpa [frozenOldCoeffs] using hb.hDnode0 k hk
      hDnodeM := by intro k hk; simpa [frozenOldCoeffs] using hb.hDnodeM k hk
      hDw := by intro k i hk hi; simpa [frozenOldCoeffs] using hb.hDw k i hk hi }
  have hold := coupledScheme_exists_and_unique_of_uniform_bounds
    (co := frozenOldCoeffs co nc) (T0 := T0) (Ca0 := Ca0) (W0 := W0) hbMod
  have hiffAll : ∀ T Ca W,
      CoupledSchemeNew p M N dx dt co nc T Ca W ↔
        CoupledScheme p M N dx dt (frozenOldCoeffs co nc) T Ca W := by
    intro T Ca W
    exact coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs
      (T := T) (Ca := Ca) (W := W) hdT hH hKappa hD0eq hDMeq hD0ne hDMne
  constructor
  · obtain ⟨T, Ca, W, hT, hinit⟩ := hold.1
    exact ⟨T, Ca, W, (hiffAll T Ca W).mpr hT, hinit⟩
  · intro T1 Ca1 W1 T2 Ca2 W2 h1 h2 hi1 hi2
    exact hold.2 T1 Ca1 W1 T2 Ca2 W2
      ((hiffAll T1 Ca1 W1).mp h1) ((hiffAll T2 Ca2 W2).mp h2) hi1 hi2

end FVMNew
