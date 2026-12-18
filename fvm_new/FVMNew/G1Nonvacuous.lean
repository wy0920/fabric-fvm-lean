import FVMNew.G1NewBridge

/-!
# A concrete non-vacuous instance of the G1 bounds

The G1 existence/uniqueness results are conditional on coefficient bounds.
This file gives a concrete `M = N = 1`, `dx = dt = 1` coefficient record
that satisfies `CoupledUniformBounds` for every `Params`, and a zero
`NewCoeffs` record.  It witnesses that the conditional hypotheses are
consistent and yields existence/uniqueness for both `CoupledScheme` and
`CoupledSchemeNew` in an explicit (deliberately simple) model instance.
-/

noncomputable section

namespace FVMNew

open FVM

/-- A simple positive coefficient record on any `M,N` grid. -/
def goodDiscCoeffs (M N : ℕ) : DiscCoeffs M N where
  Cv := fun _ _ => 1
  eps := fun _ _ => 1 / 2
  D_node := fun _ _ => 1
  lam := fun _ _ => 1
  Gam := fun _ _ => 0
  GamS := fun _ _ => 0
  dTGam := fun _ _ => 0
  H := fun _ _ => 0
  Gam0 := fun _ _ => 0
  epsH := fun _ _ => 0
  Ke := fun _ _ => 1
  D_half := fun _ _ => 1
  Dw := fun _ _ => 0
  u := fun _ _ => 0
  Tin := fun _ => 0
  Tenv := fun _ => 0
  Cain := fun _ => 0
  Caenv := fun _ => 0

/-- The zero extra coefficients for the new scheme. -/
def zeroNewCoeffs (M N : ℕ) : NewCoeffs M N where
  kappa := fun _ _ => 0
  aT := fun _ _ => 0
  aCa := fun _ _ => 0
  g := fun _ _ => 0
  beta := fun _ _ => 0

/-- The concrete coefficient record satisfies the uniform G1 bounds. -/
theorem goodDiscCoeffs_uniformBounds (p : Params) :
    Nonempty (CoupledUniformBounds p 1 1 (goodDiscCoeffs 1 1)) := by
  refine ⟨{
    hM := by norm_num
    hdx := by norm_num
    hdt := by norm_num
    cMin := 1
    hcMin_pos := by norm_num
    hCv_ge := by intro k j hk hj; simp [goodDiscCoeffs]
    sigmaMax := 0
    hSigma_le := by intro k j hk hj; simp [goodDiscCoeffs]
    hdtSigma := by norm_num
    epsMin := 1 / 2
    hepsMin_pos := by norm_num
    heps_ge := by intro k j hk hj; simp [goodDiscCoeffs]
    heps_lt_one := by intro k j hk hj; norm_num [goodDiscCoeffs]
    hH_nonneg := by intro k j hk hj; simp [goodDiscCoeffs]
    Kmin := 1
    hKmin_pos := by norm_num
    hKe_ge := by intro k i hk hi; simp [goodDiscCoeffs]
    B_T := 0
    hBT_nonneg := by norm_num
    hTadv_bound := by intro k i hk hi; simp [goodDiscCoeffs]
    hTmesh := by norm_num
    Dmin := 1
    hDmin_pos := by norm_num
    hDhalf_ge := by intro k i hk hi; simp [goodDiscCoeffs]
    B_C := 0
    hBC_nonneg := by norm_num
    hCadv_bound := by intro k i hk hi; simp [goodDiscCoeffs]
    hCmesh := by norm_num
    hDnode0 := by intro k hk; simp [goodDiscCoeffs]
    hDnodeM := by intro k hk; simp [goodDiscCoeffs]
    hDw := by intro k i hk hi; simp [goodDiscCoeffs]
  }⟩

/-- In the explicit constant model the new scheme has a solution for
every prescribed initial grid. -/
theorem coupled_schemeNew_exists_trivial (p : Params) (T0 Ca0 W0 : Grid) :
    ∃ T Ca W, CoupledSchemeNew p 1 1 1 1 (goodDiscCoeffs 1 1)
        (zeroNewCoeffs 1 1) T Ca W ∧ CoupledInitial 1 T Ca W T0 Ca0 W0 := by
  obtain ⟨hb⟩ := goodDiscCoeffs_uniformBounds p
  exact (coupledSchemeNew_exists_and_unique_of_kappa_zero
    (p := p) (M := 1) (N := 1) (co := goodDiscCoeffs 1 1)
    (nc := zeroNewCoeffs 1 1) (dx := 1) (dt := 1)
    (T0 := T0) (Ca0 := Ca0) (W0 := W0) hb
    (by intro k j; simp [goodDiscCoeffs])
    (by intro k j; simp [goodDiscCoeffs])
    (by intro k j; simp [goodDiscCoeffs])
    (by intro k j; simp [zeroNewCoeffs])
    (by intro k j; simp [goodDiscCoeffs, zeroNewCoeffs])
    (by intro k; simp [goodDiscCoeffs])
    (by intro k; simp [goodDiscCoeffs])
    (by intro k; norm_num [goodDiscCoeffs])
    (by intro k; norm_num [goodDiscCoeffs])).1

end FVMNew
