import FVMNew.G1NewTriangular
import FVMNew.G1Nonvacuous

/-!
# Non-vacuous witness for the triangular new-scheme existence extension

The round-17 theorem allows arbitrary `dTGam`.  This file supplies an
explicit model with `dTGam = lam = 1`, `H = 0`, `kappa = 0`,
`dt = 1/2`, and proves the uniform bounds and an actual
`CoupledSchemeNew` solution for every initial grid.
-/

noncomputable section

namespace FVMNew

open FVM

def triDiscCoeffs (M N : ℕ) : DiscCoeffs M N :=
  { goodDiscCoeffs M N with dTGam := fun _ _ => 1 }

/-- The nonzero-`dTGam` witness satisfies the uniform G1 bounds at
`dx=1`, `dt=1/2` (`sigmaMax=1`). -/
theorem triDiscCoeffs_uniformBounds (p : Params) :
    Nonempty (CoupledUniformBounds p 1 (1 / 2) (triDiscCoeffs 1 1)) := by
  refine ⟨{
    hM := by norm_num
    hdx := by norm_num
    hdt := by norm_num
    cMin := 1
    hcMin_pos := by norm_num
    hCv_ge := by intro k j hk hj; simp [triDiscCoeffs, goodDiscCoeffs]
    sigmaMax := 1
    hSigma_le := by intro k j hk hj; simp [triDiscCoeffs, goodDiscCoeffs]
    hdtSigma := by norm_num
    epsMin := 1 / 2
    hepsMin_pos := by norm_num
    heps_ge := by intro k j hk hj; simp [triDiscCoeffs, goodDiscCoeffs]
    heps_lt_one := by intro k j hk hj; norm_num [triDiscCoeffs, goodDiscCoeffs]
    hH_nonneg := by intro k j hk hj; simp [triDiscCoeffs, goodDiscCoeffs]
    Kmin := 1
    hKmin_pos := by norm_num
    hKe_ge := by intro k i hk hi; simp [triDiscCoeffs, goodDiscCoeffs]
    B_T := 0
    hBT_nonneg := by norm_num
    hTadv_bound := by intro k i hk hi; simp [triDiscCoeffs, goodDiscCoeffs]
    hTmesh := by norm_num
    Dmin := 1
    hDmin_pos := by norm_num
    hDhalf_ge := by intro k i hk hi; simp [triDiscCoeffs, goodDiscCoeffs]
    B_C := 0
    hBC_nonneg := by norm_num
    hCadv_bound := by intro k i hk hi; simp [triDiscCoeffs, goodDiscCoeffs]
    hCmesh := by norm_num
    hDnode0 := by intro k hk; simp [triDiscCoeffs, goodDiscCoeffs]
    hDnodeM := by intro k hk; simp [triDiscCoeffs, goodDiscCoeffs]
    hDw := by intro k i hk hi; simp [triDiscCoeffs, goodDiscCoeffs]
  }⟩

theorem coupledSchemeNew_exists_triangular_witness (p : Params)
    (T0 Ca0 W0 : Grid) :
    ∃ T Ca W, CoupledSchemeNew p 1 1 1 (1 / 2) (triDiscCoeffs 1 1)
        (zeroNewCoeffs 1 1) T Ca W ∧
      CoupledInitial 1 T Ca W T0 Ca0 W0 := by
  obtain ⟨hb⟩ := triDiscCoeffs_uniformBounds p
  have hf : frozenOldCoeffs (triDiscCoeffs 1 1) (zeroNewCoeffs 1 1) =
      triDiscCoeffs 1 1 := by
    simp [frozenOldCoeffs, triDiscCoeffs, goodDiscCoeffs, zeroNewCoeffs]
  rw [← hf] at hb
  exact coupledSchemeNew_exists_of_kappa_zero_H_zero
    (p := p) (M := 1) (N := 1) (dx := 1) (dt := 1 / 2)
    (co := triDiscCoeffs 1 1) (nc := zeroNewCoeffs 1 1)
    (T0 := T0) (Ca0 := Ca0) (W0 := W0) hb
    (by intro k j; simp [triDiscCoeffs, goodDiscCoeffs])
    (by intro k j; simp [zeroNewCoeffs])
    (by intro k; simp [triDiscCoeffs, goodDiscCoeffs])
    (by intro k; simp [triDiscCoeffs, goodDiscCoeffs])

/-- There exists a uniform-bounds record whose `dTGam` is not identically zero. -/
theorem exists_uniformBounds_with_nonzero_dTGam (p : Params) :
    ∃ co : DiscCoeffs 1 1,
      (∃ k j, co.dTGam k j ≠ 0) ∧
        Nonempty (CoupledUniformBounds p 1 (1 / 2) co) := by
  refine ⟨triDiscCoeffs 1 1, ⟨0, 0, ?_⟩, triDiscCoeffs_uniformBounds p⟩
  norm_num [triDiscCoeffs, goodDiscCoeffs]

/-- A `CoupledSchemeNew` solution can be chosen with a coefficient record
whose `dTGam` is not identically zero. -/
theorem exists_coupledSchemeNew_with_nonzero_dTGam (p : Params)
    (T0 Ca0 W0 : Grid) :
    ∃ co : DiscCoeffs 1 1, ∃ nc : NewCoeffs 1 1, ∃ T Ca W,
      (∃ k j, co.dTGam k j ≠ 0) ∧
        CoupledSchemeNew p 1 1 1 (1 / 2) co nc T Ca W ∧
        CoupledInitial 1 T Ca W T0 Ca0 W0 := by
  obtain ⟨T, Ca, W, hS, hI⟩ := coupledSchemeNew_exists_triangular_witness p T0 Ca0 W0
  exact ⟨triDiscCoeffs 1 1, zeroNewCoeffs 1 1, T, Ca, W,
    ⟨0, 0, by norm_num [triDiscCoeffs, goodDiscCoeffs]⟩, hS, hI⟩

/-- The witness's `dTGam` is concretely nonzero at the first node. -/
theorem triDiscCoeffs_dTGam_zero_zero :
    (triDiscCoeffs 1 1).dTGam 0 0 = 1 := by
  simp [triDiscCoeffs, goodDiscCoeffs]

/-- The witness concretely satisfies all the structural hypotheses of
`coupledSchemeNew_exists_of_kappa_zero_H_zero`. -/
theorem triDiscCoeffs_satisfies_triangular_hypotheses :
    (triDiscCoeffs 1 1).dTGam 0 0 = 1 ∧
    (triDiscCoeffs 1 1).H 0 0 = 0 ∧
    (zeroNewCoeffs 1 1).kappa 0 0 = 0 ∧
    (triDiscCoeffs 1 1).D_half 0 0 = (triDiscCoeffs 1 1).D_node 0 0 ∧
    (triDiscCoeffs 1 1).D_half 0 (1 - 1) = (triDiscCoeffs 1 1).D_node 0 1 := by
  simp [triDiscCoeffs, goodDiscCoeffs, zeroNewCoeffs]

/-- The nonzero-`dTGam` witness also supplies a concrete
`CoupledStepConditions` record. -/
theorem triDiscCoeffs_stepConditions (p : Params) :
    Nonempty (CoupledStepConditions p 1 (1 / 2) (triDiscCoeffs 1 1)) := by
  obtain ⟨hb⟩ := triDiscCoeffs_uniformBounds p
  exact ⟨hb.toStepConditions⟩

end FVMNew
