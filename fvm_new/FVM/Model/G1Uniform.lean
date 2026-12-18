import FVM.Model.CoupledExistence

/-!
# Uniform coefficient bounds sufficient for G1

`CoupledStepConditions` in `CoupledExistence.lean` is a per-layer set of
sign and mesh-Peclet conditions.  This file reduces it to uniform bounds
that are closer to the hypotheses used in the paper:

* `C_v ≥ c_min > 0` and `Δt · σ_max < c_min`, where
  `σ := λ ∂_TΓ_ce ≤ σ_max`, imply `tDiag > 0`.  This replaces the
  sign assumption `λ ∂_TΓ_ce ≤ 0` by an explicit time-step threshold;
* `ε ≥ ε_min > 0`, `H ≥ 0`, `ρ > 0`, and `ε < 1` imply `caDiag > 0`
  and `ρ(1−ε) > 0`;
* `K_e ≥ K_min > 0`, `|ε_H u C_va| ≤ B_T`, and
  `B_T Δx / 2 ≤ K_min` imply the temperature mesh-Peclet condition;
* `D_half ≥ D_min > 0`, `|ε_H u| ≤ B_C`, and `B_C Δx ≤ D_min` imply the
  vapor mesh-Peclet condition;
* boundary `D_node` positivity and `D_w ≥ 0` are kept explicitly.

All bounds are uniform over the layers `k < N` and the relevant nodes or
interfaces.  The two mesh conditions are sufficient; they are not claimed
to be necessary.
-/

noncomputable section

namespace FVM

/-- Uniform (layer-independent) bounds sufficient for
`CoupledStepConditions`. -/
structure CoupledUniformBounds {M N : ℕ} (p : Params) (dx dt : ℝ)
    (co : DiscCoeffs M N) where
  hM : 1 ≤ M
  hdx : 0 < dx
  hdt : 0 < dt
  cMin : ℝ
  hcMin_pos : 0 < cMin
  hCv_ge : ∀ k j, k < N → j ≤ M → cMin ≤ co.Cv k j
  sigmaMax : ℝ
  hSigma_le : ∀ k j, k < N → j ≤ M →
    co.lam k j * co.dTGam k j ≤ sigmaMax
  hdtSigma : dt * sigmaMax < cMin
  epsMin : ℝ
  hepsMin_pos : 0 < epsMin
  heps_ge : ∀ k j, k < N → j ≤ M → epsMin ≤ co.eps k j
  heps_lt_one : ∀ k j, k < N → j ≤ M → co.eps k j < 1
  hH_nonneg : ∀ k j, k < N → j ≤ M → 0 ≤ co.H k j
  Kmin : ℝ
  hKmin_pos : 0 < Kmin
  hKe_ge : ∀ k i, k < N → i < M → Kmin ≤ co.Ke k i
  B_T : ℝ
  hBT_nonneg : 0 ≤ B_T
  hTadv_bound : ∀ k i, k < N → i < M →
    |co.epsH k i * co.u k i * p.Cva| ≤ B_T
  hTmesh : B_T * dx / 2 ≤ Kmin
  Dmin : ℝ
  hDmin_pos : 0 < Dmin
  hDhalf_ge : ∀ k i, k < N → i < M → Dmin ≤ co.D_half k i
  B_C : ℝ
  hBC_nonneg : 0 ≤ B_C
  hCadv_bound : ∀ k i, k < N → i < M →
    |co.epsH k i * co.u k i| ≤ B_C
  hCmesh : B_C * dx ≤ Dmin
  hDnode0 : ∀ k, k < N → 0 < co.D_node k 0
  hDnodeM : ∀ k, k < N → 0 < co.D_node k M
  hDw : ∀ k i, k < N → i < M → 0 ≤ co.Dw k i

/-- Uniform coefficient bounds imply the per-layer `CoupledStepConditions`. -/
theorem CoupledUniformBounds.toStepConditions {M N : ℕ} {p : Params}
    {dx dt : ℝ} {co : DiscCoeffs M N}
    (hb : CoupledUniformBounds p dx dt co) :
    CoupledStepConditions p dx dt co where
  hM := hb.hM
  hdx := hb.hdx
  hdt := hb.hdt
  hTdiag := by
    intro k j hk hj
    unfold tDiag
    have hCvdiv : hb.cMin / dt ≤ co.Cv k j / dt :=
      div_le_div_of_nonneg_right (hb.hCv_ge k j hk hj) hb.hdt.le
    have hsig : co.lam k j * co.dTGam k j ≤ hb.sigmaMax :=
      hb.hSigma_le k j hk hj
    have hsiglt : co.lam k j * co.dTGam k j < hb.cMin / dt := by
      have hmaxlt : hb.sigmaMax < hb.cMin / dt := by
        rw [lt_div_iff₀ hb.hdt]
        nlinarith [hb.hdtSigma]
      linarith
    linarith
  hTpeclet := by
    intro k i hk hi
    have hbnd := hb.hTadv_bound k i hk hi
    have hdx2 : 0 ≤ dx / 2 := div_nonneg hb.hdx.le (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hbnd hdx2
    have hKe := hb.hKe_ge k i hk hi
    linarith [hmul, hb.hTmesh, hKe]
  hCadiag := by
    intro k j hk hj
    exact caDiag_pos hb.hdt (lt_of_lt_of_le hb.hepsMin_pos (hb.heps_ge k j hk hj))
      (hb.hH_nonneg k j hk hj)
  hCapeclet := by
    intro k i hk hi
    have hbnd := hb.hCadv_bound k i hk hi
    have hmul := mul_le_mul_of_nonneg_right hbnd hb.hdx.le
    have hD := hb.hDhalf_ge k i hk hi
    linarith [hmul, hb.hCmesh, hD]
  hDnode0 := hb.hDnode0
  hDnodeM := hb.hDnodeM
  hWcoeff := by
    intro k j hk hj
    exact mul_pos p.hrho (by linarith [hb.heps_lt_one k j hk hj])
  hDw := hb.hDw

/-- Conditional existence and node-wise uniqueness of `CoupledScheme` under
the uniform coefficient bounds. -/
theorem coupledScheme_exists_and_unique_of_uniform_bounds {M N : ℕ} {p : Params}
    {co : DiscCoeffs M N} {dx dt : ℝ} {T0 Ca0 W0 : Grid}
    (hb : CoupledUniformBounds p dx dt co) :
    (∃ T Ca W, CoupledScheme p M N dx dt co T Ca W ∧
        CoupledInitial M T Ca W T0 Ca0 W0) ∧
      ∀ T1 Ca1 W1 T2 Ca2 W2,
        CoupledScheme p M N dx dt co T1 Ca1 W1 →
        CoupledScheme p M N dx dt co T2 Ca2 W2 →
        CoupledInitial M T1 Ca1 W1 T0 Ca0 W0 →
        CoupledInitial M T2 Ca2 W2 T0 Ca0 W0 →
        ∀ k, k ≤ N → ∀ j, j ≤ M →
          T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j :=
  coupledScheme_exists_and_unique_of_conditions hb.toStepConditions

/-- Conditional nonemptiness of `NumericalSolution` under the uniform
coefficient and radial bounds. -/
theorem nonempty_numericalSolution_of_uniform_bounds {M N Mr : ℕ} {p : Params}
    {dx dt dr : ℝ} {co : DiscCoeffs M N} {T0 Ca0 W0 : Grid}
    (hMr : 1 ≤ Mr) (hdr : 0 < dr)
    (hb : CoupledUniformBounds p dx dt co) :
    Nonempty (NumericalSolution p M N Mr dx dt dr co T0 Ca0 W0) :=
  nonempty_numericalSolution_of_conditions hMr hdr hb.toStepConditions

end FVM
