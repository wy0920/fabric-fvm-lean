import FVMNew.BridgeG2
import FVMNew.G1NewBridge
import FVM.Model.G1Uniform

/-!
# G1 bounds from the sampled `SampledG2` interface

`SampledG2` already connects the discrete arrays `Cv`, `eps`, `Dw`,
`epsH`, `u` to continuous samples and supplies the H2 bounds for them.
This file collects the remaining coefficient bounds needed for the G1
existence/uniqueness theorem as `SampledG2G1Bounds`, and proves that they,
together with `SampledG2`, yield `CoupledUniformBounds` for the actual
discrete coefficient record.  A wrapper then gives conditional
`CoupledScheme` existence/uniqueness and a `NumericalSolution`.

The remaining fields (`lambda*dTGam` upper bound, `H ≥ 0`, `K_e` and
`D_half` lower bounds, boundary `D_node > 0`, and the two mesh
inequalities) are still explicit analytic inputs; this is an interface
reduction, not their derivation from H1–H3.
-/

noncomputable section

namespace FVMNew

open FVM

/-- Remaining uniform coefficient bounds on top of `SampledG2`. -/
structure SampledG2G1Bounds {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) where
  sigmaMax : ℝ
  hSigma_le : ∀ k j, k < N → j ≤ M →
    co.lam k j * co.dTGam k j ≤ sigmaMax
  hdtSigma : dt * sigmaMax < G.h2.Cmin
  hH_nonneg : ∀ k j, k < N → j ≤ M → 0 ≤ co.H k j
  Kmin : ℝ
  hKmin_pos : 0 < Kmin
  hKe_ge : ∀ k i, k < N → i < M → Kmin ≤ co.Ke k i
  hTmesh : AmaxT * dx / 2 ≤ Kmin
  Dmin : ℝ
  hDmin_pos : 0 < Dmin
  hDhalf_ge : ∀ k i, k < N → i < M → Dmin ≤ co.D_half k i
  hCmesh : AmaxC * dx ≤ Dmin
  hDnode0 : ∀ k, k < N → 0 < co.D_node k 0
  hDnodeM : ∀ k, k < N → 0 < co.D_node k M

/-- `SampledG2` plus the remaining explicit bounds yields
`CoupledUniformBounds` for `co`. -/
def SampledG2G1Bounds.toUniformBounds {p : Params} {M N : ℕ}
    {dx dt : ℝ} {co : DiscCoeffs M N}
    {CminT epsMinT vW AmaxT AmaxC : ℝ}
    {G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC}
    (B : SampledG2G1Bounds G) :
    CoupledUniformBounds p dx dt co where
  hM := G.hM
  hdx := G.hdx
  hdt := G.hdt
  cMin := G.h2.Cmin
  hcMin_pos := G.h2.Cmin_pos
  hCv_ge := by
    intro k j hk hj
    simpa [G.hCminT] using G.CvT k j
  sigmaMax := B.sigmaMax
  hSigma_le := B.hSigma_le
  hdtSigma := B.hdtSigma
  epsMin := epsMinT
  hepsMin_pos := by
    simpa [G.hepsMinT] using G.h2.epsmin_pos
  heps_ge := by
    intro k j hk hj
    exact G.epsLowT k j
  heps_lt_one := by
    intro k j hk hj
    exact lt_of_le_of_lt (G.epsUpperT k j) p.heps0_lt_one
  hH_nonneg := B.hH_nonneg
  Kmin := B.Kmin
  hKmin_pos := B.hKmin_pos
  hKe_ge := B.hKe_ge
  B_T := AmaxT
  hBT_nonneg := by
    rw [G.hAmaxT]
    exact mul_nonneg (mul_nonneg p.heps0.le G.h2.u_max_nonneg) p.hCva.le
  hTadv_bound := by
    intro k i hk hi
    have hmem : i ∈ Finset.range M := Finset.mem_range.mpr hi
    simpa [abs_neg] using G.AT3 G.hdt k i hmem
  hTmesh := B.hTmesh
  Dmin := B.Dmin
  hDmin_pos := B.hDmin_pos
  hDhalf_ge := B.hDhalf_ge
  B_C := AmaxC
  hBC_nonneg := by
    rw [G.hAmaxC]
    exact mul_nonneg p.heps0.le G.h2.u_max_nonneg
  hCadv_bound := by
    intro k i hk hi
    have hmem : i ∈ Finset.range M := Finset.mem_range.mpr hi
    simpa [abs_neg] using G.AC3 G.hdt k i hmem
  hCmesh := B.hCmesh
  hDnode0 := B.hDnode0
  hDnodeM := B.hDnodeM
  hDw := by
    intro k i hk hi
    have hmem : i ∈ Finset.range M := Finset.mem_range.mpr hi
    have h := G.WW k i hmem
    linarith

/-- Conditional existence and node-wise uniqueness for the original
`CoupledScheme` under `SampledG2` and the extra G1 bounds. -/
theorem coupledScheme_exists_and_unique_of_sampledG2G1
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {CminT epsMinT vW AmaxT AmaxC : ℝ}
    {G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC}
    {T0 Ca0 W0 : Grid} (B : SampledG2G1Bounds G) :
    (∃ T Ca W, CoupledScheme p M N dx dt co T Ca W ∧
        CoupledInitial M T Ca W T0 Ca0 W0) ∧
      ∀ T1 Ca1 W1 T2 Ca2 W2,
        CoupledScheme p M N dx dt co T1 Ca1 W1 →
        CoupledScheme p M N dx dt co T2 Ca2 W2 →
        CoupledInitial M T1 Ca1 W1 T0 Ca0 W0 →
        CoupledInitial M T2 Ca2 W2 T0 Ca0 W0 →
        ∀ k, k ≤ N → ∀ j, j ≤ M →
          T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j :=
  coupledScheme_exists_and_unique_of_uniform_bounds
    (T0 := T0) (Ca0 := Ca0) (W0 := W0) B.toUniformBounds

/-- Conditional nonemptiness of `NumericalSolution` under `SampledG2` and
the extra G1 bounds, plus radial positivity. -/
theorem nonempty_numericalSolution_of_sampledG2G1
    {p : Params} {M N Mr : ℕ} {dx dt dr : ℝ} {co : DiscCoeffs M N}
    {CminT epsMinT vW AmaxT AmaxC : ℝ}
    {G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC}
    {T0 Ca0 W0 : Grid} (hMr : 1 ≤ Mr) (hdr : 0 < dr)
    (B : SampledG2G1Bounds G) :
    Nonempty (NumericalSolution p M N Mr dx dt dr co T0 Ca0 W0) :=
  nonempty_numericalSolution_of_uniform_bounds hMr hdr B.toUniformBounds

/-- Frozen-linearization `CoupledSchemeNew` existence/uniqueness directly
from the `SampledG2` interface and the remaining G1 bounds. -/
theorem coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    {G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC}
    {T0 Ca0 W0 : Grid} (B : SampledG2G1Bounds G)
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
          T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j :=
  coupledSchemeNew_exists_and_unique_frozenOldCoeffs
    (T0 := T0) (Ca0 := Ca0) (W0 := W0) B.toUniformBounds
    hdT hH hKappa hD0eq hDMeq hD0ne hDMne

end FVMNew
