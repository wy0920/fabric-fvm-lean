import FVMNew.BridgeDischarge

/-!
# Structured G2 sampling interface

`SampledG2` bundles the identification of the discrete coefficient arrays
`co.Cv`, `co.eps`, `co.Dw` with the sampled continuous coefficients, together
with the side conditions needed by the conditional discharges in
`BridgeDischarge.lean`.

It is the interface under which `theorem1_endpoint_of_sampledG2` removes five
E-level hypothesis binders (`hCvT`, `hepslowT`, `hWepsT`, `hδW1`, `hwW`) from
the `red36` endpoint signature.
-/

namespace FVMNew

open FVM

structure SampledG2 (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (CminT epsMinT vW : ℝ) where
  R : PhysRange
  Wtot : ℝ → ℝ → ℝ
  Wtilde : ℝ → ℝ → ℝ
  h2 : FVM.H2 p R Wtot Wtilde
  hcoCv : co.Cv = sampledCv p Wtot dx dt
  hcoEps : co.eps = sampledEps p Wtilde dx dt
  hcoDw : co.Dw = sampledDw p Wtilde dx dt
  hCminT : CminT = h2.Cmin
  hepsMinT : epsMinT = FVM.epsMin p R
  hvW : vW = h2.LDw * h2.LW
  hWtot : ∀ k j, 0 ≤ sample2 Wtot dx dt k j ∧ sample2 Wtot dx dt k j ≤ h2.WtotTop
  hW0 : ∀ k j, 0 ≤ sample2 Wtilde dx dt k j
  hWle : ∀ k j, sample2 Wtilde dx dt k j ≤ R.W_max + FVM.delta R
  hWmem : ∀ k i, i ∈ Finset.range M → sample2 Wtilde dx dt k i ∈ FVM.OmegaW R
  hDwmin1 : 1 ≤ h2.Dwmin
  hTe : ∀ k, ((k + 1 : ℕ) : ℝ) * dt ≤ p.Te
  hx0 : ∀ i ∈ Finset.range M, 0 ≤ (i : ℝ) * dx
  hxL : ∀ i ∈ Finset.range M, (i : ℝ) * dx ≤ p.L

theorem SampledG2.CvT {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW) :
    ∀ k j, CminT ≤ co.Cv k j :=
  H2.hCvT_of_sampled_Cv G.h2 G.hcoCv G.hCminT G.hWtot

theorem SampledG2.epsLowT {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW) :
    ∀ k j, epsMinT ≤ co.eps k j :=
  H2.hepslowT_of_sampled_eps G.h2 G.hcoEps G.hepsMinT G.hWle

theorem SampledG2.epsUpperT {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW) :
    ∀ k j, co.eps k j ≤ p.eps0 :=
  H2.hWepsT_of_sampled_eps G.h2 G.hcoEps G.hW0

theorem SampledG2.δW1 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW) (hdt : 0 < dt) :
    ∀ k i, i ∈ Finset.range M →
      |coeffW co k i - coeffW co (k + 1) i| ≤ dt * vW := by
  intro k i hi
  have h := H2.hδW1_of_sampled_Dw G.h2 G.hcoDw hdt G.hTe G.hx0 G.hxL G.hWmem k i hi
  simpa [G.hvW] using h

theorem SampledG2.WW {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW) :
    ∀ k, ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j :=
  H2.hwW_of_sampled_Dw G.h2 G.hcoDw G.hDwmin1 G.hWmem

end FVMNew
