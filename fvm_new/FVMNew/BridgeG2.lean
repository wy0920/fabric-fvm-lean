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
    (co : DiscCoeffs M N) (CminT epsMinT vW AmaxT AmaxC : ℝ) where
  R : PhysRange
  Wtot : ℝ → ℝ → ℝ
  Wtilde : ℝ → ℝ → ℝ
  h2 : FVM.H2 p R Wtot Wtilde
  hdx : 0 < dx
  hdt : 0 < dt
  hM : 1 ≤ M
  hcoCv : co.Cv = sampledCv p Wtot dx dt
  hcoEps : co.eps = sampledEps p Wtilde dx dt
  hcoDw : co.Dw = sampledDw p Wtilde dx dt
  hcoEpsH : co.epsH = sampledEps p Wtilde dx dt
  hcoU : co.u = sampledU p dx dt
  hCminT : CminT = h2.Cmin
  hepsMinT : epsMinT = FVM.epsMin p R
  hvW : vW = h2.LDw * h2.LW
  hAmaxT : AmaxT = p.eps0 * h2.u_max * p.Cva
  hAmaxC : AmaxC = p.eps0 * h2.u_max
  hWtot : ∀ k j, 0 ≤ sample2 Wtot dx dt k j ∧ sample2 Wtot dx dt k j ≤ h2.WtotTop
  hW0 : ∀ k j, 0 ≤ sample2 Wtilde dx dt k j
  hWle : ∀ k j, sample2 Wtilde dx dt k j ≤ R.W_max + FVM.delta R
  hWmem : ∀ k i, i ∈ Finset.range M → sample2 Wtilde dx dt k i ∈ FVM.OmegaW R
  hDwmin1 : 1 ≤ h2.Dwmin
  hTe : ∀ k, ((k + 1 : ℕ) : ℝ) * dt ≤ p.Te
  hxL : ∀ i ∈ Finset.range M, (i : ℝ) * dx ≤ p.L

/-- `hx0` is derivable from `hdx` (and the natural-number cast). -/
theorem SampledG2.hx0 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) :
    ∀ i ∈ Finset.range M, 0 ≤ (i : ℝ) * dx := by
  intro i _
  exact mul_nonneg (Nat.cast_nonneg i) G.hdx.le

theorem SampledG2.CvT {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) :
    ∀ k j, CminT ≤ co.Cv k j :=
  H2.hCvT_of_sampled_Cv G.h2 G.hcoCv G.hCminT G.hWtot

theorem SampledG2.epsLowT {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) :
    ∀ k j, epsMinT ≤ co.eps k j :=
  H2.hepslowT_of_sampled_eps G.h2 G.hcoEps G.hepsMinT G.hWle

theorem SampledG2.epsUpperT {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) :
    ∀ k j, co.eps k j ≤ p.eps0 :=
  H2.hWepsT_of_sampled_eps G.h2 G.hcoEps G.hW0

theorem SampledG2.δW1 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) (hdt : 0 < dt) :
    ∀ k i, i ∈ Finset.range M →
      |coeffW co k i - coeffW co (k + 1) i| ≤ dt * vW := by
  intro k i hi
  have h := H2.hδW1_of_sampled_Dw G.h2 G.hcoDw hdt G.hTe G.hx0 G.hxL G.hWmem k i hi
  simpa [G.hvW] using h

theorem SampledG2.WW {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) :
    ∀ k, ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j :=
  H2.hwW_of_sampled_Dw G.h2 G.hcoDw G.hDwmin1 G.hWmem

theorem SampledG2.AT3 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) (hdt : 0 < dt) :
    ∀ k, ∀ j ∈ Finset.range M,
      |-(co.epsH k j * co.u k j * p.Cva)| ≤ AmaxT := by
  intro k j hj
  have hEpsH := congrFun (congrFun G.hcoEpsH k) j
  have hU := congrFun (congrFun G.hcoU k) j
  have hx0 := G.hx0 j hj
  have hxL := G.hxL j hj
  have ht0 : 0 ≤ (k : ℝ) * dt := by positivity
  have htL : (k : ℝ) * dt ≤ p.Te := by
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_num
    have hm := mul_le_mul_of_nonneg_right hk hdt.le
    have hcast : ((k + 1 : ℕ) : ℝ) * dt = ((k : ℝ) + 1) * dt := by push_cast; ring
    nlinarith [G.hTe k]
  have hlow := H2.sample_eps_ge G.h2 (G.hWle k j)
  have heps0 : 0 ≤ FVM.eps p (sample2 G.Wtilde dx dt k j) :=
    le_trans G.h2.epsmin_pos.le hlow
  have hup : FVM.eps p (sample2 G.Wtilde dx dt k j) ≤ p.eps0 := by
    have h := FVM.eps_antitone p (G.hW0 k j)
    simpa [FVM.eps] using h
  have hUle := H2.sample_u_bound G.h2 hx0 hxL ht0 htL
  rw [hEpsH, hU]
  simp only [sampledEps, sampledU]
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg heps0, abs_of_pos p.hCva]
  have hmul : FVM.eps p (sample2 G.Wtilde dx dt k j) * |p.u (j * dx) (k * dt)|
      ≤ p.eps0 * G.h2.u_max :=
    mul_le_mul hup hUle (abs_nonneg _) p.heps0.le
  calc FVM.eps p (sample2 G.Wtilde dx dt k j) * |p.u (j * dx) (k * dt)| * p.Cva
      ≤ p.eps0 * G.h2.u_max * p.Cva :=
        mul_le_mul_of_nonneg_right hmul p.hCva.le
    _ = AmaxT := G.hAmaxT.symm

theorem SampledG2.AC3 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC : ℝ}
    (G : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC) (hdt : 0 < dt) :
    ∀ k, ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j)| ≤ AmaxC := by
  intro k j hj
  have hEpsH := congrFun (congrFun G.hcoEpsH k) j
  have hU := congrFun (congrFun G.hcoU k) j
  have hx0 := G.hx0 j hj
  have hxL := G.hxL j hj
  have ht0 : 0 ≤ (k : ℝ) * dt := by positivity
  have htL : (k : ℝ) * dt ≤ p.Te := by
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_num
    have hm := mul_le_mul_of_nonneg_right hk hdt.le
    have hcast : ((k + 1 : ℕ) : ℝ) * dt = ((k : ℝ) + 1) * dt := by push_cast; ring
    nlinarith [G.hTe k]
  have hlow := H2.sample_eps_ge G.h2 (G.hWle k j)
  have heps0 : 0 ≤ FVM.eps p (sample2 G.Wtilde dx dt k j) :=
    le_trans G.h2.epsmin_pos.le hlow
  have hup : FVM.eps p (sample2 G.Wtilde dx dt k j) ≤ p.eps0 := by
    have h := FVM.eps_antitone p (G.hW0 k j)
    simpa [FVM.eps] using h
  have hUle := H2.sample_u_bound G.h2 hx0 hxL ht0 htL
  rw [hEpsH, hU]
  simp only [sampledEps, sampledU]
  rw [abs_neg, abs_mul, abs_of_nonneg heps0]
  calc FVM.eps p (sample2 G.Wtilde dx dt k j) * |p.u (j * dx) (k * dt)|
      ≤ p.eps0 * G.h2.u_max :=
        mul_le_mul hup hUle (abs_nonneg _) p.heps0.le
    _ = AmaxC := G.hAmaxC.symm

end FVMNew
