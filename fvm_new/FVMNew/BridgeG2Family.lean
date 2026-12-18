import FVMNew.BridgeG2
import FVMNew.ExactInterior

/-!
# Sampled exact-family interface

`SampledG2Family` extends the `SampledG2` sampling interface with the exact
discrete family `hfam`, its common arrays `Tex/Caex/Wex`, and the sampling
identifications of `hfam.CvE` and `hfam.epsE`.  From these fields the
endpoint-level error bounds `hCv5`, `heps2b`, `hrho5` follow immediately.
-/

namespace FVMNew

open FVM

structure SampledG2Family (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ)
    (Tex Caex Wex : ℕ → ℕ → ℝ) where
  toG2 : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC
  hM2 : 2 ≤ M
  hD2nz : D2 ≠ 0
  hfam : ∀ k, ExactInteriorData p M N dx dt co k
  hTex : ∀ k, (hfam k).Tex = Tex
  hCaex : ∀ k, (hfam k).Caex = Caex
  hWex : ∀ k, (hfam k).Wex = Wex
  hfamCv : ∀ k j, (hfam k).CvE j = sampledCv p toG2.Wtot dx dt k j
  hfamEps : ∀ k j, (hfam k).epsE j = sampledEps p toG2.Wtilde dx dt k j
  hc1 : 0 ≤ c1
  hc2 : 0 ≤ c2
  hc3 : 0 ≤ c3

/-- `hCv5` from the family identifications (zero difference). -/
theorem SampledG2Family.hCv5 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    (G : SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 Tex Caex Wex) :
    ∀ k j, |co.Cv k j - (fun k => (G.hfam k).CvE) k j| ≤ c1 := by
  intro k j
  have hq := congrFun (congrFun G.toG2.hcoCv k) j
  have hf := G.hfamCv k j
  simp only at hq hf ⊢
  rw [hq, hf, sub_self, abs_zero]
  exact G.hc1

/-- `heps2b` from the family identifications (zero difference). -/
theorem SampledG2Family.heps2b {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    (G : SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 Tex Caex Wex) :
    ∀ k j, |co.eps k j - (fun k => (G.hfam k).epsE) k j| ≤ c2 := by
  intro k j
  have hq := congrFun (congrFun G.toG2.hcoEps k) j
  have hf := G.hfamEps k j
  simp only at hq hf ⊢
  rw [hq, hf, sub_self, abs_zero]
  exact G.hc2

/-- `hrho5` from the family identifications (zero difference). -/
theorem SampledG2Family.hrho5 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    (G : SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 Tex Caex Wex) :
    ∀ k j,
      |p.rho * (1 - co.eps k j)
          - (fun k j => p.rho * (1 - (G.hfam k).epsE j)) k j| ≤ c3 := by
  intro k j
  have hq := congrFun (congrFun G.toG2.hcoEps k) j
  have hf := G.hfamEps k j
  simp only at hq hf ⊢
  rw [hq, hf]
  change |p.rho * (1 - sampledEps p G.toG2.Wtilde dx dt k j)
      - p.rho * (1 - sampledEps p G.toG2.Wtilde dx dt k j)| ≤ c3
  simpa using G.hc3

end FVMNew
