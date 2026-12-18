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

end FVMNew
