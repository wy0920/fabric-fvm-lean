import FVMNew.ExactExistence

/-!
# Sampled-G2 core interface

After `SampledG2Family.exists_of_sampledG2`, the exact family `hfam` and its
common-array identifications need not be carried as assumptions: they can be
constructed from any `SampledG2` plus `2 ≤ M`, `D2 ≠ 0` and nonnegative
`c1,c2,c3`.

`SampledG2Core` is the resulting smaller interface:
`toG2`, `hM2`, `hD2nz`, `hc1`, `hc2`, `hc3` (six fields).  The definition
`SampledG2Core.family` chooses a `SampledG2Family` extending it.
-/

namespace FVMNew

open FVM

structure SampledG2Core (p : Params) (M N : ℕ) (dx dt : ℝ) (co : DiscCoeffs M N)
    (CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ) where
  toG2 : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC
  hM2 : 2 ≤ M
  hD2nz : D2 ≠ 0
  hc1 : 0 ≤ c1
  hc2 : 0 ≤ c2
  hc3 : 0 ≤ c3

noncomputable def SampledG2Core.family {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    (C : SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2)
    (Tex Caex Wex : ℕ → ℕ → ℝ) :
    SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 Tex Caex Wex :=
  Classical.choose
    (SampledG2Family.exists_of_sampledG2 C.toG2 C.hM2 C.hD2nz C.hc1 C.hc2 C.hc3 Tex Caex Wex)

theorem SampledG2Core.family_toG2 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    (C : SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2)
    (Tex Caex Wex : ℕ → ℕ → ℝ) :
    (C.family Tex Caex Wex).toG2 = C.toG2 :=
  Classical.choose_spec
    (SampledG2Family.exists_of_sampledG2 C.toG2 C.hM2 C.hD2nz C.hc1 C.hc2 C.hc3 Tex Caex Wex)

end FVMNew
