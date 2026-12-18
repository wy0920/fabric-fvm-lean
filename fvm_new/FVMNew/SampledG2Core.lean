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

/-- Extensionality for `SampledG2Core`: the proof fields are propositions. -/
@[ext]
theorem SampledG2Core.ext {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    {C D : SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2}
    (htoG2 : C.toG2 = D.toG2) : C = D := by
  cases C
  cases D
  simp only at htoG2
  subst htoG2
  rfl

/-- Forget the exact-family fields of a `SampledG2Family` to its
six-field core. -/
def SampledG2Family.toCore {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    (F : SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 Tex Caex Wex) :
    SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 where
  toG2 := F.toG2
  hM2 := F.hM2
  hD2nz := F.hD2nz
  hc1 := F.hc1
  hc2 := F.hc2
  hc3 := F.hc3

theorem SampledG2Family.toCore_toG2 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    (F : SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 Tex Caex Wex) :
    F.toCore.toG2 = F.toG2 := rfl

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
  (Classical.choose_spec
    (SampledG2Family.exists_of_sampledG2 C.toG2 C.hM2 C.hD2nz C.hc1 C.hc2 C.hc3 Tex Caex Wex)).1

/-- `SampledG2Core.family` is a section of the projection `toCore`: forgetting
the constructed family fields recovers the original six-field core. -/
theorem SampledG2Core.toCore_family {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    (C : SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2)
    (Tex Caex Wex : ℕ → ℕ → ℝ) :
    (C.family Tex Caex Wex).toCore = C := by
  rcases Classical.choose_spec
    (SampledG2Family.exists_of_sampledG2 C.toG2 C.hM2 C.hD2nz C.hc1 C.hc2 C.hc3 Tex Caex Wex)
    with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [SampledG2Family.toCore]
  unfold SampledG2Core.family
  rw [h1, h2, h3, h4, h5, h6]

/-- Any `SampledG2` together with the five core scalar hypotheses yields a
`SampledG2Core`. -/
theorem SampledG2Core.nonempty_of_sampledG2 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    (G2 : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC)
    (hM2 : 2 ≤ M) (hD2nz : D2 ≠ 0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    Nonempty (SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2) :=
  ⟨⟨G2, hM2, hD2nz, hc1, hc2, hc3⟩⟩

end FVMNew
