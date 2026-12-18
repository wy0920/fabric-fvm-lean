import FVM.Model.CoupledScheme
import FVMNew.Model

/-!
# `DiscCoeffs` is a free record

The structure `FVM.DiscCoeffs` contains only 18 freely chosen functions (five
boundary arrays included); it has no internal equations.  Therefore it is
inhabited for every `M,N`, and the real bridge gap is not the existence of a
`DiscCoeffs` but the continuous formulas identifying these arrays with
sampled continuous quantities (plus the sampling bounds).
-/

namespace FVMNew

open FVM

theorem nonempty_discCoeffs (M N : ℕ) : Nonempty (DiscCoeffs M N) := by
  refine ⟨{
    Cv := fun _ _ => 0
    eps := fun _ _ => 0
    D_node := fun _ _ => 0
    lam := fun _ _ => 0
    Gam := fun _ _ => 0
    GamS := fun _ _ => 0
    dTGam := fun _ _ => 0
    H := fun _ _ => 0
    Gam0 := fun _ _ => 0
    epsH := fun _ _ => 0
    Ke := fun _ _ => 0
    D_half := fun _ _ => 0
    Dw := fun _ _ => 0
    u := fun _ _ => 0
    Tin := fun _ => 0
    Tenv := fun _ => 0
    Cain := fun _ => 0
    Caenv := fun _ => 0
  }⟩

/-- `NewCoeffs` is likewise a free five-function record. -/
theorem nonempty_newCoeffs (M N : ℕ) : Nonempty (NewCoeffs M N) := by
  refine ⟨{
    kappa := fun _ _ => 0
    aT := fun _ _ => 0
    aCa := fun _ _ => 0
    g := fun _ _ => 0
    beta := fun _ _ => 0
  }⟩

end FVMNew
