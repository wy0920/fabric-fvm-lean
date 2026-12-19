import FVMNew.E2E.«07_Solvability»

/-!
# E2E 07a: homogeneous macro linearization at one time step

The unknown is a perturbation of the new time level with zero old-level datum.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Linearized phase-change rate with zero old-level datum. -/
def hatGam (pm : PhysModel) (S : FourVarSolution m pm) (l j : ℕ)
    (dT dCa : ℕ → ℝ) : ℝ :=
  pm.dTGamCE (S.T l j) (S.Ca l j) (S.W l j) * dT j
    + pm.HGamCE (S.T l j) (S.Ca l j) (S.W l j) * dCa j

/-- Linearized radial surface flux with zero old-level datum. -/
def hatQ (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm)
    (l j : ℕ) (dCfp : ℕ → ℕ → ℝ) : ℝ :=
  (2 / m.Rf ^ 2) *
    (pm.df * (((m.Mr : ℝ) - 1 / 2) * m.dr) *
        radDiff m.dr (dCfp j) (m.Mr - 1)
      + e2eRadW m m.Mr * (dCfp j m.Mr / m.dt))

/-- Linearized sorption rate with zero old-level datum. -/
def hatGamS (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm)
    (l j : ℕ) (dCfp : ℕ → ℕ → ℝ) : ℝ :=
  (1 - epsN pm S.W l j) * hatQ m pm S l j dCfp

/-- Homogeneous macro equations at step `l+1` around the layer-`l` state. -/
structure HomogeneousMacro (m : MeshSpec) (pm : PhysModel)
    (S : FourVarSolution m pm) (l : ℕ) where
  dT : ℕ → ℝ
  dCa : ℕ → ℝ
  dW : ℕ → ℝ
  dCfp : ℕ → ℕ → ℝ
  energy_interior : ∀ j, 1 ≤ j → j ≤ m.M - 1 →
    cvN m pm S.W S.Cfp l j * (dT j / m.dt) =
      fluxDiv m.dx (fun i => Acoef m pm S.T S.Ca S.W S.Cfp l i) dT j
      - dT j * divX m.dx
          (fun i => Acoef m pm S.T S.Ca S.W S.Cfp l i) j
      + diffDiv m.dx (fun i => keFace m pm S.W S.Cfp l i) dT j
      + pm.lam (j * m.dx) (l * m.dt) *
          (hatGam pm S l j dT dCa + hatGamS m pm S l j dCfp)
  vapor_interior : ∀ j, 1 ≤ j → j ≤ m.M - 1 →
    epsN pm S.W l j * (dCa j / m.dt) =
      fluxDiv m.dx (fun i => Bcoef m pm S.T S.Ca S.W l i) dCa j
      - dCa j * divX m.dx
          (fun i => Bcoef m pm S.T S.Ca S.W l i) j
      + diffDiv m.dx (fun i => Dface pm S.W l i) dCa j
      - divX m.dx (fun i => Dface pm S.W l i) j * DeltaX m.dx dCa j
      - (hatGam pm S l j dT dCa + hatGamS m pm S l j dCfp)
  free_interior : ∀ j, 1 ≤ j → j ≤ m.M - 1 →
    rhoSN pm S.W l j * (dW j / m.dt) =
      diffDiv m.dx (fun i => dwFace pm S.W l i) dW j
      - divX m.dx (fun i => dwFace pm S.W l i) j * DeltaX m.dx dW j
      + hatGam pm S l j dT dCa
  energy_left :
    cvN m pm S.W S.Cfp l 0 * (dT 0 / m.dt) =
      Acoef m pm S.T S.Ca S.W S.Cfp l 0 * dxDiff m.dx dT 0
      + (2 / m.dx) * (keFace m pm S.W S.Cfp l 0 * dxDiff m.dx dT 0
          - dT 0 / pm.Rt0)
      + pm.lam 0 (l * m.dt) *
          (hatGam pm S l 0 dT dCa + hatGamS m pm S l 0 dCfp)
  energy_right :
    cvN m pm S.W S.Cfp l m.M * (dT m.M / m.dt) =
      Acoef m pm S.T S.Ca S.W S.Cfp l (m.M - 1) *
          dxDiff m.dx dT (m.M - 1)
      + (2 / m.dx) * (-dT m.M / (pm.Rt1 + 1 / pm.ht)
          - keFace m pm S.W S.Cfp l (m.M - 1) *
              dxDiff m.dx dT (m.M - 1))
      + pm.lam (m.M * m.dx) (l * m.dt) *
          (hatGam pm S l m.M dT dCa + hatGamS m pm S l m.M dCfp)
  vapor_left :
    epsN pm S.W l 0 * (dCa 0 / m.dt) =
      Bcoef m pm S.T S.Ca S.W l 0 * dxDiff m.dx dCa 0
      + (2 / m.dx) * (Dnode pm S.W l 0 * dxDiff m.dx dCa 0
          - dCa 0 / pm.Rd0)
      - (hatGam pm S l 0 dT dCa + hatGamS m pm S l 0 dCfp)
  vapor_right :
    epsN pm S.W l m.M * (dCa m.M / m.dt) =
      Bcoef m pm S.T S.Ca S.W l (m.M - 1) *
          dxDiff m.dx dCa (m.M - 1)
      + (2 / m.dx) * (-dCa m.M / (pm.Rd1 + 1 / pm.hc)
          - Dnode pm S.W l m.M * dxDiff m.dx dCa (m.M - 1))
      - (hatGam pm S l m.M dT dCa + hatGamS m pm S l m.M dCfp)
  free_left :
    rhoSN pm S.W l 0 * (dW 0 / m.dt) =
      (2 / m.dx) * dwFace pm S.W l 0 * dxDiff m.dx dW 0
      + hatGam pm S l 0 dT dCa
  free_right :
    rhoSN pm S.W l m.M * (dW m.M / m.dt) =
      -(2 / m.dx) * dwFace pm S.W l (m.M - 1) * dxDiff m.dx dW (m.M - 1)
      + hatGam pm S l m.M dT dCa

/-- The zero macro perturbation satisfies the homogeneous macro equations. -/
def zeroHomogeneousMacro (S : FourVarSolution m pm) (l : ℕ) :
    HomogeneousMacro m pm S l where
  dT := fun _ => 0
  dCa := fun _ => 0
  dW := fun _ => 0
  dCfp := fun _ _ => 0
  energy_interior := by
    intro j hj1 hjM
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  vapor_interior := by
    intro j hj1 hjM
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  free_interior := by
    intro j hj1 hjM
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  energy_left := by
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  energy_right := by
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  vapor_left := by
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  vapor_right := by
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  free_left := by
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
  free_right := by
    simp only [hatGam, hatGamS, hatQ, fluxDiv, avg, dxDiff, divX, diffDiv, DeltaX, radDiff,
      Pi.zero_apply, zero_div, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]

/-- The homogeneous macro and radial problems packaged together. -/
structure HomogeneousFull (m : MeshSpec) (pm : PhysModel)
    (S : FourVarSolution m pm) (l : ℕ) where
  radial : HomogeneousRadial m pm S l
  mac : HomogeneousMacro m pm S l

theorem homogeneousFull_zero_exists (S : FourVarSolution m pm) (l : ℕ) :
    ∃ Z : HomogeneousFull m pm S l,
      (∀ j ≤ m.M, Z.radial.dT j = 0 ∧ Z.radial.dCa j = 0
        ∧ Z.radial.dW j = 0 ∧ Z.mac.dT j = 0
        ∧ Z.mac.dCa j = 0 ∧ Z.mac.dW j = 0)
      ∧ (∀ j ≤ m.M, Z.radial.dCfp j m.Mr = 0) := by
  refine ⟨⟨zeroHomogeneousRadial S l, zeroHomogeneousMacro S l⟩, ?_, ?_⟩
  · intro j hj
    simp [zeroHomogeneousRadial, zeroHomogeneousMacro]
  · intro j hj
    simp [zeroHomogeneousRadial]

end E2E
end FVMNew
