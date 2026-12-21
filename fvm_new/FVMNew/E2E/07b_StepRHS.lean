import FVMNew.E2E.«07b_StepOperator»

/-! # The actual right-hand side of a frozen time step
The unknown is the new value (not the increment). Its radial flux includes
one frozen surface-capacity term, with a minus sign. No compatibility between
the old surface value and the nonlinear isotherm is required. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Constant part of the full tangent phase-change rate. -/
def stepOldPhase (S : FourVarSolution m pm) (l j : ℕ) :=
  gamN pm S.T S.Ca S.W l j - hatGam pm S l j (S.T l) (S.Ca l)

/-- Old surface-storage contribution to the conservative sorption rate. -/
def stepOldSorption (S : FourVarSolution m pm) (l j : ℕ) :=
  -(1 - epsN pm S.W l j) * (2/m.Rf^2) * e2eRadW m m.Mr * (S.Cfp l j m.Mr / m.dt)

/-- Frozen part of the surface isotherm Taylor polynomial. -/
def stepOldSurface (S : FourVarSolution m pm) (l j : ℕ) :=
  pm.g (S.T l j) (S.Ca l j) - pm.alphaCa (S.T l j) (S.Ca l j) * S.Ca l j + pm.alphaT (S.T l j) (S.Ca l j) * S.T l j

theorem gamLin_split_old (S : FourVarSolution m pm) (l j : ℕ) :
    gamLin pm S.T S.Ca S.W l j = hatGam pm S l j (S.T (l+1)) (S.Ca (l+1)) + stepOldPhase S l j := by
  unfold gamLin hatGam stepOldPhase dTGamN HGamN hatGam; ring

theorem gamS_split_old (S : FourVarSolution m pm) (l j : ℕ) :
    gamS m pm S.W S.Cfp l j = hatGamS m pm S l j (S.Cfp (l+1)) + stepOldSorption S l j := by
  unfold gamS qHat hatGamS hatQ stepOldSorption; ring

theorem tangentSurface_split_old (S : FourVarSolution m pm) (l j : ℕ) :
    pm.g (S.T l j) (S.Ca l j) + pm.alphaCa (S.T l j) (S.Ca l j) * (S.Ca (l+1) j - S.Ca l j) - pm.alphaT (S.T l j) (S.Ca l j) * (S.T (l+1) j - S.T l j) =
      pm.alphaCa (S.T l j) (S.Ca l j) * S.Ca (l+1) j - pm.alphaT (S.T l j) (S.Ca l j) * S.T (l+1) j + stepOldSurface S l j := by unfold stepOldSurface; ring

def stepRHST (S : FourVarSolution m pm) (l j : ℕ) :=
  cvN m pm S.W S.Cfp l j * (S.T l j / m.dt) + pm.lam (j*m.dx) (l*m.dt) * (stepOldPhase S l j + stepOldSorption S l j) +
    (if j = 0 then (2/m.dx)*(pm.Tin (l+1)/pm.Rt0) else if j = m.M then (2/m.dx)*(pm.Tenv (l+1)/(pm.Rt1+1/pm.ht)) else 0)

def stepRHSCa (S : FourVarSolution m pm) (l j : ℕ) :=
  epsN pm S.W l j * (S.Ca l j / m.dt) - (stepOldPhase S l j + stepOldSorption S l j) +
    (if j = 0 then (2/m.dx)*(pm.Cain (l+1)/pm.Rd0) else if j = m.M then (2/m.dx)*(pm.Caenv (l+1)/(pm.Rd1+1/pm.hc)) else 0)

def stepRHSW (S : FourVarSolution m pm) (l j : ℕ) := rhoSN pm S.W l j * (S.W l j / m.dt) + stepOldPhase S l j

def stepRHSF (S : FourVarSolution m pm) (l j i : ℕ) := if i = m.Mr then stepOldSurface S l j else S.Cfp l j i / m.dt

namespace StepActual

def energy_interior (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : Prop :=
    cvN m pm S.W S.Cfp k j * dtDiff m.dt S.T k j =
      fluxDiv m.dx (fun i => Acoef m pm S.T S.Ca S.W S.Cfp k i) (S.T (k + 1)) j
      - S.T (k + 1) j * divX m.dx
          (fun i => Acoef m pm S.T S.Ca S.W S.Cfp k i) j
      + diffDiv m.dx (fun i => keFace m pm S.W S.Cfp k i) (S.T (k + 1)) j
      + pm.lam (j * m.dx) (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k j + gamS m pm S.W S.Cfp k j)

def vapor_interior (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : Prop :=
    epsN pm S.W k j * dtDiff m.dt S.Ca k j =
      fluxDiv m.dx (fun i => Bcoef m pm S.T S.Ca S.W k i) (S.Ca (k + 1)) j
      - S.Ca (k + 1) j * divX m.dx
          (fun i => Bcoef m pm S.T S.Ca S.W k i) j
      + diffDiv m.dx (fun i => Dface pm S.W k i) (S.Ca (k + 1)) j
      - divX m.dx (fun i => Dface pm S.W k i) j *
          DeltaX m.dx (S.Ca (k + 1)) j
      - (gamLin pm S.T S.Ca S.W k j + gamS m pm S.W S.Cfp k j)

def free_interior (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : Prop :=
    rhoSN pm S.W k j * dtDiff m.dt S.W k j =
      diffDiv m.dx (fun i => dwFace pm S.W k i) (S.W (k + 1)) j
      - divX m.dx (fun i => dwFace pm S.W k i) j *
          DeltaX m.dx (S.W (k + 1)) j
      + gamLin pm S.T S.Ca S.W k j

def energy_left (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k  : ℕ) : Prop :=
    cvN m pm S.W S.Cfp k 0 * dtDiff m.dt S.T k 0 =
      Acoef m pm S.T S.Ca S.W S.Cfp k 0 * dxDiff m.dx (S.T (k + 1)) 0
      + (2 / m.dx) * (keFace m pm S.W S.Cfp k 0 * dxDiff m.dx (S.T (k + 1)) 0
          - (S.T (k + 1) 0 - pm.Tin (k + 1)) / pm.Rt0)
      + pm.lam 0 (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k 0 + gamS m pm S.W S.Cfp k 0)

def energy_right (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k  : ℕ) : Prop :=
    cvN m pm S.W S.Cfp k m.M * dtDiff m.dt S.T k m.M =
      Acoef m pm S.T S.Ca S.W S.Cfp k (m.M - 1) *
          dxDiff m.dx (S.T (k + 1)) (m.M - 1)
      + (2 / m.dx) * ((pm.Tenv (k + 1) - S.T (k + 1) m.M) /
            (pm.Rt1 + 1 / pm.ht)
          - keFace m pm S.W S.Cfp k (m.M - 1) *
              dxDiff m.dx (S.T (k + 1)) (m.M - 1))
      + pm.lam (m.M * m.dx) (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k m.M + gamS m pm S.W S.Cfp k m.M)

def vapor_left (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k  : ℕ) : Prop :=
    epsN pm S.W k 0 * dtDiff m.dt S.Ca k 0 =
      Bcoef m pm S.T S.Ca S.W k 0 * dxDiff m.dx (S.Ca (k + 1)) 0
      + (2 / m.dx) * (Dnode pm S.W k 0 * dxDiff m.dx (S.Ca (k + 1)) 0
          - (S.Ca (k + 1) 0 - pm.Cain (k + 1)) / pm.Rd0)
      - (gamLin pm S.T S.Ca S.W k 0 + gamS m pm S.W S.Cfp k 0)

def vapor_right (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k  : ℕ) : Prop :=
    epsN pm S.W k m.M * dtDiff m.dt S.Ca k m.M =
      Bcoef m pm S.T S.Ca S.W k (m.M - 1) *
          dxDiff m.dx (S.Ca (k + 1)) (m.M - 1)
      + (2 / m.dx) * ((pm.Caenv (k + 1) - S.Ca (k + 1) m.M) /
            (pm.Rd1 + 1 / pm.hc)
          - Dnode pm S.W k m.M * dxDiff m.dx (S.Ca (k + 1)) (m.M - 1))
      - (gamLin pm S.T S.Ca S.W k m.M + gamS m pm S.W S.Cfp k m.M)

def free_left (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k  : ℕ) : Prop :=
    rhoSN pm S.W k 0 * dtDiff m.dt S.W k 0 =
      (2 / m.dx) * dwFace pm S.W k 0 * dxDiff m.dx (S.W (k + 1)) 0
      + gamLin pm S.T S.Ca S.W k 0

def free_right (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k  : ℕ) : Prop :=
    rhoSN pm S.W k m.M * dtDiff m.dt S.W k m.M =
      -(2 / m.dx) * dwFace pm S.W k (m.M - 1) *
          dxDiff m.dx (S.W (k + 1)) (m.M - 1)
      + gamLin pm S.T S.Ca S.W k m.M

def radial_center (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : Prop :=
    (S.Cfp (k + 1) j 0 - S.Cfp k j 0) / m.dt =
      radOp0 pm.df m.dr (S.Cfp (k + 1) j)

def radial_interior (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j i : ℕ) : Prop :=
    (S.Cfp (k + 1) j i - S.Cfp k j i) / m.dt =
      radLap pm.df m.dr (S.Cfp (k + 1) j) i

def radial_surface (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : Prop :=
    S.Cfp (k + 1) j m.Mr =
      pm.g (S.T k j) (S.Ca k j)
        + pm.alphaCa (S.T k j) (S.Ca k j) * (S.Ca (k + 1) j - S.Ca k j)
        - pm.alphaT (S.T k j) (S.Ca k j) * (S.T (k + 1) j - S.T k j)

end StepActual

/-- The twelve equations of the scheme at one fixed step. -/
structure SchemeAt (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k : ℕ) : Prop where
  energy_interior : ∀ j, 1 ≤ j → j ≤ m.M - 1 → StepActual.energy_interior m pm S k j
  vapor_interior : ∀ j, 1 ≤ j → j ≤ m.M - 1 → StepActual.vapor_interior m pm S k j
  free_interior : ∀ j, 1 ≤ j → j ≤ m.M - 1 → StepActual.free_interior m pm S k j
  energy_left :  StepActual.energy_left m pm S k 
  energy_right :  StepActual.energy_right m pm S k 
  vapor_left :  StepActual.vapor_left m pm S k 
  vapor_right :  StepActual.vapor_right m pm S k 
  free_left :  StepActual.free_left m pm S k 
  free_right :  StepActual.free_right m pm S k 
  radial_center : ∀ j, j ≤ m.M → StepActual.radial_center m pm S k j
  radial_interior : ∀ j i, j ≤ m.M → 1 ≤ i → i ≤ m.Mr - 1 → StepActual.radial_interior m pm S k j i
  radial_surface : ∀ j, j ≤ m.M → StepActual.radial_surface m pm S k j

theorem fourVarSchemeEqs_iff_forall_schemeAt (S : FourVarSolution m pm) :
    FourVarSchemeEqs m pm S ↔ ∀ k < m.N, SchemeAt m pm S k := by
  constructor
  · intro q k hk; constructor
    · exact fun j hj1 hjM => q.energy_interior k j hk hj1 hjM
    · exact fun j hj1 hjM => q.vapor_interior k j hk hj1 hjM
    · exact fun j hj1 hjM => q.free_interior k j hk hj1 hjM
    · exact q.energy_left k hk
    · exact q.energy_right k hk
    · exact q.vapor_left k hk
    · exact q.vapor_right k hk
    · exact q.free_left k hk
    · exact q.free_right k hk
    · exact fun j hj => q.radial_center k j hk hj
    · exact fun j i hj hi hiM => q.radial_interior k j i hk hj hi hiM
    · exact fun j hj => q.radial_surface k j hk hj
  · intro q; constructor
    · exact fun k j hk hj1 hjM => (q k hk).energy_interior j hj1 hjM
    · exact fun k j hk hj1 hjM => (q k hk).vapor_interior j hj1 hjM
    · exact fun k j hk hj1 hjM => (q k hk).free_interior j hj1 hjM
    · exact fun k hk => (q k hk).energy_left
    · exact fun k hk => (q k hk).energy_right
    · exact fun k hk => (q k hk).vapor_left
    · exact fun k hk => (q k hk).vapor_right
    · exact fun k hk => (q k hk).free_left
    · exact fun k hk => (q k hk).free_right
    · exact fun k j hk hj => (q k hk).radial_center j hj
    · exact fun k j i hk hj hi hiM => (q k hk).radial_interior j i hj hi hiM
    · exact fun k j hk hj => (q k hk).radial_surface j hj

/-- Install the proposed physical new layer and leave all other times unchanged. -/
def stepInstall (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m) : FourVarSolution m pm where
  T k := if k = l+1 then stepT m x else S.T k
  Ca k := if k = l+1 then stepCa m x else S.Ca k
  W k := if k = l+1 then stepW m x else S.W k
  Cfp k := if k = l+1 then stepF m x else S.Cfp k

/-- The RHS, including old storage and the four imposed boundary forcings. -/
def stepRHS (S : FourVarSolution m pm) (l : ℕ) : StepNodes m := fun j =>
  (stepRHST S l j,stepRHSCa S l j,stepRHSW S l j,fun i => stepRHSF S l j i)

private theorem stepOp_eq_rhs_iff_rows (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m) :
    stepOp m pm S l x = stepRHS S l ↔ ∀ j ≤ m.M,
      stepRowT m pm S l x j = stepRHST S l j ∧ stepRowCa m pm S l x j = stepRHSCa S l j ∧ stepRowW m pm S l x j = stepRHSW S l j ∧ ∀ i ≤ m.Mr, stepRowF m pm S l x j i = stepRHSF S l j i := by
  constructor
  · intro h j hj
    have hj' := congrFun h (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (m.M+1))
    exact ⟨congrArg Prod.fst hj', congrArg (fun y => y.2.1) hj', congrArg (fun y => y.2.2.1) hj', fun i hi => congrArg (fun y => y.2.2.2 (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m.Mr+1))) hj'⟩
  · intro h; funext j
    obtain ⟨ht,hc,hw,hf⟩ := h j (Nat.le_of_lt_succ j.isLt)
    exact Prod.ext ht (Prod.ext hc (Prod.ext hw (funext fun i => hf i (Nat.le_of_lt_succ i.isLt))))

local macro "step_affine" : tactic => `(tactic|
  (simp only [stepInstall,dtDiff,gamLin,hatGam,gamS,qHat,hatGamS,hatQ,stepOldPhase,stepOldSorption,stepOldSurface,
      fluxDiv,divX,diffDiv,gamN,dTGamN,HGamN,cvN,cfAvg,Acoef,Bcoef,epsFace,uDisc,keFace,keN,Dface,Dnode,dwFace,dwN,rhoSN,epsN,
      Nat.left_eq_add, Nat.one_ne_zero, Nat.zero_ne_one, ite_false,ite_true, Nat.cast_zero,zero_mul, add_zero]
   constructor <;> intro eqn <;> linear_combination eqn))

variable (S : FourVarSolution m pm) (l : ℕ) (x : StepNodes m)

private theorem energy_left_row :
    stepRowT m pm S l x 0 = stepRHST S l 0 ↔ StepActual.energy_left m pm (stepInstall S l x) l := by
  simp only [stepRowT,stepRHST,StepActual.energy_left]
  step_affine

private theorem energy_right_row :
    stepRowT m pm S l x m.M = stepRHST S l m.M ↔ StepActual.energy_right m pm (stepInstall S l x) l := by
  have h0 : m.M ≠ 0 := by have := m.hM; omega
  simp only [stepRowT,stepRHST,StepActual.energy_right, ite_eq_right h0]
  step_affine

private theorem energy_interior_row (j : ℕ) (hn : 1 ≤ j) (hm : j ≤ m.M-1) :
    stepRowT m pm S l x j = stepRHST S l j ↔ StepActual.energy_interior m pm (stepInstall S l x) l j := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ m.M := by have := m.hM; omega
  simp only [stepRowT,stepRHST,StepActual.energy_interior, ite_eq_right h0,ite_eq_right h1]
  step_affine

private theorem vapor_left_row :
    stepRowCa m pm S l x 0 = stepRHSCa S l 0 ↔ StepActual.vapor_left m pm (stepInstall S l x) l := by
  simp only [stepRowCa,stepRHSCa,StepActual.vapor_left]
  step_affine

private theorem vapor_right_row :
    stepRowCa m pm S l x m.M = stepRHSCa S l m.M ↔ StepActual.vapor_right m pm (stepInstall S l x) l := by
  have h0 : m.M ≠ 0 := by have := m.hM; omega
  simp only [stepRowCa,stepRHSCa,StepActual.vapor_right, ite_eq_right h0]
  step_affine

private theorem vapor_interior_row (j : ℕ) (hn : 1 ≤ j) (hm : j ≤ m.M-1) :
    stepRowCa m pm S l x j = stepRHSCa S l j ↔ StepActual.vapor_interior m pm (stepInstall S l x) l j := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ m.M := by have := m.hM; omega
  simp only [stepRowCa,stepRHSCa,StepActual.vapor_interior, ite_eq_right h0,ite_eq_right h1]
  step_affine

private theorem free_left_row :
    stepRowW m pm S l x 0 = stepRHSW S l 0 ↔ StepActual.free_left m pm (stepInstall S l x) l := by
  simp only [stepRowW,stepRHSW,StepActual.free_left]
  step_affine

private theorem free_right_row :
    stepRowW m pm S l x m.M = stepRHSW S l m.M ↔ StepActual.free_right m pm (stepInstall S l x) l := by
  have h0 : m.M ≠ 0 := by have := m.hM; omega
  simp only [stepRowW,stepRHSW,StepActual.free_right, ite_eq_right h0]
  step_affine

private theorem free_interior_row (j : ℕ) (hn : 1 ≤ j) (hm : j ≤ m.M-1) :
    stepRowW m pm S l x j = stepRHSW S l j ↔ StepActual.free_interior m pm (stepInstall S l x) l j := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ m.M := by have := m.hM; omega
  simp only [stepRowW,stepRHSW,StepActual.free_interior, ite_eq_right h0,ite_eq_right h1]
  step_affine

private theorem radial_center_row (j : ℕ) :
    stepRowF m pm S l x j 0 = stepRHSF S l j 0 ↔ StepActual.radial_center m pm (stepInstall S l x) l j := by
  have h1 : 0 ≠ m.Mr := by have := m.hMr; omega
  simp only [stepRowF,stepRHSF,StepActual.radial_center,ite_eq_right h1]
  step_affine

private theorem radial_interior_row (j : ℕ) (i : ℕ) (hn : 1 ≤ i) (hm : i ≤ m.Mr-1) :
    stepRowF m pm S l x j i = stepRHSF S l j i ↔ StepActual.radial_interior m pm (stepInstall S l x) l j i := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ m.Mr := by have := m.hMr; omega
  simp only [stepRowF,stepRHSF,StepActual.radial_interior, ite_eq_right h0,ite_eq_right h1]
  step_affine

private theorem radial_surface_row (j : ℕ) :
    stepRowF m pm S l x j m.Mr = stepRHSF S l j m.Mr ↔ StepActual.radial_surface m pm (stepInstall S l x) l j := by
  have h0 : m.Mr ≠ 0 := by have := m.hMr; omega
  simp only [stepRowF,stepRHSF,StepActual.radial_surface, ite_eq_right h0]
  step_affine

/-- A linear equation for a *single* finite physical vector is equivalent to
all twelve actual equations at the proposed time layer. -/
theorem stepOp_eq_rhs_iff_schemeAt : stepOp m pm S l x = stepRHS S l ↔ SchemeAt m pm (stepInstall S l x) l := by
  rw [stepOp_eq_rhs_iff_rows]; constructor
  · intro h
    have a := h 0 (Nat.zero_le _)
    have b := h m.M le_rfl
    constructor
    · exact fun j hj hM => (energy_interior_row S l x j hj hM).mp (h j (by omega)).1
    · exact fun j hj hM => (vapor_interior_row S l x j hj hM).mp (h j (by omega)).2.1
    · exact fun j hj hM => (free_interior_row S l x j hj hM).mp (h j (by omega)).2.2.1
    · exact (energy_left_row S l x).mp a.1
    · exact (energy_right_row S l x).mp b.1
    · exact (vapor_left_row S l x).mp a.2.1
    · exact (vapor_right_row S l x).mp b.2.1
    · exact (free_left_row S l x).mp a.2.2.1
    · exact (free_right_row S l x).mp b.2.2.1
    · exact fun j hj => (radial_center_row S l x j).mp ((h j hj).2.2.2 0 (Nat.zero_le _))
    · exact fun j i hj hi hM => (radial_interior_row S l x j i hi hM).mp ((h j hj).2.2.2 i (by omega))
    · exact fun j hj => (radial_surface_row S l x j).mp ((h j hj).2.2.2 m.Mr le_rfl)
  · intro h j hj
    have hf (i : ℕ) (hi : i ≤ m.Mr) : stepRowF m pm S l x j i = stepRHSF S l j i := by
      by_cases h0 : i = 0
      · subst i; exact (radial_center_row S l x j).mpr (h.radial_center j hj)
      by_cases he : i = m.Mr
      · subst i; exact (radial_surface_row S l x j).mpr (h.radial_surface j hj)
      exact (radial_interior_row S l x j i (by omega) (by omega)).mpr (h.radial_interior j i hj (by omega) (by omega))
    by_cases h0 : j = 0
    · subst j; exact ⟨(energy_left_row S l x).mpr h.energy_left,(vapor_left_row S l x).mpr h.vapor_left,(free_left_row S l x).mpr h.free_left,hf⟩
    by_cases he : j = m.M
    · subst j; exact ⟨(energy_right_row S l x).mpr h.energy_right,(vapor_right_row S l x).mpr h.vapor_right,(free_right_row S l x).mpr h.free_right,hf⟩
    have ha : 1 ≤ j := by omega
    have hb : j ≤ m.M-1 := by omega
    exact ⟨(energy_interior_row S l x j ha hb).mpr (h.energy_interior j ha hb),(vapor_interior_row S l x j ha hb).mpr (h.vapor_interior j ha hb),(free_interior_row S l x j ha hb).mpr (h.free_interior j ha hb),hf⟩

/-- Existence and uniqueness on physical nodes for arbitrary frozen data as
soon as the frozen operator is bijective. No candidate solution is an input. -/
theorem step_existsUnique_of_bijective (hb : Function.Bijective (stepOp m pm S l)) :
    ∃! x : StepNodes m, SchemeAt m pm (stepInstall S l x) l := by
  obtain ⟨x,hx⟩ := hb.2 (stepRHS S l)
  exact ⟨x,(stepOp_eq_rhs_iff_schemeAt S l x).mp hx,fun y hy => hb.1 (((stepOp_eq_rhs_iff_schemeAt S l y).mpr hy).trans hx.symm)⟩

end FVMNew.E2E
