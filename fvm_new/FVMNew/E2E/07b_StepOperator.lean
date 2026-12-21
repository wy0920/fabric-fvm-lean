import FVMNew.E2E.«07a_HomogeneousMacro»
import FVM.Model.RadialExistence

/-! # The square frozen-layer system on physical nodes

At each textile node there are precisely three scalars and one radial fibre.
The macro and radial rows both evaluate the same vector. The periodic extension
below is just a totalization for the existing natural-index stencils; no stencil
in a physical row ever samples its exterior values.
-/
noncomputable section
open FVM
namespace FVMNew.E2E

abbrev StepNodes (m : MeshSpec) := Fin (m.M+1) → ℝ × ℝ × ℝ × (Fin (m.Mr+1) → ℝ)

def stepIndex (n j : ℕ) : Fin (n+1) := ⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
@[simp] theorem stepIndex_coe {n : ℕ} (j : Fin (n+1)) : stepIndex n j.val = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

variable (m : MeshSpec)
def stepT (x : StepNodes m) (j : ℕ) := (x (stepIndex m.M j)).1
def stepCa (x : StepNodes m) (j : ℕ) := (x (stepIndex m.M j)).2.1
def stepW (x : StepNodes m) (j : ℕ) := (x (stepIndex m.M j)).2.2.1
def stepF (x : StepNodes m) (j i : ℕ) := (x (stepIndex m.M j)).2.2.2 (stepIndex m.Mr i)

variable (pm : PhysModel) (S : FourVarSolution m pm) (l : ℕ)

def stepRowT (x : StepNodes m) (j : ℕ) : ℝ :=
  let T := stepT m x
  let A := Acoef m pm S.T S.Ca S.W S.Cfp l
  let K := keFace m pm S.W S.Cfp l
  let source := pm.lam (j*m.dx) (l*m.dt) * (hatGam pm S l j T (stepCa m x) + hatGamS m pm S l j (stepF m x))
  cvN m pm S.W S.Cfp l j * (T j/m.dt) - (if j=0 then A 0 * dxDiff m.dx T 0 + (2/m.dx)*(K 0 * dxDiff m.dx T 0 - T 0/pm.Rt0) + source
    else if j=m.M then A (m.M-1)*dxDiff m.dx T (m.M-1) + (2/m.dx)*(-T m.M/(pm.Rt1+1/pm.ht) - K (m.M-1)*dxDiff m.dx T (m.M-1)) + source
    else fluxDiv m.dx A T j - T j * divX m.dx A j + diffDiv m.dx K T j + source)

def stepRowCa (x : StepNodes m) (j : ℕ) : ℝ :=
  let C := stepCa m x
  let B := Bcoef m pm S.T S.Ca S.W l
  let D := Dface pm S.W l
  let source := hatGam pm S l j (stepT m x) C + hatGamS m pm S l j (stepF m x)
  epsN pm S.W l j * (C j/m.dt) - (if j=0 then B 0*dxDiff m.dx C 0 + (2/m.dx)*(Dnode pm S.W l 0 * dxDiff m.dx C 0 - C 0/pm.Rd0) - source
    else if j=m.M then B (m.M-1)*dxDiff m.dx C (m.M-1) + (2/m.dx)*(-C m.M/(pm.Rd1+1/pm.hc) - Dnode pm S.W l m.M * dxDiff m.dx C (m.M-1)) - source
    else fluxDiv m.dx B C j - C j * divX m.dx B j + diffDiv m.dx D C j - divX m.dx D j * DeltaX m.dx C j - source)

def stepRowW (x : StepNodes m) (j : ℕ) : ℝ :=
  let W := stepW m x
  let D := dwFace pm S.W l
  let source := hatGam pm S l j (stepT m x) (stepCa m x)
  rhoSN pm S.W l j * (W j/m.dt) - (if j=0 then (2/m.dx)*D 0*dxDiff m.dx W 0 + source
    else if j=m.M then -(2/m.dx)*D (m.M-1)*dxDiff m.dx W (m.M-1) + source
    else diffDiv m.dx D W j - divX m.dx D j * DeltaX m.dx W j + source)

def stepRowF (x : StepNodes m) (j i : ℕ) : ℝ :=
  let f := stepF m x j
  if i=0 then f 0/m.dt - radOp0 pm.df m.dr f
  else if i=m.Mr then f m.Mr - (pm.alphaCa (S.T l j) (S.Ca l j) * stepCa m x j - pm.alphaT (S.T l j) (S.Ca l j) * stepT m x j)
  else f i/m.dt - radLap pm.df m.dr f i

private def rows (x : StepNodes m) : StepNodes m := fun j =>
  (stepRowT m pm S l x j, stepRowCa m pm S l x j, stepRowW m pm S l x j, fun i => stepRowF m pm S l x j i)

local macro "step_linear" : tactic => `(tactic|
  (funext j; apply Prod.ext; swap; apply Prod.ext; swap; apply Prod.ext; all_goals try funext i
   all_goals dsimp only [rows, Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
     Prod.fst_add, Prod.snd_add, smul_eq_mul]
   all_goals first | unfold stepRowT | unfold stepRowCa | unfold stepRowW | unfold stepRowF
   all_goals dsimp only
   all_goals split_ifs <;> simp_all only [hatGam,hatGamS,hatQ,fluxDiv,avg,dxDiff,diffDiv,divX,DeltaX,radDiff,radLap,radOp0,radDiv,ite_false,RingHom.id_apply,
      stepT,stepCa,stepW,stepF,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring))

/-- The frozen, square, fully coupled step operator. -/
def stepOp : StepNodes m →ₗ[ℝ] StepNodes m where
  toFun := rows m pm S l
  map_add' := by intro x y; step_linear
  map_smul' := by intro a x; step_linear

/-- Componentwise form of the frozen step operator. -/
@[simp] theorem stepOp_apply (x : StepNodes m) (j : Fin (m.M + 1)) :
    stepOp m pm S l x j =
      (stepRowT m pm S l x j.val, stepRowCa m pm S l x j.val,
        stepRowW m pm S l x j.val,
        fun i : Fin (m.Mr + 1) => stepRowF m pm S l x j.val i.val) := rfl

/-- Macro and radial homogeneous equations verified on *one* shared vector. -/
def StepHomogeneous (x : StepNodes m) : Prop :=
  (∃ Z : HomogeneousMacro m pm S l, Z.dT = stepT m x ∧ Z.dCa = stepCa m x ∧ Z.dW = stepW m x ∧ Z.dCfp = stepF m x) ∧
  (∃ R : HomogeneousRadial m pm S l, R.dT = stepT m x ∧ R.dCa = stepCa m x ∧ R.dW = stepW m x ∧ R.dCfp = stepF m x)

theorem stepOp_zero_iff_rows (x : StepNodes m) : stepOp m pm S l x = 0 ↔
    ∀ j ≤ m.M, stepRowT m pm S l x j = 0 ∧ stepRowCa m pm S l x j = 0 ∧ stepRowW m pm S l x j = 0 ∧
      ∀ i ≤ m.Mr, stepRowF m pm S l x j i = 0 := by
  constructor
  · intro H j hj
    have h := congrFun H (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m.M+1))
    exact ⟨congrArg Prod.fst h, congrArg (fun y => y.2.1) h, congrArg (fun y => y.2.2.1) h,
      fun i hi => congrArg (fun y => y.2.2.2 (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (m.Mr+1))) h⟩
  · intro H; funext j
    obtain ⟨ht,hc,hw,hf⟩ := H j (Nat.le_of_lt_succ j.isLt)
    exact Prod.ext ht (Prod.ext hc (Prod.ext hw (funext (fun i => hf i (Nat.le_of_lt_succ i.isLt)))))

theorem stepNodes_eq_zero (x : StepNodes m)
    (h : ∀ j ≤ m.M, stepT m x j = 0 ∧ stepCa m x j = 0 ∧ stepW m x j = 0 ∧ ∀ i ≤ m.Mr, stepF m x j i = 0) : x = 0 := by
  funext j
  obtain ⟨a,b,c,d⟩ := h j (Nat.le_of_lt_succ j.isLt)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (x j).1 = 0; simpa only [stepT,stepIndex_coe] using a
  · change (x j).2.1 = 0; simpa only [stepCa,stepIndex_coe] using b
  · change (x j).2.2.1 = 0; simpa only [stepW,stepIndex_coe] using c
  · funext i; change (x j).2.2.2 i = 0; simpa only [stepF,stepIndex_coe] using d i (Nat.le_of_lt_succ i.isLt)

/-- The kernel equations are *exactly* the simultaneous nodal equations, with
their macro and radial perturbations identified (not independent copies). -/
theorem stepOp_zero_iff_homogeneous (x : StepNodes m) : stepOp m pm S l x = 0 ↔ StepHomogeneous m pm S l x := by
  rw [stepOp_zero_iff_rows]
  have hM := m.hM
  have hR := m.hMr
  have M₀ : m.M ≠ 0 := by omega
  have R₀ : m.Mr ≠ 0 := by omega
  constructor
  · intro H
    let A : HomogeneousMacro m pm S l := {
      dT := stepT m x, dCa := stepCa m x, dW := stepW m x, dCfp := stepF m x
      energy_interior := by intro j hj hk; simpa [stepRowT,show j ≠ 0 by omega,show j ≠ m.M by omega, sub_eq_zero] using (H j (by omega)).1
      energy_left := by simpa [stepRowT,sub_eq_zero] using (H 0 (by omega)).1
      energy_right := by simpa [stepRowT,M₀,sub_eq_zero] using (H m.M le_rfl).1
      vapor_interior := by intro j hj hk; simpa [stepRowCa,show j ≠ 0 by omega,show j ≠ m.M by omega, sub_eq_zero] using (H j (by omega)).2.1
      vapor_left := by simpa [stepRowCa,sub_eq_zero] using (H 0 (by omega)).2.1
      vapor_right := by simpa [stepRowCa,M₀,sub_eq_zero] using (H m.M le_rfl).2.1
      free_interior := by intro j hj hk; simpa [stepRowW,show j ≠ 0 by omega,show j ≠ m.M by omega, sub_eq_zero] using (H j (by omega)).2.2.1
      free_left := by simpa [stepRowW,sub_eq_zero] using (H 0 (by omega)).2.2.1
      free_right := by simpa [stepRowW,M₀,sub_eq_zero] using (H m.M le_rfl).2.2.1 }
    let B : HomogeneousRadial m pm S l := {
      dT := stepT m x, dCa := stepCa m x, dW := stepW m x, dCfp := stepF m x
      center := by intro j hj; simpa [stepRowF, sub_eq_zero] using (H j hj).2.2.2 0 (by omega)
      interior := by intro j hj i hi hk; simpa [stepRowF,show i ≠ 0 by omega,show i ≠ m.Mr by omega, sub_eq_zero] using (H j hj).2.2.2 i (by omega)
      surface := by intro j hj; simpa [stepRowF,R₀,sub_eq_zero] using (H j hj).2.2.2 m.Mr le_rfl }
    exact ⟨⟨A,rfl,rfl,rfl,rfl⟩,⟨B,rfl,rfl,rfl,rfl⟩⟩
  · rintro ⟨⟨A,at',ac,aw,af⟩,⟨B,bt,bc,bw,bf⟩⟩ j hj
    refine ⟨?_,?_,?_,?_⟩
    · simp only [stepRowT, sub_eq_zero]
      split_ifs with h₀ hM' <;> first | subst j; simpa [at',ac,af] using A.energy_left | subst j; simpa only [at',ac,af] using A.energy_right | simpa only [at',ac,af] using A.energy_interior j (by omega) (by omega)
    · simp only [stepRowCa, sub_eq_zero]
      split_ifs with h₀ hM' <;> first | subst j; simpa [at',ac,af] using A.vapor_left | subst j; simpa only [at',ac,af] using A.vapor_right | simpa only [at',ac,af] using A.vapor_interior j (by omega) (by omega)
    · simp only [stepRowW, sub_eq_zero]
      split_ifs with h₀ hM' <;> first | subst j; simpa [at',ac,aw] using A.free_left | subst j; simpa only [at',ac,aw] using A.free_right | simpa only [at',ac,aw] using A.free_interior j (by omega) (by omega)
    · intro i hi
      simp only [stepRowF]
      split_ifs with h₀ hR' <;> rw [sub_eq_zero]
      · simpa only [bf] using B.center j hj
      · simpa only [bf,bc,bt] using B.surface j hj
      · simpa only [bf] using B.interior j hj i (by omega) (by omega)

/-- Finite-dimensional linear algebra now supplies a unique solution to
*every* right-hand side, once the physical homogeneous uniqueness is proved. -/
theorem stepOp_existsUnique (huniq : ∀ x, StepHomogeneous m pm S l x → x = 0) (b : StepNodes m) :
    ∃! x, stepOp m pm S l x = b := by
  let A := stepOp m pm S l
  have hinj : Function.Injective A := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply huniq
    apply (stepOp_zero_iff_homogeneous m pm S l _).mp
    exact (A.map_sub x y).trans (sub_eq_zero.mpr hxy)
  obtain ⟨x,hx⟩ := ((LinearMap.injective_iff_surjective (f := A)).mp hinj) b
  exact ⟨x,hx,fun y hy => hinj (hy.trans hx.symm)⟩

end FVMNew.E2E
