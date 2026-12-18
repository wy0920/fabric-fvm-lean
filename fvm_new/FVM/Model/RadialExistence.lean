import FVM.Model.Solvability

noncomputable section

namespace FVM

/-- Extend a vector on `Fin (Mr+1)` to a grid by zero outside the range. -/
def radialExtend (Mr : ℕ) (x : Fin (Mr + 1) → ℝ) : Grid :=
  fun i => if h : i < Mr + 1 then x ⟨i, h⟩ else 0

@[simp] theorem radialExtend_apply_lt {Mr : ℕ} {x : Fin (Mr + 1) → ℝ}
    {i : ℕ} (h : i < Mr + 1) :
    radialExtend Mr x i = x ⟨i, h⟩ := by
  simp [radialExtend, h]

@[simp] theorem radialExtend_apply_not_lt {Mr : ℕ} {x : Fin (Mr + 1) → ℝ}
    {i : ℕ} (h : ¬ i < Mr + 1) :
    radialExtend Mr x i = 0 := by
  simp [radialExtend, h]

theorem radialExtend_add (Mr : ℕ) (x y : Fin (Mr + 1) → ℝ) :
    radialExtend Mr (x + y)
      = fun i : ℕ => radialExtend Mr x i + radialExtend Mr y i := by
  funext i
  by_cases h : i < Mr + 1
  · simp [radialExtend, h]
  · simp [radialExtend, h]

theorem radialExtend_smul (Mr : ℕ) (c : ℝ) (x : Fin (Mr + 1) → ℝ) :
    radialExtend Mr (c • x)
      = fun i : ℕ => c * radialExtend Mr x i := by
  funext i
  by_cases h : i < Mr + 1
  · simp [radialExtend, h]
  · simp [radialExtend, h]

theorem radOp0_add (df dr : ℝ) (A B : Grid) :
    radOp0 df dr (fun k : ℕ => A k + B k)
      = radOp0 df dr A + radOp0 df dr B := by
  unfold radOp0 radDiff
  ring

theorem radOp0_smul (df dr c : ℝ) (A : Grid) :
    radOp0 df dr (fun k : ℕ => c * A k)
      = c * radOp0 df dr A := by
  unfold radOp0 radDiff
  ring

theorem radLap_add (df dr : ℝ) (A B : Grid) (i : ℕ) :
    radLap df dr (fun k : ℕ => A k + B k) i
      = radLap df dr A i + radLap df dr B i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [radLap, if_true, radOp0, radDiff]
    ring
  · simp only [radLap, if_neg hi0, radDiv, radDiff]
    ring

theorem radLap_smul (df dr c : ℝ) (A : Grid) (i : ℕ) :
    radLap df dr (fun k : ℕ => c * A k) i
      = c * radLap df dr A i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [radLap, if_true, radOp0, radDiff]
    ring
  · simp only [radLap, if_neg hi0, radDiv, radDiff]
    ring

/-- One implicit radial step as a function on the finite node vector:
the centre, interior and Dirichlet surface rows are encoded separately. -/
def radialStepFun (Mr : ℕ) (df dr dt : ℝ) (x : Fin (Mr + 1) → ℝ) :
    Fin (Mr + 1) → ℝ :=
  fun i =>
    if h0 : (i : ℕ) = 0 then
      x i / dt - radOp0 df dr (radialExtend Mr x)
    else if _hM : (i : ℕ) = Mr then
      x i
    else
      x i / dt - radLap df dr (radialExtend Mr x) i.val

theorem radialStepFun_add (Mr : ℕ) (df dr dt : ℝ)
    (x y : Fin (Mr + 1) → ℝ) :
    radialStepFun Mr df dr dt (x + y)
      = radialStepFun Mr df dr dt x + radialStepFun Mr df dr dt y := by
  funext i
  simp only [Pi.add_apply, radialStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.add_apply]
    rw [radialExtend_add, radOp0_add]
    rw [add_div]
    ring
  · have hM0 : Mr ≠ 0 := by omega
    by_cases hM : (i : ℕ) = Mr
    · simp [h0, hM, hM0]
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add, radLap_add, add_div]
      ring

theorem radialStepFun_smul (Mr : ℕ) (df dr dt c : ℝ)
    (x : Fin (Mr + 1) → ℝ) :
    radialStepFun Mr df dr dt (c • x)
      = c • radialStepFun Mr df dr dt x := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, radialStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.smul_apply, smul_eq_mul]
    rw [radialExtend_smul, radOp0_smul]
    ring
  · have hM0 : Mr ≠ 0 := by omega
    by_cases hM : (i : ℕ) = Mr
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul, radLap_smul]
      ring

/-- The one-step operator as a real linear endomorphism of
`Fin (Mr+1) → ℝ`. -/
def radialStepLin (Mr : ℕ) (df dr dt : ℝ) :
    (Fin (Mr + 1) → ℝ) →ₗ[ℝ] (Fin (Mr + 1) → ℝ) where
  toFun := radialStepFun Mr df dr dt
  map_add' := radialStepFun_add Mr df dr dt
  map_smul' := radialStepFun_smul Mr df dr dt

/-- The one-step linear map has trivial kernel by the radial maximum principle. -/
theorem radialStepLin_injective {Mr : ℕ} {df dr dt : ℝ}
    (hMr : 1 ≤ Mr) (hdf : 0 < df) (hdr : 0 < dr) (hdt : 0 < dt) :
    Function.Injective (radialStepLin Mr df dr dt) := by
  intro x y hxy
  have hzero : radialStepLin Mr df dr dt (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  let D : Grid := radialExtend Mr (x - y)
  have hzfun : ∀ i : Fin (Mr + 1), radialStepLin Mr df dr dt (x - y) i = 0 :=
    fun i => congrFun hzero i
  have hDzero : ∀ i, i ≤ Mr → D i = 0 := by
    apply radial_step_zero hMr hdf hdr hdt
    · intro i hi hle
      have hi_le : i ≤ Mr := le_trans hle (Nat.sub_le Mr 1)
      have hlt : i < Mr + 1 := Nat.lt_succ_of_le hi_le
      let fi : Fin (Mr + 1) := ⟨i, hlt⟩
      have hz := hzfun fi
      change radialStepFun Mr df dr dt (x - y) fi = 0 at hz
      have h0 : (fi : ℕ) ≠ 0 := by
        dsimp [fi]
        omega
      have hM : (fi : ℕ) ≠ Mr := by
        intro h
        dsimp [fi] at h
        have hEq : i = Mr := h
        rw [hEq] at hle
        omega
      simp only [radialStepFun, h0, dif_neg, hM] at hz
      have hEq : D i / dt = radLap df dr D i := by
        simpa [D, fi, radialExtend, hlt] using sub_eq_zero.mp hz
      exact hEq
    · let f0 : Fin (Mr + 1) := ⟨0, by omega⟩
      have hz := hzfun f0
      change radialStepFun Mr df dr dt (x - y) f0 = 0 at hz
      simp only [radialStepFun, dif_pos rfl] at hz
      have hEq : D 0 / dt = radOp0 df dr D := by
        simpa [D, f0] using sub_eq_zero.mp hz
      exact hEq
    · let fM : Fin (Mr + 1) := ⟨Mr, by omega⟩
      have hz := hzfun fM
      change radialStepFun Mr df dr dt (x - y) fM = 0 at hz
      have h0 : (fM : ℕ) ≠ 0 := by
        dsimp [fM]
        omega
      simp only [radialStepFun, h0, dif_neg, dif_pos rfl] at hz
      simpa [D, fM] using hz
  funext i
  have hi := hDzero i.val (by omega)
  have hsub : (x - y) i = 0 := by
    have hlt := i.isLt
    simpa [D, radialExtend, hlt] using hi
  exact sub_eq_zero.mp hsub

/-- Right-hand side of one implicit radial step: old-time values in the
centre/interior rows and the Dirichlet value `1` in the last row. -/
def radialRhs (Mr : ℕ) (dt : ℝ) (old : Fin (Mr + 1) → ℝ) : Fin (Mr + 1) → ℝ :=
  fun i => if (i : ℕ) = Mr then 1 else old i / dt

/-- Existence of a radial scheme solution for arbitrary `Mr`, by finite-
dimensional injective⇒surjective on the one-step linear operator. -/
theorem radialScheme_exists {p : Params} {Mr : ℕ} {dr dt : ℝ}
    (hMr : 1 ≤ Mr) (hdf : 0 < p.df) (hdr : 0 < dr) (hdt : 0 < dt) :
    ∃ C : ℕ → Grid, RadialScheme p Mr dr dt C := by
  have hinj := radialStepLin_injective (Mr := Mr) (df := p.df) (dr := dr) (dt := dt)
    hMr hdf hdr hdt
  have hsurj : Function.Surjective (radialStepLin Mr p.df dr dt) :=
    (LinearMap.injective_iff_surjective (f := radialStepLin Mr p.df dr dt)).mp hinj
  let step : (Fin (Mr + 1) → ℝ) → (Fin (Mr + 1) → ℝ) :=
    fun old => Classical.choose (hsurj (radialRhs Mr dt old))
  have hstep : ∀ old : Fin (Mr + 1) → ℝ,
      radialStepLin Mr p.df dr dt (step old) = radialRhs Mr dt old :=
    fun old => Classical.choose_spec (hsurj (radialRhs Mr dt old))
  let X : ℕ → (Fin (Mr + 1) → ℝ) :=
    fun k => Nat.rec (0 : Fin (Mr + 1) → ℝ) (fun _ old => step old) k
  have hX : ∀ k : ℕ,
      radialStepLin Mr p.df dr dt (X (k + 1)) = radialRhs Mr dt (X k) := by
    intro k
    exact hstep (X k)
  let C : ℕ → Grid := fun k => radialExtend Mr (X k)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro k i hi hle
    have hlt : i < Mr + 1 := by omega
    let fi : Fin (Mr + 1) := ⟨i, hlt⟩
    have h0 : (fi : ℕ) ≠ 0 := by dsimp [fi]; omega
    have hM : (fi : ℕ) ≠ Mr := by
      intro h
      dsimp [fi] at h
      have hEq : i = Mr := h
      rw [hEq] at hle
      omega
    have hz := congrFun (hX k) fi
    change radialStepFun Mr p.df dr dt (X (k + 1)) fi
      = radialRhs Mr dt (X k) fi at hz
    simp only [radialStepFun, radialRhs, h0, hM, dif_neg] at hz
    have hEq : (X (k + 1) fi) / dt - radLap p.df dr (radialExtend Mr (X (k + 1))) i
        = (X k fi) / dt := hz
    have hC1 : C (k + 1) i = X (k + 1) fi := by
      simp [C, radialExtend, hlt, fi]
    have hC0 : C k i = X k fi := by
      simp [C, radialExtend, hlt, fi]
    rw [hC1, hC0]
    rw [sub_div]
    linarith [hEq]
  · intro k
    let f0 : Fin (Mr + 1) := ⟨0, by omega⟩
    have hz := congrFun (hX k) f0
    change radialStepFun Mr p.df dr dt (X (k + 1)) f0
      = radialRhs Mr dt (X k) f0 at hz
    have hlast : (f0 : ℕ) ≠ Mr := by dsimp [f0]; omega
    simp only [radialStepFun, radialRhs, dif_pos rfl, hlast, dif_neg] at hz
    have hEq : (X (k + 1) f0) / dt
        - radOp0 p.df dr (radialExtend Mr (X (k + 1))) = (X k f0) / dt := hz
    have hC1 : C (k + 1) 0 = X (k + 1) f0 := by
      simp [C, radialExtend, f0]
    have hC0 : C k 0 = X k f0 := by
      simp [C, radialExtend, f0]
    rw [hC1, hC0]
    rw [sub_div]
    linarith [hEq]
  · intro k
    let fM : Fin (Mr + 1) := ⟨Mr, by omega⟩
    have hz := congrFun (hX k) fM
    change radialStepFun Mr p.df dr dt (X (k + 1)) fM
      = radialRhs Mr dt (X k) fM at hz
    have h0 : (fM : ℕ) ≠ 0 := by dsimp [fM]; omega
    simp [radialStepFun, radialRhs, h0, fM] at hz
    have hC1 : C (k + 1) Mr = X (k + 1) fM := by
      simp [C, radialExtend, fM]
    rw [hC1]
    exact hz
  · intro i hi
    have hlt : i < Mr + 1 := by omega
    have hX0 : X 0 = 0 := rfl
    have : (X 0) ⟨i, hlt⟩ = 0 := by simp [hX0]
    simpa [C, radialExtend, hlt, this]

/-- Combined G1 radial statement: a solution exists and any two solutions
coincide on the whole node range `0..Mr`. -/
theorem radialScheme_exists_and_unique {p : Params} {Mr : ℕ} {dr dt : ℝ}
    (hMr : 1 ≤ Mr) (hdf : 0 < p.df) (hdr : 0 < dr) (hdt : 0 < dt) :
    (∃ C : ℕ → Grid, RadialScheme p Mr dr dt C) ∧
      ∀ C C' : ℕ → Grid, RadialScheme p Mr dr dt C →
        RadialScheme p Mr dr dt C' → ∀ k i, i ≤ Mr → C k i = C' k i := by
  constructor
  · exact radialScheme_exists (p := p) (Mr := Mr) (dr := dr) (dt := dt) hMr hdf hdr hdt
  · intro C C' hC hC'
    exact radialScheme_unique_on (p := p) (Mr := Mr) (dr := dr) (dt := dt)
      hMr hdf hdr hdt hC hC'

/-- The radial part of `NumericalSolution` is now discharged by
`radialScheme_exists`.  Hence existence of a numerical solution reduces to
the existence of a coupled T/Ca/W scheme with the corresponding initial data. -/
theorem nonempty_numericalSolution_of_coupled {p : Params} {M N Mr : ℕ}
    {dx dt dr : ℝ} {co : DiscCoeffs M N} {T0 Ca0 W0 : ℕ → ℝ}
    {T Ca W : ℕ → ℕ → ℝ}
    (hMr : 1 ≤ Mr) (hdf : 0 < p.df) (hdr : 0 < dr) (hdt : 0 < dt)
    (hcoupled : CoupledScheme p M N dx dt co T Ca W)
    (hinitial : CoupledInitial M T Ca W T0 Ca0 W0) :
    Nonempty (NumericalSolution p M N Mr dx dt dr co T0 Ca0 W0) := by
  obtain ⟨C, hC⟩ := radialScheme_exists (p := p) (Mr := Mr) (dr := dr) (dt := dt)
    hMr hdf hdr hdt
  exact ⟨{
    T := T
    Ca := Ca
    W := W
    C := C
    radial := hC
    coupled := hcoupled
    initial := hinitial }⟩

/-- Exact reduction of G1 to the existence of a coupled T/Ca/W solution:
under the radial positivity hypotheses, `NumericalSolution` is nonempty iff
there is a `CoupledScheme` solution with the prescribed initial data. -/
theorem nonempty_numericalSolution_iff_coupled {p : Params} {M N Mr : ℕ}
    {dx dt dr : ℝ} {co : DiscCoeffs M N} {T0 Ca0 W0 : ℕ → ℝ}
    (hMr : 1 ≤ Mr) (hdf : 0 < p.df) (hdr : 0 < dr) (hdt : 0 < dt) :
    Nonempty (NumericalSolution p M N Mr dx dt dr co T0 Ca0 W0) ↔
      ∃ T Ca W : ℕ → ℕ → ℝ,
        CoupledScheme p M N dx dt co T Ca W ∧
          CoupledInitial M T Ca W T0 Ca0 W0 := by
  constructor
  · rintro ⟨S⟩
    exact ⟨S.T, S.Ca, S.W, S.coupled, S.initial⟩
  · rintro ⟨T, Ca, W, hcoupled, hinitial⟩
    exact nonempty_numericalSolution_of_coupled (p := p) (M := M) (N := N)
      (Mr := Mr) (dx := dx) (dt := dt) (dr := dr) (co := co)
      (T0 := T0) (Ca0 := Ca0) (W0 := W0) hMr hdf hdr hdt hcoupled hinitial

end FVM
