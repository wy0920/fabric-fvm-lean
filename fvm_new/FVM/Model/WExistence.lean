import FVM.Model.RadialExistence

noncomputable section

namespace FVM

theorem dxDiff_add' {dx : ℝ} (hdx : dx ≠ 0) (A B : Grid) (i : ℕ) :
    dxDiff dx (fun k : ℕ => A k + B k) i
      = dxDiff dx A i + dxDiff dx B i := by
  unfold dxDiff
  field_simp [hdx]
  ring

theorem dxDiff_smul' {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (A : Grid) (i : ℕ) :
    dxDiff dx (fun k : ℕ => c * A k) i = c * dxDiff dx A i := by
  unfold dxDiff
  field_simp [hdx]

/-- One implicit W step as a function on the finite node vector. -/
def WStepFun (M : ℕ) (a : ℕ → ℝ) (K : Grid) (dx dt : ℝ)
    (x : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i =>
    let v := radialExtend M x
    if _h0 : (i : ℕ) = 0 then
      a 0 * x i / dt - (2 / dx) * K 0 * dxDiff dx v 0
    else if _hM : (i : ℕ) = M then
      a M * x i / dt + (2 / dx) * K (M - 1) * dxDiff dx v (M - 1)
    else
      a i * x i / dt
        - (diffDiv dx K v i - divX dx K i * DeltaX dx v i)

theorem WStepFun_add {M : ℕ} {a : ℕ → ℝ} {K : Grid} {dx dt : ℝ}
    (hdx : dx ≠ 0) (x y : Fin (M + 1) → ℝ) :
    WStepFun M a K dx dt (x + y)
      = WStepFun M a K dx dt x + WStepFun M a K dx dt y := by
  funext i
  simp only [Pi.add_apply, WStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.add_apply]
    rw [radialExtend_add, dxDiff_add']
    · ring
    · exact hdx
  · have hM0 : M ≠ 0 := by omega
    by_cases hM : (i : ℕ) = M
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add, dxDiff_add']
      · ring
      · exact hdx
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add, WOp_add (j := (i : ℕ)) hdx K
        (radialExtend M x) (radialExtend M y) (by omega)]
      ring

theorem WStepFun_smul {M : ℕ} {a : ℕ → ℝ} {K : Grid} {dx dt c : ℝ}
    (hdx : dx ≠ 0) (x : Fin (M + 1) → ℝ) :
    WStepFun M a K dx dt (c • x)
      = c • WStepFun M a K dx dt x := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, WStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.smul_apply, smul_eq_mul]
    rw [radialExtend_smul, dxDiff_smul' hdx]
    ring
  · have hM0 : M ≠ 0 := by omega
    by_cases hM : (i : ℕ) = M
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul, dxDiff_smul' hdx]
      ring
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul, WOp_smul hdx K c (radialExtend M x) ?_]
      · ring
      · omega

/-- The one-step W operator as a real linear endomorphism on the finite node
vector space (with the nonzero `dx` proof as a parameter for the displayed
linearity proofs). -/
def WStepLin (M : ℕ) (a : ℕ → ℝ) (K : Grid) (dx dt : ℝ) (hdx : dx ≠ 0) :
    (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) where
  toFun := WStepFun M a K dx dt
  map_add' := WStepFun_add hdx
  map_smul' := fun c x => WStepFun_smul (c := c) hdx x

/-- The finite-dimensional W step operator has trivial kernel, by the
homogeneous one-step maximum principle `W_step_zero`. -/
theorem WStepLin_injective {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℝ} {K : Grid}
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j) :
    Function.Injective
      (WStepLin M a K dx dt (ne_of_gt hdx)) := by
  intro x y hxy
  have hzero : WStepLin M a K dx dt (ne_of_gt hdx) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  let v : Grid := radialExtend M (x - y)
  have hzfun : ∀ i : Fin (M + 1),
      WStepLin M a K dx dt (ne_of_gt hdx) (x - y) i = 0 :=
    fun i => congrFun hzero i
  have hvzero : ∀ j, j ≤ M → v j = 0 := by
    apply W_step_zero hM hdx hdt ha hK
    · intro j hj hle
      have hlt : j < M + 1 := by omega
      let fi : Fin (M + 1) := ⟨j, hlt⟩
      have hz := hzfun fi
      change WStepFun M a K dx dt (x - y) fi = 0 at hz
      have h0 : (fi : ℕ) ≠ 0 := by dsimp [fi]; omega
      have hMne : (fi : ℕ) ≠ M := by
        intro h
        dsimp [fi] at h
        omega
      simp only [WStepFun, h0, dif_neg, hMne] at hz
      have hEq : a j * (v j / dt)
          = diffDiv dx K v j - divX dx K j * DeltaX dx v j := by
        simpa [v, fi, radialExtend, hlt, mul_div_assoc] using sub_eq_zero.mp hz
      exact hEq
    · let f0 : Fin (M + 1) := ⟨0, by omega⟩
      have hz := hzfun f0
      change WStepFun M a K dx dt (x - y) f0 = 0 at hz
      simp [WStepFun, f0] at hz
      have hEq : a 0 * (v 0 / dt) = (2 / dx) * K 0 * dxDiff dx v 0 := by
        simpa [v, f0, radialExtend, mul_div_assoc] using sub_eq_zero.mp hz
      exact hEq
    · let fM : Fin (M + 1) := ⟨M, by omega⟩
      have hz := hzfun fM
      change WStepFun M a K dx dt (x - y) fM = 0 at hz
      have h0 : (fM : ℕ) ≠ 0 := by dsimp [fM]; omega
      simp [WStepFun, fM, h0] at hz
      have hEq : a M * (v M / dt)
          = -((2 / dx) * K (M - 1) * dxDiff dx v (M - 1)) := by
        have hz' : a M * ((x - y) fM / dt)
            + (2 / dx) * K (M - 1)
              * dxDiff dx (radialExtend M (x - y)) (M - 1) = 0 := by
          simpa [v, fM, mul_div_assoc] using hz
        have hvM : v M = (x - y) fM := by
          simp [v, fM, radialExtend]
        rw [hvM]
        linarith
      exact hEq
  funext i
  have hi := hvzero i.val (by omega)
  have hsub : (x - y) i = 0 := by
    have hlt := i.isLt
    simpa [v, radialExtend, hlt] using hi
  exact sub_eq_zero.mp hsub

/-- Finite-dimensional surjectivity: every right-hand side of one implicit
W step is solvable under the positivity hypotheses. -/
theorem WStepLin_surjective {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℝ} {K : Grid}
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j) :
    Function.Surjective (WStepLin M a K dx dt (ne_of_gt hdx)) :=
  (LinearMap.injective_iff_surjective
    (f := WStepLin M a K dx dt (ne_of_gt hdx))).mp
    (WStepLin_injective hM hdx hdt ha hK)

/-- Every right-hand side of the one-step W linear equation has a solution. -/
theorem WStep_exists_solution {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℝ} {K : Grid}
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j)
    (b : Fin (M + 1) → ℝ) :
    ∃ x : Fin (M + 1) → ℝ,
      WStepLin M a K dx dt (ne_of_gt hdx) x = b :=
  WStepLin_surjective hM hdx hdt ha hK b

/-- Unique solvability form of the one-step W linear equation. -/
theorem WStep_existsUnique_solution {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℝ} {K : Grid}
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j)
    (b : Fin (M + 1) → ℝ) :
    ∃! x : Fin (M + 1) → ℝ,
      WStepLin M a K dx dt (ne_of_gt hdx) x = b := by
  obtain ⟨x, hx⟩ := WStep_exists_solution hM hdx hdt ha hK b
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact WStepLin_injective hM hdx hdt ha hK (by rw [hy, hx])

/-- Affine implicit W step with old layer `old` and forcing `g` has a unique
solution: the right-hand side is `a_i*old_i/dt + g_i`. -/
theorem WStep_affine_existsUnique {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℝ} {K : Grid}
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j)
    (old g : Fin (M + 1) → ℝ) :
    ∃! x : Fin (M + 1) → ℝ,
      WStepLin M a K dx dt (ne_of_gt hdx) x
        = fun i : Fin (M + 1) => a (i : ℕ) * old i / dt + g i :=
  WStep_existsUnique_solution hM hdx hdt ha hK
    (fun i : Fin (M + 1) => a (i : ℕ) * old i / dt + g i)

end FVM
