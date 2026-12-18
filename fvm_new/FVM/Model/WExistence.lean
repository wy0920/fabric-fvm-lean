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

end FVM
