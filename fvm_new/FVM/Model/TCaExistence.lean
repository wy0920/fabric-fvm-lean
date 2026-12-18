import FVM.Model.WExistence

/-!
# One-step existence for the temperature and vapor equations

This file continues the finite-dimensional one-step programme begun in
`WExistence.lean`.

The homogeneous temperature and vapor operators below are the operators
obtained by moving every unknown value of the new time layer to the left
in the `T` and `Ca` equations of `CoupledScheme`.  The extra diagonal
entries `r0`, `rM` are the Robin diagonal contributions at the two
boundaries.

The sufficient sign hypotheses used here are explicit:

* `d j > 0` at every node (for `T`, this is `tDiag`; for `Ca`, this is
  `caDiag`);
* a mesh-Peclet condition `|b i| * dx / 2 ≤ K i` at every interface for
  the first-order central-advection/diffusion balance;
* nonnegative boundary diagonal contributions `r0`, `rM`.

Under these hypotheses every homogeneous one-step problem has only the
zero solution.  Finite-dimensional duality then gives existence and
uniqueness for every right-hand side, exactly as for the `W` step.
-/

noncomputable section

namespace FVM

/-! ## A useful coefficient estimate for the temperature stencil -/

private lemma tUpCoeff_nonpos {b K dx : ℝ} (hdx : 0 < dx)
    (hK : |b| * dx / 2 ≤ K) :
    b / (2 * dx) - K / dx ^ 2 ≤ 0 := by
  have hb : b * dx / 2 ≤ K := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self b)
      (by positivity : (0 : ℝ) ≤ dx / 2)
    nlinarith
  have hdx2 : 0 < dx ^ 2 := pow_pos hdx 2
  have heq : b / (2 * dx) - K / dx ^ 2 = (b * dx / 2 - K) / dx ^ 2 := by
    field_simp [hdx.ne']
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdx2.le

private lemma tLoCoeff_nonpos {b K dx : ℝ} (hdx : 0 < dx)
    (hK : |b| * dx / 2 ≤ K) :
    -b / (2 * dx) - K / dx ^ 2 ≤ 0 := by
  have hb : -b * dx / 2 ≤ K := by
    have h := mul_le_mul_of_nonneg_right (neg_le_abs b)
      (by positivity : (0 : ℝ) ≤ dx / 2)
    nlinarith
  have hdx2 : 0 < dx ^ 2 := pow_pos hdx 2
  have heq : -b / (2 * dx) - K / dx ^ 2 = (-b * dx / 2 - K) / dx ^ 2 := by
    field_simp [hdx.ne']
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdx2.le

/-! ## The temperature one-step operator -/

/-- Homogeneous temperature one-step operator on a finite node vector.

The rows are:

* `i = 0`: `d₀ v₀ + b₀ δ_x v₀ - (2/Δx) K₀ δ_x v₀ + r₀ v₀`;
* `0 < i < M`: `dᵢ vᵢ + ½(bᵢ δ_x vᵢ + bᵢ₋₁ δ_x vᵢ₋₁)
  - (Kᵢ δ_x vᵢ - Kᵢ₋₁ δ_x vᵢ₋₁)/Δx`;
* `i = M`: `d_M v_M + b_{M-1} δ_x v_{M-1}
  + (2/Δx) K_{M-1} δ_x v_{M-1} + r_M v_M`.
-/
def TStepFun (M : ℕ) (d b K : Grid) (dx r0 rM : ℝ)
    (x : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i =>
    let v := radialExtend M x
    if _h0 : (i : ℕ) = 0 then
      d 0 * v 0 + b 0 * dxDiff dx v 0
        - (2 / dx) * K 0 * dxDiff dx v 0 + r0 * v 0
    else if _hM : (i : ℕ) = M then
      d M * v M + b (M - 1) * dxDiff dx v (M - 1)
        + (2 / dx) * K (M - 1) * dxDiff dx v (M - 1) + rM * v M
    else
      d i * v i
        + (1 / 2) * (b i * dxDiff dx v i + b (i - 1) * dxDiff dx v (i - 1))
        - (K i * dxDiff dx v i - K (i - 1) * dxDiff dx v (i - 1)) / dx

theorem TStepFun_add {M : ℕ} {d b K : Grid} {dx r0 rM : ℝ}
    (hdx : dx ≠ 0) (x y : Fin (M + 1) → ℝ) :
    TStepFun M d b K dx r0 rM (x + y)
      = TStepFun M d b K dx r0 rM x + TStepFun M d b K dx r0 rM y := by
  funext i
  simp only [Pi.add_apply, TStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.add_apply]
    rw [radialExtend_add]
    simp only [dxDiff_add' hdx]
    ring
  · have hM0 : M ≠ 0 := by omega
    by_cases hM : (i : ℕ) = M
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add]
      simp only [dxDiff_add' hdx]
      ring
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add]
      simp only [dxDiff_add' hdx]
      ring

theorem TStepFun_smul {M : ℕ} {d b K : Grid} {dx r0 rM c : ℝ}
    (hdx : dx ≠ 0) (x : Fin (M + 1) → ℝ) :
    TStepFun M d b K dx r0 rM (c • x)
      = c • TStepFun M d b K dx r0 rM x := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, TStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.smul_apply, smul_eq_mul]
    rw [radialExtend_smul]
    simp only [dxDiff_smul' hdx]
    ring
  · have hM0 : M ≠ 0 := by omega
    by_cases hM : (i : ℕ) = M
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul]
      simp only [dxDiff_smul' hdx]
      ring
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul]
      simp only [dxDiff_smul' hdx]
      ring

/-- The one-step temperature operator as a real linear endomorphism of
`Fin (M+1) → ℝ`. -/
def TStepLin (M : ℕ) (d b K : Grid) (dx r0 rM : ℝ) (hdx : dx ≠ 0) :
    (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) where
  toFun := TStepFun M d b K dx r0 rM
  map_add' := TStepFun_add hdx
  map_smul' := fun c x => TStepFun_smul (c := c) hdx x

/-- Discrete maximum principle for the homogeneous temperature one-step
operator.  Under the strict diagonal margin and the mesh-Peclet sign
conditions, a homogeneous equation can have no positive maximum; applying
the same statement to `-x` gives `x = 0`. -/
theorem T_step_nonpos {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hKb : ∀ i, i < M → |b i| * dx / 2 ≤ K i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    {x : Fin (M + 1) → ℝ}
    (hx : TStepLin M d b K dx r0 rM (ne_of_gt hdx) x = 0) :
    ∀ i : Fin (M + 1), x i ≤ 0 := by
  intro j
  by_contra hnot
  push_neg at hnot
  let v : Grid := radialExtend M x
  have hxj : v j = x j := by
    simp [v, j.isLt]
  have hvposj : 0 < v j := by linarith [hxj, hnot]
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image (Finset.range (M + 1)) v hne
  have hi_le : i ≤ M := by simpa using hi
  have hmax_mem : ∀ k, k ≤ M → v k ≤ v i := by
    intro k hk
    exact hmax k (by simpa using hk)
  have hposi : 0 < v i := lt_of_lt_of_le hvposj (hmax_mem j.val (by omega))
  have hil : i < M + 1 := Nat.lt_succ_of_le hi_le
  let fi : Fin (M + 1) := ⟨i, hil⟩
  have hzi : TStepFun M d b K dx r0 rM x fi = 0 := by
    have h := congrFun hx fi
    simpa [TStepLin] using h
  by_cases hi0 : i = 0
  · subst i
    have hv1 : v 1 ≤ v 0 := hmax_mem 1 (by omega)
    have hA : b 0 / dx - 2 * K 0 / dx ^ 2 ≤ 0 := by
      have h := tUpCoeff_nonpos (b := b 0) (K := K 0) hdx (hKb 0 (by omega))
      have heq : b 0 / dx - 2 * K 0 / dx ^ 2
          = 2 * (b 0 / (2 * dx) - K 0 / dx ^ 2) := by
        field_simp [hdx.ne']
      rw [heq]
      linarith
    have hsplit : TStepFun M d b K dx r0 rM x fi
        = (d 0 + r0) * v 0
          + (b 0 / dx - 2 * K 0 / dx ^ 2) * (v 1 - v 0) := by
      simp only [TStepFun, fi, Nat.cast_zero, dif_pos rfl, dxDiff, v, radialExtend]
      field_simp [hdx.ne']
      ring
    have hterm1 : 0 < (d 0 + r0) * v 0 :=
      mul_pos (by linarith [hd 0 (by omega)]) hposi
    have hterm2 : 0 ≤ (b 0 / dx - 2 * K 0 / dx ^ 2) * (v 1 - v 0) :=
      mul_nonneg_of_nonpos_of_nonpos hA (by linarith)
    rw [hsplit] at hzi
    linarith
  · by_cases hiM : i = M
    · subst i
      have hprev : v (M - 1) ≤ v M := hmax_mem (M - 1) (by omega)
      have hKlast := hKb (M - 1) (by omega)
      have hA0 := tLoCoeff_nonpos (b := b (M - 1)) (K := K (M - 1)) hdx hKlast
      have hA : -b (M - 1) / dx - 2 * K (M - 1) / dx ^ 2 ≤ 0 := by
        have heq : -b (M - 1) / dx - 2 * K (M - 1) / dx ^ 2
            = 2 * (-b (M - 1) / (2 * dx) - K (M - 1) / dx ^ 2) := by
          field_simp [hdx.ne']
        rw [heq]
        linarith
      have hsplit : TStepFun M d b K dx r0 rM x fi
          = (d M + rM) * v M
            + (-b (M - 1) / dx - 2 * K (M - 1) / dx ^ 2)
              * (v (M - 1) - v M) := by
        have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
        have h0M : M ≠ 0 := by omega
        simp [TStepFun, fi, hi0, dxDiff]
        simp only [hsub]
        dsimp only [v]
        rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)]
        rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)]
        field_simp [hdx.ne']
        ring
      have hterm1 : 0 < (d M + rM) * v M :=
        mul_pos (by linarith [hd M (by omega)]) hposi
      have hterm2 : 0 ≤ (-b (M - 1) / dx - 2 * K (M - 1) / dx ^ 2)
          * (v (M - 1) - v M) :=
        mul_nonneg_of_nonpos_of_nonpos hA (by linarith)
      rw [hsplit] at hzi
      linarith
    · have hi1 : 1 ≤ i := by omega
      have hiMlt : i < M := by omega
      have hKi := hKb i hiMlt
      have hKim := hKb (i - 1) (by omega)
      have hAp := tUpCoeff_nonpos (b := b i) (K := K i) hdx hKi
      have hAm := tLoCoeff_nonpos (b := b (i - 1)) (K := K (i - 1)) hdx hKim
      have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      have hsplit : TStepFun M d b K dx r0 rM x fi
          = d i * v i
            + (b i / (2 * dx) - K i / dx ^ 2) * (v (i + 1) - v i)
            + (-b (i - 1) / (2 * dx) - K (i - 1) / dx ^ 2)
              * (v (i - 1) - v i) := by
        simp [TStepFun, fi, hi0, hiM, dxDiff]
        simp only [hsub]
        dsimp only [v]
        field_simp [hdx.ne']
        ring
      have hvnext : v (i + 1) ≤ v i := hmax_mem (i + 1) (by omega)
      have hvprev : v (i - 1) ≤ v i := hmax_mem (i - 1) (by omega)
      have hterm1 : 0 < d i * v i := mul_pos (hd i (by omega)) hposi
      have hterm2 : 0 ≤
          (b i / (2 * dx) - K i / dx ^ 2) * (v (i + 1) - v i) :=
        mul_nonneg_of_nonpos_of_nonpos hAp (by linarith)
      have hterm3 : 0 ≤
          (-b (i - 1) / (2 * dx) - K (i - 1) / dx ^ 2)
            * (v (i - 1) - v i) :=
        mul_nonneg_of_nonpos_of_nonpos hAm (by linarith)
      rw [hsplit] at hzi
      linarith

/-- The homogeneous temperature one-step problem has only the zero solution. -/
theorem T_step_zero {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hKb : ∀ i, i < M → |b i| * dx / 2 ≤ K i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    {x : Fin (M + 1) → ℝ}
    (hx : TStepLin M d b K dx r0 rM (ne_of_gt hdx) x = 0) :
    x = 0 := by
  have hnonpos := T_step_nonpos hM hdx hd hKb hr0 hrM hx
  have hneg : TStepLin M d b K dx r0 rM (ne_of_gt hdx) (-x) = 0 := by
    rw [map_neg, hx, neg_zero]
  have hnonneg := T_step_nonpos hM hdx hd hKb hr0 hrM hneg
  funext i
  have h1 := hnonpos i
  have h2 := hnonneg i
  simp only [Pi.neg_apply] at h2
  have h2' : 0 ≤ x i := by linarith
  exact le_antisymm h1 h2'

/-- The finite-dimensional temperature one-step operator is injective. -/
theorem TStepLin_injective {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hKb : ∀ i, i < M → |b i| * dx / 2 ≤ K i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM) :
    Function.Injective (TStepLin M d b K dx r0 rM (ne_of_gt hdx)) := by
  intro x y hxy
  have hzero : TStepLin M d b K dx r0 rM (ne_of_gt hdx) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hz := T_step_zero hM hdx hd hKb hr0 hrM hzero
  exact sub_eq_zero.mp hz

/-- Finite-dimensional surjectivity of the temperature one-step operator. -/
theorem TStepLin_surjective {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hKb : ∀ i, i < M → |b i| * dx / 2 ≤ K i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM) :
    Function.Surjective (TStepLin M d b K dx r0 rM (ne_of_gt hdx)) :=
  (LinearMap.injective_iff_surjective
    (f := TStepLin M d b K dx r0 rM (ne_of_gt hdx))).mp
    (TStepLin_injective hM hdx hd hKb hr0 hrM)

/-- Every right-hand side of the temperature one-step linear equation has a
solution. -/
theorem TStep_exists_solution {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hKb : ∀ i, i < M → |b i| * dx / 2 ≤ K i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    (rhs : Fin (M + 1) → ℝ) :
    ∃ x : Fin (M + 1) → ℝ,
      TStepLin M d b K dx r0 rM (ne_of_gt hdx) x = rhs :=
  TStepLin_surjective hM hdx hd hKb hr0 hrM rhs

/-- Unique solvability of an affine temperature step. -/
theorem TStep_affine_existsUnique {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hKb : ∀ i, i < M → |b i| * dx / 2 ≤ K i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    (rhs : Fin (M + 1) → ℝ) :
    ∃! x : Fin (M + 1) → ℝ,
      TStepLin M d b K dx r0 rM (ne_of_gt hdx) x = rhs := by
  obtain ⟨x, hx⟩ := TStep_exists_solution hM hdx hd hKb hr0 hrM rhs
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact TStepLin_injective hM hdx hd hKb hr0 hrM (by rw [hy, hx])

/-! ## The vapor (`Ca`) one-step operator -/

/-- Homogeneous vapor one-step operator on a finite node vector.

The interior diffusion is the symmetric form
`-((Dᵢ + Dᵢ₋₁)/2) (vᵢ₊₁ - 2vᵢ + vᵢ₋₁)/Δx²`, which is exactly
`-(diffDiv D v - divX D · DeltaX v)` used by the `Ca` equation. -/
def CaStepFun (M : ℕ) (d c D : Grid) (dx r0 rM : ℝ)
    (x : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i =>
    let v := radialExtend M x
    if _h0 : (i : ℕ) = 0 then
      d 0 * v 0 + c 0 * dxDiff dx v 0
        - (2 / dx) * D 0 * dxDiff dx v 0 + r0 * v 0
    else if _hM : (i : ℕ) = M then
      d M * v M + c (M - 1) * dxDiff dx v (M - 1)
        + (2 / dx) * D (M - 1) * dxDiff dx v (M - 1) + rM * v M
    else
      d i * v i
        + (1 / 2) * (c i * dxDiff dx v i + c (i - 1) * dxDiff dx v (i - 1))
        - ((D i + D (i - 1)) / 2)
          * ((v (i + 1) - 2 * v i + v (i - 1)) / dx ^ 2)

theorem CaStepFun_add {M : ℕ} {d c D : Grid} {dx r0 rM : ℝ}
    (hdx : dx ≠ 0) (x y : Fin (M + 1) → ℝ) :
    CaStepFun M d c D dx r0 rM (x + y)
      = CaStepFun M d c D dx r0 rM x + CaStepFun M d c D dx r0 rM y := by
  funext i
  simp only [Pi.add_apply, CaStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.add_apply]
    rw [radialExtend_add]
    simp only [dxDiff_add' hdx]
    ring
  · have hM0 : M ≠ 0 := by omega
    by_cases hM : (i : ℕ) = M
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add]
      simp only [dxDiff_add' hdx]
      ring
    · simp [h0, hM, hM0, Pi.add_apply]
      rw [radialExtend_add]
      simp only [dxDiff_add' hdx]
      ring

theorem CaStepFun_smul {M : ℕ} {d c D : Grid} {dx r0 rM k : ℝ}
    (hdx : dx ≠ 0) (x : Fin (M + 1) → ℝ) :
    CaStepFun M d c D dx r0 rM (k • x)
      = k • CaStepFun M d c D dx r0 rM x := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, CaStepFun]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, dif_pos, Pi.smul_apply, smul_eq_mul]
    rw [radialExtend_smul]
    simp only [dxDiff_smul' hdx]
    ring
  · have hM0 : M ≠ 0 := by omega
    by_cases hM : (i : ℕ) = M
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul]
      simp only [dxDiff_smul' hdx]
      ring
    · simp [h0, hM, hM0, Pi.smul_apply, smul_eq_mul]
      rw [radialExtend_smul]
      simp only [dxDiff_smul' hdx]
      ring

/-- The vapor one-step operator as a real linear endomorphism. -/
def CaStepLin (M : ℕ) (d c D : Grid) (dx r0 rM : ℝ) (hdx : dx ≠ 0) :
    (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) where
  toFun := CaStepFun M d c D dx r0 rM
  map_add' := CaStepFun_add hdx
  map_smul' := fun k x => CaStepFun_smul (k := k) hdx x

/-- Discrete maximum principle for the homogeneous vapor one-step operator.

The mesh-Peclet hypothesis here is `|c i| * dx ≤ D i`, reflecting the
factor-two difference between the symmetric vapor diffusion stencil and
the conservative temperature stencil. -/
theorem Ca_step_nonpos {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hDc : ∀ i, i < M → |c i| * dx ≤ D i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    {x : Fin (M + 1) → ℝ}
    (hx : CaStepLin M d c D dx r0 rM (ne_of_gt hdx) x = 0) :
    ∀ i : Fin (M + 1), x i ≤ 0 := by
  intro j
  by_contra hnot
  push_neg at hnot
  let v : Grid := radialExtend M x
  have hxj : v j = x j := by
    simp [v, j.isLt]
  have hvposj : 0 < v j := by linarith [hxj, hnot]
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image (Finset.range (M + 1)) v hne
  have hi_le : i ≤ M := by simpa using hi
  have hmax_mem : ∀ k, k ≤ M → v k ≤ v i := by
    intro k hk
    exact hmax k (by simpa using hk)
  have hposi : 0 < v i := lt_of_lt_of_le hvposj (hmax_mem j.val (by omega))
  have hil : i < M + 1 := Nat.lt_succ_of_le hi_le
  let fi : Fin (M + 1) := ⟨i, hil⟩
  have hzi : CaStepFun M d c D dx r0 rM x fi = 0 := by
    have h := congrFun hx fi
    simpa [CaStepLin] using h
  by_cases hi0 : i = 0
  · subst i
    have hv1 : v 1 ≤ v 0 := hmax_mem 1 (by omega)
    have hKi := hDc 0 (by omega)
    have hA : c 0 / dx - 2 * D 0 / dx ^ 2 ≤ 0 := by
      have hcD : c 0 * dx ≤ 2 * D 0 := by
        have h1 : c 0 * dx ≤ |c 0| * dx :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hdx.le
        have hDnn : 0 ≤ D 0 :=
          le_trans (mul_nonneg (abs_nonneg _) hdx.le) hKi
        linarith
      have heq : c 0 / dx - 2 * D 0 / dx ^ 2
          = (c 0 * dx - 2 * D 0) / dx ^ 2 := by
        field_simp [hdx.ne']
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_pos hdx 2).le
    have hsplit : CaStepFun M d c D dx r0 rM x fi
        = (d 0 + r0) * v 0
          + (c 0 / dx - 2 * D 0 / dx ^ 2) * (v 1 - v 0) := by
      simp only [CaStepFun, fi, dif_pos rfl, dxDiff, v, radialExtend]
      field_simp [hdx.ne']
      ring
    have hterm1 : 0 < (d 0 + r0) * v 0 :=
      mul_pos (by linarith [hd 0 (by omega)]) hposi
    have hterm2 : 0 ≤ (c 0 / dx - 2 * D 0 / dx ^ 2) * (v 1 - v 0) :=
      mul_nonneg_of_nonpos_of_nonpos hA (by linarith)
    rw [hsplit] at hzi
    linarith
  · by_cases hiM : i = M
    · subst i
      have hprev : v (M - 1) ≤ v M := hmax_mem (M - 1) (by omega)
      have hKlast := hDc (M - 1) (by omega)
      have hA : -c (M - 1) / dx - 2 * D (M - 1) / dx ^ 2 ≤ 0 := by
        have hcD : -c (M - 1) * dx ≤ 2 * D (M - 1) := by
          have h1 : -c (M - 1) * dx ≤ |c (M - 1)| * dx :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) hdx.le
          have hDnn : 0 ≤ D (M - 1) :=
            le_trans (mul_nonneg (abs_nonneg _) hdx.le) hKlast
          linarith
        have heq : -c (M - 1) / dx - 2 * D (M - 1) / dx ^ 2
            = (-c (M - 1) * dx - 2 * D (M - 1)) / dx ^ 2 := by
          field_simp [hdx.ne']
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_pos hdx 2).le
      have hsplit : CaStepFun M d c D dx r0 rM x fi
          = (d M + rM) * v M
            + (-c (M - 1) / dx - 2 * D (M - 1) / dx ^ 2)
              * (v (M - 1) - v M) := by
        have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
        have h0M : M ≠ 0 := by omega
        simp [CaStepFun, fi, hi0, dxDiff]
        simp only [hsub]
        dsimp only [v]
        rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)]
        rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)]
        field_simp [hdx.ne']
        ring
      have hterm1 : 0 < (d M + rM) * v M :=
        mul_pos (by linarith [hd M (by omega)]) hposi
      have hterm2 : 0 ≤ (-c (M - 1) / dx - 2 * D (M - 1) / dx ^ 2)
          * (v (M - 1) - v M) :=
        mul_nonneg_of_nonpos_of_nonpos hA (by linarith)
      rw [hsplit] at hzi
      linarith
    · have hi1 : 1 ≤ i := by omega
      have hiMlt : i < M := by omega
      have hDi := hDc i hiMlt
      have hDim := hDc (i - 1) (by omega)
      have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      have hDprev_nn : 0 ≤ D (i - 1) :=
        le_trans (mul_nonneg (abs_nonneg _) hdx.le) hDim
      have hDnext_nn : 0 ≤ D i :=
        le_trans (mul_nonneg (abs_nonneg _) hdx.le) hDi
      have hAp : c i / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2) ≤ 0 := by
        have hciD : c i * dx ≤ D i :=
          le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hdx.le) hDi
        have heq : c i / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2)
            = (c i * dx - (D i + D (i - 1))) / (2 * dx ^ 2) := by
          field_simp [hdx.ne']
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by positivity : (0 : ℝ) < 2 * dx ^ 2).le
      have hAm : -c (i - 1) / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2) ≤ 0 := by
        have hcD : -c (i - 1) * dx ≤ D (i - 1) :=
          le_trans (mul_le_mul_of_nonneg_right (neg_le_abs _) hdx.le) hDim
        have heq : -c (i - 1) / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2)
            = (-c (i - 1) * dx - (D i + D (i - 1))) / (2 * dx ^ 2) := by
          field_simp [hdx.ne']
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by positivity : (0 : ℝ) < 2 * dx ^ 2).le
      have hsplit : CaStepFun M d c D dx r0 rM x fi
          = d i * v i
            + (c i / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2))
              * (v (i + 1) - v i)
            + (-c (i - 1) / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2))
              * (v (i - 1) - v i) := by
        simp [CaStepFun, fi, hi0, hiM, dxDiff]
        simp only [hsub]
        dsimp only [v]
        field_simp [hdx.ne']
        ring
      have hvnext : v (i + 1) ≤ v i := hmax_mem (i + 1) (by omega)
      have hvprev : v (i - 1) ≤ v i := hmax_mem (i - 1) (by omega)
      have hterm1 : 0 < d i * v i := mul_pos (hd i (by omega)) hposi
      have hterm2 : 0 ≤
          (c i / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2))
            * (v (i + 1) - v i) :=
        mul_nonneg_of_nonpos_of_nonpos hAp (by linarith)
      have hterm3 : 0 ≤
          (-c (i - 1) / (2 * dx) - (D i + D (i - 1)) / (2 * dx ^ 2))
            * (v (i - 1) - v i) :=
        mul_nonneg_of_nonpos_of_nonpos hAm (by linarith)
      rw [hsplit] at hzi
      linarith

/-- The homogeneous vapor one-step problem has only the zero solution. -/
theorem Ca_step_zero {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hDc : ∀ i, i < M → |c i| * dx ≤ D i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    {x : Fin (M + 1) → ℝ}
    (hx : CaStepLin M d c D dx r0 rM (ne_of_gt hdx) x = 0) :
    x = 0 := by
  have hnonpos := Ca_step_nonpos hM hdx hd hDc hr0 hrM hx
  have hneg : CaStepLin M d c D dx r0 rM (ne_of_gt hdx) (-x) = 0 := by
    rw [map_neg, hx, neg_zero]
  have hnonneg := Ca_step_nonpos hM hdx hd hDc hr0 hrM hneg
  funext i
  have h1 := hnonpos i
  have h2 := hnonneg i
  simp only [Pi.neg_apply] at h2
  have h2' : 0 ≤ x i := by linarith
  exact le_antisymm h1 h2'

/-- The finite-dimensional vapor one-step operator is injective. -/
theorem CaStepLin_injective {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hDc : ∀ i, i < M → |c i| * dx ≤ D i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM) :
    Function.Injective (CaStepLin M d c D dx r0 rM (ne_of_gt hdx)) := by
  intro x y hxy
  have hzero : CaStepLin M d c D dx r0 rM (ne_of_gt hdx) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hz := Ca_step_zero hM hdx hd hDc hr0 hrM hzero
  exact sub_eq_zero.mp hz

/-- Finite-dimensional surjectivity of the vapor one-step operator. -/
theorem CaStepLin_surjective {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hDc : ∀ i, i < M → |c i| * dx ≤ D i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM) :
    Function.Surjective (CaStepLin M d c D dx r0 rM (ne_of_gt hdx)) :=
  (LinearMap.injective_iff_surjective
    (f := CaStepLin M d c D dx r0 rM (ne_of_gt hdx))).mp
    (CaStepLin_injective hM hdx hd hDc hr0 hrM)

/-- Every right-hand side of the vapor one-step linear equation has a
solution. -/
theorem CaStep_exists_solution {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hDc : ∀ i, i < M → |c i| * dx ≤ D i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    (rhs : Fin (M + 1) → ℝ) :
    ∃ x : Fin (M + 1) → ℝ,
      CaStepLin M d c D dx r0 rM (ne_of_gt hdx) x = rhs :=
  CaStepLin_surjective hM hdx hd hDc hr0 hrM rhs

/-- Unique solvability of an affine vapor step. -/
theorem CaStep_affine_existsUnique {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (hdx : 0 < dx) (hd : ∀ j, j ≤ M → 0 < d j)
    (hDc : ∀ i, i < M → |c i| * dx ≤ D i)
    (hr0 : 0 ≤ r0) (hrM : 0 ≤ rM)
    (rhs : Fin (M + 1) → ℝ) :
    ∃! x : Fin (M + 1) → ℝ,
      CaStepLin M d c D dx r0 rM (ne_of_gt hdx) x = rhs := by
  obtain ⟨x, hx⟩ := CaStep_exists_solution hM hdx hd hDc hr0 hrM rhs
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact CaStepLin_injective hM hdx hd hDc hr0 hrM (by rw [hy, hx])

end FVM
