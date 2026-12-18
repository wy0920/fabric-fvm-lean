import FVM.Model.TCaExistence

/-!
# Existence of a coupled `T/Ca/W` solution

This file starts the row-by-row identification of the finite-dimensional
operators of `WExistence.lean` and `TCaExistence.lean` with the actual
equations of `CoupledScheme`.

For a fixed time layer `k`, all coefficients are frozen in `co`; after
moving the new-layer unknowns to the left, the `T`, `Ca`, and `W` rows are
independent linear systems.  The lemmas below identify the three rows
with `TStepLin`, `CaStepLin`, and `WStepLin`.  The recursive sequence and
the sufficient coefficient hypotheses are assembled at the end of this
file.
-/

noncomputable section

namespace FVM

lemma radialExtend_finGrid (M : ℕ) (V : Grid) {j : ℕ} (hj : j < M + 1) :
    radialExtend M (fun i : Fin (M + 1) => V (i : ℕ)) j = V j := by
  have h := radialExtend_apply_lt (Mr := M) (x := fun i : Fin (M + 1) => V (i : ℕ))
    (i := j) hj
  simpa using h

/-! ## Coefficients and right-hand sides for one coupled step -/

/-- Moving the `T` time term to the left gives the diagonal `tDiag`. -/
def tDiagArr {M N : ℕ} (co : DiscCoeffs M N) (dt : ℝ) (k : ℕ) : Grid :=
  fun j => tDiag (co.Cv k j) (co.lam k j) (co.dTGam k j) dt

/-- The temperature advective coefficient `ε_H u C_va`. -/
def tAdvArr {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (k : ℕ) : Grid :=
  fun i => co.epsH k i * co.u k i * p.Cva

/-- The temperature diffusion coefficient `K_e`. -/
def tDiffArr {M N : ℕ} (co : DiscCoeffs M N) (k : ℕ) : Grid :=
  fun i => co.Ke k i

/-- Right-hand side of one temperature step after moving all new-layer
unknowns to the left. -/
def tRhs {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (dx dt : ℝ) (k : ℕ)
    (old : Grid) : Fin (M + 1) → ℝ :=
  fun i =>
    let j : ℕ := i
    let d := tDiag (co.Cv k j) (co.lam k j) (co.dTGam k j) dt
    let src := co.lam k j * co.Gam k j + co.lam k j * co.GamS k j
    if _h0 : j = 0 then
      d * old j + (2 / (dx * p.Rt0)) * co.Tin (k + 1) + src
    else if _hM : j = M then
      d * old j + (2 / (dx * RtM p)) * co.Tenv (k + 1) + src
    else
      d * old j + src

/-- Moving the `Ca` time term and the `H·Ca` term to the left gives
`caDiag`. -/
def caDiagArr {M N : ℕ} (co : DiscCoeffs M N) (dt : ℝ) (k : ℕ) : Grid :=
  fun j => caDiag (co.eps k j) (co.H k j) dt

/-- The vapor advective coefficient `ε_H u`. -/
def caAdvArr {M N : ℕ} (co : DiscCoeffs M N) (k : ℕ) : Grid :=
  fun i => co.epsH k i * co.u k i

/-- The vapor diffusion coefficient `D_half`. -/
def caDiffArr {M N : ℕ} (co : DiscCoeffs M N) (k : ℕ) : Grid :=
  fun i => co.D_half k i

/-- Right-hand side of one vapor step after moving all new-layer unknowns
to the left. -/
def caRhs {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (dx dt : ℝ) (k : ℕ)
    (old : Grid) : Fin (M + 1) → ℝ :=
  fun i =>
    let j : ℕ := i
    let e := co.eps k j / dt
    let sink := co.Gam0 k j + co.GamS k j
    let D := co.D_half k j
    let sinkL := (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      * co.Cain (k + 1) - sink
    let sinkM := (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      * co.Caenv (k + 1) - sink
    if _h0 : j = 0 then e * old j + sinkL
    else if _hM : j = M then e * old j + sinkM
    else e * old j - sink

/-! ## Formula lemmas for the three temperature rows -/

lemma TStepFun_left_formula {M : ℕ} {d b K : Grid} {dx r0 rM : ℝ}
    (x : Fin (M + 1) → ℝ) :
    TStepFun M d b K dx r0 rM x ⟨0, by omega⟩
      = (d 0 + r0) * radialExtend M x 0
        + (b 0 / dx - 2 * K 0 / dx ^ 2) * (radialExtend M x 1 - radialExtend M x 0) := by
  simp only [TStepFun, dif_pos rfl, dxDiff]
  let v := radialExtend M x
  change d 0 * v 0 + b 0 * ((v 1 - v 0) / dx)
      - (2 / dx) * K 0 * ((v 1 - v 0) / dx) + r0 * v 0
    = (d 0 + r0) * v 0
      + (b 0 / dx - 2 * K 0 / dx ^ 2) * (v 1 - v 0)
  ring

lemma TStepFun_interior_formula {M : ℕ} {d b K : Grid} {dx r0 rM : ℝ}
    (x : Fin (M + 1) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    TStepFun M d b K dx r0 rM x ⟨j, by omega⟩
      = d j * radialExtend M x j
        + (b j / (2 * dx) - K j / dx ^ 2)
          * (radialExtend M x (j + 1) - radialExtend M x j)
        + (-b (j - 1) / (2 * dx) - K (j - 1) / dx ^ 2)
          * (radialExtend M x (j - 1) - radialExtend M x j) := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  simp [TStepFun, hj0, hjM', dxDiff]
  simp only [hsub]
  dsimp only [radialExtend]
  have hlt1 : j < M + 1 := by omega
  have hlt2 : j + 1 < M + 1 := by omega
  have hlt3 : j - 1 < M + 1 := by omega
  simp only [dif_pos hlt1, dif_pos hlt2, dif_pos hlt3]
  ring

lemma TStepFun_right_formula {M : ℕ} (hM : 1 ≤ M) {d b K : Grid}
    {dx r0 rM : ℝ} (x : Fin (M + 1) → ℝ) :
    TStepFun M d b K dx r0 rM x ⟨M, by omega⟩
      = (d M + rM) * radialExtend M x M
        + (-b (M - 1) / dx - 2 * K (M - 1) / dx ^ 2)
          * (radialExtend M x (M - 1) - radialExtend M x M) := by
  have h0M : M ≠ 0 := by omega
  have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
  simp [TStepFun, h0M, dxDiff]
  simp only [hsub]
  dsimp only [radialExtend]
  have hlt1 : M < M + 1 := by omega
  have hlt2 : M - 1 < M + 1 := by omega
  simp only [dif_pos hlt1, dif_pos hlt2]
  ring

/-! ## The actual temperature rows from the finite-dimensional step -/

lemma T_int_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : TStepLin M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
        dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) (ne_of_gt hdx) x
      = tRhs p co dx dt k old)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    co.Cv k j * ((radialExtend M x j - old j) / dt)
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
          (radialExtend M x) j
        + radialExtend M x j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (radialExtend M x) j
        + co.lam k j * co.dTGam k j * (radialExtend M x j - old j)
        + co.lam k j * co.Gam k j
        + co.lam k j * co.GamS k j := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  have hfi : TStepFun M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) x ⟨j, by omega⟩
      = tRhs p co dx dt k old ⟨j, by omega⟩ := by
    simpa [TStepLin] using congrFun hrow ⟨j, by omega⟩
  rw [TStepFun_interior_formula x hj1 hjM] at hfi
  simp [tRhs, tDiagArr, tAdvArr, tDiffArr, hj0, hjM'] at hfi
  simp only [fluxDiv, divX, diffDiv, avg, dxDiff, tDiag] at hfi ⊢
  field_simp [hdx.ne', hdt.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  simp only [show 1 + j = j + 1 by omega,
    show 1 + (j - 1) = j by omega] at hfi ⊢
  linarith

lemma T_b0_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : TStepLin M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
        dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) (ne_of_gt hdx) x
      = tRhs p co dx dt k old) :
    co.Cv k 0 * ((radialExtend M x 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (radialExtend M x) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (radialExtend M x) 0
            - (radialExtend M x 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * co.dTGam k 0 * (radialExtend M x 0 - old 0)
        + co.lam k 0 * co.Gam k 0
        + co.lam k 0 * co.GamS k 0 := by
  have hfi : TStepFun M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) x ⟨0, by omega⟩
      = tRhs p co dx dt k old ⟨0, by omega⟩ := by
    simpa [TStepLin] using congrFun hrow ⟨0, by omega⟩
  rw [TStepFun_left_formula] at hfi
  simp [tRhs, tDiagArr, tAdvArr, tDiffArr] at hfi
  simp only [dxDiff, tDiag] at hfi ⊢
  field_simp [hdx.ne', hdt.ne', p.hRt0.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  simp only [radialExtend_apply_lt (Mr := M) (x := x) (i := 0) (by omega),
    radialExtend_apply_lt (Mr := M) (x := x) (i := 1) (by omega)] at hfi ⊢
  have hz : (0 : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hz] at hfi
  linarith

lemma T_bM_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : TStepLin M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
        dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) (ne_of_gt hdx) x
      = tRhs p co dx dt k old) :
    co.Cv k M * ((radialExtend M x M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (radialExtend M x) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - radialExtend M x M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (radialExtend M x) (M - 1))
        + co.lam k M * co.dTGam k M * (radialExtend M x M - old M)
        + co.lam k M * co.Gam k M
        + co.lam k M * co.GamS k M := by
  have h0M : M ≠ 0 := by omega
  have hfi : TStepFun M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) x ⟨M, by omega⟩
      = tRhs p co dx dt k old ⟨M, by omega⟩ := by
    simpa [TStepLin] using congrFun hrow ⟨M, by omega⟩
  rw [TStepFun_right_formula hM] at hfi
  simp [tRhs, tDiagArr, tAdvArr, tDiffArr, h0M] at hfi
  simp only [dxDiff, tDiag] at hfi ⊢
  field_simp [hdx.ne', hdt.ne', (RtM_pos p).ne'] at hfi ⊢
  ring_nf at hfi ⊢
  rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)] at hfi
  rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)] at hfi
  simp only [show 1 + (M - 1) = M by omega]
  linarith

/-! ## Formula lemmas for the three vapor rows -/

lemma CaStepFun_left_formula {M : ℕ} {d c D : Grid} {dx r0 rM : ℝ}
    (x : Fin (M + 1) → ℝ) :
    CaStepFun M d c D dx r0 rM x ⟨0, by omega⟩
      = (d 0 + r0) * radialExtend M x 0
        + (c 0 / dx - 2 * D 0 / dx ^ 2) * (radialExtend M x 1 - radialExtend M x 0) := by
  simp only [CaStepFun, dif_pos rfl, dxDiff]
  let v := radialExtend M x
  change d 0 * v 0 + c 0 * ((v 1 - v 0) / dx)
      - (2 / dx) * D 0 * ((v 1 - v 0) / dx) + r0 * v 0
    = (d 0 + r0) * v 0
      + (c 0 / dx - 2 * D 0 / dx ^ 2) * (v 1 - v 0)
  ring

lemma CaStepFun_interior_formula {M : ℕ} {d c D : Grid} {dx r0 rM : ℝ}
    (hdx : dx ≠ 0) (x : Fin (M + 1) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    CaStepFun M d c D dx r0 rM x ⟨j, by omega⟩
      = d j * radialExtend M x j
        + (c j / (2 * dx) - (D j + D (j - 1)) / (2 * dx ^ 2))
          * (radialExtend M x (j + 1) - radialExtend M x j)
        + (-c (j - 1) / (2 * dx) - (D j + D (j - 1)) / (2 * dx ^ 2))
          * (radialExtend M x (j - 1) - radialExtend M x j) := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  simp [CaStepFun, hj0, hjM', dxDiff]
  simp only [hsub]
  dsimp only [radialExtend]
  have hlt1 : j < M + 1 := by omega
  have hlt2 : j + 1 < M + 1 := by omega
  have hlt3 : j - 1 < M + 1 := by omega
  simp only [dif_pos hlt1, dif_pos hlt2, dif_pos hlt3]
  field_simp [hdx]
  ring

lemma CaStepFun_right_formula {M : ℕ} (hM : 1 ≤ M) {d c D : Grid}
    {dx r0 rM : ℝ} (x : Fin (M + 1) → ℝ) :
    CaStepFun M d c D dx r0 rM x ⟨M, by omega⟩
      = (d M + rM) * radialExtend M x M
        + (-c (M - 1) / dx - 2 * D (M - 1) / dx ^ 2)
          * (radialExtend M x (M - 1) - radialExtend M x M) := by
  have h0M : M ≠ 0 := by omega
  have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
  simp [CaStepFun, h0M, dxDiff]
  simp only [hsub]
  dsimp only [radialExtend]
  have hlt1 : M < M + 1 := by omega
  have hlt2 : M - 1 < M + 1 := by omega
  simp only [dif_pos hlt1, dif_pos hlt2]
  ring

/-! ## The actual vapor rows from the finite-dimensional step -/

lemma Ca_int_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : CaStepLin M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k)
        dx (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
          (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
        (ne_of_gt hdx) x = caRhs p co dx dt k old)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    co.eps k j * ((radialExtend M x j - old j) / dt)
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (radialExtend M x) j
        + radialExtend M x j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (radialExtend M x) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (radialExtend M x) j
        - (co.Gam0 k j + co.H k j * radialExtend M x j)
        - co.GamS k j := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  have hfi : CaStepFun M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k)
      dx (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
        (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      x ⟨j, by omega⟩
      = caRhs p co dx dt k old ⟨j, by omega⟩ := by
    simpa [CaStepLin] using congrFun hrow ⟨j, by omega⟩
  rw [CaStepFun_interior_formula (ne_of_gt hdx) x hj1 hjM] at hfi
  simp [caRhs, caDiagArr, caAdvArr, caDiffArr, hj0, hjM'] at hfi
  simp only [fluxDiv, divX, diffDiv, DeltaX, avg, dxDiff, caDiag] at hfi ⊢
  field_simp [hdx.ne', hdt.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  simp only [show 1 + j = j + 1 by omega,
    show 1 + (j - 1) = j by omega] at hfi ⊢
  linarith

lemma Ca_b0_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hDnode0 : co.D_node k 0 ≠ 0)
    (hrow : CaStepLin M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k)
        dx (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
          (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
        (ne_of_gt hdx) x = caRhs p co dx dt k old) :
    co.eps k 0 * ((radialExtend M x 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (radialExtend M x) 0
        - (co.Gam0 k 0 + co.H k 0 * radialExtend M x 0)
        - co.GamS k 0
        + (2 * co.D_half k 0 / dx) * (dxDiff dx (radialExtend M x) 0
            - (1 / co.D_node k 0) * ((radialExtend M x 0 - co.Cain (k + 1)) / p.Rd0)) := by
  have hfi : CaStepFun M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k)
      dx (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
        (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      x ⟨0, by omega⟩
      = caRhs p co dx dt k old ⟨0, by omega⟩ := by
    simpa [CaStepLin] using congrFun hrow ⟨0, by omega⟩
  rw [CaStepFun_left_formula] at hfi
  simp [caRhs, caDiagArr, caAdvArr, caDiffArr] at hfi
  simp only [dxDiff, caDiag] at hfi ⊢
  field_simp [hdx.ne', hdt.ne', hDnode0, p.hRd0.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  simp only [radialExtend_apply_lt (Mr := M) (x := x) (i := 0) (by omega),
    radialExtend_apply_lt (Mr := M) (x := x) (i := 1) (by omega)] at hfi ⊢
  have hz : (0 : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hz] at hfi
  linarith

lemma Ca_bM_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hDnodeM : co.D_node k M ≠ 0)
    (hrow : CaStepLin M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k)
        dx (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
          (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
        (ne_of_gt hdx) x = caRhs p co dx dt k old) :
    co.eps k M * ((radialExtend M x M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (radialExtend M x) (M - 1)
        - (co.Gam0 k M + co.H k M * radialExtend M x M)
        - co.GamS k M
        + (2 * co.D_half k (M - 1) / dx)
            * ((1 / co.D_node k M) * ((co.Caenv (k + 1) - radialExtend M x M) / RdM p)
              - dxDiff dx (radialExtend M x) (M - 1)) := by
  have h0M : M ≠ 0 := by omega
  have hfi : CaStepFun M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k)
      dx (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
        (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      x ⟨M, by omega⟩
      = caRhs p co dx dt k old ⟨M, by omega⟩ := by
    simpa [CaStepLin] using congrFun hrow ⟨M, by omega⟩
  rw [CaStepFun_right_formula hM] at hfi
  simp [caRhs, caDiagArr, caAdvArr, caDiffArr, h0M] at hfi
  simp only [dxDiff, caDiag] at hfi ⊢
  field_simp [hdx.ne', hdt.ne', hDnodeM, (RdM_pos p).ne'] at hfi ⊢
  ring_nf at hfi ⊢
  rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)] at hfi
  rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)] at hfi
  simp only [show 1 + (M - 1) = M by omega]
  linarith

/-! ## Extensions, right-hand side, and actual rows for `W` -/

/-- The water coefficient `ρ(1-ε)` extended by `1` off the node range. -/
def wCoeffExt {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (k : ℕ) : Grid :=
  fun j => if j ≤ M then p.rho * (1 - co.eps k j) else 1

/-- The capillary diffusion coefficient `D_w` extended by `0` off the
interface range. -/
def wDiffExt {M N : ℕ} (co : DiscCoeffs M N) (k : ℕ) : Grid :=
  fun i => if i < M then co.Dw k i else 0

/-- Right-hand side of one capillary-water step. -/
def wRhs {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (dt : ℝ) (k : ℕ)
    (old : Grid) : Fin (M + 1) → ℝ :=
  fun i => wCoeffExt p co k i * old i / dt + co.Gam k i

lemma W_int_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : WStepLin M (wCoeffExt p co k) (wDiffExt co k) dx dt (ne_of_gt hdx) x
      = wRhs p co dt k old)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    p.rho * (1 - co.eps k j) * ((radialExtend M x j - old j) / dt)
      = diffDiv dx (fun i => co.Dw k i) (radialExtend M x) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (radialExtend M x) j
    + co.Gam k j := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  have hjle : j ≤ M := by omega
  have hjm_lt : j - 1 < M := by omega
  have hfi : WStepFun M (wCoeffExt p co k) (wDiffExt co k) dx dt x ⟨j, by omega⟩
      = wRhs p co dt k old ⟨j, by omega⟩ := by
    simpa [WStepLin] using congrFun hrow ⟨j, by omega⟩
  simp [WStepFun, wRhs, wCoeffExt, wDiffExt, hj0, hjM', hjle, hjM, hjm_lt] at hfi
  unfold wDiffExt at hfi
  simp only [diffDiv, divX, DeltaX, dxDiff, avg] at hfi ⊢
  simp only [if_pos hjM, if_pos hjm_lt] at hfi
  field_simp [hdx.ne', hdt.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  simp only [show 1 + j = j + 1 by omega,
    show 1 + (j - 1) = j by omega] at hfi ⊢
  rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := j) (by omega)] at hfi
  linarith

lemma W_b0_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : WStepLin M (wCoeffExt p co k) (wDiffExt co k) dx dt (ne_of_gt hdx) x
      = wRhs p co dt k old) :
    p.rho * (1 - co.eps k 0) * ((radialExtend M x 0 - old 0) / dt)
      = (2 / dx) * co.Dw k 0 * dxDiff dx (radialExtend M x) 0 + co.Gam k 0 := by
  have hfi : WStepFun M (wCoeffExt p co k) (wDiffExt co k) dx dt x ⟨0, by omega⟩
      = wRhs p co dt k old ⟨0, by omega⟩ := by
    simpa [WStepLin] using congrFun hrow ⟨0, by omega⟩
  simp [WStepFun, wRhs, wCoeffExt, wDiffExt,
    (show 0 ≤ M by omega), (show 0 < M by omega)] at hfi
  simp only [dxDiff] at hfi ⊢
  field_simp [hdx.ne', hdt.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  simp only [radialExtend_apply_lt (Mr := M) (x := x) (i := 0) (by omega),
    radialExtend_apply_lt (Mr := M) (x := x) (i := 1) (by omega)] at hfi ⊢
  have hz : (0 : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hz] at hfi
  linarith

lemma W_bM_of_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hrow : WStepLin M (wCoeffExt p co k) (wDiffExt co k) dx dt (ne_of_gt hdx) x
      = wRhs p co dt k old) :
    p.rho * (1 - co.eps k M) * ((radialExtend M x M - old M) / dt)
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (radialExtend M x) (M - 1)
        + co.Gam k M := by
  have h0M : M ≠ 0 := by omega
  have hfi : WStepFun M (wCoeffExt p co k) (wDiffExt co k) dx dt x ⟨M, by omega⟩
      = wRhs p co dt k old ⟨M, by omega⟩ := by
    simpa [WStepLin] using congrFun hrow ⟨M, by omega⟩
  simp [WStepFun, wRhs, wCoeffExt, wDiffExt, h0M,
    (show M ≤ M by omega), (show M - 1 < M by omega)] at hfi
  simp only [dxDiff] at hfi ⊢
  field_simp [hdx.ne', hdt.ne'] at hfi ⊢
  ring_nf at hfi ⊢
  rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)] at hfi
  simp only [show 1 + (M - 1) = M by omega] at hfi ⊢
  linarith

/-! ## Sufficient step conditions and construction of the three step maps -/

/-- Explicit sufficient coefficient conditions for all steps `k < N`.

They are deliberately kept separate from `CoupledScheme`: they are the
diagonal-positivity, boundary-nonvanishing and mesh-Peclet inequalities
needed by the one-step maximum principles. -/
structure CoupledStepConditions {M N : ℕ} (p : Params) (dx dt : ℝ)
    (co : DiscCoeffs M N) : Prop where
  hM : 1 ≤ M
  hdx : 0 < dx
  hdt : 0 < dt
  hTdiag : ∀ k j, k < N → j ≤ M →
    0 < tDiag (co.Cv k j) (co.lam k j) (co.dTGam k j) dt
  hTpeclet : ∀ k i, k < N → i < M →
    |co.epsH k i * co.u k i * p.Cva| * dx / 2 ≤ co.Ke k i
  hCadiag : ∀ k j, k < N → j ≤ M →
    0 < caDiag (co.eps k j) (co.H k j) dt
  hCapeclet : ∀ k i, k < N → i < M →
    |co.epsH k i * co.u k i| * dx ≤ co.D_half k i
  hDnode0 : ∀ k, k < N → 0 < co.D_node k 0
  hDnodeM : ∀ k, k < N → 0 < co.D_node k M
  hWcoeff : ∀ k j, k < N → j ≤ M → 0 < p.rho * (1 - co.eps k j)
  hDw : ∀ k i, k < N → i < M → 0 ≤ co.Dw k i

lemma TStep_actual_exists {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    ∃ x : Fin (M + 1) → ℝ,
      TStepLin M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
          dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) (ne_of_gt hc.hdx) x
        = tRhs p co dx dt k old := by
  apply TStep_exists_solution hc.hM hc.hdx
  · intro j hj
    simpa [tDiagArr] using hc.hTdiag k j hk hj
  · intro i hi
    simpa [tAdvArr, tDiffArr] using hc.hTpeclet k i hk hi
  · exact div_nonneg (by norm_num) (mul_pos hc.hdx p.hRt0).le
  · exact div_nonneg (by norm_num) (mul_pos hc.hdx (RtM_pos p)).le

lemma CaStep_actual_exists {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    ∃ x : Fin (M + 1) → ℝ,
      CaStepLin M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k) dx
          (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
          (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
          (ne_of_gt hc.hdx) x
        = caRhs p co dx dt k old := by
  have hMpos : 0 < M := by have := hc.hM; omega
  have hpred : M - 1 < M := by omega
  apply CaStep_exists_solution hc.hM hc.hdx
  · intro j hj
    simpa [caDiagArr] using hc.hCadiag k j hk hj
  · intro i hi
    simpa [caAdvArr, caDiffArr] using hc.hCapeclet k i hk hi
  · have hD0 : 0 ≤ co.D_half k 0 :=
      le_trans (mul_nonneg (abs_nonneg _) hc.hdx.le)
        (hc.hCapeclet k 0 hk hMpos)
    exact div_nonneg (mul_nonneg (by norm_num) hD0)
      (mul_pos (mul_pos hc.hdx (hc.hDnode0 k hk)) p.hRd0).le
  · have hDm : 0 ≤ co.D_half k (M - 1) :=
      le_trans (mul_nonneg (abs_nonneg _) hc.hdx.le)
        (hc.hCapeclet k (M - 1) hk hpred)
    exact div_nonneg (mul_nonneg (by norm_num) hDm)
      (mul_pos (mul_pos hc.hdx (hc.hDnodeM k hk)) (RdM_pos p)).le

lemma WStep_actual_exists {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    ∃ x : Fin (M + 1) → ℝ,
      WStepLin M (wCoeffExt p co k) (wDiffExt co k) dx dt (ne_of_gt hc.hdx) x
        = wRhs p co dt k old := by
  have ha : ∀ j, 0 < wCoeffExt p co k j := by
    intro j
    by_cases hj : j ≤ M
    · simpa [wCoeffExt, hj] using hc.hWcoeff k j hk hj
    · simp [wCoeffExt, hj]
  have hK : ∀ i, 0 ≤ wDiffExt co k i := by
    intro i
    by_cases hi : i < M
    · simpa [wDiffExt, hi] using hc.hDw k i hk hi
    · simp [wDiffExt, hi]
  exact WStep_exists_solution hc.hM hc.hdx hc.hdt ha hK (wRhs p co dt k old)

/-! ## Next-layer maps and their actual scheme rows -/

def tNext {M N : ℕ} {p : Params} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hc : CoupledStepConditions p dx dt co) (k : ℕ) (old : Grid) : Grid :=
  if hk : k < N then
    radialExtend M (Classical.choose
      (TStep_actual_exists (dx := dx) (dt := dt) hc hk old))
  else old

def caNext {M N : ℕ} {p : Params} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hc : CoupledStepConditions p dx dt co) (k : ℕ) (old : Grid) : Grid :=
  if hk : k < N then
    radialExtend M (Classical.choose
      (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old))
  else old

def wNext {M N : ℕ} {p : Params} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hc : CoupledStepConditions p dx dt co) (k : ℕ) (old : Grid) : Grid :=
  if hk : k < N then
    radialExtend M (Classical.choose
      (WStep_actual_exists (dx := dx) (dt := dt) hc hk old))
  else old

lemma tNext_int_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    co.Cv k j * ((tNext hc k old j - old j) / dt)
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
          (tNext hc k old) j
        + tNext hc k old j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (tNext hc k old) j
        + co.lam k j * co.dTGam k j * (tNext hc k old j - old j)
        + co.lam k j * co.Gam k j
        + co.lam k j * co.GamS k j := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : tNext hc k old = radialExtend M x := by
    simp [tNext, hk, x]
  rw [hV]
  exact T_int_of_step hc.hdx hc.hdt hx hj1 hjM

lemma tNext_b0_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    co.Cv k 0 * ((tNext hc k old 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (tNext hc k old) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (tNext hc k old) 0
            - (tNext hc k old 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * co.dTGam k 0 * (tNext hc k old 0 - old 0)
        + co.lam k 0 * co.Gam k 0
        + co.lam k 0 * co.GamS k 0 := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : tNext hc k old = radialExtend M x := by
    simp [tNext, hk, x]
  rw [hV]
  exact T_b0_of_step hc.hM hc.hdx hc.hdt hx

lemma tNext_bM_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    co.Cv k M * ((tNext hc k old M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (tNext hc k old) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - tNext hc k old M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (tNext hc k old) (M - 1))
        + co.lam k M * co.dTGam k M * (tNext hc k old M - old M)
        + co.lam k M * co.Gam k M
        + co.lam k M * co.GamS k M := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : tNext hc k old = radialExtend M x := by
    simp [tNext, hk, x]
  rw [hV]
  exact T_bM_of_step hc.hM hc.hdx hc.hdt hx

lemma caNext_int_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    co.eps k j * ((caNext hc k old j - old j) / dt)
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (caNext hc k old) j
        + caNext hc k old j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (caNext hc k old) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (caNext hc k old) j
        - (co.Gam0 k j + co.H k j * caNext hc k old j)
        - co.GamS k j := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : caNext hc k old = radialExtend M x := by
    simp [caNext, hk, x]
  rw [hV]
  exact Ca_int_of_step hc.hdx hc.hdt hx hj1 hjM

lemma caNext_b0_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    co.eps k 0 * ((caNext hc k old 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (caNext hc k old) 0
        - (co.Gam0 k 0 + co.H k 0 * caNext hc k old 0)
        - co.GamS k 0
        + (2 * co.D_half k 0 / dx) * (dxDiff dx (caNext hc k old) 0
            - (1 / co.D_node k 0) * ((caNext hc k old 0 - co.Cain (k + 1)) / p.Rd0)) := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : caNext hc k old = radialExtend M x := by
    simp [caNext, hk, x]
  rw [hV]
  exact Ca_b0_of_step hc.hM hc.hdx hc.hdt (hc.hDnode0 k hk).ne' hx

lemma caNext_bM_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    co.eps k M * ((caNext hc k old M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (caNext hc k old) (M - 1)
        - (co.Gam0 k M + co.H k M * caNext hc k old M)
        - co.GamS k M
        + (2 * co.D_half k (M - 1) / dx)
            * ((1 / co.D_node k M) * ((co.Caenv (k + 1) - caNext hc k old M) / RdM p)
              - dxDiff dx (caNext hc k old) (M - 1)) := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : caNext hc k old = radialExtend M x := by
    simp [caNext, hk, x]
  rw [hV]
  exact Ca_bM_of_step hc.hM hc.hdx hc.hdt (hc.hDnodeM k hk).ne' hx

lemma wNext_int_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    p.rho * (1 - co.eps k j) * ((wNext hc k old j - old j) / dt)
      = diffDiv dx (fun i => co.Dw k i) (wNext hc k old) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (wNext hc k old) j
        + co.Gam k j := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : wNext hc k old = radialExtend M x := by
    simp [wNext, hk, x]
  rw [hV]
  exact W_int_of_step hc.hdx hc.hdt hx hj1 hjM

lemma wNext_b0_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    p.rho * (1 - co.eps k 0) * ((wNext hc k old 0 - old 0) / dt)
      = (2 / dx) * co.Dw k 0 * dxDiff dx (wNext hc k old) 0 + co.Gam k 0 := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : wNext hc k old = radialExtend M x := by
    simp [wNext, hk, x]
  rw [hV]
  exact W_b0_of_step hc.hM hc.hdx hc.hdt hx

lemma wNext_bM_spec {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    (old : Grid) :
    p.rho * (1 - co.eps k M) * ((wNext hc k old M - old M) / dt)
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (wNext hc k old) (M - 1)
        + co.Gam k M := by
  let x : Fin (M + 1) → ℝ := Classical.choose
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hx := Classical.choose_spec
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hV : wNext hc k old = radialExtend M x := by
    simp [wNext, hk, x]
  rw [hV]
  exact W_bM_of_step hc.hM hc.hdx hc.hdt hx

/-! ## The recursive coupled sequences -/

def tSeq {M N : ℕ} {p : Params} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hc : CoupledStepConditions p dx dt co) (T0 : Grid) : ℕ → Grid
  | 0 => T0
  | k + 1 => tNext hc k (tSeq hc T0 k)

def caSeq {M N : ℕ} {p : Params} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hc : CoupledStepConditions p dx dt co) (Ca0 : Grid) : ℕ → Grid
  | 0 => Ca0
  | k + 1 => caNext hc k (caSeq hc Ca0 k)

def wSeq {M N : ℕ} {p : Params} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hc : CoupledStepConditions p dx dt co) (W0 : Grid) : ℕ → Grid
  | 0 => W0
  | k + 1 => wNext hc k (wSeq hc W0 k)

/-- Under the explicit sufficient coefficient conditions, a coupled
`T/Ca/W` solution exists on all `k < N` and matches the prescribed initial
data. -/
theorem coupledScheme_exists_of_conditions {M N : ℕ} {p : Params}
    {co : DiscCoeffs M N} {dx dt : ℝ} {T0 Ca0 W0 : Grid}
    (hc : CoupledStepConditions p dx dt co) :
    ∃ T Ca W, CoupledScheme p M N dx dt co T Ca W ∧
      CoupledInitial M T Ca W T0 Ca0 W0 := by
  let T : ℕ → Grid := tSeq hc T0
  let Ca : ℕ → Grid := caSeq hc Ca0
  let W : ℕ → Grid := wSeq hc W0
  refine ⟨T, Ca, W, ?_, ?_⟩
  · constructor
    · intro k j hk hj1 hjle
      have hjM : j < M := by omega
      have hspec := tNext_int_spec hc hk (T k) hj1 hjM
      have hsucc : T (k + 1) = tNext hc k (T k) := by simp [T, tSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k j hk hj1 hjle
      have hjM : j < M := by omega
      have hspec := caNext_int_spec hc hk (Ca k) hj1 hjM
      have hsucc : Ca (k + 1) = caNext hc k (Ca k) := by simp [Ca, caSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k j hk hj1 hjle
      have hjM : j < M := by omega
      have hspec := wNext_int_spec hc hk (W k) hj1 hjM
      have hsucc : W (k + 1) = wNext hc k (W k) := by simp [W, wSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k hk
      have hspec := tNext_b0_spec hc hk (T k)
      have hsucc : T (k + 1) = tNext hc k (T k) := by simp [T, tSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k hk
      have hspec := tNext_bM_spec hc hk (T k)
      have hsucc : T (k + 1) = tNext hc k (T k) := by simp [T, tSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k hk
      have hspec := caNext_b0_spec hc hk (Ca k)
      have hsucc : Ca (k + 1) = caNext hc k (Ca k) := by simp [Ca, caSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k hk
      have hspec := caNext_bM_spec hc hk (Ca k)
      have hsucc : Ca (k + 1) = caNext hc k (Ca k) := by simp [Ca, caSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k hk
      have hspec := wNext_b0_spec hc hk (W k)
      have hsucc : W (k + 1) = wNext hc k (W k) := by simp [W, wSeq]
      simpa [dtDiff, hsucc] using hspec
    · intro k hk
      have hspec := wNext_bM_spec hc hk (W k)
      have hsucc : W (k + 1) = wNext hc k (W k) := by simp [W, wSeq]
      simpa [dtDiff, hsucc] using hspec
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      simp [T, tSeq]
    · intro j hj
      simp [Ca, caSeq]
    · intro j hj
      simp [W, wSeq]

/-- A `NumericalSolution` exists under the explicit sufficient
coupled-step conditions and the radial positivity hypotheses. -/
theorem nonempty_numericalSolution_of_conditions {M N Mr : ℕ} {p : Params}
    {dx dt dr : ℝ} {co : DiscCoeffs M N} {T0 Ca0 W0 : ℕ → ℝ}
    (hMr : 1 ≤ Mr) (hdr : 0 < dr)
    (hc : CoupledStepConditions p dx dt co) :
    Nonempty (NumericalSolution p M N Mr dx dt dr co T0 Ca0 W0) := by
  obtain ⟨T, Ca, W, hscheme, hinitial⟩ := coupledScheme_exists_of_conditions hc
  exact nonempty_numericalSolution_of_coupled hMr p.hdf hdr hc.hdt hscheme hinitial

/-! ## Reverse row implications (used for uniqueness) -/

lemma T_int_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hdx : 0 < dx) (hdt : 0 < dt) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M)
    (hEq : co.Cv k j * ((radialExtend M x j - old j) / dt)
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
          (radialExtend M x) j
        + radialExtend M x j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (radialExtend M x) j
        + co.lam k j * co.dTGam k j * (radialExtend M x j - old j)
        + co.lam k j * co.Gam k j
        + co.lam k j * co.GamS k j) :
    TStepFun M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) x ⟨j, by omega⟩
      = tRhs p co dx dt k old ⟨j, by omega⟩ := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  rw [TStepFun_interior_formula x hj1 hjM]
  simp [tRhs, tDiagArr, tAdvArr, tDiffArr, hj0, hjM']
  simp only [fluxDiv, divX, diffDiv, avg, dxDiff, tDiag] at hEq ⊢
  field_simp [hdx.ne', hdt.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [show 1 + j = j + 1 by omega,
    show 1 + (j - 1) = j by omega] at hEq ⊢
  linarith

lemma T_b0_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hEq : co.Cv k 0 * ((radialExtend M x 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (radialExtend M x) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (radialExtend M x) 0
            - (radialExtend M x 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * co.dTGam k 0 * (radialExtend M x 0 - old 0)
        + co.lam k 0 * co.Gam k 0
        + co.lam k 0 * co.GamS k 0) :
    TStepFun M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) x ⟨0, by omega⟩
      = tRhs p co dx dt k old ⟨0, by omega⟩ := by
  rw [TStepFun_left_formula]
  simp [tRhs, tDiagArr, tAdvArr, tDiffArr]
  simp only [dxDiff, tDiag] at hEq ⊢
  field_simp [hdx.ne', hdt.ne', p.hRt0.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [radialExtend_apply_lt (Mr := M) (x := x) (i := 0) (by omega),
    radialExtend_apply_lt (Mr := M) (x := x) (i := 1) (by omega)] at hEq ⊢
  have hz : (0 : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hz]
  linarith

lemma T_bM_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hEq : co.Cv k M * ((radialExtend M x M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (radialExtend M x) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - radialExtend M x M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (radialExtend M x) (M - 1))
        + co.lam k M * co.dTGam k M * (radialExtend M x M - old M)
        + co.lam k M * co.Gam k M
        + co.lam k M * co.GamS k M) :
    TStepFun M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) x ⟨M, by omega⟩
      = tRhs p co dx dt k old ⟨M, by omega⟩ := by
  have h0M : M ≠ 0 := by omega
  rw [TStepFun_right_formula hM]
  simp [tRhs, tDiagArr, tAdvArr, tDiffArr, h0M]
  simp only [dxDiff, tDiag] at hEq ⊢
  field_simp [hdx.ne', hdt.ne', (RtM_pos p).ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [show 1 + (M - 1) = M by omega] at hEq ⊢
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)] at hEq
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)] at hEq
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)]
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)]
  linarith

lemma Ca_int_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hdx : 0 < dx) (hdt : 0 < dt) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M)
    (hEq : co.eps k j * ((radialExtend M x j - old j) / dt)
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (radialExtend M x) j
        + radialExtend M x j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (radialExtend M x) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (radialExtend M x) j
        - (co.Gam0 k j + co.H k j * radialExtend M x j)
        - co.GamS k j) :
    CaStepFun M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k) dx
      (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      x ⟨j, by omega⟩ = caRhs p co dx dt k old ⟨j, by omega⟩ := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  rw [CaStepFun_interior_formula (ne_of_gt hdx) x hj1 hjM]
  simp [caRhs, caDiagArr, caAdvArr, caDiffArr, hj0, hjM']
  simp only [fluxDiv, divX, diffDiv, DeltaX, avg, dxDiff, caDiag] at hEq ⊢
  field_simp [hdx.ne', hdt.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [show 1 + j = j + 1 by omega,
    show 1 + (j - 1) = j by omega] at hEq ⊢
  linarith

lemma Ca_b0_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hDnode0 : co.D_node k 0 ≠ 0)
    (hEq : co.eps k 0 * ((radialExtend M x 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (radialExtend M x) 0
        - (co.Gam0 k 0 + co.H k 0 * radialExtend M x 0)
        - co.GamS k 0
        + (2 * co.D_half k 0 / dx) * (dxDiff dx (radialExtend M x) 0
            - (1 / co.D_node k 0) * ((radialExtend M x 0 - co.Cain (k + 1)) / p.Rd0))) :
    CaStepFun M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k) dx
      (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      x ⟨0, by omega⟩ = caRhs p co dx dt k old ⟨0, by omega⟩ := by
  rw [CaStepFun_left_formula]
  simp [caRhs, caDiagArr, caAdvArr, caDiffArr]
  simp only [dxDiff, caDiag] at hEq ⊢
  field_simp [hdx.ne', hdt.ne', hDnode0, p.hRd0.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [radialExtend_apply_lt (Mr := M) (x := x) (i := 0) (by omega),
    radialExtend_apply_lt (Mr := M) (x := x) (i := 1) (by omega)] at hEq ⊢
  have hz : (0 : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hz]
  linarith

lemma Ca_bM_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hDnodeM : co.D_node k M ≠ 0)
    (hEq : co.eps k M * ((radialExtend M x M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (radialExtend M x) (M - 1)
        - (co.Gam0 k M + co.H k M * radialExtend M x M)
        - co.GamS k M
        + (2 * co.D_half k (M - 1) / dx)
            * ((1 / co.D_node k M) * ((co.Caenv (k + 1) - radialExtend M x M) / RdM p)
              - dxDiff dx (radialExtend M x) (M - 1))) :
    CaStepFun M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k) dx
      (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      x ⟨M, by omega⟩ = caRhs p co dx dt k old ⟨M, by omega⟩ := by
  have h0M : M ≠ 0 := by omega
  rw [CaStepFun_right_formula hM]
  simp [caRhs, caDiagArr, caAdvArr, caDiffArr, h0M]
  simp only [dxDiff, caDiag] at hEq ⊢
  field_simp [hdx.ne', hdt.ne', hDnodeM, (RdM_pos p).ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [show 1 + (M - 1) = M by omega] at hEq ⊢
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)] at hEq
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)] at hEq
  linarith

lemma W_int_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hdx : 0 < dx) (hdt : 0 < dt) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M)
    (hEq : p.rho * (1 - co.eps k j) * ((radialExtend M x j - old j) / dt)
      = diffDiv dx (fun i => co.Dw k i) (radialExtend M x) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (radialExtend M x) j
        + co.Gam k j) :
    WStepFun M (wCoeffExt p co k) (wDiffExt co k) dx dt x ⟨j, by omega⟩
      = wRhs p co dt k old ⟨j, by omega⟩ := by
  have hj0 : j ≠ 0 := by omega
  have hjM' : j ≠ M := by omega
  have hjle : j ≤ M := by omega
  have hjm_lt : j - 1 < M := by omega
  simp [WStepFun, wRhs, wCoeffExt, wDiffExt, hj0, hjM', hjle, hjM, hjm_lt]
  unfold wDiffExt
  simp only [diffDiv, divX, DeltaX, dxDiff] at hEq ⊢
  simp only [if_pos hjM, if_pos hjm_lt]
  field_simp [hdx.ne', hdt.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [show 1 + j = j + 1 by omega,
    show 1 + (j - 1) = j by omega] at hEq ⊢
  repeat rw [← radialExtend_apply_lt (Mr := M) (x := x) (i := j) (by omega)]
  linarith

lemma W_b0_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hEq : p.rho * (1 - co.eps k 0) * ((radialExtend M x 0 - old 0) / dt)
      = (2 / dx) * co.Dw k 0 * dxDiff dx (radialExtend M x) 0 + co.Gam k 0) :
    WStepFun M (wCoeffExt p co k) (wDiffExt co k) dx dt x ⟨0, by omega⟩
      = wRhs p co dt k old ⟨0, by omega⟩ := by
  simp [WStepFun, wRhs, wCoeffExt, wDiffExt,
    (show 0 ≤ M by omega), (show 0 < M by omega)]
  simp only [dxDiff] at hEq ⊢
  field_simp [hdx.ne', hdt.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [radialExtend_apply_lt (Mr := M) (x := x) (i := 0) (by omega),
    radialExtend_apply_lt (Mr := M) (x := x) (i := 1) (by omega)] at hEq ⊢
  have hz : (0 : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hz]
  linarith

lemma W_bM_to_step_row {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hEq : p.rho * (1 - co.eps k M) * ((radialExtend M x M - old M) / dt)
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (radialExtend M x) (M - 1)
        + co.Gam k M) :
    WStepFun M (wCoeffExt p co k) (wDiffExt co k) dx dt x ⟨M, by omega⟩
      = wRhs p co dt k old ⟨M, by omega⟩ := by
  have h0M : M ≠ 0 := by omega
  simp [WStepFun, wRhs, wCoeffExt, wDiffExt, h0M,
    (show M ≤ M by omega), (show M - 1 < M by omega)]
  simp only [dxDiff] at hEq ⊢
  field_simp [hdx.ne', hdt.ne'] at hEq ⊢
  ring_nf at hEq ⊢
  simp only [show 1 + (M - 1) = M by omega] at hEq ⊢
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)] at hEq
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)] at hEq
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M) (by omega)]
  repeat rw [radialExtend_apply_lt (Mr := M) (x := x) (i := M - 1) (by omega)]
  linarith

lemma T_actual_to_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hint : ∀ j, 1 ≤ j → j < M →
      co.Cv k j * ((radialExtend M x j - old j) / dt)
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
            (radialExtend M x) j
          + radialExtend M x j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
          + diffDiv dx (fun i => co.Ke k i) (radialExtend M x) j
          + co.lam k j * co.dTGam k j * (radialExtend M x j - old j)
          + co.lam k j * co.Gam k j
          + co.lam k j * co.GamS k j)
    (hb0 : co.Cv k 0 * ((radialExtend M x 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (radialExtend M x) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (radialExtend M x) 0
            - (radialExtend M x 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * co.dTGam k 0 * (radialExtend M x 0 - old 0)
        + co.lam k 0 * co.Gam k 0
        + co.lam k 0 * co.GamS k 0)
    (hbM : co.Cv k M * ((radialExtend M x M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (radialExtend M x) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - radialExtend M x M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (radialExtend M x) (M - 1))
        + co.lam k M * co.dTGam k M * (radialExtend M x M - old M)
        + co.lam k M * co.Gam k M
        + co.lam k M * co.GamS k M) :
    TStepLin M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) (ne_of_gt hdx) x
      = tRhs p co dx dt k old := by
  funext i
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi]
    simpa [TStepLin] using T_b0_to_step_row hM hdx hdt hb0
  · by_cases hiM : (i : ℕ) = M
    · have hi : i = ⟨M, by omega⟩ := Fin.ext hiM
      rw [hi]
      simpa [TStepLin] using T_bM_to_step_row hM hdx hdt hbM
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hiMlt : (i : ℕ) < M := by omega
      have h := T_int_to_step_row (p := p) (co := co) (dx := dx) (dt := dt)
        (k := k) (x := x) (old := old) hdx hdt hi1 hiMlt
        (hint (i : ℕ) hi1 hiMlt)
      simpa [TStepLin] using h

lemma Ca_actual_to_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hDnode0 : co.D_node k 0 ≠ 0) (hDnodeM : co.D_node k M ≠ 0)
    (hint : ∀ j, 1 ≤ j → j < M →
      co.eps k j * ((radialExtend M x j - old j) / dt)
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (radialExtend M x) j
          + radialExtend M x j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx (fun i => co.D_half k i) (radialExtend M x) j
          - divX dx (fun i => co.D_half k i) j * DeltaX dx (radialExtend M x) j
          - (co.Gam0 k j + co.H k j * radialExtend M x j)
          - co.GamS k j)
    (hb0 : co.eps k 0 * ((radialExtend M x 0 - old 0) / dt)
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (radialExtend M x) 0
        - (co.Gam0 k 0 + co.H k 0 * radialExtend M x 0)
        - co.GamS k 0
        + (2 * co.D_half k 0 / dx) * (dxDiff dx (radialExtend M x) 0
            - (1 / co.D_node k 0) * ((radialExtend M x 0 - co.Cain (k + 1)) / p.Rd0)))
    (hbM : co.eps k M * ((radialExtend M x M - old M) / dt)
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (radialExtend M x) (M - 1)
        - (co.Gam0 k M + co.H k M * radialExtend M x M)
        - co.GamS k M
        + (2 * co.D_half k (M - 1) / dx)
            * ((1 / co.D_node k M) * ((co.Caenv (k + 1) - radialExtend M x M) / RdM p)
              - dxDiff dx (radialExtend M x) (M - 1))) :
    CaStepLin M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k) dx
      (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      (ne_of_gt hdx) x = caRhs p co dx dt k old := by
  funext i
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi]
    simpa [CaStepLin] using Ca_b0_to_step_row hM hdx hdt hDnode0 hb0
  · by_cases hiM : (i : ℕ) = M
    · have hi : i = ⟨M, by omega⟩ := Fin.ext hiM
      rw [hi]
      simpa [CaStepLin] using Ca_bM_to_step_row hM hdx hdt hDnodeM hbM
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hiMlt : (i : ℕ) < M := by omega
      have h := Ca_int_to_step_row (p := p) (co := co) (dx := dx) (dt := dt)
        (k := k) (x := x) (old := old) hdx hdt hi1 hiMlt
        (hint (i : ℕ) hi1 hiMlt)
      simpa [CaStepLin] using h

lemma W_actual_to_step {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {x : Fin (M + 1) → ℝ} {old : Grid}
    (hM : 1 ≤ M) (hdx : 0 < dx) (hdt : 0 < dt)
    (hint : ∀ j, 1 ≤ j → j < M →
      p.rho * (1 - co.eps k j) * ((radialExtend M x j - old j) / dt)
        = diffDiv dx (fun i => co.Dw k i) (radialExtend M x) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (radialExtend M x) j
          + co.Gam k j)
    (hb0 : p.rho * (1 - co.eps k 0) * ((radialExtend M x 0 - old 0) / dt)
      = (2 / dx) * co.Dw k 0 * dxDiff dx (radialExtend M x) 0 + co.Gam k 0)
    (hbM : p.rho * (1 - co.eps k M) * ((radialExtend M x M - old M) / dt)
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (radialExtend M x) (M - 1)
        + co.Gam k M) :
    WStepLin M (wCoeffExt p co k) (wDiffExt co k) dx dt (ne_of_gt hdx) x
      = wRhs p co dt k old := by
  funext i
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi]
    simpa [WStepLin] using W_b0_to_step_row hM hdx hdt hb0
  · by_cases hiM : (i : ℕ) = M
    · have hi : i = ⟨M, by omega⟩ := Fin.ext hiM
      rw [hi]
      simpa [WStepLin] using W_bM_to_step_row hM hdx hdt hbM
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hiMlt : (i : ℕ) < M := by omega
      have h := W_int_to_step_row (p := p) (co := co) (dx := dx) (dt := dt)
        (k := k) (x := x) (old := old) hdx hdt hi1 hiMlt
        (hint (i : ℕ) hi1 hiMlt)
      simpa [WStepLin] using h

lemma T_step_eq_tNext {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co)
    {T Ca W : ℕ → Grid}
    (hscheme : CoupledScheme p M N dx dt co T Ca W)
    {k : ℕ} (hk : k < N) :
    ∀ j, j ≤ M → T (k + 1) j = tNext hc k (T k) j := by
  have hMpos : 0 < M := by have := hc.hM; omega
  let x : Fin (M + 1) → ℝ := fun i => T (k + 1) (i : ℕ)
  let old : Grid := T k
  have hrow : TStepLin M (tDiagArr co dt k) (tAdvArr p co k) (tDiffArr co k)
      dx (2 / (dx * p.Rt0)) (2 / (dx * RtM p)) (ne_of_gt hc.hdx) x
      = tRhs p co dx dt k old := by
    apply T_actual_to_step hc.hM hc.hdx hc.hdt
    · intro j hj1 hjM
      have h := hscheme.T_int k j hk hj1 (by omega)
      have hVj : radialExtend M x j = T (k + 1) j := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : j < M + 1)
      have hV1 : radialExtend M x (j + 1) = T (k + 1) (j + 1) := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : j + 1 < M + 1)
      have hVm : radialExtend M x (j - 1) = T (k + 1) (j - 1) := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : j - 1 < M + 1)
      simp only [dtDiff, dxDiff, fluxDiv, divX, diffDiv, avg] at h ⊢
      simp only [Nat.sub_add_cancel hj1] at h ⊢
      simp only [hVj, hV1, hVm] at h ⊢
      simpa [x, old] using h
    · have h := hscheme.T_b0 k hk
      have hV0 : radialExtend M x 0 = T (k + 1) 0 := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : 0 < M + 1)
      have hV1 : radialExtend M x 1 = T (k + 1) 1 := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : 1 < M + 1)
      simp only [dtDiff, dxDiff] at h ⊢
      simp only [hV0, hV1] at h ⊢
      simpa [x, old] using h
    · have h := hscheme.T_bM k hk
      have hVM : radialExtend M x M = T (k + 1) M := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : M < M + 1)
      have hVMm : radialExtend M x (M - 1) = T (k + 1) (M - 1) := by
        simpa [x] using radialExtend_finGrid M (T (k + 1)) (by omega : M - 1 < M + 1)
      simp only [dtDiff, dxDiff] at h ⊢
      simp only [Nat.sub_add_cancel hc.hM] at h ⊢
      simp only [hVM, hVMm] at h ⊢
      simpa [x, old] using h
  let xN : Fin (M + 1) → ℝ := Classical.choose
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hxN := Classical.choose_spec
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hxEq : x = xN := by
    apply TStepLin_injective (d := tDiagArr co dt k) (b := tAdvArr p co k)
      (K := tDiffArr co k) (r0 := 2 / (dx * p.Rt0)) (rM := 2 / (dx * RtM p))
      hc.hM hc.hdx
    · intro j hj
      simpa [tDiagArr] using hc.hTdiag k j hk hj
    · intro i hi
      simpa [tAdvArr, tDiffArr] using hc.hTpeclet k i hk hi
    · exact div_nonneg (by norm_num) (mul_pos hc.hdx p.hRt0).le
    · exact div_nonneg (by norm_num) (mul_pos hc.hdx (RtM_pos p)).le
    · rw [hrow, hxN]
  intro j hj
  have hval := congrFun hxEq ⟨j, by omega⟩
  simp [tNext, hk, xN, old, radialExtend, x, hj] at hval ⊢
  exact hval

lemma Ca_step_eq_tNext {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co)
    {T Ca W : ℕ → Grid}
    (hscheme : CoupledScheme p M N dx dt co T Ca W)
    {k : ℕ} (hk : k < N) :
    ∀ j, j ≤ M → Ca (k + 1) j = caNext hc k (Ca k) j := by
  have hMpos : 0 < M := by have := hc.hM; omega
  have hpred : M - 1 < M := by omega
  let x : Fin (M + 1) → ℝ := fun i => Ca (k + 1) (i : ℕ)
  let old : Grid := Ca k
  have hrow : CaStepLin M (caDiagArr co dt k) (caAdvArr co k) (caDiffArr co k) dx
      (2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      (ne_of_gt hc.hdx) x = caRhs p co dx dt k old := by
    apply Ca_actual_to_step hc.hM hc.hdx hc.hdt (hc.hDnode0 k hk).ne' (hc.hDnodeM k hk).ne'
    · intro j hj1 hjM
      have h := hscheme.Ca_int k j hk hj1 (by omega)
      have hVj : radialExtend M x j = Ca (k + 1) j := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : j < M + 1)
      have hV1 : radialExtend M x (j + 1) = Ca (k + 1) (j + 1) := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : j + 1 < M + 1)
      have hVm : radialExtend M x (j - 1) = Ca (k + 1) (j - 1) := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : j - 1 < M + 1)
      simp only [dtDiff, dxDiff, fluxDiv, divX, diffDiv, DeltaX, avg] at h ⊢
      simp only [Nat.sub_add_cancel hj1] at h ⊢
      simp only [hVj, hV1, hVm] at h ⊢
      simpa [x, old] using h
    · have h := hscheme.Ca_b0 k hk
      have hV0 : radialExtend M x 0 = Ca (k + 1) 0 := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : 0 < M + 1)
      have hV1 : radialExtend M x 1 = Ca (k + 1) 1 := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : 1 < M + 1)
      simp only [dtDiff, dxDiff] at h ⊢
      simp only [hV0, hV1] at h ⊢
      simpa [x, old] using h
    · have h := hscheme.Ca_bM k hk
      have hVM : radialExtend M x M = Ca (k + 1) M := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : M < M + 1)
      have hVMm : radialExtend M x (M - 1) = Ca (k + 1) (M - 1) := by
        simpa [x] using radialExtend_finGrid M (Ca (k + 1)) (by omega : M - 1 < M + 1)
      simp only [dtDiff, dxDiff] at h ⊢
      simp only [Nat.sub_add_cancel hc.hM] at h ⊢
      simp only [hVM, hVMm] at h ⊢
      simpa [x, old] using h
  let xN : Fin (M + 1) → ℝ := Classical.choose
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hxN := Classical.choose_spec
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hxEq : x = xN := by
    apply CaStepLin_injective (d := caDiagArr co dt k) (c := caAdvArr co k)
      (D := caDiffArr co k) (r0 := 2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (rM := 2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      hc.hM hc.hdx
    · intro j hj
      simpa [caDiagArr] using hc.hCadiag k j hk hj
    · intro i hi
      simpa [caAdvArr, caDiffArr] using hc.hCapeclet k i hk hi
    · have hD0 : 0 ≤ co.D_half k 0 :=
        le_trans (mul_nonneg (abs_nonneg _) hc.hdx.le) (hc.hCapeclet k 0 hk hMpos)
      exact div_nonneg (mul_nonneg (by norm_num) hD0)
        (mul_pos (mul_pos hc.hdx (hc.hDnode0 k hk)) p.hRd0).le
    · have hDm : 0 ≤ co.D_half k (M - 1) :=
        le_trans (mul_nonneg (abs_nonneg _) hc.hdx.le) (hc.hCapeclet k (M - 1) hk hpred)
      exact div_nonneg (mul_nonneg (by norm_num) hDm)
        (mul_pos (mul_pos hc.hdx (hc.hDnodeM k hk)) (RdM_pos p)).le
    · rw [hrow, hxN]
  intro j hj
  have hval := congrFun hxEq ⟨j, by omega⟩
  simp [caNext, hk, xN, old, radialExtend, x, hj] at hval ⊢
  exact hval

lemma W_step_eq_tNext {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co)
    {T Ca W : ℕ → Grid}
    (hscheme : CoupledScheme p M N dx dt co T Ca W)
    {k : ℕ} (hk : k < N) :
    ∀ j, j ≤ M → W (k + 1) j = wNext hc k (W k) j := by
  have hMpos : 0 < M := by have := hc.hM; omega
  let x : Fin (M + 1) → ℝ := fun i => W (k + 1) (i : ℕ)
  let old : Grid := W k
  have hrow : WStepLin M (wCoeffExt p co k) (wDiffExt co k) dx dt (ne_of_gt hc.hdx) x
      = wRhs p co dt k old := by
    apply W_actual_to_step hc.hM hc.hdx hc.hdt
    · intro j hj1 hjM
      have h := hscheme.W_int k j hk hj1 (by omega)
      have hVj : radialExtend M x j = W (k + 1) j := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : j < M + 1)
      have hV1 : radialExtend M x (j + 1) = W (k + 1) (j + 1) := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : j + 1 < M + 1)
      have hVm : radialExtend M x (j - 1) = W (k + 1) (j - 1) := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : j - 1 < M + 1)
      simp only [dtDiff, dxDiff, divX, diffDiv, DeltaX, avg] at h ⊢
      simp only [Nat.sub_add_cancel hj1] at h ⊢
      simp only [hVj, hV1, hVm] at h ⊢
      simpa [x, old] using h
    · have h := hscheme.W_b0 k hk
      have hV0 : radialExtend M x 0 = W (k + 1) 0 := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : 0 < M + 1)
      have hV1 : radialExtend M x 1 = W (k + 1) 1 := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : 1 < M + 1)
      simp only [dtDiff, dxDiff] at h ⊢
      simp only [hV0, hV1] at h ⊢
      simpa [x, old] using h
    · have h := hscheme.W_bM k hk
      have hVM : radialExtend M x M = W (k + 1) M := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : M < M + 1)
      have hVMm : radialExtend M x (M - 1) = W (k + 1) (M - 1) := by
        simpa [x] using radialExtend_finGrid M (W (k + 1)) (by omega : M - 1 < M + 1)
      simp only [dtDiff, dxDiff] at h ⊢
      simp only [Nat.sub_add_cancel hc.hM] at h ⊢
      simp only [hVM, hVMm] at h ⊢
      simpa [x, old] using h
  let xN : Fin (M + 1) → ℝ := Classical.choose
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hxN := Classical.choose_spec
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old)
  have hxEq : x = xN := by
    have ha : ∀ j, 0 < wCoeffExt p co k j := by
      intro j
      by_cases hj : j ≤ M
      · simpa [wCoeffExt, hj] using hc.hWcoeff k j hk hj
      · simp [wCoeffExt, hj]
    have hK : ∀ i, 0 ≤ wDiffExt co k i := by
      intro i
      by_cases hi : i < M
      · simpa [wDiffExt, hi] using hc.hDw k i hk hi
      · simp [wDiffExt, hi]
    exact WStepLin_injective hc.hM hc.hdx hc.hdt ha hK (by rw [hrow, hxN])
  intro j hj
  have hval := congrFun hxEq ⟨j, by omega⟩
  simp [wNext, hk, xN, old, radialExtend, x, hj] at hval ⊢
  exact hval

/-! ## Independence of a next layer from off-grid old values -/

lemma tRhs_congr_nodes {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {old1 old2 : Grid}
    (h : ∀ j, j ≤ M → old1 j = old2 j) :
    tRhs p co dx dt k old1 = tRhs p co dx dt k old2 := by
  funext i
  have hi : (i : ℕ) ≤ M := by omega
  simp [tRhs, h (i : ℕ) hi]

lemma caRhs_congr_nodes {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} {k : ℕ} {old1 old2 : Grid}
    (h : ∀ j, j ≤ M → old1 j = old2 j) :
    caRhs p co dx dt k old1 = caRhs p co dx dt k old2 := by
  funext i
  have hi : (i : ℕ) ≤ M := by omega
  simp [caRhs, h (i : ℕ) hi]

lemma wRhs_congr_nodes {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dt : ℝ} {k : ℕ} {old1 old2 : Grid}
    (h : ∀ j, j ≤ M → old1 j = old2 j) :
    wRhs p co dt k old1 = wRhs p co dt k old2 := by
  funext i
  have hi : (i : ℕ) ≤ M := by omega
  simp [wRhs, h (i : ℕ) hi]

lemma tNext_congr_nodes {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    {old1 old2 : Grid} (h : ∀ j, j ≤ M → old1 j = old2 j) :
    tNext hc k old1 = tNext hc k old2 := by
  have hrhs := tRhs_congr_nodes (p := p) (co := co) (dx := dx) (dt := dt)
    (k := k) (old1 := old1) (old2 := old2) h
  let x1 : Fin (M + 1) → ℝ := Classical.choose
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old1)
  let x2 : Fin (M + 1) → ℝ := Classical.choose
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old2)
  have hx1 := Classical.choose_spec
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old1)
  have hx2 := Classical.choose_spec
    (TStep_actual_exists (dx := dx) (dt := dt) hc hk old2)
  have hx12 : x1 = x2 := by
    apply TStepLin_injective (d := tDiagArr co dt k) (b := tAdvArr p co k)
      (K := tDiffArr co k) (r0 := 2 / (dx * p.Rt0)) (rM := 2 / (dx * RtM p))
      hc.hM hc.hdx
    · intro j hj
      simpa [tDiagArr] using hc.hTdiag k j hk hj
    · intro i hi
      simpa [tAdvArr, tDiffArr] using hc.hTpeclet k i hk hi
    · exact div_nonneg (by norm_num) (mul_pos hc.hdx p.hRt0).le
    · exact div_nonneg (by norm_num) (mul_pos hc.hdx (RtM_pos p)).le
    · rw [hx1, hx2, hrhs]
  have hnext1 : tNext hc k old1 = radialExtend M x1 := by
    simp [tNext, hk, x1]
  have hnext2 : tNext hc k old2 = radialExtend M x2 := by
    simp [tNext, hk, x2]
  rw [hnext1, hnext2, hx12]

lemma caNext_congr_nodes {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    {old1 old2 : Grid} (h : ∀ j, j ≤ M → old1 j = old2 j) :
    caNext hc k old1 = caNext hc k old2 := by
  have hMpos : 0 < M := by have := hc.hM; omega
  have hpred : M - 1 < M := by omega
  have hrhs := caRhs_congr_nodes (p := p) (co := co) (dx := dx) (dt := dt)
    (k := k) (old1 := old1) (old2 := old2) h
  let x1 : Fin (M + 1) → ℝ := Classical.choose
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old1)
  let x2 : Fin (M + 1) → ℝ := Classical.choose
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old2)
  have hx1 := Classical.choose_spec
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old1)
  have hx2 := Classical.choose_spec
    (CaStep_actual_exists (dx := dx) (dt := dt) hc hk old2)
  have hx12 : x1 = x2 := by
    apply CaStepLin_injective (d := caDiagArr co dt k) (c := caAdvArr co k)
      (D := caDiffArr co k) (r0 := 2 * co.D_half k 0 / (dx * co.D_node k 0 * p.Rd0))
      (rM := 2 * co.D_half k (M - 1) / (dx * co.D_node k M * RdM p))
      hc.hM hc.hdx
    · intro j hj
      simpa [caDiagArr] using hc.hCadiag k j hk hj
    · intro i hi
      simpa [caAdvArr, caDiffArr] using hc.hCapeclet k i hk hi
    · have hD0 : 0 ≤ co.D_half k 0 :=
        le_trans (mul_nonneg (abs_nonneg _) hc.hdx.le) (hc.hCapeclet k 0 hk hMpos)
      exact div_nonneg (mul_nonneg (by norm_num) hD0)
        (mul_pos (mul_pos hc.hdx (hc.hDnode0 k hk)) p.hRd0).le
    · have hDm : 0 ≤ co.D_half k (M - 1) :=
        le_trans (mul_nonneg (abs_nonneg _) hc.hdx.le) (hc.hCapeclet k (M - 1) hk hpred)
      exact div_nonneg (mul_nonneg (by norm_num) hDm)
        (mul_pos (mul_pos hc.hdx (hc.hDnodeM k hk)) (RdM_pos p)).le
    · rw [hx1, hx2, hrhs]
  have hnext1 : caNext hc k old1 = radialExtend M x1 := by
    simp [caNext, hk, x1]
  have hnext2 : caNext hc k old2 = radialExtend M x2 := by
    simp [caNext, hk, x2]
  rw [hnext1, hnext2, hx12]

lemma wNext_congr_nodes {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {dx dt : ℝ} (hc : CoupledStepConditions p dx dt co) {k : ℕ} (hk : k < N)
    {old1 old2 : Grid} (h : ∀ j, j ≤ M → old1 j = old2 j) :
    wNext hc k old1 = wNext hc k old2 := by
  have hrhs := wRhs_congr_nodes (p := p) (co := co) (dt := dt)
    (k := k) (old1 := old1) (old2 := old2) h
  let x1 : Fin (M + 1) → ℝ := Classical.choose
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old1)
  let x2 : Fin (M + 1) → ℝ := Classical.choose
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old2)
  have hx1 := Classical.choose_spec
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old1)
  have hx2 := Classical.choose_spec
    (WStep_actual_exists (dx := dx) (dt := dt) hc hk old2)
  have hx12 : x1 = x2 := by
    have ha : ∀ j, 0 < wCoeffExt p co k j := by
      intro j
      by_cases hj : j ≤ M
      · simpa [wCoeffExt, hj] using hc.hWcoeff k j hk hj
      · simp [wCoeffExt, hj]
    have hK : ∀ i, 0 ≤ wDiffExt co k i := by
      intro i
      by_cases hi : i < M
      · simpa [wDiffExt, hi] using hc.hDw k i hk hi
      · simp [wDiffExt, hi]
    exact WStepLin_injective hc.hM hc.hdx hc.hdt ha hK (by rw [hx1, hx2, hrhs])
  have hnext1 : wNext hc k old1 = radialExtend M x1 := by
    simp [wNext, hk, x1]
  have hnext2 : wNext hc k old2 = radialExtend M x2 := by
    simp [wNext, hk, x2]
  rw [hnext1, hnext2, hx12]

/-- Uniqueness, on all nodes `0..M` and all layers `0..N`, of the coupled
scheme under the explicit sufficient coefficient conditions. -/
theorem coupledScheme_unique_on_of_conditions {M N : ℕ} {p : Params}
    {co : DiscCoeffs M N} {dx dt : ℝ} {T0 Ca0 W0 : Grid}
    (hc : CoupledStepConditions p dx dt co)
    {T1 Ca1 W1 T2 Ca2 W2 : ℕ → Grid}
    (h1 : CoupledScheme p M N dx dt co T1 Ca1 W1)
    (h2 : CoupledScheme p M N dx dt co T2 Ca2 W2)
    (hi1 : CoupledInitial M T1 Ca1 W1 T0 Ca0 W0)
    (hi2 : CoupledInitial M T2 Ca2 W2 T0 Ca0 W0) :
    ∀ k, k ≤ N → ∀ j, j ≤ M →
      T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j := by
  intro k
  induction k with
  | zero =>
    intro hk j hj
    have ht1 := hi1.T0_eq j hj
    have ht2 := hi2.T0_eq j hj
    have hc1 := hi1.Ca0_eq j hj
    have hc2 := hi2.Ca0_eq j hj
    have hw1 := hi1.W0_eq j hj
    have hw2 := hi2.W0_eq j hj
    exact ⟨ht1.trans ht2.symm, hc1.trans hc2.symm, hw1.trans hw2.symm⟩
  | succ k ih =>
    intro hk j hj
    have hkN : k < N := by omega
    have ihk := ih (by omega)
    have hTprev : ∀ t, t ≤ M → T1 k t = T2 k t := fun t ht => (ihk t ht).1
    have hCprev : ∀ t, t ≤ M → Ca1 k t = Ca2 k t := fun t ht => (ihk t ht).2.1
    have hWprev : ∀ t, t ≤ M → W1 k t = W2 k t := fun t ht => (ihk t ht).2.2
    have hT1next := T_step_eq_tNext hc h1 hkN j hj
    have hT2next := T_step_eq_tNext hc h2 hkN j hj
    have hTc := tNext_congr_nodes hc hkN hTprev
    have hC1next := Ca_step_eq_tNext hc h1 hkN j hj
    have hC2next := Ca_step_eq_tNext hc h2 hkN j hj
    have hCc := caNext_congr_nodes hc hkN hCprev
    have hW1next := W_step_eq_tNext hc h1 hkN j hj
    have hW2next := W_step_eq_tNext hc h2 hkN j hj
    have hWc := wNext_congr_nodes hc hkN hWprev
    refine ⟨?_, ?_, ?_⟩
    · rw [hT1next, hT2next]
      exact congrFun hTc j
    · rw [hC1next, hC2next]
      exact congrFun hCc j
    · rw [hW1next, hW2next]
      exact congrFun hWc j

/-- Combined conditional G1 statement: existence and node-wise uniqueness
of the coupled scheme under `CoupledStepConditions`. -/
theorem coupledScheme_exists_and_unique_of_conditions {M N : ℕ} {p : Params}
    {co : DiscCoeffs M N} {dx dt : ℝ} {T0 Ca0 W0 : Grid}
    (hc : CoupledStepConditions p dx dt co) :
    (∃ T Ca W, CoupledScheme p M N dx dt co T Ca W ∧
        CoupledInitial M T Ca W T0 Ca0 W0) ∧
      ∀ T1 Ca1 W1 T2 Ca2 W2,
        CoupledScheme p M N dx dt co T1 Ca1 W1 →
        CoupledScheme p M N dx dt co T2 Ca2 W2 →
        CoupledInitial M T1 Ca1 W1 T0 Ca0 W0 →
        CoupledInitial M T2 Ca2 W2 T0 Ca0 W0 →
        ∀ k, k ≤ N → ∀ j, j ≤ M →
          T1 k j = T2 k j ∧ Ca1 k j = Ca2 k j ∧ W1 k j = W2 k j := by
  refine ⟨coupledScheme_exists_of_conditions hc, ?_⟩
  intro T1 Ca1 W1 T2 Ca2 W2 h1 h2 hi1 hi2
  exact coupledScheme_unique_on_of_conditions hc h1 h2 hi1 hi2

end FVM
