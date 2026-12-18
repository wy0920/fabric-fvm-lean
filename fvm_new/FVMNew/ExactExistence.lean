import FVMNew.ExactInterior
import FVMNew.BridgeG2Family

/-!
# Any chosen exact arrays extend to an `ExactInteriorData`

The residual arrays `R1,R2,R3` in `ExactInteriorData` are free fields.  Given
`2 ≤ M`, arbitrary exact arrays `Tex,Caex,Wex,CvE,...` can be completed to an
`ExactInteriorData` by defining `R1,R2,R3` as the corresponding residuals
(with boundary values at `j=0,M` and zero off the stencil).

This records that the `hfam` field of `SampledG2Family` is not an additional
existence assumption on the exact arrays: the actual content is in the
residual bounds (e.g. `hR1b,hR2b,hR3b,hD2b`) and the sampling
identifications.
-/

namespace FVMNew

open FVM

noncomputable def exactR1 (p : Params) {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    (k : ℕ) (Tex Caex Wex : ℕ → ℕ → ℝ) (CvE epsHE uE KeE GamE dTGamE HE GamSExact : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  if j = 0 then
    CvE 0 * dtDiff dt Tex k 0
      - (exactA p epsHE uE 0 * dxDiff dx (Tex (k + 1)) 0
        + (2 / dx) * (KeE 0 * dxDiff dx (Tex (k + 1)) 0
            - (Tex (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * exactGamCE GamE dTGamE HE Tex Caex k 0
        + co.lam k 0 * GamSExact 0)
  else if j = M then
    CvE M * dtDiff dt Tex k M
      - (exactA p epsHE uE (M - 1) * dxDiff dx (Tex (k + 1)) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - Tex (k + 1) M) / RtM p
            - KeE (M - 1) * dxDiff dx (Tex (k + 1)) (M - 1))
        + co.lam k M * exactGamCE GamE dTGamE HE Tex Caex k M
        + co.lam k M * GamSExact M)
  else
    CvE j * dtDiff dt Tex k j
      - (fluxDiv dx (exactA p epsHE uE) (Tex (k + 1)) j
        + Tex (k + 1) j * divX dx (fun i => epsHE i * uE i * p.Cva) j
        + diffDiv dx KeE (Tex (k + 1)) j
        + co.lam k j * exactGamCE GamE dTGamE HE Tex Caex k j
        + co.lam k j * GamSExact j)

noncomputable def exactR2 (p : Params) {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    (k : ℕ) (Tex Caex Wex : ℕ → ℕ → ℝ) (epsE epsHE uE DHalfE DnodeE GamE dTGamE HE GamSExact : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  if j = 0 then
    epsE 0 * dtDiff dt Caex k 0
      - (exactB epsHE uE 0 * dxDiff dx (Caex (k + 1)) 0
        - exactGamCE GamE dTGamE HE Tex Caex k 0
        - GamSExact 0
        + (2 / dx) * (DnodeE 0 * dxDiff dx (Caex (k + 1)) 0
            - (Caex (k + 1) 0 - co.Cain (k + 1)) / p.Rd0))
  else if j = M then
    epsE M * dtDiff dt Caex k M
      - (exactB epsHE uE (M - 1) * dxDiff dx (Caex (k + 1)) (M - 1)
        - exactGamCE GamE dTGamE HE Tex Caex k M
        - GamSExact M
        + (2 / dx) * ((co.Caenv (k + 1) - Caex (k + 1) M) / RdM p
            - DnodeE M * dxDiff dx (Caex (k + 1)) (M - 1)))
  else
    epsE j * dtDiff dt Caex k j
      - (fluxDiv dx (exactB epsHE uE) (Caex (k + 1)) j
        + Caex (k + 1) j * divX dx (fun i => epsHE i * uE i) j
        + diffDiv dx DHalfE (Caex (k + 1)) j
        - divX dx DHalfE j * DeltaX dx (Caex (k + 1)) j
        - exactGamCE GamE dTGamE HE Tex Caex k j
        - GamSExact j)

noncomputable def exactR3 (p : Params) {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    (k : ℕ) (Tex Caex Wex : ℕ → ℕ → ℝ) (epsE DwE GamE dTGamE HE : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then
    p.rho * (1 - epsE 0) * dtDiff dt Wex k 0
      - ((2 / dx) * DwE 0 * dxDiff dx (Wex (k + 1)) 0
        + exactGamCE GamE dTGamE HE Tex Caex k 0)
  else if j = M then
    p.rho * (1 - epsE M) * dtDiff dt Wex k M
      - (-(2 / dx) * DwE (M - 1) * dxDiff dx (Wex (k + 1)) (M - 1)
        + exactGamCE GamE dTGamE HE Tex Caex k M)
  else
    p.rho * (1 - epsE j) * dtDiff dt Wex k j
      - (diffDiv dx DwE (Wex (k + 1)) j
        - divX dx DwE j * DeltaX dx (Wex (k + 1)) j
        + exactGamCE GamE dTGamE HE Tex Caex k j)

theorem exists_exactInteriorData
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} (k : ℕ) (hM1 : 1 ≤ M)
    (Tex Caex Wex : ℕ → ℕ → ℝ)
    (CvE epsE epsHE uE KeE DHalfE DwE GamE dTGamE HE GamSExact DnodeE : ℕ → ℝ) :
    ∃ h : ExactInteriorData p M N dx dt co k,
      h.Tex = Tex ∧ h.Caex = Caex ∧ h.Wex = Wex ∧ h.CvE = CvE ∧ h.epsE = epsE ∧
      h.epsHE = epsHE ∧ h.uE = uE ∧ h.KeE = KeE ∧ h.DHalfE = DHalfE ∧ h.DwE = DwE ∧
      h.GamE = GamE ∧ h.dTGamE = dTGamE ∧ h.HE = HE ∧ h.GamSExact = GamSExact ∧
      h.DnodeE = DnodeE := by
  let R1 := exactR1 (M := M) (N := N) (dx := dx) (dt := dt) (co := co) p k
    Tex Caex Wex CvE epsHE uE KeE GamE dTGamE HE GamSExact
  let R2 := exactR2 (M := M) (N := N) (dx := dx) (dt := dt) (co := co) p k
    Tex Caex Wex epsE epsHE uE DHalfE DnodeE GamE dTGamE HE GamSExact
  let R3 := exactR3 (M := M) (N := N) (dx := dx) (dt := dt) (co := co) p k
    Tex Caex Wex epsE DwE GamE dTGamE HE
  refine ⟨{
    Tex := Tex, Caex := Caex, Wex := Wex,
    CvE := CvE, epsE := epsE, epsHE := epsHE, uE := uE, KeE := KeE,
    DHalfE := DHalfE, DwE := DwE, GamE := GamE, dTGamE := dTGamE,
    HE := HE, GamSExact := GamSExact, DnodeE := DnodeE,
    R1 := R1, R2 := R2, R3 := R3,
    hT := by
      intro j h1 hj
      have h0 : j ≠ 0 := by omega
      have hM : j ≠ M := by omega
      simp only [R1, exactR1, h0, hM, if_false, if_true]
      ring
    hC := by
      intro j h1 hj
      have h0 : j ≠ 0 := by omega
      have hM : j ≠ M := by omega
      simp only [R2, exactR2, h0, hM, if_false, if_true]
      ring
    hW := by
      intro j h1 hj
      have h0 : j ≠ 0 := by omega
      have hM : j ≠ M := by omega
      simp only [R3, exactR3, h0, hM, if_false, if_true]
      ring
    hTb0 := by
      simp only [R1, exactR1, if_true]
      ring
    hTbM := by
      have hM0 : M ≠ 0 := by omega
      simp only [R1, exactR1, hM0, if_false, if_true]
      ring
    hCab0 := by
      simp only [R2, exactR2, if_true]
      ring
    hCabM := by
      have hM0 : M ≠ 0 := by omega
      simp only [R2, exactR2, hM0, if_false, if_true]
      ring
    hWb0 := by
      simp only [R3, exactR3, if_true]
      ring
    hWbM := by
      have hM0 : M ≠ 0 := by omega
      simp only [R3, exactR3, hM0, if_false, if_true]
      ring
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Any `SampledG2` interface (plus `2 ≤ M`, `D2 ≠ 0`, nonnegative `cᵢ` and
chosen common arrays) can be completed to a `SampledG2Family` by
`exists_exactInteriorData`, choosing `CvE := sampledCv` and
`epsE := sampledEps`. -/
theorem SampledG2Family.exists_of_sampledG2
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2 : ℝ}
    (G2 : SampledG2 p M N dx dt co CminT epsMinT vW AmaxT AmaxC)
    (hM2 : 2 ≤ M) (hD2nz : D2 ≠ 0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (Tex Caex Wex : ℕ → ℕ → ℝ) :
    ∃ F : SampledG2Family p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3
        D2 Tex Caex Wex,
      F.toG2 = G2 ∧ F.hM2 = hM2 ∧ F.hD2nz = hD2nz ∧
      F.hc1 = hc1 ∧ F.hc2 = hc2 ∧ F.hc3 = hc3 := by
  have hspec : ∀ k, ∃ h : ExactInteriorData p M N dx dt co k,
      h.Tex = Tex ∧ h.Caex = Caex ∧ h.Wex = Wex ∧
      h.CvE = (fun j => sampledCv p G2.Wtot dx dt k j) ∧
      h.epsE = (fun j => sampledEps p G2.Wtilde dx dt k j) := by
    intro k
    obtain ⟨h, hT, hC, hW, hCv, hEp, _⟩ :=
      exists_exactInteriorData (p := p) (M := M) (N := N) (dx := dx) (dt := dt)
        (co := co) k (by omega) Tex Caex Wex
        (fun j => sampledCv p G2.Wtot dx dt k j)
        (fun j => sampledEps p G2.Wtilde dx dt k j)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0)
    exact ⟨h, hT, hC, hW, hCv, hEp⟩
  choose hfam hprop using hspec
  refine ⟨{
    toG2 := G2
    hM2 := hM2
    hD2nz := hD2nz
    hfam := hfam
    hTex := fun k => (hprop k).1
    hCaex := fun k => (hprop k).2.1
    hWex := fun k => (hprop k).2.2.1
    hfamCv := by
      intro k j
      rw [(hprop k).2.2.2.1]
    hfamEps := by
      intro k j
      rw [(hprop k).2.2.2.2]
    hc1 := hc1
    hc2 := hc2
    hc3 := hc3
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FVMNew
