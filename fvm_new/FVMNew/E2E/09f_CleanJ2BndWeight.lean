import FVMNew.E2E.«09e_CleanJ2corr»

set_option maxHeartbeats 1000000

/-!
# Clean boundary weight-variation estimate for `J2`

The audited `bndWeightCoarse` had a factor `4 * mainRHS / dx^2` because it
bounded endpoint errors only by the global Sobolev estimate.  The paper's
Lemma 2 endpoint bound is instead `|e| <= delta * sqrt(dx)`.  Keeping that
`sqrt(dx)` factor cancels the `sqrt(2/dx)` from the time endpoint Sobolev
estimate after Young absorption.

This file first isolates the endpoint Young calculation and then applies it
to the four actual boundary weight terms in `bndWeightDiffBound`.  The current
version uses the already formalized `apriori_Linf_all` at layer `k+1` for the
small endpoint error; removing that remaining forward reference is a separate
step.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Generic endpoint weight-variation estimate with the `sqrt(dx)` endpoint
smallness retained. -/
theorem endpoint_weight_clean
    {A0 aT aC aW deltaA dx den eta NT NC NW vT vC vW : ℝ}
    (hA0 : 0 ≤ A0) (haT : 0 ≤ aT) (haC : 0 ≤ aC) (haW : 0 ≤ aW)
    (hdeltaA : 0 ≤ deltaA) (hdx : 0 < dx) (hden : 0 < den) (heta : 0 < eta)
    (hNT : 0 ≤ NT) (hNC : 0 ≤ NC) (hNW : 0 ≤ NW)
    (hvT : |vT| ≤ Real.sqrt (2 / dx) * Real.sqrt NT)
    (hvC : |vC| ≤ Real.sqrt (2 / dx) * Real.sqrt NC)
    (hvW : |vW| ≤ Real.sqrt (2 / dx) * Real.sqrt NW) :
    (A0 + aT * |vT| + aC * |vC| + aW * |vW|) * (deltaA ^ 2 * dx) / den
      ≤ eta * (NT + NC + NW)
        + (A0 * deltaA ^ 2 / den
            + deltaA ^ 4 * (aT ^ 2 + aC ^ 2 + aW ^ 2)
                / (2 * eta * den ^ 2)) * dx := by
  let s : ℝ := Real.sqrt (2 / dx)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 / dx := by
    dsimp only [s]
    exact Real.sq_sqrt (div_nonneg (by norm_num) hdx.le)
  have hterm : ∀ (c q N : ℝ), 0 ≤ c → 0 ≤ N →
      |q| ≤ s * Real.sqrt N →
      c * |q| * (deltaA ^ 2 * dx) / den
        ≤ eta * N
          + (deltaA ^ 4 * c ^ 2 / (2 * eta * den ^ 2)) * dx := by
    intro c q N hc hN hq
    let B : ℝ := c * (deltaA ^ 2 * dx) / den * s
    have hcD : 0 ≤ c * (deltaA ^ 2 * dx) / den := by
      apply div_nonneg
      · exact mul_nonneg hc (mul_nonneg (sq_nonneg _) hdx.le)
      · exact hden.le
    have hB : 0 ≤ B := mul_nonneg hcD hs
    have h1 : c * |q| * (deltaA ^ 2 * dx) / den
        ≤ B * Real.sqrt N := by
      calc c * |q| * (deltaA ^ 2 * dx) / den
          = (c * (deltaA ^ 2 * dx) / den) * |q| := by ring
        _ ≤ (c * (deltaA ^ 2 * dx) / den) * (s * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left hq hcD
        _ = B * Real.sqrt N := by dsimp only [B]; ring
    have hy := young_abs_le (eps := eta) heta
      (a := Real.sqrt N) (b := B)
    have hy' : B * Real.sqrt N
        ≤ eta * N + B ^ 2 / (4 * eta) := by
      have hbT : |Real.sqrt N * B| = B * Real.sqrt N := by
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg N) hB)]
        ring
      have hNne : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
      have h := hy
      rw [hbT] at h
      simpa [hNne] using h
    have hB2 : B ^ 2 = (deltaA ^ 4 * c ^ 2 * 2 * dx) / den ^ 2 := by
      dsimp only [B]
      rw [show (c * (deltaA ^ 2 * dx) / den * s) ^ 2
          = (c * (deltaA ^ 2 * dx) / den) ^ 2 * s ^ 2 by ring]
      rw [hs2]
      field_simp [hden.ne', hdx.ne']
    calc c * |q| * (deltaA ^ 2 * dx) / den
        ≤ B * Real.sqrt N := h1
      _ ≤ eta * N + B ^ 2 / (4 * eta) := hy'
      _ = eta * N
            + (deltaA ^ 4 * c ^ 2 / (2 * eta * den ^ 2)) * dx := by
          rw [hB2]
          field_simp [heta.ne', hden.ne']
          ring
  have hT := hterm aT vT NT haT hNT hvT
  have hC := hterm aC vC NC haC hNC hvC
  have hW := hterm aW vW NW haW hNW hvW
  have hA0term : A0 * (deltaA ^ 2 * dx) / den
      = (A0 * deltaA ^ 2 / den) * dx := by ring
  have hnonneg : 0 ≤ A0 + aT * |vT| + aC * |vC| + aW * |vW| := by
    have := abs_nonneg vT; have := abs_nonneg vC; have := abs_nonneg vW
    positivity
  have hsum := add_le_add (add_le_add hT hC) hW
  have hsum' : aT * |vT| * (deltaA ^ 2 * dx) / den
        + aC * |vC| * (deltaA ^ 2 * dx) / den
        + aW * |vW| * (deltaA ^ 2 * dx) / den
      ≤ eta * (NT + NC + NW)
        + (deltaA ^ 4 * (aT ^ 2 + aC ^ 2 + aW ^ 2)
            / (2 * eta * den ^ 2)) * dx := by
    refine hsum.trans (le_of_eq ?_)
    ring
  calc (A0 + aT * |vT| + aC * |vC| + aW * |vW|) * (deltaA ^ 2 * dx) / den
      = A0 * (deltaA ^ 2 * dx) / den
        + (aT * |vT| * (deltaA ^ 2 * dx) / den
          + aC * |vC| * (deltaA ^ 2 * dx) / den
          + aW * |vW| * (deltaA ^ 2 * dx) / den) := by ring
    _ ≤ (A0 * deltaA ^ 2 / den) * dx
        + (eta * (NT + NC + NW)
          + (deltaA ^ 4 * (aT ^ 2 + aC ^ 2 + aW ^ 2)
              / (2 * eta * den ^ 2)) * dx) := by
        rw [hA0term]
        linarith [hsum']
    _ = eta * (NT + NC + NW)
        + (A0 * deltaA ^ 2 / den
            + deltaA ^ 4 * (aT ^ 2 + aC ^ 2 + aW ^ 2)
                / (2 * eta * den ^ 2)) * dx := by ring

/-- **Clean boundary weight-variation bound for `J2`.**  The endpoint error
smallness `|e| ≤ delta * sqrt(dx)` from `apriori_Linf_all` cancels the
`sqrt(2/dx)` endpoint time-difference bound.  The resulting right side has
only `eta * Tdiss` and an explicit `C * dx` remainder; in particular there is
no `1/dx²` in the constant.

This version still obtains the endpoint smallness from `MainH1Bound ... (k+1)`;
the forward reference is confined to this call and is recorded in the status
ledger. -/
theorem bndWeightDiffBound_le_clean (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      bndWeightDiffBound hyp ex S reg k / m.dt
        ≤ η * Tdiss m ex S k + C * m.dx := by
  let δA : ℝ := deltaA m pm hyp
  let D : ℝ := δA * Real.sqrt m.dx
  let NT : ℝ := normL2Sq m (dtErrT m ex S k)
  let NC : ℝ := normL2Sq m (dtErrCa m ex S k)
  let NW : ℝ := normL2Sq m (dtErrW m ex S k)
  let dT : ℝ := hyp.lamMin * (1 - pm.eps0)
  let dC : ℝ := 1 - pm.eps0
  let A0T : ℝ := hyp.Cg3 * (reg.ETt + reg.ECat) / dT
    + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
        + hyp.lamMax * hyp.epsLip * reg.EWt) / dT ^ 2
  let aTT : ℝ := hyp.Cg3 / dT
  let aTW : ℝ := hyp.alphaTMax * hyp.lamMax * hyp.epsLip / dT ^ 2
  let A0C : ℝ := hyp.Cg3 * (reg.ETt + reg.ECat) / dC
    + hyp.alphaCaMax * hyp.epsLip * reg.EWt / dC ^ 2
  let aCT : ℝ := hyp.Cg3 / dC
  let aCW : ℝ := hyp.alphaCaMax * hyp.epsLip / dC ^ 2
  let denT0 : ℝ := 2 * pm.Rt0
  let denTM : ℝ := 2 * (pm.Rt1 + 1 / pm.ht)
  let denC0 : ℝ := 2 * pm.Rd0
  let denCM : ℝ := 2 * (pm.Rd1 + 1 / pm.hc)
  let e : ℝ := η / 4
  let CT0 : ℝ := A0T * δA ^ 2 / denT0
    + δA ^ 4 * (aTT ^ 2 + aTT ^ 2 + aTW ^ 2) / (2 * e * denT0 ^ 2)
  let CTM : ℝ := A0T * δA ^ 2 / denTM
    + δA ^ 4 * (aTT ^ 2 + aTT ^ 2 + aTW ^ 2) / (2 * e * denTM ^ 2)
  let CC0 : ℝ := A0C * δA ^ 2 / denC0
    + δA ^ 4 * (aCT ^ 2 + aCT ^ 2 + aCW ^ 2) / (2 * e * denC0 ^ 2)
  let CCM : ℝ := A0C * δA ^ 2 / denCM
    + δA ^ 4 * (aCT ^ 2 + aCT ^ 2 + aCW ^ 2) / (2 * e * denCM ^ 2)
  have hδA : 0 ≤ δA := (deltaA_pos m pm hyp).le
  have hD2 : D ^ 2 = δA ^ 2 * m.dx := by
    dsimp only [D]
    rw [mul_pow, Real.sq_sqrt m.dx_pos.le]
  have hTnn : 0 ≤ hyp.lamMin * (1 - pm.eps0) :=
    mul_nonneg hyp.lamMin_pos.le (sub_nonneg.mpr hyp.eps0_lt_one.le)
  have hCnn : 0 ≤ 1 - pm.eps0 := sub_nonneg.mpr hyp.eps0_lt_one.le
  have hdTpos : 0 < dT := by
    dsimp only [dT]
    exact mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
  have hdCpos : 0 < dC := by
    dsimp only [dC]
    exact sub_pos.mpr hyp.eps0_lt_one
  have hTmax : 0 ≤ hyp.alphaTMax :=
    le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
  have hepsMax : 0 ≤ hyp.epsMax :=
    le_trans hyp.epsMin_pos.le hyp.epsMin_le
  have hA0T : 0 ≤ A0T := by
    dsimp only [A0T, dT]
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hTnn
    · apply div_nonneg
      · apply mul_nonneg hTmax
        apply add_nonneg
        · exact mul_nonneg (by linarith [hepsMax]) hyp.lamLip_nonneg
        · exact mul_nonneg (mul_nonneg (le_trans hyp.lamMin_pos.le hyp.lamMin_le)
            hyp.epsLip_nonneg) reg.EWt_nonneg
      · positivity
  have haTT : 0 ≤ aTT := by
    dsimp only [aTT, dT]
    exact div_nonneg hyp.Cg3_nonneg hTnn
  have haTW : 0 ≤ aTW := by
    dsimp only [aTW, dT]
    exact div_nonneg (mul_nonneg (mul_nonneg hTmax
      (le_trans hyp.lamMin_pos.le hyp.lamMin_le)) hyp.epsLip_nonneg) (sq_nonneg dT)
  have hA0C : 0 ≤ A0C := by
    dsimp only [A0C, dC]
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hCnn
    · exact div_nonneg (mul_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg)
        reg.EWt_nonneg) (sq_nonneg dC)
  have haCT : 0 ≤ aCT := by
    dsimp only [aCT, dC]
    exact div_nonneg hyp.Cg3_nonneg hCnn
  have haCW : 0 ≤ aCW := by
    dsimp only [aCW, dC]
    exact div_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg) (sq_nonneg dC)
  have hdenT0 : 0 < denT0 := mul_pos (by norm_num) hyp.Rt0_pos
  have hdenTM : 0 < denTM := by
    dsimp only [denTM]
    exact mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))
  have hdenC0 : 0 < denC0 := mul_pos (by norm_num) hyp.Rd0_pos
  have hdenCM : 0 < denCM := by
    dsimp only [denCM]
    exact mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))
  have he : 0 < e := by dsimp only [e]; positivity
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hLin := apriori_Linf_all (m := m) (pm := pm) hyp tb ex S hE0 hmainNext hcond
  have hET0 : |errT ex S (k + 1) 0| ≤ D := by
    simpa only [D, δA] using hLin.1 0 (Nat.zero_le _)
  have hETM : |errT ex S (k + 1) m.M| ≤ D := by
    simpa only [D, δA] using hLin.1 m.M le_rfl
  have hEC0 : |errCa ex S (k + 1) 0| ≤ D := by
    simpa only [D, δA] using hLin.2.1 0 (Nat.zero_le _)
  have hECM : |errCa ex S (k + 1) m.M| ≤ D := by
    simpa only [D, δA] using hLin.2.1 m.M le_rfl
  have hvT0 : |dtErrT m ex S k 0|
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt NT := by
    simpa only [NT] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrT m ex S k) (j := 0) (Nat.zero_le _)
  have hvTM : |dtErrT m ex S k m.M|
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt NT := by
    simpa only [NT] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrT m ex S k) (j := m.M) le_rfl
  have hvC0 : |dtErrCa m ex S k 0|
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt NC := by
    simpa only [NC] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrCa m ex S k) (j := 0) (Nat.zero_le _)
  have hvCM : |dtErrCa m ex S k m.M|
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt NC := by
    simpa only [NC] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrCa m ex S k) (j := m.M) le_rfl
  have hvW0 : |dtErrW m ex S k 0|
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt NW := by
    simpa only [NW] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrW m ex S k) (j := 0) (Nat.zero_le _)
  have hvWM : |dtErrW m ex S k m.M|
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt NW := by
    simpa only [NW] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrW m ex S k) (j := m.M) le_rfl
  have hY := endpoint_weight_clean (A0 := A0T) (aT := aTT) (aC := aTT) (aW := aTW)
    (deltaA := δA) (dx := m.dx) (den := denT0) (eta := e)
    (NT := NT) (NC := NC) (NW := NW)
    (vT := dtErrT m ex S k 0) (vC := dtErrCa m ex S k 0) (vW := dtErrW m ex S k 0)
    hA0T haTT haTT haTW hδA m.dx_pos hdenT0 he hNT hNC hNW hvT0 hvC0 hvW0
  have hY' := endpoint_weight_clean (A0 := A0T) (aT := aTT) (aC := aTT) (aW := aTW)
    (deltaA := δA) (dx := m.dx) (den := denTM) (eta := e)
    (NT := NT) (NC := NC) (NW := NW)
    (vT := dtErrT m ex S k m.M) (vC := dtErrCa m ex S k m.M) (vW := dtErrW m ex S k m.M)
    hA0T haTT haTT haTW hδA m.dx_pos hdenTM he hNT hNC hNW hvTM hvCM hvWM
  have hZ := endpoint_weight_clean (A0 := A0C) (aT := aCT) (aC := aCT) (aW := aCW)
    (deltaA := δA) (dx := m.dx) (den := denC0) (eta := e)
    (NT := NT) (NC := NC) (NW := NW)
    (vT := dtErrT m ex S k 0) (vC := dtErrCa m ex S k 0) (vW := dtErrW m ex S k 0)
    hA0C haCT haCT haCW hδA m.dx_pos hdenC0 he hNT hNC hNW hvT0 hvC0 hvW0
  have hZ' := endpoint_weight_clean (A0 := A0C) (aT := aCT) (aC := aCT) (aW := aCW)
    (deltaA := δA) (dx := m.dx) (den := denCM) (eta := e)
    (NT := NT) (NC := NC) (NW := NW)
    (vT := dtErrT m ex S k m.M) (vC := dtErrCa m ex S k m.M) (vW := dtErrW m ex S k m.M)
    hA0C haCT haCT haCW hδA m.dx_pos hdenCM he hNT hNC hNW hvTM hvCM hvWM

  have hsqT0 : (errT ex S (k + 1) 0) ^ 2 ≤ δA ^ 2 * m.dx := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hET0 2
    rw [sq_abs] at h
    rw [hD2] at h
    exact h
  have hsqTM : (errT ex S (k + 1) m.M) ^ 2 ≤ δA ^ 2 * m.dx := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hETM 2
    rw [sq_abs] at h
    rw [hD2] at h
    exact h
  have hsqC0 : (errCa ex S (k + 1) 0) ^ 2 ≤ δA ^ 2 * m.dx := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hEC0 2
    rw [sq_abs] at h
    rw [hD2] at h
    exact h
  have hsqCM : (errCa ex S (k + 1) m.M) ^ 2 ≤ δA ^ 2 * m.dx := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hECM 2
    rw [sq_abs] at h
    rw [hD2] at h
    exact h

  have hbase : bndWeightDiffBound hyp ex S reg k / m.dt
      = (A0T + aTT * |dtErrT m ex S k 0| + aTT * |dtErrCa m ex S k 0|
            + aTW * |dtErrW m ex S k 0|) * (errT ex S (k + 1) 0) ^ 2 / denT0
        + (A0T + aTT * |dtErrT m ex S k m.M| + aTT * |dtErrCa m ex S k m.M|
            + aTW * |dtErrW m ex S k m.M|) * (errT ex S (k + 1) m.M) ^ 2 / denTM
        + (A0C + aCT * |dtErrT m ex S k 0| + aCT * |dtErrCa m ex S k 0|
            + aCW * |dtErrW m ex S k 0|) * (errCa ex S (k + 1) 0) ^ 2 / denC0
        + (A0C + aCT * |dtErrT m ex S k m.M| + aCT * |dtErrCa m ex S k m.M|
            + aCW * |dtErrW m ex S k m.M|) * (errCa ex S (k + 1) m.M) ^ 2 / denCM := by
    unfold bndWeightDiffBound
    rw [muTTimeBound_eq_dt_affine hyp ex S reg k 0,
      muTTimeBound_eq_dt_affine hyp ex S reg k m.M,
      muCTimeBound_eq_dt_affine hyp ex S reg k 0,
      muCTimeBound_eq_dt_affine hyp ex S reg k m.M]
    dsimp only [A0T, aTT, aTW, A0C, aCT, aCW, dT, dC, denT0, denTM, denC0, denCM]
    field_simp [ne_of_gt m.dt_pos]
  have hcoefT0 : 0 ≤ A0T + aTT * |dtErrT m ex S k 0|
        + aTT * |dtErrCa m ex S k 0| + aTW * |dtErrW m ex S k 0| := by
    have := abs_nonneg (dtErrT m ex S k 0)
    have := abs_nonneg (dtErrCa m ex S k 0)
    have := abs_nonneg (dtErrW m ex S k 0)
    positivity
  have hcoefTM : 0 ≤ A0T + aTT * |dtErrT m ex S k m.M|
        + aTT * |dtErrCa m ex S k m.M| + aTW * |dtErrW m ex S k m.M| := by
    have := abs_nonneg (dtErrT m ex S k m.M)
    have := abs_nonneg (dtErrCa m ex S k m.M)
    have := abs_nonneg (dtErrW m ex S k m.M)
    positivity
  have hcoefC0 : 0 ≤ A0C + aCT * |dtErrT m ex S k 0|
        + aCT * |dtErrCa m ex S k 0| + aCW * |dtErrW m ex S k 0| := by
    have := abs_nonneg (dtErrT m ex S k 0)
    have := abs_nonneg (dtErrCa m ex S k 0)
    have := abs_nonneg (dtErrW m ex S k 0)
    positivity
  have hcoefCM : 0 ≤ A0C + aCT * |dtErrT m ex S k m.M|
        + aCT * |dtErrCa m ex S k m.M| + aCW * |dtErrW m ex S k m.M| := by
    have := abs_nonneg (dtErrT m ex S k m.M)
    have := abs_nonneg (dtErrCa m ex S k m.M)
    have := abs_nonneg (dtErrW m ex S k m.M)
    positivity
  have htermT0 : (A0T + aTT * |dtErrT m ex S k 0|
        + aTT * |dtErrCa m ex S k 0| + aTW * |dtErrW m ex S k 0|)
        * (errT ex S (k + 1) 0) ^ 2 / denT0
      ≤ e * (NT + NC + NW) + CT0 * m.dx := by
    have h1 : (A0T + aTT * |dtErrT m ex S k 0|
          + aTT * |dtErrCa m ex S k 0| + aTW * |dtErrW m ex S k 0|)
          * (errT ex S (k + 1) 0) ^ 2 / denT0
        ≤ (A0T + aTT * |dtErrT m ex S k 0|
          + aTT * |dtErrCa m ex S k 0| + aTW * |dtErrW m ex S k 0|)
          * (δA ^ 2 * m.dx) / denT0 := by
      have hc := div_nonneg hcoefT0 hdenT0.le
      calc _ = ((A0T + aTT * |dtErrT m ex S k 0|
              + aTT * |dtErrCa m ex S k 0| + aTW * |dtErrW m ex S k 0|) / denT0)
              * (errT ex S (k + 1) 0) ^ 2 := by ring
        _ ≤ ((A0T + aTT * |dtErrT m ex S k 0|
              + aTT * |dtErrCa m ex S k 0| + aTW * |dtErrW m ex S k 0|) / denT0)
              * (δA ^ 2 * m.dx) := mul_le_mul_of_nonneg_left hsqT0 hc
        _ = _ := by ring
    refine h1.trans ?_
    simpa only [CT0] using hY
  have htermTM : (A0T + aTT * |dtErrT m ex S k m.M|
        + aTT * |dtErrCa m ex S k m.M| + aTW * |dtErrW m ex S k m.M|)
        * (errT ex S (k + 1) m.M) ^ 2 / denTM
      ≤ e * (NT + NC + NW) + CTM * m.dx := by
    have h1 : (A0T + aTT * |dtErrT m ex S k m.M|
          + aTT * |dtErrCa m ex S k m.M| + aTW * |dtErrW m ex S k m.M|)
          * (errT ex S (k + 1) m.M) ^ 2 / denTM
        ≤ (A0T + aTT * |dtErrT m ex S k m.M|
          + aTT * |dtErrCa m ex S k m.M| + aTW * |dtErrW m ex S k m.M|)
          * (δA ^ 2 * m.dx) / denTM := by
      have hc := div_nonneg hcoefTM hdenTM.le
      calc _ = ((A0T + aTT * |dtErrT m ex S k m.M|
              + aTT * |dtErrCa m ex S k m.M| + aTW * |dtErrW m ex S k m.M|) / denTM)
              * (errT ex S (k + 1) m.M) ^ 2 := by ring
        _ ≤ ((A0T + aTT * |dtErrT m ex S k m.M|
              + aTT * |dtErrCa m ex S k m.M| + aTW * |dtErrW m ex S k m.M|) / denTM)
              * (δA ^ 2 * m.dx) := mul_le_mul_of_nonneg_left hsqTM hc
        _ = _ := by ring
    refine h1.trans ?_
    simpa only [CTM] using hY'
  have htermC0 : (A0C + aCT * |dtErrT m ex S k 0|
        + aCT * |dtErrCa m ex S k 0| + aCW * |dtErrW m ex S k 0|)
        * (errCa ex S (k + 1) 0) ^ 2 / denC0
      ≤ e * (NT + NC + NW) + CC0 * m.dx := by
    have h1 : (A0C + aCT * |dtErrT m ex S k 0|
          + aCT * |dtErrCa m ex S k 0| + aCW * |dtErrW m ex S k 0|)
          * (errCa ex S (k + 1) 0) ^ 2 / denC0
        ≤ (A0C + aCT * |dtErrT m ex S k 0|
          + aCT * |dtErrCa m ex S k 0| + aCW * |dtErrW m ex S k 0|)
          * (δA ^ 2 * m.dx) / denC0 := by
      have hc := div_nonneg hcoefC0 hdenC0.le
      calc _ = ((A0C + aCT * |dtErrT m ex S k 0|
              + aCT * |dtErrCa m ex S k 0| + aCW * |dtErrW m ex S k 0|) / denC0)
              * (errCa ex S (k + 1) 0) ^ 2 := by ring
        _ ≤ ((A0C + aCT * |dtErrT m ex S k 0|
              + aCT * |dtErrCa m ex S k 0| + aCW * |dtErrW m ex S k 0|) / denC0)
              * (δA ^ 2 * m.dx) := mul_le_mul_of_nonneg_left hsqC0 hc
        _ = _ := by ring
    refine h1.trans ?_
    simpa only [CC0] using hZ
  have htermCM : (A0C + aCT * |dtErrT m ex S k m.M|
        + aCT * |dtErrCa m ex S k m.M| + aCW * |dtErrW m ex S k m.M|)
        * (errCa ex S (k + 1) m.M) ^ 2 / denCM
      ≤ e * (NT + NC + NW) + CCM * m.dx := by
    have h1 : (A0C + aCT * |dtErrT m ex S k m.M|
          + aCT * |dtErrCa m ex S k m.M| + aCW * |dtErrW m ex S k m.M|)
          * (errCa ex S (k + 1) m.M) ^ 2 / denCM
        ≤ (A0C + aCT * |dtErrT m ex S k m.M|
          + aCT * |dtErrCa m ex S k m.M| + aCW * |dtErrW m ex S k m.M|)
          * (δA ^ 2 * m.dx) / denCM := by
      have hc := div_nonneg hcoefCM hdenCM.le
      calc _ = ((A0C + aCT * |dtErrT m ex S k m.M|
              + aCT * |dtErrCa m ex S k m.M| + aCW * |dtErrW m ex S k m.M|) / denCM)
              * (errCa ex S (k + 1) m.M) ^ 2 := by ring
        _ ≤ ((A0C + aCT * |dtErrT m ex S k m.M|
              + aCT * |dtErrCa m ex S k m.M| + aCW * |dtErrW m ex S k m.M|) / denCM)
              * (δA ^ 2 * m.dx) := mul_le_mul_of_nonneg_left hsqCM hc
        _ = _ := by ring
    refine h1.trans ?_
    simpa only [CCM] using hZ'
  have hCnonneg : 0 ≤ CT0 + CTM + CC0 + CCM := by
    dsimp only [CT0, CTM, CC0, CCM]
    positivity
  refine ⟨CT0 + CTM + CC0 + CCM, hCnonneg, ?_⟩
  rw [hbase]
  have hsum := add_le_add (add_le_add (add_le_add htermT0 htermTM) htermC0) htermCM
  have hSle : NT + NC + NW ≤ Tdiss m ex S k := by
    dsimp only [NT, NC, NW]
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc hr, hT, hW]
  refine hsum.trans ?_
  have hRHS : (e * (NT + NC + NW) + CT0 * m.dx)
        + (e * (NT + NC + NW) + CTM * m.dx)
        + (e * (NT + NC + NW) + CC0 * m.dx)
        + (e * (NT + NC + NW) + CCM * m.dx)
      = η * (NT + NC + NW) + (CT0 + CTM + CC0 + CCM) * m.dx := by
    dsimp only [e]
    ring
  rw [hRHS]
  have hm := mul_le_mul_of_nonneg_left hSle hη.le
  linarith [hm]

end E2E
end FVMNew
