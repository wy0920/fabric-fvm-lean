import FVMNew.E2E.«09f_CleanJ2BndWeight»

set_option maxHeartbeats 1000000

/-!
# Clean one-step `J2` estimate without a future-layer hypothesis

This assembles three already verified pieces:

* `J2main + J2robin ≤ -(HmacroNext k - HmacroPrevCur k) / dt`;
* the clean `J2weight` absorption bound (only `MainH1Bound ... k`);
* the clean `J2corr` absorption bound (only `MainH1Bound ... k`).

The result removes every forward reference from the one-step diffusion
estimate.  The remaining current-weight energy `HmacroPrevCur k` is explicit;
closing its telescoping sum still requires the separate weight-variation
analysis.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Uniform macro-energy coefficient produced by the clean one-step `J2`
assembly; it is independent of the time layer. -/
noncomputable def j2StepC (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) : ℝ :=
  2 * slopeEc m pm hyp ex reg * (slopeEc m pm hyp ex reg + 1)
      * j2WeightCH (m := m) (pm := pm) hyp * j2WeightCT (m := m) (pm := pm) hyp
    + 2 * ((((pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
        * (hyp.alphaCaMax / (1 - pm.eps0))) ^ 2 + 1)
      / j3KappaC (m := m) (pm := pm) hyp)

theorem j2StepC_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) :
    0 ≤ j2StepC (m := m) (pm := pm) hyp ex reg := by
  unfold j2StepC
  have hM := slopeEc_nonneg m pm hyp ex reg
  have hM1 : 0 ≤ slopeEc m pm hyp ex reg + 1 := by linarith
  have hCH := j2WeightCH_nonneg (m := m) (pm := pm) hyp
  have hCT := j2WeightCT_pos (m := m) (pm := pm) hyp
  have hκ := j3KappaC_pos (m := m) (pm := pm) hyp
  have hDaTau : 0 ≤ pm.Da / pm.tau := div_nonneg hyp.Da_pos.le hyp.tau_pos.le
  have hdC : 0 ≤ 1 - pm.eps0 := sub_nonneg.mpr hyp.eps0_lt_one.le
  have haC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le) hdC
  have hC0 : 0 ≤ (pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
      * (hyp.alphaCaMax / (1 - pm.eps0)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg)
      (by linarith [reg.EW_nonneg])) haC
  positivity

/-- **Clean one-step `J2` bound.**  It uses only `MainH1Bound ... k` and has
the ledger form
`-(HmacroNext k - HmacroPrevCur k)/dt + eta*Tdiss + C*HmacroNext/eta`. -/
theorem J2_clean_step (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {η : ℝ} (hη : 0 < η) :
    J2 m pm ex S k
        ≤ -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + ((j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S k) := by
  let M : ℝ := slopeEc m pm hyp ex reg
  let CH : ℝ := j2WeightCH (m := m) (pm := pm) hyp
  let CT : ℝ := j2WeightCT (m := m) (pm := pm) hyp
  let dC : ℝ := 1 - pm.eps0
  let C0 : ℝ := (pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
    * (hyp.alphaCaMax / dC)
  let κC : ℝ := j3KappaC (m := m) (pm := pm) hyp
  let Cw : ℝ := 2 * M * (M + 1) * CH * CT
  let Ccorr : ℝ := 2 * (C0 ^ 2 + 1) / κC
  let C : ℝ := Cw + Ccorr
  let εw : ℝ := η / (2 * (M + 1))
  let εc : ℝ := η / 2
  have hM : 0 ≤ M := slopeEc_nonneg m pm hyp ex reg
  have hM1 : 0 < M + 1 := by linarith
  have hCH : 0 ≤ CH := j2WeightCH_nonneg (m := m) (pm := pm) hyp
  have hCT : 0 < CT := j2WeightCT_pos (m := m) (pm := pm) hyp
  have hκ : 0 < κC := j3KappaC_pos (m := m) (pm := pm) hyp
  have hεw : 0 < εw := div_pos hη (by positivity : 0 < 2 * (M + 1))
  have hεc : 0 < εc := half_pos hη
  have hDaTau : 0 ≤ pm.Da / pm.tau := div_nonneg hyp.Da_pos.le hyp.tau_pos.le
  have hdC : 0 < dC := by
    dsimp only [dC]
    exact sub_pos.mpr hyp.eps0_lt_one
  have haC : 0 ≤ hyp.alphaCaMax / dC :=
    div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le) hdC.le
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg)
      (by linarith [reg.EW_nonneg])) haC
  have hCw : 0 ≤ Cw := by
    dsimp only [Cw]
    have hM1nn : 0 ≤ M + 1 := hM1.le
    have hCTnn : 0 ≤ CT := hCT.le
    positivity
  have hCcorr : 0 ≤ Ccorr := by
    dsimp only [Ccorr]
    positivity
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    linarith
  have hweight := abs_J2weight_clean_eps (m := m) (pm := pm) hyp tb ex S reg hrange
    hE0 hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe (ε := εw) hεw
  have hweight0 : |J2weight m pm ex S k|
      ≤ M * εw * Tdiss m ex S k
        + (M * CH * CT / εw) * HmacroNext m pm ex S k := by
    simpa only [M, CH, CT] using hweight
  have hweight' : J2weight m pm ex S k
      ≤ η / 2 * Tdiss m ex S k
        + (Cw / η) * HmacroNext m pm ex S k := by
    refine (le_abs_self (J2weight m pm ex S k)).trans (hweight0.trans ?_)
    have hcoefT : M * εw ≤ η / 2 := by
      dsimp only [εw]
      rw [show M * (η / (2 * (M + 1))) = (M / (M + 1)) * (η / 2) by
        field_simp [ne_of_gt hM1]]
      have hr : M / (M + 1) ≤ 1 := by
        rw [div_le_one hM1]
        linarith
      have hhalf : 0 ≤ η / 2 := by positivity
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hhalf
    have hcoefH : M * CH * CT / εw = Cw / η := by
      dsimp only [εw, Cw]
      field_simp [ne_of_gt hη, ne_of_gt hM1]
    have hTn : 0 ≤ Tdiss m ex S k := by
      unfold Tdiss
      have hT := normL2Sq_nonneg m (dtErrT m ex S k)
      have hC' := normL2Sq_nonneg m (dtErrCa m ex S k)
      have hW := normL2Sq_nonneg m (dtErrW m ex S k)
      have hr := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
      have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      nlinarith [mul_nonneg hc hr]
    have hTle : M * εw * Tdiss m ex S k ≤ η / 2 * Tdiss m ex S k :=
      mul_le_mul_of_nonneg_right hcoefT hTn
    have hcoefH' : M * CH * CT / εw = Cw / η := hcoefH
    rw [hcoefH']
    linarith

  have hcorr := abs_J2corr_clean_tdiss (m := m) (pm := pm) hyp tb ex S reg hE0
    hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe (ε := εc) hεc
  have hcorr' : J2corr m pm ex S k
      ≤ η / 2 * Tdiss m ex S k
        + (Ccorr / η) * HmacroNext m pm ex S k := by
    refine (le_abs_self (J2corr m pm ex S k)).trans (hcorr.trans ?_)
    dsimp only [C0, κC, Ccorr, dC, εc]
    field_simp [ne_of_gt hη, ne_of_gt hκ]
    apply le_of_eq
    ring

  have hmainrobin := J2main_robin_le_energy_of_expanded (m := m) (pm := pm) hyp ex S k
    hbox hx0 hxL ht0 htTe
  have hdecomp := J2_full_decomposition (m := m) (pm := pm) ex S k
  have hCdef : C = j2StepC (m := m) (pm := pm) hyp ex reg := by
    dsimp only [C, j2StepC, Cw, Ccorr, C0, M, CH, CT, dC, κC]
    ring
  rw [← hCdef]
  calc J2 m pm ex S k
      = J2weight m pm ex S k + (J2main m pm ex S k + J2robin m pm ex S k)
          + J2corr m pm ex S k := by
        rw [hdecomp]
        ring
    _ ≤ (η / 2 * Tdiss m ex S k
            + (Cw / η) * HmacroNext m pm ex S k)
          + (-(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt)
          + (η / 2 * Tdiss m ex S k
            + (Ccorr / η) * HmacroNext m pm ex S k) := by
        linarith [hweight', hmainrobin, hcorr']
    _ = -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt
          + η * Tdiss m ex S k
          + (C / η) * HmacroNext m pm ex S k := by
        dsimp only [C]
        ring

/-- Telescoping form of the clean `J2` step: the current-weight energy
`HmacroPrevCur (k+1)` is compared with the standard next-layer energy
`HmacroNext k`, leaving an explicit nonnegative weight-difference term `W`.
Summing this form over `k` telescopes `HmacroNext`. -/
theorem J2_clean_step_telescoped (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N) (hbox : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe : ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {η W : ℝ} (hη : 0 < η)
    (hW : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k ≤ W) :
    J2 m pm ex S (k + 1)
      ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
        + W / m.dt
        + η * Tdiss m ex S (k + 1)
        + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
            * HmacroNext m pm ex S (k + 1) := by
  have hstep := J2_clean_step (m := m) (pm := pm) hyp tb ex S reg hrange hE0
    (k := k + 1) hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe hη
  have hWdiv := div_le_div_of_nonneg_right hW (le_of_lt m.dt_pos)
  have hEq : -(HmacroNext m pm ex S (k + 1) - HmacroPrevCur m pm ex S (k + 1)) / m.dt
      = -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
        + (HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt := by
    ring
  rw [hEq] at hstep
  linarith [hstep, hWdiv]

/-- The same telescoped clean step with the current–previous macro energy
difference discharged by the named `macroWeightDiffBound`.  Crucially, only
`MainH1Bound ... (k+1)` is used (the layer being estimated); the old
`MainH1Bound ... (k+2)` premise is gone. -/
theorem J2_clean_step_macroWeight (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    (ht0' : 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ((k + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {η : ℝ} (hη : 0 < η) :
    J2 m pm ex S (k + 1)
      ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
        + macroWeightDiffBound hyp ex S reg k / m.dt
        + η * Tdiss m ex S (k + 1)
        + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
            * HmacroNext m pm ex S (k + 1) := by
  have hW := HmacroPrevCur_sub_HmacroNext_le_bound (m := m) (pm := pm) hyp tb ex S reg
    hE0 hmain hcond (by omega : k < m.N) hbox0 hbox1 hx0 hxL ht0 htTe
  exact J2_clean_step_telescoped (m := m) (pm := pm) hyp tb ex S reg hrange hE0
    (k := k) hmain hcond hdx1 hk hbox1 hx0 hxL ht0' htTe' hη hW

end E2E
end FVMNew
