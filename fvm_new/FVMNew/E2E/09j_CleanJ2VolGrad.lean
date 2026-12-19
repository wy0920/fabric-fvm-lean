import FVMNew.E2E.«09i_CleanJ2VolRate»

set_option maxHeartbeats 1000000

/-!
# Retain volume gradient factors in the weight-difference estimate

`abs_HmacroVol_diff_le_weightCoeff` bounded the three layer-`(k+1)` gradients
by `1` before multiplying the coefficient time increments.  That discards the
only factor which can be absorbed into `HmacroNext`.  Here the same proof
keeps the three squared gradients, giving

`|HmacroVolPrevCur(k+1) - HmacroVolNext k| <= volWeightGradBound k`.

The bound uses only layers `k` and `k+1` boxes and time differences; it does
not use a future-layer `MainH1Bound`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem keTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    0 ≤ keTimeBound hyp ex S reg k i := by
  unfold keTimeBound
  apply mul_nonneg (mul_nonneg hyp.KeLip_nonneg m.dt_pos.le)
  apply add_nonneg (add_nonneg reg.EWt_nonneg (abs_nonneg _))
  apply mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (e2eRadW_nonneg m (by have := Finset.mem_range.mp hr; omega))
    (add_nonneg reg.ECradt_nonneg (abs_nonneg _))

theorem dFaceTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ dFaceTimeBound hyp ex S reg k j := by
  unfold dFaceTimeBound
  apply mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le)
    hyp.epsLip_nonneg) m.dt_pos.le)
  exact add_nonneg reg.EWt_nonneg (div_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))

theorem dwFaceTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ dwFaceTimeBound hyp ex S reg k j := by
  unfold dwFaceTimeBound
  apply mul_nonneg (mul_nonneg hyp.DwLip_nonneg m.dt_pos.le)
  exact add_nonneg reg.EWt_nonneg (div_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))

theorem avgMuTKeCoeffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ avgMuTKeCoeffBound hyp ex S reg k j := by
  unfold avgMuTKeCoeffBound
  apply add_nonneg
  · apply mul_nonneg
    · exact div_nonneg (add_nonneg (muTTimeBound_nonneg hyp ex S reg k j)
        (muTTimeBound_nonneg hyp ex S reg k (j + 1))) (by norm_num)
    · exact le_trans hyp.KeMin_pos.le hyp.KeMin_le
  · apply mul_nonneg
    · apply div_nonneg (le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le)
      exact mul_nonneg hyp.lamMin_pos.le (sub_nonneg.mpr hyp.eps0_lt_one.le)
    · exact div_nonneg (add_nonneg (keTimeBound_nonneg hyp ex S reg k j)
        (keTimeBound_nonneg hyp ex S reg k (j + 1))) (by norm_num)

theorem avgMuCDcoeffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ avgMuCDcoeffBound hyp ex S reg k j := by
  unfold avgMuCDcoeffBound
  apply add_nonneg
  · apply mul_nonneg
    · exact div_nonneg (add_nonneg (muCTimeBound_nonneg hyp ex S reg k j)
        (muCTimeBound_nonneg hyp ex S reg k (j + 1))) (by norm_num)
    · exact mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le)
        (le_trans hyp.epsMin_pos.le hyp.epsMin_le)
  · apply mul_nonneg
    · exact div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
        (sub_nonneg.mpr hyp.eps0_lt_one.le)
    · exact dFaceTimeBound_nonneg hyp ex S reg k j

/-- Volume weight variation with the three layer-`(k+1)` squared gradients
retained. -/
noncomputable def volWeightGradBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
    weightCoeffTimeBound hyp ex S reg k j
      * ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)

theorem abs_HmacroVolVol_diff_le_gradCoeff (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k|
      ≤ volWeightGradBound (m := m) (pm := pm) hyp ex S reg k := by
  rw [HmacroVolPrevCur_sub_HmacroVolNext]
  have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  rw [abs_mul, abs_of_nonneg hdx2]
  refine mul_le_mul_of_nonneg_left ?_ hdx2
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.range m.M)
    (f := fun j => (avg (fun i => muT m pm S (k + 1) i) j
                * keFace m pm S.W S.Cfp (k + 1) j
              - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
            * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + (avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
              - avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
            * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + (dwFace pm S.W (k + 1) j - dwFace pm S.W k j)
            * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)
  refine hsum.trans ?_
  apply Finset.sum_le_sum
  intro j hjrange
  have hj : j < m.M := Finset.mem_range.mp hjrange
  let cT := avg (fun i => muT m pm S (k + 1) i) j
      * keFace m pm S.W S.Cfp (k + 1) j
      - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
  let cC := avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
      - avg (fun i => muC m pm S k i) j * Dface pm S.W k j
  let cW := dwFace pm S.W (k + 1) j - dwFace pm S.W k j
  let aT := dxDiff m.dx (errT ex S (k + 1)) j
  let aC := dxDiff m.dx (errCa ex S (k + 1)) j
  let aW := dxDiff m.dx (errW ex S (k + 1)) j
  change |cT * aT ^ 2 + cC * aC ^ 2 + cW * aW ^ 2|
      ≤ weightCoeffTimeBound hyp ex S reg k j * (aT ^ 2 + aC ^ 2 + aW ^ 2)
  have hbt := abs_avgMuT_keFace_diff_le_bound hyp ex S reg hk hj hbox0 hbox1
    hx0 hxL ht0 htTe
  have hbc := abs_avgMuC_Dface_diff_le_bound hyp ex S reg hk hj hbox0 hbox1
  have hbw := abs_dwFace_time_step_le_bound hyp ex S reg hk hj hbox0 hbox1
  have hT : |cT * aT ^ 2| ≤ avgMuTKeCoeffBound hyp ex S reg k j * aT ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg aT)]
    exact mul_le_mul_of_nonneg_right hbt (sq_nonneg aT)
  have hC : |cC * aC ^ 2| ≤ avgMuCDcoeffBound hyp ex S reg k j * aC ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg aC)]
    exact mul_le_mul_of_nonneg_right hbc (sq_nonneg aC)
  have hW : |cW * aW ^ 2| ≤ dwFaceTimeBound hyp ex S reg k j * aW ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg aW)]
    exact mul_le_mul_of_nonneg_right hbw (sq_nonneg aW)
  have htri : |cT * aT ^ 2 + cC * aC ^ 2 + cW * aW ^ 2|
      ≤ |cT * aT ^ 2| + |cC * aC ^ 2| + |cW * aW ^ 2| := by
    calc |(cT * aT ^ 2 + cC * aC ^ 2) + cW * aW ^ 2|
        ≤ |cT * aT ^ 2 + cC * aC ^ 2| + |cW * aW ^ 2| := abs_add_le _ _
      _ ≤ |cT * aT ^ 2| + |cC * aC ^ 2| + |cW * aW ^ 2| := by
        have := abs_add_le (cT * aT ^ 2) (cC * aC ^ 2)
        linarith
  refine htri.trans ?_
  dsimp only [weightCoeffTimeBound]
  nlinarith [hT, hC, hW, sq_nonneg aT, sq_nonneg aC, sq_nonneg aW,
    avgMuTKeCoeffBound_nonneg hyp ex S reg k j,
    avgMuCDcoeffBound_nonneg hyp ex S reg k j,
    dwFaceTimeBound_nonneg hyp ex S reg k j]

/-- Time-step-free version of `volWeightGradBound`. -/
noncomputable def volWeightGradRate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
    j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
      * ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)

theorem volWeightGradBound_div_dt_eq_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) :
    volWeightGradBound (m := m) (pm := pm) hyp ex S reg k / m.dt
      = volWeightGradRate (m := m) (pm := pm) hyp ex S reg k := by
  unfold volWeightGradBound volWeightGradRate
  have hsum : (∑ j ∈ Finset.range m.M,
        weightCoeffTimeBound hyp ex S reg k j
          * ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
      = m.dt * (∑ j ∈ Finset.range m.M,
          j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
            * ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
              + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
              + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [weightCoeffTimeBound_eq_dt_mul_rate]
    ring
  rw [hsum]
  field_simp [ne_of_gt m.dt_pos]

/-- Clean telescoped `J2` step with volume weight variation retaining its
gradient factor, hence written as `volWeightGradRate` with no explicit
`1/dt` or `1/dx`. -/
theorem J2_clean_step_volGradRate (hyp : H1H2H3 m pm) (tb : TruncationBounds)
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
    {η ηb : ℝ} (hη : 0 < η) (hηb : 0 < ηb) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
          + ηb * Tdiss m ex S k
          + Cb * m.dx
          + η * Tdiss m ex S (k + 1)
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
  obtain ⟨Cb, hCb, hbnd⟩ := bndWeightDiffBound_le_clean (m := m) (pm := pm)
    hyp tb ex S reg hE0 (k := k) hmain hcond hηb
  have hvol := abs_HmacroVolVol_diff_le_gradCoeff (m := m) (pm := pm) hyp ex S reg
    (by omega : k < m.N) hbox0 hbox1 hx0 hxL ht0 htTe
  have hbndAbs := abs_HmacroBnd_diff_le_bound (m := m) (pm := pm) hyp ex S reg
    (by omega : k < m.N) hbox0 hbox1 hx0 hxL
  have hsplit : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k
      = (HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k)
        + (HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k) := by
    unfold HmacroPrevCur
    rw [HmacroNext_eq_vol_add_bnd]
    ring
  have hbndMul : bndWeightDiffBound hyp ex S reg k
      ≤ m.dt * (ηb * Tdiss m ex S k + Cb * m.dx) := by
    have := (div_le_iff₀ m.dt_pos).mp hbnd
    calc bndWeightDiffBound hyp ex S reg k
        ≤ (ηb * Tdiss m ex S k + Cb * m.dx) * m.dt := this
      _ = m.dt * (ηb * Tdiss m ex S k + Cb * m.dx) := by ring
  let W : ℝ := volWeightGradBound (m := m) (pm := pm) hyp ex S reg k
    + m.dt * (ηb * Tdiss m ex S k + Cb * m.dx)
  have hW : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k ≤ W := by
    dsimp only [W]
    rw [hsplit]
    have h1 : HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k
        ≤ volWeightGradBound (m := m) (pm := pm) hyp ex S reg k :=
      (le_abs_self _).trans hvol
    have h2 : HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k
        ≤ bndWeightDiffBound hyp ex S reg k :=
      (le_abs_self _).trans hbndAbs
    linarith
  have hstep := J2_clean_step_telescoped (m := m) (pm := pm) hyp tb ex S reg
    hrange hE0 (k := k) hmain hcond hdx1 hk hbox1 hx0 hxL ht0' htTe' hη hW
  refine ⟨Cb, hCb, ?_⟩
  have hWdiv : W / m.dt
      = volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
        + ηb * Tdiss m ex S k + Cb * m.dx := by
    dsimp only [W]
    rw [← volWeightGradBound_div_dt_eq_rate (m := m) (pm := pm) hyp ex S reg k]
    field_simp [ne_of_gt m.dt_pos]
    ring
  rw [hWdiv] at hstep
  linarith [hstep]

end E2E
end FVMNew
