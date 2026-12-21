import FVMNew.E2E.«09n_CleanJ2VolYoungFinal»

set_option maxHeartbeats 2000000

/-!
# Final Young absorption of the `J2` volume weight rate

Combines the constant, time-difference, and radial parts of
`j2VolScalarMajorant` and proves

`volWeightGradRate k ≤ eta * Tdiss k + C * HmacroNext k`

for every `eta > 0`, with no negative powers of `dx` or `dt`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Coefficient of `HmacroNext` after Young absorption of the volume rate.
It uses the scalar majorant, radial geometry, and `η`, but no inverse `dx` or `dt`. -/
def j2VolYoungCH (hyp : H1H2H3 m pm) {ex : ExactSolutionData m pm}
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  let c0 := j2VolC0 hyp reg
  let cT := j2VolCT hyp
  let cW := j2VolCW hyp reg
  let cR := j2VolCR hyp
  let K := j2VolRadK m
  let αT := η / (12 * (cT + 1))
  let αW := η / (12 * (cT + cW + 1))
  let αR := η / (4 * (cR + 1) * m.Rf ^ 2)
  (c0 + 3 * cT / (2 * αT) + 3 * cT / (2 * αT)
    + 3 * (cT + cW) / (2 * αW) + 3 * cR * K ^ 2 / (2 * αR)) / j2VolCmin hyp

theorem volWeightGradRate_young_explicit (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ j2VolYoungCH hyp reg η ∧
      volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
        ≤ η * Tdiss m ex S k + j2VolYoungCH hyp reg η * HmacroNext m pm ex S k := by
  let G : ℕ → ℝ := fun j =>
    (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
      + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
      + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2
  let c0 : ℝ := j2VolC0 (m := m) (pm := pm) hyp reg
  let cT : ℝ := j2VolCT (m := m) (pm := pm) hyp
  let cW : ℝ := j2VolCW (m := m) (pm := pm) hyp reg
  let cR : ℝ := j2VolCR (m := m) (pm := pm) hyp
  let K : ℝ := j2VolRadK (m := m)
  let cmin : ℝ := j2VolCmin (m := m) (pm := pm) hyp
  let αT : ℝ := η / (12 * (cT + 1))
  let αW : ℝ := η / (12 * (cT + cW + 1))
  let αR : ℝ := η / (4 * (cR + 1) * m.Rf ^ 2)
  let Hc : ℝ := c0 + 3 * cT / (2 * αT) + 3 * cT / (2 * αT)
      + 3 * (cT + cW) / (2 * αW)
      + 3 * cR * K ^ 2 / (2 * αR)
  let CH : ℝ := Hc / cmin
  have hc0 : 0 ≤ c0 := j2VolC0_nonneg (m := m) (pm := pm) hyp reg
  have hcT : 0 ≤ cT := j2VolCT_nonneg (m := m) (pm := pm) hyp
  have hcW : 0 ≤ cW := j2VolCW_nonneg (m := m) (pm := pm) hyp reg
  have hcR : 0 ≤ cR := j2VolCR_nonneg (m := m) (pm := pm) hyp
  have hK : 0 ≤ K := j2VolRadK_nonneg
  have hcmin : 0 < cmin := j2VolCmin_pos hyp
  have hcT1 : 0 < cT + 1 := by linarith
  have hcW1 : 0 < cT + cW + 1 := by linarith
  have hcR1 : 0 < cR + 1 := by linarith
  have hRf2 : 0 < m.Rf ^ 2 := sq_pos_of_pos m.hRf
  have hαT : 0 < αT := by dsimp only [αT]; positivity
  have hαW : 0 < αW := by dsimp only [αW]; positivity
  have hαR : 0 < αR := by dsimp only [αR]; positivity
  have hCH : 0 ≤ CH := by
    dsimp only [CH, Hc]
    positivity
  have hG0 : ∀ j < m.M, 0 ≤ G j := by
    intro j hj
    dsimp only [G]
    positivity
  have hG3 : ∀ j < m.M, G j ≤ 3 := by
    intro j hj
    exact grad_sq_sum_le_three (m := m) (pm := pm) hyp tb ex S reg hE0 hmain hcond hj
  have hGsum : (m.dx / 2) * (∑ j ∈ Finset.range m.M, G j)
      ≤ HmacroNext m pm ex S k / cmin := by
    have := j2VolGradSum_le_Hmacro (m := m) (pm := pm) hyp ex S reg
      (k := k) hbox (fun i hi => ⟨hx0 i hi, hxL i hi⟩) ht0 htTe
    simpa only [G, cmin, j2VolGradSum, j2VolCmin] using this
  have hbase : volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
      ≤ (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          j2VolScalarMajorant (m := m) (pm := pm) hyp ex S reg k j * G j) := by
    unfold volWeightGradRate
    apply mul_le_mul_of_nonneg_left _
      (div_nonneg m.dx_pos.le (by norm_num : (0 : ℝ) ≤ 2))
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      (j2WeightCoeffRate_le_majorant (m := m) (pm := pm) hyp ex S reg k j)
      (hG0 j (Finset.mem_range.mp hj))
  have hTT := time_majorant_young (m := m) (v := dtErrT m ex S k) (G := G)
    hcT hαT hG0 hG3
  have hTC := time_majorant_young (m := m) (v := dtErrCa m ex S k) (G := G)
    hcT hαT hG0 hG3
  have hTW := time_majorant_young (m := m) (v := dtErrW m ex S k) (G := G)
    (by linarith : 0 ≤ cT + cW) hαW hG0 hG3
  have hRR := rad_majorant_young (m := m) (pm := pm) ex S k G hcR hαR hG0 hG3
  have hdecomp : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
      j2VolScalarMajorant (m := m) (pm := pm) hyp ex S reg k j * G j)
      = c0 * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j)
        + cT * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) * G j))
        + cT * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) * G j))
        + (cT + cW) * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) * G j))
        + cR * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (j2VolRad (m := m) (pm := pm) ex S k j
              + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j)) := by
    unfold j2VolScalarMajorant
    simp only [j2VolC0, j2VolCT, j2VolCW, j2VolCR, j2VolScalarMajorant,
      c0, cT, cW, cR]
    simp only [Finset.mul_sum]
    repeat rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hsumAB := add_le_add hTT hTC
  have hsumABC := add_le_add hsumAB hTW
  have hsumABCD := add_le_add hsumABC hRR
  have hfactor : ∀ (c : ℝ) (f : ℕ → ℝ),
      c * ((m.dx / 2) * (∑ j ∈ Finset.range m.M, f j))
        = (m.dx / 2) * (∑ j ∈ Finset.range m.M, c * f j) := by
    intro c f
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hTTm : cT * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
        (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) * G j))
      ≤ 2 * cT * αT * normL2Sq m (dtErrT m ex S k)
        + (3 * cT / (2 * αT)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
    rw [hfactor cT (fun j => (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) * G j)]
    simpa only [mul_assoc] using hTT
  have hTCm : cT * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
        (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) * G j))
      ≤ 2 * cT * αT * normL2Sq m (dtErrCa m ex S k)
        + (3 * cT / (2 * αT)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
    rw [hfactor cT (fun j => (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) * G j)]
    simpa only [mul_assoc] using hTC
  have hTWm : (cT + cW) * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
        (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) * G j))
      ≤ 2 * (cT + cW) * αW * normL2Sq m (dtErrW m ex S k)
        + (3 * (cT + cW) / (2 * αW)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
    rw [hfactor (cT + cW)
      (fun j => (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) * G j)]
    simpa only [mul_assoc] using hTW
  have hRRm : cR * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
        (j2VolRad (m := m) (pm := pm) ex S k j
          + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j))
      ≤ 2 * cR * αR * normXRSq m (fun j => dtErrEta m ex S k j)
        + (3 * cR * K ^ 2 / (2 * αR)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
    rw [hfactor cR (fun j => (j2VolRad (m := m) (pm := pm) ex S k j
      + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j)]
    simpa only [K, mul_assoc] using hRR
  have hsumAll := add_le_add (add_le_add (add_le_add (add_le_add
    (le_refl (c0 * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))) hTTm) hTCm) hTWm) hRRm
  have hcoefRadNN : 0 ≤ (2 / m.Rf ^ 2) := by positivity
  have hNT : normL2Sq m (dtErrT m ex S k) ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := mul_nonneg hcoefRadNN
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hNC : normL2Sq m (dtErrCa m ex S k) ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := mul_nonneg hcoefRadNN
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hNW : normL2Sq m (dtErrW m ex S k) ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
    have hr := mul_nonneg hcoefRadNN
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hTdnn : 0 ≤ Tdiss m ex S k := by
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := mul_nonneg hcoefRadNN
      (normXRSq_nonneg m (fun j => dtErrEta m ex S k j))
    linarith
  have hXR : normXRSq m (fun j => dtErrEta m ex S k j)
      ≤ (m.Rf ^ 2 / 2) * Tdiss m ex S k := by
    have hmul : (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
        ≤ Tdiss m ex S k := by
      unfold Tdiss
      have hT := normL2Sq_nonneg m (dtErrT m ex S k)
      have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
      have hW := normL2Sq_nonneg m (dtErrW m ex S k)
      linarith
    have hhalf : 0 ≤ m.Rf ^ 2 / 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hmul hhalf
    have hEq : (m.Rf ^ 2 / 2) * ((2 / m.Rf ^ 2)
        * normXRSq m (fun j => dtErrEta m ex S k j))
        = normXRSq m (fun j => dtErrEta m ex S k j) := by
      field_simp [m.hRf.ne']
    linarith [hm, hEq]
  have hcoefT : 2 * cT * αT ≤ η / 6 := by
    dsimp only [αT]
    field_simp [hη.ne', hcT1.ne']
    nlinarith [hη.le, hcT]
  have hcoefW : 2 * (cT + cW) * αW ≤ η / 6 := by
    dsimp only [αW]
    field_simp [hη.ne', hcW1.ne']
    nlinarith [hη.le, hcT, hcW]
  have hcoefR : 2 * cR * αR * (m.Rf ^ 2 / 2) ≤ η / 4 := by
    have hEqR : 2 * cR * αR * (m.Rf ^ 2 / 2) = (cR / (cR + 1)) * (η / 4) := by
      dsimp only [αR]
      field_simp [hη.ne', hcR1.ne', hRf2.ne', m.hRf.ne']
    rw [hEqR]
    have hfrac : cR / (cR + 1) ≤ 1 := by
      rw [div_le_one hcR1]
      linarith
    have hpn : 0 ≤ η / 4 := by positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac hpn
  have hTsT : 2 * cT * αT * normL2Sq m (dtErrT m ex S k) ≤ η / 6 * Tdiss m ex S k := by
    have := mul_le_mul_of_nonneg_right hcoefT (normL2Sq_nonneg m (dtErrT m ex S k))
    have := mul_le_mul_of_nonneg_left hNT (by positivity : 0 ≤ η / 6)
    linarith
  have hTsC : 2 * cT * αT * normL2Sq m (dtErrCa m ex S k) ≤ η / 6 * Tdiss m ex S k := by
    have := mul_le_mul_of_nonneg_right hcoefT (normL2Sq_nonneg m (dtErrCa m ex S k))
    have := mul_le_mul_of_nonneg_left hNC (by positivity : 0 ≤ η / 6)
    linarith
  have hTsW : 2 * (cT + cW) * αW * normL2Sq m (dtErrW m ex S k)
      ≤ η / 6 * Tdiss m ex S k := by
    have := mul_le_mul_of_nonneg_right hcoefW (normL2Sq_nonneg m (dtErrW m ex S k))
    have := mul_le_mul_of_nonneg_left hNW (by positivity : 0 ≤ η / 6)
    linarith
  have hTsR : 2 * cR * αR * normXRSq m (fun j => dtErrEta m ex S k j)
      ≤ η / 4 * Tdiss m ex S k := by
    have := mul_le_mul_of_nonneg_left hXR (by positivity : 0 ≤ 2 * cR * αR)
    have hEq : 2 * cR * αR * (m.Rf ^ 2 / 2 * Tdiss m ex S k)
        = (2 * cR * αR * (m.Rf ^ 2 / 2)) * Tdiss m ex S k := by ring
    have := mul_le_mul_of_nonneg_right hcoefR hTdnn
    nlinarith [this, hEq]
  have hHcoeff : 0 ≤ Hc := by
    dsimp only [Hc]
    positivity
  have hGmul := mul_le_mul_of_nonneg_left hGsum hHcoeff
  have hHbound : Hc * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j)
      ≤ CH * HmacroNext m pm ex S k := by
    have hEq : Hc * (HmacroNext m pm ex S k / cmin)
        = CH * HmacroNext m pm ex S k := by
      dsimp only [CH]
      ring
    rw [← hEq]
    exact hGmul
  have hfin : c0 * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j)
        + (2 * cT * αT * normL2Sq m (dtErrT m ex S k)
          + (3 * cT / (2 * αT)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
        + (2 * cT * αT * normL2Sq m (dtErrCa m ex S k)
          + (3 * cT / (2 * αT)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
        + (2 * (cT + cW) * αW * normL2Sq m (dtErrW m ex S k)
          + (3 * (cT + cW) / (2 * αW)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
        + (2 * cR * αR * normXRSq m (fun j => dtErrEta m ex S k j)
          + (3 * cR * K ^ 2 / (2 * αR)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
      ≤ η * Tdiss m ex S k + CH * HmacroNext m pm ex S k := by
    have hcombine : c0 * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j)
          + (2 * cT * αT * normL2Sq m (dtErrT m ex S k)
            + (3 * cT / (2 * αT)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
          + (2 * cT * αT * normL2Sq m (dtErrCa m ex S k)
            + (3 * cT / (2 * αT)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
          + (2 * (cT + cW) * αW * normL2Sq m (dtErrW m ex S k)
            + (3 * (cT + cW) / (2 * αW)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
          + (2 * cR * αR * normXRSq m (fun j => dtErrEta m ex S k j)
            + (3 * cR * K ^ 2 / (2 * αR)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j))
        = (2 * cT * αT * normL2Sq m (dtErrT m ex S k)
            + 2 * cT * αT * normL2Sq m (dtErrCa m ex S k)
            + 2 * (cT + cW) * αW * normL2Sq m (dtErrW m ex S k)
            + 2 * cR * αR * normXRSq m (fun j => dtErrEta m ex S k j))
          + Hc * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
      dsimp only [Hc]
      ring
    rw [hcombine]
    have htimeTotal : 2 * cT * αT * normL2Sq m (dtErrT m ex S k)
          + 2 * cT * αT * normL2Sq m (dtErrCa m ex S k)
          + 2 * (cT + cW) * αW * normL2Sq m (dtErrW m ex S k)
          + 2 * cR * αR * normXRSq m (fun j => dtErrEta m ex S k j)
        ≤ η * Tdiss m ex S k := by
      nlinarith [hTsT, hTsC, hTsW, hTsR, hη.le, hTdnn]
    nlinarith [htimeTotal, hHbound]
  refine ⟨hCH, ?_⟩
  calc volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
      ≤ (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          j2VolScalarMajorant (m := m) (pm := pm) hyp ex S reg k j * G j) := hbase
    _ = c0 * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j)
        + cT * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) * G j))
        + cT * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) * G j))
        + (cT + cW) * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) * G j))
        + cR * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            (j2VolRad (m := m) (pm := pm) ex S k j
              + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j)) := hdecomp
    _ ≤ _ := hsumAll
    _ ≤ η * Tdiss m ex S k + CH * HmacroNext m pm ex S k := hfin

theorem volWeightGradRate_young (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
        ≤ η * Tdiss m ex S k + C * HmacroNext m pm ex S k :=
  ⟨j2VolYoungCH hyp reg η, volWeightGradRate_young_explicit hyp tb ex S reg hE0
    hmain hcond hbox hx0 hxL ht0 htTe hη⟩

end E2E
end FVMNew
