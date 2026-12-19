import FVMNew.E2E.«09k_CleanJ2VolAbsorb»

set_option maxHeartbeats 1000000

/-!
# Scalar majorant for `j2WeightCoeffRate`

This file expands the explicit rate `j2WeightCoeffRate` into a linear majorant
in the absolute time-difference errors and the weighted radial time difference.
It is the bookkeeping step needed before applying Young to the volume weight
rate; no analytic assumption is introduced.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Weighted absolute radial time-difference error at one macro node. -/
noncomputable def j2VolRad (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k i : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m.Mr + 1), e2eRadW m r * |dtErrEta m ex S k i r|

/-- Sum of the radial weights. -/
noncomputable def j2VolRadSum (m : MeshSpec) : ℝ :=
  ∑ r ∈ Finset.range (m.Mr + 1), e2eRadW m r

theorem j2VolRad_nonneg (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k i : ℕ) : 0 ≤ j2VolRad (m := m) (pm := pm) ex S k i := by
  unfold j2VolRad
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (e2eRadW_nonneg m (by have := Finset.mem_range.mp hr; omega))
    (abs_nonneg _)

theorem j2VolRadSum_nonneg : 0 ≤ j2VolRadSum (m := m) := by
  unfold j2VolRadSum
  apply Finset.sum_nonneg
  intro r hr
  exact e2eRadW_nonneg m (by have := Finset.mem_range.mp hr; omega)

/-- Constant part of the scalar majorant. -/
noncomputable def j2VolC0 (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  let dT := hyp.lamMin * (1 - pm.eps0)
  let dC := 1 - pm.eps0
  let A0T := hyp.Cg3 * (reg.ETt + reg.ECat) / dT
    + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
        + hyp.lamMax * hyp.epsLip * reg.EWt) / dT ^ 2
  let A0C := hyp.Cg3 * (reg.ETt + reg.ECat) / dC
    + hyp.alphaCaMax * hyp.epsLip * reg.EWt / dC ^ 2
  let BKe := hyp.KeLip * (reg.EWt
    + (2 / m.Rf ^ 2) * reg.ECradt * j2VolRadSum (m := m))
  2 * hyp.KeMax * A0T
    + 2 * (hyp.alphaTMax / dT) * BKe
    + 2 * (pm.Da / pm.tau * hyp.epsMax) * A0C
    + (hyp.alphaCaMax / dC) * ((pm.Da / pm.tau) * hyp.epsLip) * reg.EWt
    + hyp.DwLip * reg.EWt

/-- Coefficient of the sum of adjacent absolute time differences. -/
noncomputable def j2VolCT (hyp : H1H2H3 m pm) : ℝ :=
  let dT := hyp.lamMin * (1 - pm.eps0)
  let dC := 1 - pm.eps0
  hyp.KeMax * ((hyp.Cg3 / dT) + hyp.alphaTMax * hyp.lamMax * hyp.epsLip / dT ^ 2)
    + (pm.Da / pm.tau * hyp.epsMax) * ((hyp.Cg3 / dC)
      + hyp.alphaCaMax * hyp.epsLip / dC ^ 2)

/-- Coefficient of the water time-difference / radial contributions. -/
noncomputable def j2VolCW (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  let dT := hyp.lamMin * (1 - pm.eps0)
  let dC := 1 - pm.eps0
  (hyp.alphaTMax / dT) * hyp.KeLip
    + (hyp.alphaCaMax / dC) * ((pm.Da / pm.tau) * hyp.epsLip)
    + hyp.DwLip

/-- Coefficient of the weighted radial absolute time differences. -/
noncomputable def j2VolCR (hyp : H1H2H3 m pm) : ℝ :=
  let dT := hyp.lamMin * (1 - pm.eps0)
  (hyp.alphaTMax / dT) * (hyp.KeLip * (2 / m.Rf ^ 2))

/-- Pointwise scalar majorant of `j2WeightCoeffRate`. -/
noncomputable def j2VolScalarMajorant (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  j2VolC0 (m := m) (pm := pm) hyp reg
    + j2VolCT (m := m) (pm := pm) hyp
        * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|
          + |dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|
          + |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|)
    + j2VolCW (m := m) (pm := pm) hyp reg
        * (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|)
    + j2VolCR (m := m) (pm := pm) hyp
        * (j2VolRad (m := m) (pm := pm) ex S k j
          + j2VolRad (m := m) (pm := pm) ex S k (j + 1))

theorem j2VolC0_nonneg (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) :
    0 ≤ j2VolC0 (m := m) (pm := pm) hyp reg := by
  dsimp only [j2VolC0]
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hTpos : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos hCpos
  have hrad := j2VolRadSum_nonneg (m := m)
  have hTmax : 0 ≤ hyp.alphaTMax :=
    le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
  have hKmax : 0 ≤ hyp.KeMax := le_trans hyp.KeMin_pos.le hyp.KeMin_le
  have hA0T : 0 ≤ hyp.Cg3 * (reg.ETt + reg.ECat) / (hyp.lamMin * (1 - pm.eps0))
      + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
          + hyp.lamMax * hyp.epsLip * reg.EWt)
          / (hyp.lamMin * (1 - pm.eps0)) ^ 2 := by
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hTpos.le
    · apply div_nonneg
      · apply mul_nonneg hTmax
        apply add_nonneg
        · exact mul_nonneg (by linarith [le_trans hyp.epsMin_pos.le hyp.epsMin_le])
            hyp.lamLip_nonneg
        · exact mul_nonneg (mul_nonneg (le_trans hyp.lamMin_pos.le hyp.lamMin_le)
            hyp.epsLip_nonneg) reg.EWt_nonneg
      · exact pow_pos hTpos 2 |>.le
  have hA0C : 0 ≤ hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
      + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2 := by
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hCpos.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg)
        reg.EWt_nonneg) (pow_pos hCpos 2).le
  have hBKe : 0 ≤ hyp.KeLip * (reg.EWt
      + (2 / m.Rf ^ 2) * reg.ECradt * j2VolRadSum (m := m)) := by
    apply mul_nonneg hyp.KeLip_nonneg
    apply add_nonneg reg.EWt_nonneg
    apply mul_nonneg
    · exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) reg.ECradt_nonneg
    · exact hrad
  have hDmax : 0 ≤ pm.Da / pm.tau * hyp.epsMax :=
    mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le)
      (le_trans hyp.epsMin_pos.le hyp.epsMin_le)
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · apply add_nonneg
        · apply mul_nonneg (mul_nonneg (by norm_num) hKmax) hA0T
        · apply mul_nonneg
          · apply mul_nonneg (by norm_num)
            exact div_nonneg hTmax hTpos.le
          · exact hBKe
      · apply mul_nonneg (mul_nonneg (by norm_num) hDmax) hA0C
    · exact mul_nonneg (mul_nonneg
        (div_nonneg hCmax hCpos.le)
        (mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsLip_nonneg))
        reg.EWt_nonneg
  · exact mul_nonneg hyp.DwLip_nonneg reg.EWt_nonneg

theorem j2VolCT_nonneg (hyp : H1H2H3 m pm) :
    0 ≤ j2VolCT (m := m) (pm := pm) hyp := by
  dsimp only [j2VolCT]
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hTpos : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos hCpos
  have hKmax : 0 ≤ hyp.KeMax := le_trans hyp.KeMin_pos.le hyp.KeMin_le
  have hTmax : 0 ≤ hyp.alphaTMax :=
    le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
  have hDmax : 0 ≤ pm.Da / pm.tau * hyp.epsMax :=
    mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le)
      (le_trans hyp.epsMin_pos.le hyp.epsMin_le)
  apply add_nonneg
  · apply mul_nonneg hKmax
    apply add_nonneg
    · exact div_nonneg hyp.Cg3_nonneg hTpos.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hTmax
        (le_trans hyp.lamMin_pos.le hyp.lamMin_le)) hyp.epsLip_nonneg)
        (pow_pos hTpos 2).le
  · apply mul_nonneg hDmax
    apply add_nonneg
    · exact div_nonneg hyp.Cg3_nonneg hCpos.le
    · exact div_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg) (pow_pos hCpos 2).le

theorem j2VolCW_nonneg (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) :
    0 ≤ j2VolCW (m := m) (pm := pm) hyp reg := by
  dsimp only [j2VolCW]
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hTpos : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos hCpos
  have hTmax : 0 ≤ hyp.alphaTMax :=
    le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
  apply add_nonneg
  · apply add_nonneg
    · exact mul_nonneg (div_nonneg hTmax hTpos.le) hyp.KeLip_nonneg
    · exact mul_nonneg (div_nonneg hCmax hCpos.le)
        (mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsLip_nonneg)
  · exact hyp.DwLip_nonneg

theorem j2VolCR_nonneg (hyp : H1H2H3 m pm) :
    0 ≤ j2VolCR (m := m) (pm := pm) hyp := by
  dsimp only [j2VolCR]
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hTpos : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos hCpos
  have hTmax : 0 ≤ hyp.alphaTMax :=
    le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  apply mul_nonneg (div_nonneg hTmax hTpos.le)
  apply mul_nonneg hyp.KeLip_nonneg
  exact div_nonneg (by norm_num) (sq_nonneg _)

theorem j2MuTRate_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    0 ≤ j2MuTRate (m := m) (pm := pm) hyp ex S reg k i := by
  unfold j2MuTRate
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hTpos : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos hCpos
  have hTmax : 0 ≤ hyp.alphaTMax :=
    le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  have hlamMax : 0 ≤ hyp.lamMax := le_trans hyp.lamMin_pos.le hyp.lamMin_le
  have hepsMax : 0 ≤ hyp.epsMax := le_trans hyp.epsMin_pos.le hyp.epsMin_le
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · apply add_nonneg
        · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
            (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hTpos.le
        · exact div_nonneg (mul_nonneg hTmax
            (add_nonneg (mul_nonneg (by linarith [hepsMax]) hyp.lamLip_nonneg)
              (mul_nonneg (mul_nonneg hlamMax hyp.epsLip_nonneg) reg.EWt_nonneg)))
            (pow_pos hTpos 2).le
      · exact mul_nonneg (div_nonneg hyp.Cg3_nonneg hTpos.le) (abs_nonneg _)
    · exact mul_nonneg (div_nonneg hyp.Cg3_nonneg hTpos.le) (abs_nonneg _)
  · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hTmax hlamMax)
      hyp.epsLip_nonneg) (pow_pos hTpos 2).le) (abs_nonneg _)

theorem j2MuCRate_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    0 ≤ j2MuCRate (m := m) (pm := pm) hyp ex S reg k i := by
  unfold j2MuCRate
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · apply add_nonneg
        · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
            (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hCpos.le
        · exact div_nonneg (mul_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg)
            reg.EWt_nonneg) (pow_pos hCpos 2).le
      · exact mul_nonneg (div_nonneg hyp.Cg3_nonneg hCpos.le) (abs_nonneg _)
    · exact mul_nonneg (div_nonneg hyp.Cg3_nonneg hCpos.le) (abs_nonneg _)
  · exact mul_nonneg (div_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg)
      (pow_pos hCpos 2).le) (abs_nonneg _)

theorem j2KeRate_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    0 ≤ j2KeRate (m := m) (pm := pm) hyp ex S reg k i := by
  unfold j2KeRate
  apply mul_nonneg hyp.KeLip_nonneg
  apply add_nonneg
  · apply add_nonneg reg.EWt_nonneg (abs_nonneg _)
  · apply mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
    apply Finset.sum_nonneg
    intro r hr
    exact mul_nonneg (e2eRadW_nonneg m (by have := Finset.mem_range.mp hr; omega))
      (add_nonneg reg.ECradt_nonneg (abs_nonneg _))

theorem j2DFaceRate_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ j2DFaceRate (m := m) (pm := pm) hyp ex S reg k j := by
  unfold j2DFaceRate
  apply mul_nonneg
  · exact mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsLip_nonneg
  · exact add_nonneg reg.EWt_nonneg (div_nonneg
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))

theorem j2DwFaceRate_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ j2DwFaceRate (m := m) (pm := pm) hyp ex S reg k j := by
  unfold j2DwFaceRate
  apply mul_nonneg hyp.DwLip_nonneg
  exact add_nonneg reg.EWt_nonneg (div_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))

theorem j2VolScalarMajorant_nonneg (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ j2VolScalarMajorant (m := m) (pm := pm) hyp ex S reg k j := by
  unfold j2VolScalarMajorant
  have hc0 := j2VolC0_nonneg (m := m) (pm := pm) hyp reg
  have hct := j2VolCT_nonneg (m := m) (pm := pm) hyp
  have hcw := j2VolCW_nonneg (m := m) (pm := pm) hyp reg
  have hcr := j2VolCR_nonneg (m := m) (pm := pm) hyp
  have hrj := j2VolRad_nonneg (m := m) (pm := pm) ex S k j
  have hrj1 := j2VolRad_nonneg (m := m) (pm := pm) ex S k (j + 1)
  have htriple : 0 ≤ |dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|
      + |dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|
      + |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)| := by
    positivity
  have hW : 0 ≤ |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)| := by positivity
  have hrad : 0 ≤ j2VolRad (m := m) (pm := pm) ex S k j
      + j2VolRad (m := m) (pm := pm) ex S k (j + 1) := by linarith
  nlinarith [mul_nonneg hct htriple, mul_nonneg hcw hW, mul_nonneg hcr hrad]

end E2E
end FVMNew
