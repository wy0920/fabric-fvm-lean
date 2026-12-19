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

theorem j2MuTRate_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    j2MuTRate (m := m) (pm := pm) hyp ex S reg k i
      ≤ (hyp.Cg3 * (reg.ETt + reg.ECat) / (hyp.lamMin * (1 - pm.eps0))
          + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
              + hyp.lamMax * hyp.epsLip * reg.EWt)
              / (hyp.lamMin * (1 - pm.eps0)) ^ 2)
        + (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0))
            + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
                / (hyp.lamMin * (1 - pm.eps0)) ^ 2)
          * (|dtErrT m ex S k i| + |dtErrCa m ex S k i| + |dtErrW m ex S k i|) := by
  unfold j2MuTRate
  have hd : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
  have hlamMax : 0 ≤ hyp.lamMax := le_trans hyp.lamMin_pos.le hyp.lamMin_le
  have haTW : 0 ≤ hyp.alphaTMax * hyp.lamMax * hyp.epsLip
      / (hyp.lamMin * (1 - pm.eps0)) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hTmax hlamMax) hyp.epsLip_nonneg)
      (pow_pos hd 2).le
  have haTT : 0 ≤ hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)) :=
    div_nonneg hyp.Cg3_nonneg hd.le
  have haT := abs_nonneg (dtErrT m ex S k i)
  have haC := abs_nonneg (dtErrCa m ex S k i)
  have haW := abs_nonneg (dtErrW m ex S k i)
  nlinarith [mul_nonneg haTW (add_nonneg haT haC), mul_nonneg haTT haW]

theorem j2MuCRate_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    j2MuCRate (m := m) (pm := pm) hyp ex S reg k i
      ≤ (hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
          + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2)
        + (hyp.Cg3 / (1 - pm.eps0)
            + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2)
          * (|dtErrT m ex S k i| + |dtErrCa m ex S k i| + |dtErrW m ex S k i|) := by
  unfold j2MuCRate
  have hCpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
  have haCW : 0 ≤ hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2 :=
    div_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg) (pow_pos hCpos 2).le
  have haCT : 0 ≤ hyp.Cg3 / (1 - pm.eps0) := div_nonneg hyp.Cg3_nonneg hCpos.le
  have haT := abs_nonneg (dtErrT m ex S k i)
  have haC := abs_nonneg (dtErrCa m ex S k i)
  have haW := abs_nonneg (dtErrW m ex S k i)
  nlinarith [mul_nonneg haCW (add_nonneg haT haC), mul_nonneg haCT haW]

theorem j2KeRate_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    j2KeRate (m := m) (pm := pm) hyp ex S reg k i
      ≤ hyp.KeLip * (reg.EWt
          + (2 / m.Rf ^ 2) * reg.ECradt * j2VolRadSum (m := m))
        + hyp.KeLip * |dtErrW m ex S k i|
        + (hyp.KeLip * (2 / m.Rf ^ 2)) * j2VolRad (m := m) (pm := pm) ex S k i := by
  unfold j2KeRate j2VolRad j2VolRadSum
  have hsplit : (∑ r ∈ Finset.range (m.Mr + 1),
        e2eRadW m r * (reg.ECradt + |dtErrEta m ex S k i r|))
      = reg.ECradt * (∑ r ∈ Finset.range (m.Mr + 1), e2eRadW m r)
        + (∑ r ∈ Finset.range (m.Mr + 1), e2eRadW m r * |dtErrEta m ex S k i r|) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hsplit]
  apply le_of_eq
  ring

theorem j2DFaceRate_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    j2DFaceRate (m := m) (pm := pm) hyp ex S reg k j
      ≤ (pm.Da / pm.tau) * hyp.epsLip
          * (reg.EWt + |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) := by
  unfold j2DFaceRate
  have ha := abs_nonneg (dtErrW m ex S k j)
  have hb := abs_nonneg (dtErrW m ex S k (j + 1))
  have hcoef : 0 ≤ (pm.Da / pm.tau) * hyp.epsLip :=
    mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsLip_nonneg
  nlinarith [mul_nonneg hcoef (add_nonneg ha hb)]

theorem j2DwFaceRate_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    j2DwFaceRate (m := m) (pm := pm) hyp ex S reg k j
      ≤ hyp.DwLip * (reg.EWt + |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) := by
  unfold j2DwFaceRate
  have ha := abs_nonneg (dtErrW m ex S k j)
  have hb := abs_nonneg (dtErrW m ex S k (j + 1))
  have hcoef : 0 ≤ hyp.DwLip := hyp.DwLip_nonneg
  nlinarith [mul_nonneg hcoef (add_nonneg ha hb)]

theorem j2WeightCoeffRate_le_majorant (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
      ≤ j2VolScalarMajorant (m := m) (pm := pm) hyp ex S reg k j := by
  let dT : ℝ := hyp.lamMin * (1 - pm.eps0)
  let dC : ℝ := 1 - pm.eps0
  let A0T : ℝ := hyp.Cg3 * (reg.ETt + reg.ECat) / dT
    + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
        + hyp.lamMax * hyp.epsLip * reg.EWt) / dT ^ 2
  let A0C : ℝ := hyp.Cg3 * (reg.ETt + reg.ECat) / dC
    + hyp.alphaCaMax * hyp.epsLip * reg.EWt / dC ^ 2
  let bMT : ℝ := hyp.Cg3 / dT + hyp.alphaTMax * hyp.lamMax * hyp.epsLip / dT ^ 2
  let bMC : ℝ := hyp.Cg3 / dC + hyp.alphaCaMax * hyp.epsLip / dC ^ 2
  let BKe : ℝ := hyp.KeLip * (reg.EWt
    + (2 / m.Rf ^ 2) * reg.ECradt * j2VolRadSum (m := m))
  let bKeW : ℝ := hyp.KeLip
  let bKeRad : ℝ := hyp.KeLip * (2 / m.Rf ^ 2)
  let Dcoef : ℝ := (pm.Da / pm.tau) * hyp.epsLip
  let K1 : ℝ := hyp.KeMax
  let K2 : ℝ := hyp.alphaTMax / dT
  let K3 : ℝ := pm.Da / pm.tau * hyp.epsMax
  let K4 : ℝ := hyp.alphaCaMax / dC
  let trj : ℝ := |dtErrT m ex S k j| + |dtErrCa m ex S k j| + |dtErrW m ex S k j|
  let trj1 : ℝ := |dtErrT m ex S k (j + 1)| + |dtErrCa m ex S k (j + 1)|
    + |dtErrW m ex S k (j + 1)|
  let wj : ℝ := |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|
  let rj : ℝ := j2VolRad (m := m) (pm := pm) ex S k j
    + j2VolRad (m := m) (pm := pm) ex S k (j + 1)
  have hMuTj : j2MuTRate (m := m) (pm := pm) hyp ex S reg k j ≤ A0T + bMT * trj := by
    simpa only [A0T, bMT, dT, trj] using j2MuTRate_bound (m := m) (pm := pm) hyp ex S reg k j
  have hMuTj1 : j2MuTRate (m := m) (pm := pm) hyp ex S reg k (j + 1)
      ≤ A0T + bMT * trj1 := by
    simpa only [A0T, bMT, dT, trj1] using j2MuTRate_bound (m := m) (pm := pm) hyp ex S reg k (j + 1)
  have hMuCj : j2MuCRate (m := m) (pm := pm) hyp ex S reg k j ≤ A0C + bMC * trj := by
    simpa only [A0C, bMC, dC, trj] using j2MuCRate_bound (m := m) (pm := pm) hyp ex S reg k j
  have hMuCj1 : j2MuCRate (m := m) (pm := pm) hyp ex S reg k (j + 1)
      ≤ A0C + bMC * trj1 := by
    simpa only [A0C, bMC, dC, trj1] using j2MuCRate_bound (m := m) (pm := pm) hyp ex S reg k (j + 1)
  have hKej : j2KeRate (m := m) (pm := pm) hyp ex S reg k j
      ≤ BKe + bKeW * |dtErrW m ex S k j|
        + bKeRad * j2VolRad (m := m) (pm := pm) ex S k j := by
    simpa only [BKe, bKeW, bKeRad] using j2KeRate_bound (m := m) (pm := pm) hyp ex S reg k j
  have hKej1 : j2KeRate (m := m) (pm := pm) hyp ex S reg k (j + 1)
      ≤ BKe + bKeW * |dtErrW m ex S k (j + 1)|
        + bKeRad * j2VolRad (m := m) (pm := pm) ex S k (j + 1) := by
    simpa only [BKe, bKeW, bKeRad] using j2KeRate_bound (m := m) (pm := pm) hyp ex S reg k (j + 1)
  have hDF : j2DFaceRate (m := m) (pm := pm) hyp ex S reg k j
      ≤ Dcoef * (reg.EWt + wj) := by
    simpa only [Dcoef, wj, add_assoc] using j2DFaceRate_bound (m := m) (pm := pm) hyp ex S reg k j
  have hDW : j2DwFaceRate (m := m) (pm := pm) hyp ex S reg k j
      ≤ hyp.DwLip * (reg.EWt + wj) := by
    simpa only [wj, add_assoc] using j2DwFaceRate_bound (m := m) (pm := pm) hyp ex S reg k j
  have htrj_nn : 0 ≤ trj := by dsimp only [trj]; positivity
  have htrj1_nn : 0 ≤ trj1 := by dsimp only [trj1]; positivity
  have hwj_nn : 0 ≤ wj := by dsimp only [wj]; positivity
  have hTavg : (j2MuTRate (m := m) (pm := pm) hyp ex S reg k j
        + j2MuTRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2
      ≤ 2 * A0T + bMT * (trj + trj1) := by
    have hnn := add_nonneg (j2MuTRate_nonneg hyp ex S reg k j)
      (j2MuTRate_nonneg hyp ex S reg k (j + 1))
    nlinarith
  have hCavg : (j2MuCRate (m := m) (pm := pm) hyp ex S reg k j
        + j2MuCRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2
      ≤ 2 * A0C + bMC * (trj + trj1) := by
    have hnn := add_nonneg (j2MuCRate_nonneg hyp ex S reg k j)
      (j2MuCRate_nonneg hyp ex S reg k (j + 1))
    nlinarith
  have hKeAvg : (j2KeRate (m := m) (pm := pm) hyp ex S reg k j
        + j2KeRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2
      ≤ 2 * BKe + bKeW * wj + bKeRad * rj := by
    have hnn := add_nonneg (j2KeRate_nonneg hyp ex S reg k j)
      (j2KeRate_nonneg hyp ex S reg k (j + 1))
    have hw1 : |dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)| = wj := rfl
    dsimp only [rj]
    nlinarith
  have hK1nn : 0 ≤ K1 := by dsimp only [K1]; exact le_trans hyp.KeMin_pos.le hyp.KeMin_le
  have hK2nn : 0 ≤ K2 := by
    dsimp only [K2]
    have hdTpos : 0 < dT := mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
    exact div_nonneg (le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le) hdTpos.le
  have hK3nn : 0 ≤ K3 := by
    dsimp only [K3]
    exact mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le)
      (le_trans hyp.epsMin_pos.le hyp.epsMin_le)
  have hK4nn : 0 ≤ K4 := by
    dsimp only [K4]
    exact div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
      (sub_pos.mpr hyp.eps0_lt_one).le
  have hDwnn : 0 ≤ hyp.DwLip := hyp.DwLip_nonneg
  have hterm1 := mul_le_mul_of_nonneg_right hTavg hK1nn
  have hterm2 := mul_le_mul_of_nonneg_left hKeAvg hK2nn
  have hterm3 := mul_le_mul_of_nonneg_right hCavg hK3nn
  have hterm4 := mul_le_mul_of_nonneg_left hDF hK4nn
  have hterm5 := hDW
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hterm5
  have hweight_eq : j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
      = ((j2MuTRate (m := m) (pm := pm) hyp ex S reg k j
          + j2MuTRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2) * hyp.KeMax
        + (hyp.alphaTMax / dT)
            * ((j2KeRate (m := m) (pm := pm) hyp ex S reg k j
              + j2KeRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2)
        + ((j2MuCRate (m := m) (pm := pm) hyp ex S reg k j
          + j2MuCRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2)
            * (pm.Da / pm.tau * hyp.epsMax)
        + (hyp.alphaCaMax / dC) * j2DFaceRate (m := m) (pm := pm) hyp ex S reg k j
        + j2DwFaceRate (m := m) (pm := pm) hyp ex S reg k j := by
    unfold j2WeightCoeffRate
    dsimp only [dC]
  rw [hweight_eq]
  have hsum' := hsum
  dsimp only [K1, K2, K3, K4] at hsum'
  refine hsum'.trans (le_of_eq ?_)
  dsimp only [j2VolScalarMajorant, j2VolC0, j2VolCT, j2VolCW, j2VolCR,
    A0T, A0C, BKe, bKeW, bKeRad, bMT, bMC, Dcoef, dT, dC,
    trj, trj1, wj, rj]
  ring

/-- The volume coefficient bound `R` is now explicit: the finite sum of the
pointwise scalar majorants. -/
theorem J2_clean_step_explicitScalar (hyp : H1H2H3 m pm) (tb : TruncationBounds)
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
    let R := ∑ j ∈ Finset.range m.M,
      j2VolScalarMajorant (m := m) (pm := pm) hyp ex S reg k j
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      J2 m pm ex S (k + 1)
        ≤ -(HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt
          + ηb * Tdiss m ex S k
          + Cb * m.dx
          + η * Tdiss m ex S (k + 1)
          + (R / j2VolCmin (m := m) (pm := pm) hyp) * HmacroNext m pm ex S k
          + (j2StepC (m := m) (pm := pm) hyp ex reg / η)
              * HmacroNext m pm ex S (k + 1) := by
  intro R
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    exact Finset.sum_nonneg (fun j hj =>
      j2VolScalarMajorant_nonneg (m := m) (pm := pm) hyp ex S reg k j)
  have hR : ∀ j ∈ Finset.range m.M,
      j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j ≤ R := by
    intro j hj
    refine (j2WeightCoeffRate_le_majorant (m := m) (pm := pm)
      hyp ex S reg k j).trans ?_
    exact Finset.single_le_sum (fun i hi =>
      j2VolScalarMajorant_nonneg (m := m) (pm := pm) hyp ex S reg k i) hj
  simpa only [R] using J2_clean_step_volCoeffBound (m := m) (pm := pm)
    hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk hbox0 hbox1 hx0 hxL
    ht0 htTe ht0' htTe' hη hηb hR0 hR

end E2E
end FVMNew
