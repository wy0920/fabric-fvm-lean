import FVMNew.E2E.«09y_CleanJ237J4Sum»

set_option maxHeartbeats 1000000

/-!
# First clean step for `J4conv`

The old `J4CoeffBound` contains a factor `1/dx`.  Multiplied by the outer
`dx` of `J4conv`, this factor cancels *before* any absolute-value or Young
estimate.  We isolate that cancellation in a pointwise bound by layer-`k`
errors only; no `1/dx` remains.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- The error-only majorant produced after cancelling the `dx` factor of
`J4CoeffBound`. -/
noncomputable def j4convErrMajorant (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  avg (fun i => |errW ex S k i|) j
    + (|errCa ex S k j| + |errCa ex S k (j + 1)|)
    + (|errT ex S k j| + |errT ex S k (j + 1)|)

noncomputable def j4convErrK (hyp : H1H2H3 m pm) : ℝ :=
  |pm.Cva| * |pm.Kx_mu * pm.Rv|
    * (2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
        + hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) + hyp.epsMax)

theorem j4convErrK_nonneg (hyp : H1H2H3 m pm) : 0 ≤ j4convErrK (m := m) (pm := pm) hyp := by
  unfold j4convErrK
  have ha := hyp.epsLip_nonneg
  have hE := le_trans hyp.epsMin_pos.le hyp.epsMin_le
  have hT := TBoundAbs_nonneg hyp
  have hC := CaBoundAbs_nonneg hyp
  positivity

theorem j4convErrMajorant_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    0 ≤ j4convErrMajorant (m := m) (pm := pm) hyp ex S k j := by
  unfold j4convErrMajorant
  have h1 : 0 ≤ avg (fun i => |errW ex S k i|) j := by
    unfold avg
    positivity
  have h2 : 0 ≤ |errCa ex S k j| + |errCa ex S k (j + 1)| := by positivity
  have h3 : 0 ≤ |errT ex S k j| + |errT ex S k (j + 1)| := by positivity
  linarith

theorem dx_mul_J4CoeffBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    m.dx * J4CoeffBound hyp ex S k j
      ≤ j4convErrK (m := m) (pm := pm) hyp
          * j4convErrMajorant (m := m) (pm := pm) hyp ex S k j := by
  let Kx : ℝ := |pm.Kx_mu * pm.Rv|
  let A : ℝ := 2 * CaBoundAbs hyp * TBoundAbs hyp
  let K : ℝ := |pm.Cva| * Kx
  have hCva := abs_nonneg pm.Cva
  have hKx := abs_nonneg (pm.Kx_mu * pm.Rv)
  have hAcoef : 0 ≤ A := by
    dsimp only [A]
    have hC := CaBoundAbs_nonneg hyp
    have hT := TBoundAbs_nonneg hyp
    positivity
  have hT := TBoundAbs_nonneg hyp
  have hC := CaBoundAbs_nonneg hyp
  have hepsLip := hyp.epsLip_nonneg
  have hepsMax := le_trans hyp.epsMin_pos.le hyp.epsMin_le
  have hepsFace : 0 ≤ avg (fun i => |errW ex S k i|) j := by
    unfold avg; positivity
  have hCa : 0 ≤ |errCa ex S k j| + |errCa ex S k (j + 1)| := by positivity
  have hTerr : 0 ≤ |errT ex S k j| + |errT ex S k (j + 1)| := by positivity
  let Eca : ℝ := |errCa ex S k j| + |errCa ex S k (j + 1)|
  let Etr : ℝ := |errT ex S k j| + |errT ex S k (j + 1)|
  have hEca : 0 ≤ Eca := by dsimp only [Eca]; positivity
  have hEtr : 0 ≤ Etr := by dsimp only [Etr]; positivity
  have hfirstnn : 0 ≤ 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp := by positivity
  have hsecnn : 0 ≤ hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) :=
    mul_nonneg hepsMax (add_nonneg hT hC)
  unfold J4CoeffBound epsFaceDiffBound uDiscBoundAbs uDiscDiffBound
  rw [mul_add, mul_add]
  have hEq1 : m.dx * (|pm.Cva| * (hyp.epsLip * avg (fun i => |errW ex S k i|) j
        * (|pm.Kx_mu * pm.Rv| * (2 * CaBoundAbs hyp * TBoundAbs hyp / m.dx)))
      ) = (|pm.Cva| * Kx * (hyp.epsLip * A)) * avg (fun i => |errW ex S k i|) j := by
    dsimp only [Kx, A]
    field_simp [ne_of_gt m.dx_pos]
  have hEq2 : m.dx * (|pm.Cva| * (hyp.epsMax *
        (|pm.Kx_mu * pm.Rv| *
          ((TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr) / m.dx))))
      = (|pm.Cva| * Kx * hyp.epsMax) *
          (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr) := by
    dsimp only [Kx]
    field_simp [ne_of_gt m.dx_pos]
  rw [hEq1, hEq2]
  have hcoef1 : |pm.Cva| * Kx * (hyp.epsLip * A)
      ≤ j4convErrK (m := m) (pm := pm) hyp := by
    unfold j4convErrK
    dsimp only [Kx, A]
    have hle : 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
        ≤ 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
          + hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) + hyp.epsMax := by
      linarith [hsecnn, hepsMax]
    have hm := mul_le_mul_of_nonneg_left hle (mul_nonneg hCva hKx)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
  have hcoef2 : |pm.Cva| * Kx * hyp.epsMax
        * (TBoundAbs hyp + CaBoundAbs hyp)
      ≤ j4convErrK (m := m) (pm := pm) hyp := by
    unfold j4convErrK
    dsimp only [Kx]
    have hle : hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp)
        ≤ 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
          + hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) + hyp.epsMax := by
      linarith [hfirstnn, hepsMax]
    have hm := mul_le_mul_of_nonneg_left hle (mul_nonneg hCva hKx)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
  have h1 : |pm.Cva| * Kx * (hyp.epsLip * A)
        * avg (fun i => |errW ex S k i|) j
      ≤ j4convErrK (m := m) (pm := pm) hyp
          * avg (fun i => |errW ex S k i|) j :=
    mul_le_mul_of_nonneg_right hcoef1 hepsFace
  have hfactor : TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr
      ≤ (TBoundAbs hyp + CaBoundAbs hyp) * (Eca + Etr) := by
    nlinarith [hT, hC, hEca, hEtr]
  have h2 : |pm.Cva| * Kx * hyp.epsMax *
        (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr)
      ≤ j4convErrK (m := m) (pm := pm) hyp * (Eca + Etr) := by
    calc |pm.Cva| * Kx * hyp.epsMax *
          (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr)
        = (|pm.Cva| * Kx * hyp.epsMax)
            * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr) := by ring
      _ ≤ (|pm.Cva| * Kx * hyp.epsMax)
            * ((TBoundAbs hyp + CaBoundAbs hyp) * (Eca + Etr)) :=
          mul_le_mul_of_nonneg_left hfactor (mul_nonneg (mul_nonneg hCva hKx) hepsMax)
      _ = (|pm.Cva| * Kx * hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp))
            * (Eca + Etr) := by ring
      _ ≤ j4convErrK (m := m) (pm := pm) hyp * (Eca + Etr) :=
          mul_le_mul_of_nonneg_right hcoef2 (add_nonneg hEca hEtr)
  unfold j4convErrMajorant
  rw [show avg (fun i => |errW ex S k i|) j
        + (|errCa ex S k j| + |errCa ex S k (j + 1)|)
        + (|errT ex S k j| + |errT ex S k (j + 1)|)
      = avg (fun i => |errW ex S k i|) j + (Eca + Etr) by
        dsimp only [Eca, Etr]; ring]
  calc (|pm.Cva| * Kx * (hyp.epsLip * A) * avg (fun i => |errW ex S k i|) j
        + |pm.Cva| * Kx * hyp.epsMax * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr))
      ≤ j4convErrK (m := m) (pm := pm) hyp * avg (fun i => |errW ex S k i|) j
          + j4convErrK (m := m) (pm := pm) hyp * (Eca + Etr) := add_le_add h1 h2
    _ = j4convErrK (m := m) (pm := pm) hyp
          * (avg (fun i => |errW ex S k i|) j + (Eca + Etr)) := by ring

noncomputable def j4convBK (hyp : H1H2H3 m pm) : ℝ :=
  |pm.Kx_mu * pm.Rv| *
    (2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
      + hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) + hyp.epsMax)

theorem j4convBK_nonneg (hyp : H1H2H3 m pm) : 0 ≤ j4convBK (m := m) (pm := pm) hyp := by
  unfold j4convBK
  have hC := CaBoundAbs_nonneg hyp
  have hT := TBoundAbs_nonneg hyp
  have he := hyp.epsLip_nonneg
  have hE := le_trans hyp.epsMin_pos.le hyp.epsMin_le
  positivity

theorem dx_mul_J4BCoeffBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    m.dx * J4BCoeffBound hyp ex S k j
      ≤ j4convBK (m := m) (pm := pm) hyp
          * j4convErrMajorant (m := m) (pm := pm) hyp ex S k j := by
  let Kx : ℝ := |pm.Kx_mu * pm.Rv|
  let A : ℝ := 2 * CaBoundAbs hyp * TBoundAbs hyp
  have hKx := abs_nonneg (pm.Kx_mu * pm.Rv)
  have hT := TBoundAbs_nonneg hyp
  have hC := CaBoundAbs_nonneg hyp
  have hepsLip := hyp.epsLip_nonneg
  have hepsMax := le_trans hyp.epsMin_pos.le hyp.epsMin_le
  have hepsFace : 0 ≤ avg (fun i => |errW ex S k i|) j := by
    unfold avg; positivity
  let Eca : ℝ := |errCa ex S k j| + |errCa ex S k (j + 1)|
  let Etr : ℝ := |errT ex S k j| + |errT ex S k (j + 1)|
  have hEca : 0 ≤ Eca := by dsimp only [Eca]; positivity
  have hEtr : 0 ≤ Etr := by dsimp only [Etr]; positivity
  have hfirstnn : 0 ≤ 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp := by positivity
  have hsecnn : 0 ≤ hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) :=
    mul_nonneg hepsMax (add_nonneg hT hC)
  unfold J4BCoeffBound epsFaceDiffBound uDiscBoundAbs uDiscDiffBound
  rw [mul_add]
  have hEq1 : m.dx * (hyp.epsLip * avg (fun i => |errW ex S k i|) j
        * (|pm.Kx_mu * pm.Rv| * (2 * CaBoundAbs hyp * TBoundAbs hyp / m.dx)))
      = (Kx * (hyp.epsLip * A)) * avg (fun i => |errW ex S k i|) j := by
    dsimp only [Kx, A]
    field_simp [ne_of_gt m.dx_pos]
  have hEq2 : m.dx * (hyp.epsMax *
        (|pm.Kx_mu * pm.Rv| *
          ((TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr) / m.dx)))
      = (Kx * hyp.epsMax) * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr) := by
    dsimp only [Kx]
    field_simp [ne_of_gt m.dx_pos]
  rw [hEq1, hEq2]
  have hcoef1 : Kx * (hyp.epsLip * A) ≤ j4convBK (m := m) (pm := pm) hyp := by
    unfold j4convBK
    dsimp only [Kx, A]
    have hle : 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
        ≤ 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
          + hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) + hyp.epsMax := by
      linarith [hsecnn, hepsMax]
    have hm := mul_le_mul_of_nonneg_left hle hKx
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
  have hcoef2 : Kx * hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp)
      ≤ j4convBK (m := m) (pm := pm) hyp := by
    unfold j4convBK
    dsimp only [Kx]
    have hle : hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp)
        ≤ 2 * hyp.epsLip * CaBoundAbs hyp * TBoundAbs hyp
          + hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp) + hyp.epsMax := by
      linarith [hfirstnn, hepsMax]
    have hm := mul_le_mul_of_nonneg_left hle hKx
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
  have h1 : Kx * (hyp.epsLip * A) * avg (fun i => |errW ex S k i|) j
      ≤ j4convBK (m := m) (pm := pm) hyp * avg (fun i => |errW ex S k i|) j :=
    mul_le_mul_of_nonneg_right hcoef1 hepsFace
  have hfactor : TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr
      ≤ (TBoundAbs hyp + CaBoundAbs hyp) * (Eca + Etr) := by
    nlinarith [hT, hC, hEca, hEtr]
  have h2 : Kx * hyp.epsMax * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr)
      ≤ j4convBK (m := m) (pm := pm) hyp * (Eca + Etr) := by
    calc Kx * hyp.epsMax * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr)
        = (Kx * hyp.epsMax) * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr) := by ring
      _ ≤ (Kx * hyp.epsMax) * ((TBoundAbs hyp + CaBoundAbs hyp) * (Eca + Etr)) :=
          mul_le_mul_of_nonneg_left hfactor (mul_nonneg hKx hepsMax)
      _ = (Kx * hyp.epsMax * (TBoundAbs hyp + CaBoundAbs hyp)) * (Eca + Etr) := by ring
      _ ≤ j4convBK (m := m) (pm := pm) hyp * (Eca + Etr) :=
          mul_le_mul_of_nonneg_right hcoef2 (add_nonneg hEca hEtr)
  unfold j4convErrMajorant
  rw [show avg (fun i => |errW ex S k i|) j
        + (|errCa ex S k j| + |errCa ex S k (j + 1)|)
        + (|errT ex S k j| + |errT ex S k (j + 1)|)
      = avg (fun i => |errW ex S k i|) j + (Eca + Etr) by
        dsimp only [Eca, Etr]; ring]
  calc Kx * (hyp.epsLip * A) * avg (fun i => |errW ex S k i|) j
        + Kx * hyp.epsMax * (TBoundAbs hyp * Eca + CaBoundAbs hyp * Etr)
      ≤ j4convBK (m := m) (pm := pm) hyp * avg (fun i => |errW ex S k i|) j
          + j4convBK (m := m) (pm := pm) hyp * (Eca + Etr) := add_le_add h1 h2
    _ = j4convBK (m := m) (pm := pm) hyp
          * (avg (fun i => |errW ex S k i|) j + (Eca + Etr)) := by ring

end E2E
end FVMNew
