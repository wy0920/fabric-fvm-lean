import FVMNew.E2E.«09b_CleanJ2weight»

set_option maxHeartbeats 1000000

/-!
# Remove the explicit `1 / dt` from the volume weight-difference term

Every summand of `volWeightDiffBound` carries a factor `dt` (through
`muTTimeBound`, `muCTimeBound`, `keTimeBound`, `dFaceTimeBound`, and
`dwFaceTimeBound`).  This file names the remaining rates and proves the exact
identity

`volWeightDiffBound k / dt = volWeightRate k`.

This is a coefficient-rate identity for the volume component, not a bound
on the full `J2` step.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- `muTTimeBound` without its time-step factor. -/
noncomputable def j2MuTRate (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) : ℝ :=
  hyp.Cg3 * (reg.ETt + reg.ECat) / (hyp.lamMin * (1 - pm.eps0))
    + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
        + hyp.lamMax * hyp.epsLip * reg.EWt)
        / (hyp.lamMin * (1 - pm.eps0)) ^ 2
    + (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0))) * |dtErrT m ex S k i|
    + (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0))) * |dtErrCa m ex S k i|
    + (hyp.alphaTMax * hyp.lamMax * hyp.epsLip
        / (hyp.lamMin * (1 - pm.eps0)) ^ 2) * |dtErrW m ex S k i|

theorem muTTimeBound_eq_dt_mul_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k i : ℕ) :
    muTTimeBound hyp ex S reg k i
      = m.dt * j2MuTRate (m := m) (pm := pm) hyp ex S reg k i := by
  rw [muTTimeBound_eq_dt_affine]
  rfl

/-- `muCTimeBound` without its time-step factor. -/
noncomputable def j2MuCRate (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) : ℝ :=
  hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
    + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2
    + (hyp.Cg3 / (1 - pm.eps0)) * |dtErrT m ex S k i|
    + (hyp.Cg3 / (1 - pm.eps0)) * |dtErrCa m ex S k i|
    + (hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2) * |dtErrW m ex S k i|

theorem muCTimeBound_eq_dt_mul_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k i : ℕ) :
    muCTimeBound hyp ex S reg k i
      = m.dt * j2MuCRate (m := m) (pm := pm) hyp ex S reg k i := by
  rw [muCTimeBound_eq_dt_affine]
  rfl

/-- `keTimeBound` without its time-step factor. -/
noncomputable def j2KeRate (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) : ℝ :=
  hyp.KeLip *
    (reg.EWt + |dtErrW m ex S k i|
      + (2 / m.Rf ^ 2) * ∑ r ∈ Finset.range (m.Mr + 1),
          e2eRadW m r * (reg.ECradt + |dtErrEta m ex S k i r|))

theorem keTimeBound_eq_dt_mul_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k i : ℕ) :
    keTimeBound hyp ex S reg k i
      = m.dt * j2KeRate (m := m) (pm := pm) hyp ex S reg k i := by
  unfold keTimeBound j2KeRate
  ring

/-- `dFaceTimeBound` without its time-step factor. -/
noncomputable def j2DFaceRate (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  (pm.Da / pm.tau) * hyp.epsLip
    * (reg.EWt + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2)

theorem dFaceTimeBound_eq_dt_mul_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) :
    dFaceTimeBound hyp ex S reg k j
      = m.dt * j2DFaceRate (m := m) (pm := pm) hyp ex S reg k j := by
  unfold dFaceTimeBound j2DFaceRate
  ring

/-- `dwFaceTimeBound` without its time-step factor. -/
noncomputable def j2DwFaceRate (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  hyp.DwLip * (reg.EWt + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2)

theorem dwFaceTimeBound_eq_dt_mul_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) :
    dwFaceTimeBound hyp ex S reg k j
      = m.dt * j2DwFaceRate (m := m) (pm := pm) hyp ex S reg k j := by
  unfold dwFaceTimeBound j2DwFaceRate
  ring

/-- The rate form of `weightCoeffTimeBound`. -/
noncomputable def j2WeightCoeffRate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  ((j2MuTRate (m := m) (pm := pm) hyp ex S reg k j
      + j2MuTRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2) * hyp.KeMax
    + (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
        * ((j2KeRate (m := m) (pm := pm) hyp ex S reg k j
          + j2KeRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2)
    + ((j2MuCRate (m := m) (pm := pm) hyp ex S reg k j
      + j2MuCRate (m := m) (pm := pm) hyp ex S reg k (j + 1)) / 2)
        * (pm.Da / pm.tau * hyp.epsMax)
    + (hyp.alphaCaMax / (1 - pm.eps0))
        * j2DFaceRate (m := m) (pm := pm) hyp ex S reg k j
    + j2DwFaceRate (m := m) (pm := pm) hyp ex S reg k j

theorem weightCoeffTimeBound_eq_dt_mul_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) :
    weightCoeffTimeBound hyp ex S reg k j
      = m.dt * j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j := by
  unfold weightCoeffTimeBound avgMuTKeCoeffBound avgMuCDcoeffBound
  rw [muTTimeBound_eq_dt_mul_rate hyp ex S reg k j,
    muTTimeBound_eq_dt_mul_rate hyp ex S reg k (j + 1),
    keTimeBound_eq_dt_mul_rate hyp ex S reg k j,
    keTimeBound_eq_dt_mul_rate hyp ex S reg k (j + 1),
    muCTimeBound_eq_dt_mul_rate hyp ex S reg k j,
    muCTimeBound_eq_dt_mul_rate hyp ex S reg k (j + 1),
    dFaceTimeBound_eq_dt_mul_rate hyp ex S reg k j,
    dwFaceTimeBound_eq_dt_mul_rate hyp ex S reg k j]
  unfold j2WeightCoeffRate
  ring

/-- The time-step-free volume weight-difference rate. -/
noncomputable def volWeightRate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
    j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j

theorem volWeightDiffBound_div_dt_eq_rate (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) :
    volWeightDiffBound hyp ex S reg k / m.dt
      = volWeightRate (m := m) (pm := pm) hyp ex S reg k := by
  unfold volWeightDiffBound volWeightRate
  have hsum : (∑ j ∈ Finset.range m.M, weightCoeffTimeBound hyp ex S reg k j)
      = m.dt * (∑ j ∈ Finset.range m.M,
          j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact weightCoeffTimeBound_eq_dt_mul_rate hyp ex S reg k j
  rw [hsum]
  field_simp [ne_of_gt m.dt_pos]

end E2E
end FVMNew
