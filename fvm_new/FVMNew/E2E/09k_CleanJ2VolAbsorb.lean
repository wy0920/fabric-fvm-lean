import FVMNew.E2E.«09j_CleanJ2VolGrad»

set_option maxHeartbeats 1000000

/-!
# Absorb the gradient-retaining volume weight rate into `HmacroNext`

Once the scalar coefficient rate `j2WeightCoeffRate k j` is bounded by a
constant `R`, the retained squared gradients in `volWeightGradRate k` are
absorbed into `HmacroNext k` using the positive lower bounds on the three
energy weights.  No time-error absorption is needed for this step.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Common positive lower bound for the three weights in `HmacroNext`. -/
noncomputable def j2VolCmin (hyp : H1H2H3 m pm) : ℝ :=
  min (j3KappaT (m := m) (pm := pm) hyp)
    (min (j3KappaC (m := m) (pm := pm) hyp) hyp.DwMin)

theorem j2VolCmin_pos (hyp : H1H2H3 m pm) : 0 < j2VolCmin (m := m) (pm := pm) hyp := by
  unfold j2VolCmin
  exact lt_min (j3KappaT_pos hyp) (lt_min (j3KappaC_pos hyp) hyp.DwMin_pos)

theorem j2VolCmin_le_T (hyp : H1H2H3 m pm) :
    j2VolCmin (m := m) (pm := pm) hyp ≤ j3KappaT (m := m) (pm := pm) hyp :=
  min_le_left _ _

theorem j2VolCmin_le_C (hyp : H1H2H3 m pm) :
    j2VolCmin (m := m) (pm := pm) hyp ≤ j3KappaC (m := m) (pm := pm) hyp :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem j2VolCmin_le_W (hyp : H1H2H3 m pm) :
    j2VolCmin (m := m) (pm := pm) hyp ≤ hyp.DwMin :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Pointwise coefficient bound absorption for the volume weight rate. -/
theorem volWeightGradRate_le_of_coeff_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ j ∈ Finset.range m.M,
      j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j ≤ R) :
    volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
      ≤ (R / j2VolCmin (m := m) (pm := pm) hyp) * HmacroNext m pm ex S k := by
  let cmin : ℝ := j2VolCmin (m := m) (pm := pm) hyp
  have hcpos : 0 < cmin := j2VolCmin_pos hyp
  have hfull := HmacroNext_ge_full_grad (m := m) (pm := pm) hyp ex S hbox hx ht htTe
  have hpoint : (∑ j ∈ Finset.range m.M,
        j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
          * ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
      ≤ (R / cmin) * (∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let aT : ℝ := dxDiff m.dx (errT ex S (k + 1)) j
    let aC : ℝ := dxDiff m.dx (errCa ex S (k + 1)) j
    let aW : ℝ := dxDiff m.dx (errW ex S (k + 1)) j
    have hGnn : 0 ≤ aT ^ 2 + aC ^ 2 + aW ^ 2 := by positivity
    have hrate : j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j ≤ R := hR j hj
    have hwT : cmin ≤ j3WeightT hyp S k j :=
      le_trans (j2VolCmin_le_T hyp)
        (j3WeightT_ge hyp S hbox (Finset.mem_range.mp hj) hx ht htTe)
    have hwC : cmin ≤ j3WeightC hyp S k j :=
      le_trans (j2VolCmin_le_C hyp)
        (j3WeightC_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
    have hwW : cmin ≤ j3WeightW S k j :=
      le_trans (j2VolCmin_le_W hyp)
        (j3WeightW_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
    have hweighted_ge : cmin * (aT ^ 2 + aC ^ 2 + aW ^ 2)
        ≤ j3WeightT hyp S k j * aT ^ 2 + j3WeightC hyp S k j * aC ^ 2
          + j3WeightW S k j * aW ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hwT (sq_nonneg aT)
      have h2 := mul_le_mul_of_nonneg_right hwC (sq_nonneg aC)
      have h3 := mul_le_mul_of_nonneg_right hwW (sq_nonneg aW)
      nlinarith
    have hrew : j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
          * (aT ^ 2 + aC ^ 2 + aW ^ 2)
        ≤ R * (aT ^ 2 + aC ^ 2 + aW ^ 2) :=
      mul_le_mul_of_nonneg_right hrate hGnn
    have hstep : R * (aT ^ 2 + aC ^ 2 + aW ^ 2)
        ≤ (R / cmin) * (j3WeightT hyp S k j * aT ^ 2
          + j3WeightC hyp S k j * aC ^ 2 + j3WeightW S k j * aW ^ 2) := by
      have := mul_le_mul_of_nonneg_left hweighted_ge (div_nonneg hR0 hcpos.le)
      have hEq : (R / cmin) * (cmin * (aT ^ 2 + aC ^ 2 + aW ^ 2))
          = R * (aT ^ 2 + aC ^ 2 + aW ^ 2) := by
        field_simp [ne_of_gt hcpos]
      rw [← hEq]
      exact this
    exact hrew.trans hstep
  have hdxhalf : 0 ≤ m.dx / 2 := div_nonneg m.dx_pos.le (by norm_num)
  have hsum : volWeightGradRate (m := m) (pm := pm) hyp ex S reg k
      ≤ (R / cmin) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)) := by
    unfold volWeightGradRate
    calc (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          j2WeightCoeffRate (m := m) (pm := pm) hyp ex S reg k j
            * ((dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
              + (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
              + (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
        ≤ (m.dx / 2) * ((R / cmin) * (∑ j ∈ Finset.range m.M,
            (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
              + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
              + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))) :=
          mul_le_mul_of_nonneg_left hpoint hdxhalf
      _ = R / cmin * (m.dx / 2 * (∑ j ∈ Finset.range m.M,
            (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
              + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
              + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))) := by
          ring
  have hscale : (R / cmin) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
      ≤ (R / cmin) * HmacroNext m pm ex S k :=
    mul_le_mul_of_nonneg_left hfull (div_nonneg hR0 hcpos.le)
  exact hsum.trans hscale

end E2E
end FVMNew
