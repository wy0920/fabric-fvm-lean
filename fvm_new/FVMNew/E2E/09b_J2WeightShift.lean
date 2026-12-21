import FVMNew.E2E.«08b_MasterAssembly»
import FVMNew.E2E.«09j_CleanJ2VolGrad»

/-! # Changing the frozen weights at a fixed error layer

Both energies use errors at `k+1`. Only their face and Robin weights change.
The endpoint absorption corollary uses the main bound at `k+1`; the raw
weight-shift inequality needs only the two expanded boxes.
-/

noncomputable section
open FVM
namespace FVMNew.E2E

variable {m : MeshSpec} {pm : PhysModel}

private theorem robin_weight_shift_le {a b B R : ℝ} (e : ℝ)
    (h : |a - b| ≤ B) (hR : 0 < R) :
    a / (2 * R) * e ^ 2 - b / (2 * R) * e ^ 2 ≤ B / (2 * R) * e ^ 2 := by
  rw [← sub_mul, ← sub_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ((le_abs_self _).trans h) (mul_nonneg (by norm_num) hR.le))
    (sq_nonneg _)

/-- The four signed Robin increments retain their original half weights. -/
theorem HmacroBnd_weightShift_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k) (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L) :
    HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k ≤
      bndWeightDiffBound hyp ex S reg k := by
  have hT (i : ℕ) (hi : i ≤ m.M) : |muT m pm S (k + 1) i - muT m pm S k i| ≤
      muTTimeBound hyp ex S reg k i :=
    abs_muT_time_step_le hyp ex S reg hk hi hbox0 hbox1 (hx i hi).1 (hx i hi).2
  have hC (i : ℕ) (hi : i ≤ m.M) : |muC m pm S (k + 1) i - muC m pm S k i| ≤
      muCTimeBound hyp ex S reg k i := abs_muC_time_step_le hyp ex S reg hk hi hbox0 hbox1
  unfold HmacroBndPrevCur HmacroBndNext bndWeightDiffBound
  simp only [add_sub_add_comm]
  exact add_le_add (add_le_add (add_le_add
    (robin_weight_shift_le _ (hT 0 (Nat.zero_le _)) hyp.Rt0_pos)
    (robin_weight_shift_le _ (hT m.M le_rfl) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))))
    (robin_weight_shift_le _ (hC 0 (Nat.zero_le _)) hyp.Rd0_pos))
    (robin_weight_shift_le _ (hC m.M le_rfl) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos)))

/-- The signed change of the full macro energy, divided by the time step. -/
theorem Hmacro_weightShift_div_dt_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k) (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt ≤
      volWeightGradRate hyp ex S reg k + bndWeightDiffBound hyp ex S reg k / m.dt := by
  have hV := abs_HmacroVolVol_diff_le_gradCoeff hyp ex S reg hk hbox0 hbox1
    (fun i hi => (hx i hi).1) (fun i hi => (hx i hi).2) ht htTe
  have hB := HmacroBnd_weightShift_le hyp ex S reg hk hbox0 hbox1 hx
  rw [HmacroPrevCur, HmacroNext_eq_vol_add_bnd, add_sub_add_comm,
    ← volWeightGradBound_div_dt_eq_rate, ← add_div]
  exact div_le_div_of_nonneg_right (add_le_add ((le_abs_self _).trans hV) hB) m.dt_pos.le

/-- Absorb the four endpoint squares; keep the volume rate for its own Young estimate. -/
theorem Hmacro_weightShift_div_dt_le_of_hmain (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k) (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) {η : ℝ} (hη : 0 < η) :
    (HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k) / m.dt ≤
      volWeightGradRate hyp ex S reg k + (4 * η * Tdiss m ex S k +
        bndWeightEnergyCoeff (m := m) (pm := pm) hyp reg η * HmacroNext m pm ex S k) :=
  (Hmacro_weightShift_div_dt_le hyp ex S reg hk hbox0 hbox1 hx ht htTe).trans
    (add_le_add le_rfl (bndWeightDiffBound_div_dt_le_energy_of_hmain hyp tb ex S reg hE0 hmain
      hcond hbox0 hx ht htTe hη))

end FVMNew.E2E
