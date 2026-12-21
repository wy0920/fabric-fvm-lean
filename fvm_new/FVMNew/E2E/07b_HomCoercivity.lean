import FVMNew.E2E.«05c_AprioriConsequences»

/-! Positivity on the actual finite grid, and the strict small-time-step
conclusion of the homogeneous energy argument. No conclusion outside the
physical node sets would be valid for the `ℕ → ℝ` stencil representation. -/
noncomputable section
open FVM
namespace FVMNew.E2E

theorem node_zero_of_normL2Sq_le_zero {m : MeshSpec} {v : Grid}
    (hz : normL2Sq m v ≤ 0) {j : ℕ} (hj : j ≤ m.M) : v j = 0 := by
  unfold normL2Sq ip at hz
  simp only [mul_assoc, ← sq] at hz
  have hs := nonpos_of_mul_nonpos_right hz m.dx_pos
  have hb := Finset.single_le_sum (f := fun i => trapW m.M i * (v i)^2)
    (s := Finset.range (m.M+1)) (fun i _ => mul_nonneg (trapW_nonneg _ _) (sq_nonneg _))
    (show j ∈ Finset.range (m.M+1) by simp; omega)
  have hp : 0 < trapW m.M j := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (trapW_ge_half _ _)
  have := nonpos_of_mul_nonpos_right (hb.trans hs) hp
  nlinarith

theorem node_zero_of_normXRSq_le_zero {m : MeshSpec} {U : ℕ → Grid}
    (hz : normXRSq m U ≤ 0) {j i : ℕ} (hj : j ≤ m.M) (hi : i ≤ m.Mr) : U j i = 0 := by
  have hs := (normRadSq_le_of_normXRSq m U j hj).trans
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) m.dx_pos.le) hz)
  unfold normRadSq at hs
  have ht := Finset.single_le_sum (f := fun a => e2eRadW m a * (U j a)^2)
    (s := Finset.range (m.Mr+1)) (fun a ha => mul_nonneg (e2eRadW_nonneg m (by simpa using ha)) (sq_nonneg _))
    (show i ∈ Finset.range (m.Mr+1) by simpa using hi)
  have hp : 0 < e2eRadW m i := by
    rw [e2eRadW_eq_wR]; exact mul_pos m.dr_pos (FVMNew.radW_pos m.dr_pos hi)
  have := nonpos_of_mul_nonpos_right (ht.trans hs) hp
  nlinarith

/-- Half of the coercive margin is retained even for a non-strict timestep
restriction and a vanishing remainder coefficient. -/
def homDtCap (mass C : ℝ) := mass / (2*(1+|C|))

theorem homDtCap_pos {mass : ℝ} (hp : 0 < mass) (C : ℝ) : 0 < homDtCap mass C := by
  unfold homDtCap; positivity

theorem homDtCap_strict {dt mass C : ℝ} (hd : 0 < dt) (hc : dt ≤ homDtCap mass C) : C*dt < mass := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1+|C|))).mp hc
  have a := mul_le_mul_of_nonneg_right (le_abs_self C) hd.le
  nlinarith [mul_nonneg (abs_nonneg C) hd.le]

theorem hom_thermal_nodes_zero {m : MeshSpec} {u v : Grid} {F : ℕ → Grid} {mass C b : ℝ}
    (hb : 0 < b) (hc : m.dt ≤ homDtCap mass C)
    (htest : mass * (normL2Sq m u + normL2Sq m v) + b*normXRSq m F ≤
      C*m.dt*(normL2Sq m u + normL2Sq m v)) :
    (∀ j ≤ m.M, u j = 0 ∧ v j = 0) ∧ (∀ j ≤ m.M, ∀ i ≤ m.Mr, F j i = 0) := by
  have hgap := sub_pos.mpr (homDtCap_strict m.dt_pos hc)
  have hu := normL2Sq_nonneg m u
  have hv := normL2Sq_nonneg m v
  have hf := normXRSq_nonneg m F
  have hmass : (mass-C*m.dt)*(normL2Sq m u + normL2Sq m v) ≤ 0 := by
    linarith only [htest, mul_nonneg hb.le hf]
  have huv := nonpos_of_mul_nonpos_right hmass hgap
  have hf' : b*normXRSq m F ≤ 0 := by linarith only [htest,mul_nonneg hgap.le (add_nonneg hu hv)]
  exact ⟨fun _ hj => ⟨node_zero_of_normL2Sq_le_zero (by linarith) hj,
                      node_zero_of_normL2Sq_le_zero (by linarith) hj⟩,
         fun _ hj _ hi => node_zero_of_normXRSq_le_zero (nonpos_of_mul_nonpos_right hf' hb) hj hi⟩

end FVMNew.E2E
