import FVMNew.E2E.«10_EstimateJ6_J7»

set_option maxHeartbeats 1000000

/-!
# Clean J3 estimate (audit rewrite)

This file replaces the audited `J3` estimate.  It uses only the inductive
information at layer `k` (never `MainH1Bound (k+1)`), and Young absorption
against the weighted gradient energy `HmacroNext` already present in the
energy ledger.  No `sqrt (2 / dx)` or negative power of `dx` occurs in the
final bound.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Lower bound on the temperature weight from its two-sided bounds. -/
theorem muT_ge_alphaTMin_div_lamMax (hyp : H1H2H3 m pm)
    (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hx : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    hyp.alphaTMin / hyp.lamMax ≤ muT m pm S k j := by
  have ha := (alphaT_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).1
  have he := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  have heLe : 1 - epsN pm S.W k j ≤ 1 := by
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).1
    linarith [le_of_lt hyp.epsMin_pos, hb]
  have hlam := hyp.lam_ge ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  have hlamle := hyp.lam_le ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  have hdenpos : 0 < pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
      * (1 - epsN pm S.W k j) := mul_pos (lt_of_lt_of_le hyp.lamMin_pos hlam) he
  have hlamMaxpos : 0 < hyp.lamMax := lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le
  unfold muT
  rw [div_le_div_iff₀ hlamMaxpos hdenpos]
  have hdenle : pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
      * (1 - epsN pm S.W k j) ≤ hyp.lamMax := by
    nlinarith [he.le, hlamle, hlam]
  nlinarith [mul_le_mul ha hdenle (le_of_lt hdenpos)
    (le_trans (le_of_lt (hyp.alphaTMin_pos)) ha)]

/-- Lower bound on the vapor weight. -/
theorem muC_ge_alphaCaMin (hyp : H1H2H3 m pm)
    (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    hyp.alphaCaMin ≤ muC m pm S k j := by
  have ha := (alphaCa_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).1
  have he := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  have heLe : 1 - epsN pm S.W k j ≤ 1 := by
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).1
    linarith [le_of_lt hyp.epsMin_pos, hb]
  unfold muC
  rw [le_div_iff₀ he]
  nlinarith [mul_le_mul_of_nonneg_left heLe (le_trans (le_of_lt hyp.alphaCaMin_pos) ha),
    mul_le_mul ha heLe he.le (le_trans (le_of_lt hyp.alphaCaMin_pos) ha)]

theorem keFace_ge_KeMin (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    hyp.KeMin ≤ keFace m pm S.W S.Cfp k j := by
  unfold keFace avg
  have h0 := hyp.Ke_ge (S.W k j) (cfAvg m S.Cfp k j)
    (hbox.W_low j (le_of_lt hj)) (hbox.W_high j (le_of_lt hj))
    (hbox.Cf_low j (le_of_lt hj)) (hbox.Cf_high j (le_of_lt hj))
  have h1 := hyp.Ke_ge (S.W k (j + 1)) (cfAvg m S.Cfp k (j + 1))
    (hbox.W_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_high (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.Cf_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.Cf_high (j + 1) (Nat.succ_le_of_lt hj))
  change hyp.KeMin ≤ (pm.Ke (S.W k j) (cfAvg m S.Cfp k j)
    + pm.Ke (S.W k (j + 1)) (cfAvg m S.Cfp k (j + 1))) / 2
  linarith

theorem dwFace_ge_DwMin (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    hyp.DwMin ≤ dwFace pm S.W k j := by
  unfold dwFace dwN avg
  have h0 := hyp.Dw_ge (S.W k j) (hbox.W_low j (le_of_lt hj)) (hbox.W_high j (le_of_lt hj))
  have h1 := hyp.Dw_ge (S.W k (j + 1))
    (hbox.W_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_high (j + 1) (Nat.succ_le_of_lt hj))
  change hyp.DwMin ≤ (pm.Dw (S.W k j) + pm.Dw (S.W k (j + 1))) / 2
  linarith

theorem Dface_ge_Da_epsMin_tau (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    pm.Da * hyp.epsMin / pm.tau ≤ Dface pm S.W k j := by
  unfold Dface Dnode avg
  have e0 := hyp.eps_ge (S.W k j) (hbox.W_low j (le_of_lt hj)) (hbox.W_high j (le_of_lt hj))
  have e1 := hyp.eps_ge (S.W k (j + 1))
    (hbox.W_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_high (j + 1) (Nat.succ_le_of_lt hj))
  have hPa := le_of_lt hyp.Da_pos
  have htau := le_of_lt hyp.tau_pos
  have h0 : pm.Da * hyp.epsMin / pm.tau ≤ pm.Da * epsN pm S.W k j / pm.tau := by
    apply div_le_div_of_nonneg_right _ htau
    simpa [epsN] using mul_le_mul_of_nonneg_left e0 hPa
  have h1 : pm.Da * hyp.epsMin / pm.tau ≤ pm.Da * epsN pm S.W k (j + 1) / pm.tau := by
    apply div_le_div_of_nonneg_right _ htau
    simpa [epsN] using mul_le_mul_of_nonneg_left e1 hPa
  change pm.Da * hyp.epsMin / pm.tau ≤
    (pm.Da * epsN pm S.W k j / pm.tau + pm.Da * epsN pm S.W k (j + 1) / pm.tau) / 2
  linarith

theorem avg_muT_ge (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    hyp.alphaTMin / hyp.lamMax ≤ avg (fun i => muT m pm S k i) j := by
  have h0 := muT_ge_alphaTMin_div_lamMax hyp S k j
    (hbox.T_low j (le_of_lt hj)) (hbox.T_high j (le_of_lt hj))
    (hbox.Ca_low j (le_of_lt hj)) (hbox.Ca_high j (le_of_lt hj))
    (hbox.W_low j (le_of_lt hj)) (hbox.W_high j (le_of_lt hj))
    (hx j (le_of_lt hj)).1 (hx j (le_of_lt hj)).2 ht htTe
  have h1 := muT_ge_alphaTMin_div_lamMax hyp S k (j + 1)
    (hbox.T_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.T_high (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.Ca_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.Ca_high (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_high (j + 1) (Nat.succ_le_of_lt hj))
    (hx (j + 1) (Nat.succ_le_of_lt hj)).1 (hx (j + 1) (Nat.succ_le_of_lt hj)).2 ht htTe
  unfold avg
  linarith

theorem avg_muC_ge (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M) :
    hyp.alphaCaMin ≤ avg (fun i => muC m pm S k i) j := by
  have h0 := muC_ge_alphaCaMin hyp S k j
    (hbox.T_low j (le_of_lt hj)) (hbox.T_high j (le_of_lt hj))
    (hbox.Ca_low j (le_of_lt hj)) (hbox.Ca_high j (le_of_lt hj))
    (hbox.W_low j (le_of_lt hj)) (hbox.W_high j (le_of_lt hj))
  have h1 := muC_ge_alphaCaMin hyp S k (j + 1)
    (hbox.T_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.T_high (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.Ca_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.Ca_high (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_high (j + 1) (Nat.succ_le_of_lt hj))
  unfold avg
  linarith

noncomputable def j3WeightT (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k j : ℕ) : ℝ :=
  avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j

noncomputable def j3WeightC (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k j : ℕ) : ℝ :=
  avg (fun i => muC m pm S k i) j * Dface pm S.W k j

noncomputable def j3WeightW (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  dwFace pm S.W k j

noncomputable def j3KappaT (hyp : H1H2H3 m pm) : ℝ :=
  (hyp.alphaTMin / hyp.lamMax) * hyp.KeMin

noncomputable def j3KappaC (hyp : H1H2H3 m pm) : ℝ :=
  hyp.alphaCaMin * (pm.Da * hyp.epsMin / pm.tau)

theorem j3KappaT_pos (hyp : H1H2H3 m pm) : 0 < j3KappaT (m := m) (pm := pm) hyp := by
  unfold j3KappaT
  exact mul_pos (div_pos hyp.alphaTMin_pos
    (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)) hyp.KeMin_pos

theorem j3KappaC_pos (hyp : H1H2H3 m pm) : 0 < j3KappaC (m := m) (pm := pm) hyp := by
  unfold j3KappaC
  exact mul_pos hyp.alphaCaMin_pos
    (div_pos (mul_pos hyp.Da_pos hyp.epsMin_pos) hyp.tau_pos)

theorem j3WeightT_ge (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    j3KappaT (m := m) (pm := pm) hyp ≤ j3WeightT hyp S k j := by
  unfold j3WeightT j3KappaT
  exact mul_le_mul (avg_muT_ge hyp S hbox hj hx ht htTe)
    (keFace_ge_KeMin hyp S k hbox hj)
    (le_of_lt hyp.KeMin_pos)
    (le_trans (le_of_lt (div_pos hyp.alphaTMin_pos (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)))
      (avg_muT_ge hyp S hbox hj hx ht htTe))

theorem j3WeightC_ge (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M) :
    j3KappaC (m := m) (pm := pm) hyp ≤ j3WeightC hyp S k j := by
  unfold j3WeightC j3KappaC
  have hμ := avg_muC_ge hyp S hbox hj
  have hD := Dface_ge_Da_epsMin_tau hyp S k hbox hj
  have hDnn : 0 ≤ pm.Da * hyp.epsMin / pm.tau :=
    (div_pos (mul_pos hyp.Da_pos hyp.epsMin_pos) hyp.tau_pos).le
  exact mul_le_mul hμ hD hDnn (le_trans (le_of_lt hyp.alphaCaMin_pos) hμ)

theorem j3WeightW_ge (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M) :
    hyp.DwMin ≤ j3WeightW (m := m) S k j := by
  unfold j3WeightW
  exact dwFace_ge_DwMin hyp S k hbox hj

theorem HmacroNext_ge_Tgrad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hdxhalf : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hW := fun j (hj : j < m.M) => j3WeightT_ge hyp S hbox hj hx ht htTe
  have hC := fun j (hj : j < m.M) => j3WeightC_ge hyp S hbox hj
  have hWw := fun j (hj : j < m.M) => j3WeightW_ge hyp S hbox hj
  have hterm : (∑ j ∈ Finset.range m.M,
        j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2)
      ≤ ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hWT : 0 ≤ j3WeightT hyp S k j := le_trans (le_of_lt (j3KappaT_pos hyp)) (hW j hjM)
    have hWC : 0 ≤ j3WeightC hyp S k j := le_trans (le_of_lt (j3KappaC_pos hyp)) (hC j hjM)
    have hWW : 0 ≤ j3WeightW S k j := le_trans hyp.DwMin_pos.le (hWw j hjM)
    nlinarith [mul_nonneg hWC (sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j)),
      mul_nonneg hWW (sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j))]
  have hm := mul_le_mul_of_nonneg_left hterm hdxhalf
  have hA : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
      ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := hm
  have hboundary : 0 ≤
      (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2
      + (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
          * (errT ex S (k + 1) m.M) ^ 2
      + (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2
      + (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
          * (errCa ex S (k + 1) m.M) ^ 2 := by
    have hT0 := muT_ge_alphaTMin_div_lamMax hyp S k 0
      (hbox.T_low 0 (Nat.zero_le _)) (hbox.T_high 0 (Nat.zero_le _))
      (hbox.Ca_low 0 (Nat.zero_le _)) (hbox.Ca_high 0 (Nat.zero_le _))
      (hbox.W_low 0 (Nat.zero_le _)) (hbox.W_high 0 (Nat.zero_le _))
      (hx 0 (Nat.zero_le _)).1 (hx 0 (Nat.zero_le _)).2 ht htTe
    have hTM := muT_ge_alphaTMin_div_lamMax hyp S k m.M
      (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
      (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
      (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
      (hx m.M le_rfl).1 (hx m.M le_rfl).2 ht htTe
    have hC0 := muC_ge_alphaCaMin hyp S k 0
      (hbox.T_low 0 (Nat.zero_le _)) (hbox.T_high 0 (Nat.zero_le _))
      (hbox.Ca_low 0 (Nat.zero_le _)) (hbox.Ca_high 0 (Nat.zero_le _))
      (hbox.W_low 0 (Nat.zero_le _)) (hbox.W_high 0 (Nat.zero_le _))
    have hCM := muC_ge_alphaCaMin hyp S k m.M
      (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
      (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
      (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
    have hbaseT : 0 < hyp.alphaTMin / hyp.lamMax :=
      div_pos hyp.alphaTMin_pos (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)
    have hRT0pos : 0 < 2 * pm.Rt0 := mul_pos (by norm_num) hyp.Rt0_pos
    have hRT1pos : 0 < 2 * (pm.Rt1 + 1 / pm.ht) :=
      mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))
    have hRC0pos : 0 < 2 * pm.Rd0 := mul_pos (by norm_num) hyp.Rd0_pos
    have hRC1pos : 0 < 2 * (pm.Rd1 + 1 / pm.hc) :=
      mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))
    have b0 : 0 ≤ (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2 :=
      mul_nonneg (div_nonneg (le_trans (le_of_lt hbaseT) hT0) hRT0pos.le) (sq_nonneg _)
    have b1 : 0 ≤ (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
          * (errT ex S (k + 1) m.M) ^ 2 :=
      mul_nonneg (div_nonneg (le_trans (le_of_lt hbaseT) hTM) hRT1pos.le) (sq_nonneg _)
    have c0 : 0 ≤ (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2 :=
      mul_nonneg (div_nonneg (le_trans hyp.alphaCaMin_pos.le hC0) hRC0pos.le) (sq_nonneg _)
    have c1 : 0 ≤ (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
          * (errCa ex S (k + 1) m.M) ^ 2 :=
      mul_nonneg (div_nonneg (le_trans hyp.alphaCaMin_pos.le hCM) hRC1pos.le) (sq_nonneg _)
    linarith
  unfold HmacroNext
  dsimp only [j3WeightT, j3WeightC, j3WeightW]
  dsimp only [j3WeightT, j3WeightC, j3WeightW] at hA
  convert hA.trans (le_add_of_nonneg_right hboundary) using 1 <;> ring


end E2E
end FVMNew
