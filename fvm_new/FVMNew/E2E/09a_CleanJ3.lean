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

/-- Upper bound for `|muT|` used in the clean `J3` estimate. -/
noncomputable def j3AT (hyp : H1H2H3 m pm) : ℝ :=
  hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))

/-- Upper bound for `|muC|` used in the clean `J3` estimate. -/
noncomputable def j3AC (hyp : H1H2H3 m pm) : ℝ :=
  hyp.alphaCaMax / (1 - pm.eps0)

/-- Coefficient multiplying the gradient energy in the clean `J3` bound. -/
noncomputable def j3CH (hyp : H1H2H3 m pm) : ℝ :=
  2 + 1 / j3KappaC (m := m) (pm := pm) hyp + 1 / hyp.DwMin

/-- Coefficient multiplying the time-difference `L²` norm in the clean `J3`
bound. -/
noncomputable def j3CT (hyp : H1H2H3 m pm) : ℝ :=
  (j3AT (m := m) (pm := pm) hyp) ^ 2 / j3KappaT (m := m) (pm := pm) hyp
    + (j3AC (m := m) (pm := pm) hyp) ^ 2 / j3KappaC (m := m) (pm := pm) hyp
    + (j3AC (m := m) (pm := pm) hyp) ^ 2 + 1

theorem j3KappaT_pos (hyp : H1H2H3 m pm) : 0 < j3KappaT (m := m) (pm := pm) hyp := by
  unfold j3KappaT
  exact mul_pos (div_pos hyp.alphaTMin_pos
    (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)) hyp.KeMin_pos

theorem j3KappaC_pos (hyp : H1H2H3 m pm) : 0 < j3KappaC (m := m) (pm := pm) hyp := by
  unfold j3KappaC
  exact mul_pos hyp.alphaCaMin_pos
    (div_pos (mul_pos hyp.Da_pos hyp.epsMin_pos) hyp.tau_pos)

theorem j3CH_nonneg (hyp : H1H2H3 m pm) : 0 ≤ j3CH (m := m) (pm := pm) hyp := by
  unfold j3CH
  have h1 : 0 ≤ 1 / j3KappaC (m := m) (pm := pm) hyp :=
    div_nonneg zero_le_one (j3KappaC_pos hyp).le
  have h2 : 0 ≤ 1 / hyp.DwMin := div_nonneg zero_le_one hyp.DwMin_pos.le
  linarith

theorem j3CT_pos (hyp : H1H2H3 m pm) : 0 < j3CT (m := m) (pm := pm) hyp := by
  unfold j3CT
  have h1 : 0 ≤ (j3AT (m := m) (pm := pm) hyp) ^ 2
      / j3KappaT (m := m) (pm := pm) hyp :=
    div_nonneg (sq_nonneg _) (j3KappaT_pos hyp).le
  have h2 : 0 ≤ (j3AC (m := m) (pm := pm) hyp) ^ 2
      / j3KappaC (m := m) (pm := pm) hyp :=
    div_nonneg (sq_nonneg _) (j3KappaC_pos hyp).le
  have h3 : 0 ≤ (j3AC (m := m) (pm := pm) hyp) ^ 2 := sq_nonneg _
  linarith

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

/-! ## Clean weighted Young and gradient-energy tools -/

/-- Weighted Young inequality without square roots. -/
theorem abs_mul_le_weighted_young {δ w a b : ℝ} (hδ : 0 < δ) (hw : 0 < w) :
    |a| * |b| ≤ (δ / 2) * w * a ^ 2 + b ^ 2 / (2 * δ * w) := by
  have hden : 0 < 2 * δ * w := by positivity
  have hsq : 0 ≤ (δ * w * |a| - |b|) ^ 2 / (2 * δ * w) :=
    div_nonneg (sq_nonneg _) hden.le
  have hEq : (δ * w * |a| - |b|) ^ 2 / (2 * δ * w)
      = (δ / 2) * w * a ^ 2 - |a| * |b| + b ^ 2 / (2 * δ * w) := by
    field_simp [ne_of_gt hδ, ne_of_gt hw]
    ring_nf
    rw [sq_abs, sq_abs]
  rw [hEq] at hsq
  linarith

/-- The squared absolute face average is controlled by the two nodal squares. -/
theorem sq_half_sum_abs_le (a b : ℝ) :
    ((|a| + |b|) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  nlinarith [h, ha2, hb2]

/-- Face average of `muT * dtErrT` is bounded quadratically by the two adjacent
time-difference errors. -/
theorem avg_muT_dtErrT_sq_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ)
    (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (avg (fun i => muT m pm S k i * dtErrT m ex S k i) j) ^ 2
      ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) ^ 2
          * (dtErrT m ex S k j ^ 2 + dtErrT m ex S k (j + 1) ^ 2) / 2 := by
  let a : ℝ := hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
  have ha : 0 ≤ a := by
    dsimp only [a]
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    · exact mul_nonneg (le_of_lt hyp.lamMin_pos)
        (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have h := abs_avg_muT_dtErrT_le (m := m) (pm := pm) hyp ex S k j
    hbox.T_low hbox.T_high hbox.Ca_low hbox.Ca_high hbox.W_low hbox.W_high
    hj hx ht htTe
  have hsq0 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq1 := hsq0
  rw [sq_abs] at hsq1
  have hsq : (avg (fun i => muT m pm S k i * dtErrT m ex S k i) j) ^ 2
      ≤ (a * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)) ^ 2 := by
    simpa only [a, mul_div_assoc] using hsq1
  have hhalf := sq_half_sum_abs_le (dtErrT m ex S k j) (dtErrT m ex S k (j + 1))
  calc (avg (fun i => muT m pm S k i * dtErrT m ex S k i) j) ^ 2
      ≤ (a * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)) ^ 2 := hsq
    _ = a ^ 2 * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2) ^ 2 := by ring
    _ ≤ a ^ 2 * ((dtErrT m ex S k j ^ 2 + dtErrT m ex S k (j + 1) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hhalf (sq_nonneg a)
    _ = a ^ 2 * (dtErrT m ex S k j ^ 2 + dtErrT m ex S k (j + 1) ^ 2) / 2 := by ring

/-- Face average of `muC * dtErrCa` is bounded quadratically by the two adjacent
time-difference errors. -/
theorem avg_muC_dtErrCa_sq_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ)
    (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M) :
    (avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j) ^ 2
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) ^ 2
          * (dtErrCa m ex S k j ^ 2 + dtErrCa m ex S k (j + 1) ^ 2) / 2 := by
  let a : ℝ := hyp.alphaCaMax / (1 - pm.eps0)
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg (le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le)
      (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have h := abs_avg_muC_dtErrCa_le (m := m) (pm := pm) hyp ex S k j
    hbox.T_low hbox.T_high hbox.Ca_low hbox.Ca_high hbox.W_low hbox.W_high hj
  have hsq0 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq1 := hsq0
  rw [sq_abs] at hsq1
  have hsq : (avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j) ^ 2
      ≤ (a * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)) ^ 2 := by
    simpa only [a, mul_div_assoc] using hsq1
  have hhalf := sq_half_sum_abs_le (dtErrCa m ex S k j) (dtErrCa m ex S k (j + 1))
  calc (avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j) ^ 2
      ≤ (a * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)) ^ 2 := hsq
    _ = a ^ 2 * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2) ^ 2 := by ring
    _ ≤ a ^ 2 * ((dtErrCa m ex S k j ^ 2 + dtErrCa m ex S k (j + 1) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hhalf (sq_nonneg a)
    _ = a ^ 2 * (dtErrCa m ex S k j ^ 2 + dtErrCa m ex S k (j + 1) ^ 2) / 2 := by ring

/-- Generic weighted face Young estimate: a weighted gradient energy at layer
`k+1` absorbs a face average whose square is controlled by the two adjacent
entries of `v`. -/
theorem weighted_face_young (m : MeshSpec) {w D E : ℕ → ℝ} {v : Grid} {κ a δ : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ)
    (hw : ∀ j < m.M, κ ≤ w j)
    (hD : ∀ j < m.M, (D j) ^ 2 ≤ a ^ 2 * (v j ^ 2 + v (j + 1) ^ 2) / 2) :
    m.dx * (∑ j ∈ Finset.range m.M, |E j| * |D j|)
      ≤ δ * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, w j * E j ^ 2)
        + (a ^ 2 / (δ * κ)) * normL2Sq m v := by
  have hterm : ∀ j ∈ Finset.range m.M,
      |E j| * |D j|
        ≤ (δ / 2) * (w j * E j ^ 2) + (D j) ^ 2 / (2 * δ * w j) := by
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have hwpos : 0 < w j := lt_of_lt_of_le hκ (hw j hjM)
    have hY := abs_mul_le_weighted_young (δ := δ) (w := w j) (a := E j) (b := D j)
      hδ hwpos
    simpa [sq_abs, mul_assoc] using hY
  have hsum := Finset.sum_le_sum hterm
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt m.dx_pos)
  have hsplit : m.dx * (∑ j ∈ Finset.range m.M,
        ((δ / 2) * (w j * E j ^ 2) + (D j) ^ 2 / (2 * δ * w j)))
      = δ * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, w j * E j ^ 2)
        + m.dx * ∑ j ∈ Finset.range m.M, (D j) ^ 2 / (2 * δ * w j) := by
    have hfirst : m.dx * (∑ j ∈ Finset.range m.M,
          (δ / 2) * (w j * E j ^ 2))
        = δ * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, w j * E j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [Finset.sum_add_distrib, mul_add, hfirst]
  have hsecond : m.dx * (∑ j ∈ Finset.range m.M, (D j) ^ 2 / (2 * δ * w j))
      ≤ (a ^ 2 / (δ * κ)) * normL2Sq m v := by
    have hpt : ∀ j ∈ Finset.range m.M,
        (D j) ^ 2 / (2 * δ * w j)
          ≤ (a ^ 2 / (4 * δ * κ)) * (v j ^ 2 + v (j + 1) ^ 2) := by
      intro j hj
      have hjM : j < m.M := Finset.mem_range.mp hj
      have hwpos : 0 < w j := lt_of_lt_of_le hκ (hw j hjM)
      have hdenpos : 0 < 2 * δ * w j := by positivity
      have hdenκ : 0 < 2 * δ * κ := by positivity
      have hle : (D j) ^ 2 / (2 * δ * w j) ≤ (D j) ^ 2 / (2 * δ * κ) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) hdenκ
        nlinarith [hδ, hw j hjM]
      have hle2 : (D j) ^ 2 / (2 * δ * κ)
          ≤ (a ^ 2 * (v j ^ 2 + v (j + 1) ^ 2) / 2) / (2 * δ * κ) := by
        apply div_le_div_of_nonneg_right (hD j hjM) hdenκ.le
      refine hle.trans (hle2.trans (le_of_eq ?_))
      field_simp [ne_of_gt hδ, ne_of_gt hκ]
      ring
    have hs := Finset.sum_le_sum hpt
    have hscaled := mul_le_mul_of_nonneg_left hs (le_of_lt m.dx_pos)
    have hfactor : m.dx * (∑ j ∈ Finset.range m.M,
          (a ^ 2 / (4 * δ * κ)) * (v j ^ 2 + v (j + 1) ^ 2))
        = (a ^ 2 / (4 * δ * κ)) *
            (m.dx * (∑ j ∈ Finset.range m.M, (v j ^ 2 + v (j + 1) ^ 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hpair := sum_pair_sq_le_two_sum v m.M
    have hraw := dx_sum_sq_le_two_norm m v
    have hdxpair : m.dx * (∑ j ∈ Finset.range m.M, (v j ^ 2 + v (j + 1) ^ 2))
        ≤ 4 * normL2Sq m v := by
      have h1 := mul_le_mul_of_nonneg_left hpair (le_of_lt m.dx_pos)
      nlinarith [h1, hraw]
    have hcoef : 0 ≤ a ^ 2 / (4 * δ * κ) := by positivity
    have hpow : (a ^ 2 / (4 * δ * κ)) * (m.dx *
          (∑ j ∈ Finset.range m.M, (v j ^ 2 + v (j + 1) ^ 2)))
        ≤ (a ^ 2 / (4 * δ * κ)) * (4 * normL2Sq m v) :=
      mul_le_mul_of_nonneg_left hdxpair hcoef
    have heq : (a ^ 2 / (4 * δ * κ)) * (4 * normL2Sq m v)
        = (a ^ 2 / (δ * κ)) * normL2Sq m v := by
      field_simp [ne_of_gt hδ, ne_of_gt hκ]
    exact hscaled.trans (by
      calc m.dx * (∑ j ∈ Finset.range m.M,
            (a ^ 2 / (4 * δ * κ)) * (v j ^ 2 + v (j + 1) ^ 2))
          = (a ^ 2 / (4 * δ * κ)) *
              (m.dx * (∑ j ∈ Finset.range m.M, (v j ^ 2 + v (j + 1) ^ 2))) := hfactor
        _ ≤ (a ^ 2 / (4 * δ * κ)) * (4 * normL2Sq m v) := hpow
        _ = _ := heq)
  rw [hsplit] at hmul
  linarith [hmul, hsecond]

/-- The Robin boundary part of `HmacroNext` is nonnegative. -/
theorem HmacroNext_boundary_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤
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

/-- `HmacroNext` dominates the full layer-`k` weighted gradient energy. -/
theorem HmacroNext_ge_full_grad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)
      ≤ HmacroNext m pm ex S k := by
  have hb := HmacroNext_boundary_nonneg hyp ex S hbox hx ht htTe
  unfold HmacroNext
  dsimp only [j3WeightT, j3WeightC, j3WeightW]
  convert le_add_of_nonneg_right hb using 1
  · ring

/-- `HmacroNext` dominates the weighted vapor-gradient component. -/
theorem HmacroNext_ge_Cgrad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hfull := HmacroNext_ge_full_grad hyp ex S hbox hx ht htTe
  have hpart : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
      ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
    apply Finset.sum_le_sum
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hT0 : 0 ≤ j3WeightT hyp S k j :=
      le_trans (le_of_lt (j3KappaT_pos (m := m) (pm := pm) hyp))
        (j3WeightT_ge hyp S hbox hjM hx ht htTe)
    have hW0 : 0 ≤ j3WeightW S k j :=
      le_trans hyp.DwMin_pos.le (j3WeightW_ge (m := m) (pm := pm) hyp S hbox hjM)
    nlinarith [mul_nonneg hT0 (sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)),
      mul_nonneg hW0 (sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j))]
  exact hpart.trans hfull

/-- `HmacroNext` dominates the weighted free-water-gradient component. -/
theorem HmacroNext_ge_Wgrad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hfull := HmacroNext_ge_full_grad hyp ex S hbox hx ht htTe
  have hpart : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2
      ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
    apply Finset.sum_le_sum
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hT0 : 0 ≤ j3WeightT hyp S k j :=
      le_trans (le_of_lt (j3KappaT_pos (m := m) (pm := pm) hyp))
        (j3WeightT_ge hyp S hbox hjM hx ht htTe)
    have hC0 : 0 ≤ j3WeightC hyp S k j :=
      le_trans (le_of_lt (j3KappaC_pos (m := m) (pm := pm) hyp))
        (j3WeightC_ge (m := m) (pm := pm) hyp S hbox hjM)
    nlinarith [mul_nonneg hT0 (sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)),
      mul_nonneg hC0 (sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j))]
  exact hpart.trans hfull

/-- A positive lower bound on a weighted gradient energy gives a plain
`dx`-weighted gradient bound through `HmacroNext`. -/
theorem dx_sum_sq_le_of_weighted_grad (m : MeshSpec) {w E : ℕ → ℝ} {κ H : ℝ}
    (hκ : 0 < κ) (hw : ∀ j < m.M, κ ≤ w j)
    (hH : (m.dx / 2) * ∑ j ∈ Finset.range m.M, w j * E j ^ 2 ≤ H) :
    m.dx * (∑ j ∈ Finset.range m.M, E j ^ 2) ≤ (2 / κ) * H := by
  have hsum : κ * (∑ j ∈ Finset.range m.M, E j ^ 2)
      ≤ ∑ j ∈ Finset.range m.M, w j * E j ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (hw j (Finset.mem_range.mp hj)) (sq_nonneg _)
  have hx := mul_le_mul_of_nonneg_left hsum
    (div_nonneg (le_of_lt m.dx_pos) (by norm_num) : 0 ≤ m.dx / 2)
  have hle : (m.dx / 2) * (κ * ∑ j ∈ Finset.range m.M, E j ^ 2) ≤ H :=
    hx.trans hH
  calc m.dx * (∑ j ∈ Finset.range m.M, E j ^ 2)
      = (2 / κ) * ((m.dx / 2) * (κ * ∑ j ∈ Finset.range m.M, E j ^ 2)) := by
        field_simp [ne_of_gt hκ]
    _ ≤ (2 / κ) * H := by
      exact mul_le_mul_of_nonneg_left hle (div_nonneg (by norm_num) hκ.le)

/-- Plain temperature-gradient energy is controlled by `HmacroNext`. -/
theorem dx_gradT_sq_le_HmacroNext (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    m.dx * (∑ j ∈ Finset.range m.M,
        (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2)
      ≤ (2 / j3KappaT (m := m) (pm := pm) hyp) * HmacroNext m pm ex S k := by
  apply dx_sum_sq_le_of_weighted_grad (m := m) (w := j3WeightT hyp S k)
    (E := fun j => dxDiff m.dx (errT ex S (k + 1)) j) (j3KappaT_pos hyp)
  · intro j hj
    exact j3WeightT_ge hyp S hbox hj hx ht htTe
  · have hfull := HmacroNext_ge_full_grad hyp ex S hbox hx ht htTe
    have hpart : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
      apply Finset.sum_le_sum
      intro j hj
      have hC0 : 0 ≤ j3WeightC hyp S k j :=
        le_trans (le_of_lt (j3KappaC_pos (m := m) (pm := pm) hyp))
          (j3WeightC_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
      have hW0 : 0 ≤ j3WeightW S k j :=
        le_trans hyp.DwMin_pos.le
          (j3WeightW_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
      nlinarith [mul_nonneg hC0 (sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j)),
        mul_nonneg hW0 (sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j))]
    exact hpart.trans hfull

/-- Plain vapor-gradient energy is controlled by `HmacroNext`. -/
theorem dx_gradC_sq_le_HmacroNext (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    m.dx * (∑ j ∈ Finset.range m.M,
        (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2)
      ≤ (2 / j3KappaC (m := m) (pm := pm) hyp) * HmacroNext m pm ex S k := by
  apply dx_sum_sq_le_of_weighted_grad (m := m) (w := j3WeightC hyp S k)
    (E := fun j => dxDiff m.dx (errCa ex S (k + 1)) j)
    (j3KappaC_pos (m := m) (pm := pm) hyp)
  · intro j hj
    exact j3WeightC_ge (m := m) (pm := pm) hyp S hbox hj
  · have hfull := HmacroNext_ge_full_grad hyp ex S hbox hx ht htTe
    have hpart : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
      apply Finset.sum_le_sum
      intro j hj
      have hT0 : 0 ≤ j3WeightT hyp S k j :=
        le_trans (le_of_lt (j3KappaT_pos (m := m) (pm := pm) hyp))
          (j3WeightT_ge hyp S hbox (Finset.mem_range.mp hj) hx ht htTe)
      have hW0 : 0 ≤ j3WeightW S k j :=
        le_trans hyp.DwMin_pos.le
          (j3WeightW_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
      nlinarith [mul_nonneg hT0 (sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)),
        mul_nonneg hW0 (sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j))]
    exact hpart.trans hfull

/-- Plain free-water-gradient energy is controlled by `HmacroNext`. -/
theorem dx_gradW_sq_le_HmacroNext (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    m.dx * (∑ j ∈ Finset.range m.M,
        (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)
      ≤ (2 / hyp.DwMin) * HmacroNext m pm ex S k := by
  apply dx_sum_sq_le_of_weighted_grad (m := m) (w := j3WeightW S k)
    (E := fun j => dxDiff m.dx (errW ex S (k + 1)) j) hyp.DwMin_pos
  · intro j hj
    exact j3WeightW_ge (m := m) (pm := pm) hyp S hbox hj
  · have hfull := HmacroNext_ge_full_grad hyp ex S hbox hx ht htTe
    have hpart : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2
        ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + j3WeightW S k j * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
      apply Finset.sum_le_sum
      intro j hj
      have hT0 : 0 ≤ j3WeightT hyp S k j :=
        le_trans (le_of_lt (j3KappaT_pos (m := m) (pm := pm) hyp))
          (j3WeightT_ge hyp S hbox (Finset.mem_range.mp hj) hx ht htTe)
      have hC0 : 0 ≤ j3WeightC hyp S k j :=
        le_trans (le_of_lt (j3KappaC_pos (m := m) (pm := pm) hyp))
          (j3WeightC_ge (m := m) (pm := pm) hyp S hbox (Finset.mem_range.mp hj))
      nlinarith [mul_nonneg hT0 (sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)),
        mul_nonneg hC0 (sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j))]
    exact hpart.trans hfull

/-- Sum of squared centered interior differences is controlled by the squared
edge-difference sum, without losing a factor of `1 / dx`. -/
theorem sum_center_sq_le_grad (m : MeshSpec) (v : Grid) :
    (∑ j ∈ Finset.Icc 1 (m.M - 1), (DeltaX m.dx v j) ^ 2)
      ≤ ∑ i ∈ Finset.range m.M, (dxDiff m.dx v i) ^ 2 := by
  let E : ℕ → ℝ := fun i => dxDiff m.dx v i
  have hpt : ∀ j ∈ Finset.Icc 1 (m.M - 1),
      (DeltaX m.dx v j) ^ 2 ≤ (E j ^ 2 + E (j - 1) ^ 2) / 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [DeltaX_eq_avg_dxDiff m.dx v hj1]
    dsimp only [E]
    nlinarith [sq_nonneg (dxDiff m.dx v j - dxDiff m.dx v (j - 1))]
  have hs := Finset.sum_le_sum hpt
  have hsub : Finset.Icc 1 (m.M - 1) ⊆ Finset.range m.M := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  have hsum1 : (∑ j ∈ Finset.Icc 1 (m.M - 1), E j ^ 2)
      ≤ ∑ i ∈ Finset.range m.M, E i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (E i))
  have hshift : (∑ j ∈ Finset.Icc 1 (m.M - 1), E (j - 1) ^ 2)
      = ∑ i ∈ Finset.range (m.M - 1), E i ^ 2 := by
    apply Finset.sum_bij (fun j _ => j - 1)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro i hi
      refine ⟨i + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      simp only [Finset.mem_range] at hi
      omega
    · intro a ha
      rfl
  have hsum2 : (∑ j ∈ Finset.Icc 1 (m.M - 1), E (j - 1) ^ 2)
      ≤ ∑ i ∈ Finset.range m.M, E i ^ 2 := by
    rw [hshift]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact sq_nonneg (E i)
  have hsplit : (∑ j ∈ Finset.Icc 1 (m.M - 1), (E j ^ 2 + E (j - 1) ^ 2) / 2)
      = (1 / 2 : ℝ) * ((∑ j ∈ Finset.Icc 1 (m.M - 1), E j ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), E (j - 1) ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring
  rw [hsplit] at hs
  linarith [hs, hsum1, hsum2]

/-- Centered interior differences obey the same `HmacroNext` bound as the
underlying edge differences. -/
theorem dx_center_sq_le_of_grad_bound (m : MeshSpec) (v : Grid) {κ H : ℝ}
    (hκ : 0 < κ)
    (hgrad : m.dx * (∑ i ∈ Finset.range m.M, (dxDiff m.dx v i) ^ 2)
      ≤ (2 / κ) * H) :
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (DeltaX m.dx v j) ^ 2)
      ≤ (2 / κ) * H := by
  have hsum := sum_center_sq_le_grad m v
  have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt m.dx_pos)
  exact hm.trans hgrad

/-- Raw convective `J3` bound using only layer-`k` slope information.  The
future gradients are retained explicitly, not replaced by a constant. -/
theorem abs_J3conv_le_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1) (hk : k < m.N) :
    |J3conv m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          ∑ j ∈ Finset.range m.M,
            (|dxDiff m.dx (errT ex S (k + 1)) j|
                * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
              + |dxDiff m.dx (errCa ex S (k + 1)) j|
                * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hAE := apriori_slope_bounds hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe
  have hEsc : 0 ≤ slopeEc m pm hyp ex reg := slopeEc_nonneg m pm hyp ex reg
  have hterm : ∀ j ∈ Finset.range m.M,
      |Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|
      ≤ slopeEc m pm hyp ex reg *
          (|dxDiff m.dx (errT ex S (k + 1)) j|
              * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
            + |dxDiff m.dx (errCa ex S (k + 1)) j|
              * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|) := by
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have hA := (hAE j hjM).2.1
    have hB := (hAE j hjM).2.2.1
    have h1 := abs_mul3_le
      (a := Acoef m pm S.T S.Ca S.W S.Cfp k j)
      (b := dxDiff m.dx (errT ex S (k + 1)) j)
      (c := avg (fun i => muT m pm S k i * dtErrT m ex S k i) j)
      (A := slopeEc m pm hyp ex reg)
      (B := |dxDiff m.dx (errT ex S (k + 1)) j|)
      (C := |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|)
      hEsc (abs_nonneg _) (abs_nonneg _) hA le_rfl le_rfl
    have h2 := abs_mul3_le
      (a := Bcoef m pm S.T S.Ca S.W k j)
      (b := dxDiff m.dx (errCa ex S (k + 1)) j)
      (c := avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
      (A := slopeEc m pm hyp ex reg)
      (B := |dxDiff m.dx (errCa ex S (k + 1)) j|)
      (C := |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|)
      hEsc (abs_nonneg _) (abs_nonneg _) hB le_rfl le_rfl
    have h1' : |Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
        ≤ slopeEc m pm hyp ex reg *
            (|dxDiff m.dx (errT ex S (k + 1)) j|
              * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|) := by
      simpa [mul_assoc] using h1
    have h2' : |Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|
        ≤ slopeEc m pm hyp ex reg *
            (|dxDiff m.dx (errCa ex S (k + 1)) j|
              * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|) := by
      simpa [mul_assoc] using h2
    have ht := abs_add_le
      (a := Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j)
      (b := Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
    linarith [ht, h1', h2']
  unfold J3conv
  rw [abs_mul, abs_of_pos m.dx_pos]
  have hsum := Finset.abs_sum_le_sum_abs
    (s := Finset.range m.M)
    (f := fun j => Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
  have hbound := hsum.trans (Finset.sum_le_sum hterm)
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt m.dx_pos)
  refine hmul.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Raw diffusive `J3` bound using only layer-`k` slope information. -/
theorem abs_J3diff_le_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1) (hk : k < m.N) :
    |J3diff m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          ∑ j ∈ Finset.Icc 1 (m.M - 1),
            (|DeltaX m.dx (errCa ex S (k + 1)) j|
                * |muC m pm S k j * dtErrCa m ex S k j|
              + |DeltaX m.dx (errW ex S (k + 1)) j|
                * |dtErrW m ex S k j|) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hAE := apriori_slope_bounds hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe
  have hEsc : 0 ≤ slopeEc m pm hyp ex reg := slopeEc_nonneg m pm hyp ex reg
  have hterm : ∀ j ∈ Finset.Icc 1 (m.M - 1),
      |divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j|
      ≤ slopeEc m pm hyp ex reg *
          (|DeltaX m.dx (errCa ex S (k + 1)) j|
              * |muC m pm S k j * dtErrCa m ex S k j|
            + |DeltaX m.dx (errW ex S (k + 1)) j|
              * |dtErrW m ex S k j|) := by
    intro j hjIcc
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
    have hjU : j ≤ m.M - 1 := (Finset.mem_Icc.mp hjIcc).2
    have hjM : j < m.M := by omega
    have hDivD := (hAE j hjM).2.2.2.2.2.2.2.1
    have hDivW := (hAE j hjM).2.2.2.2.2.2.2.2
    have h2 := abs_mul3_le
      (a := divX m.dx (fun i => dwFace pm S.W k i) j)
      (b := DeltaX m.dx (errW ex S (k + 1)) j)
      (c := dtErrW m ex S k j)
      (A := slopeEc m pm hyp ex reg)
      (B := |DeltaX m.dx (errW ex S (k + 1)) j|)
      (C := |dtErrW m ex S k j|)
      hEsc (abs_nonneg _) (abs_nonneg _) hDivW le_rfl le_rfl
    have h1' : |divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j|
        ≤ slopeEc m pm hyp ex reg *
            (|DeltaX m.dx (errCa ex S (k + 1)) j|
              * |muC m pm S k j * dtErrCa m ex S k j|) := by
      have hEq : divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
          = divX m.dx (fun i => Dface pm S.W k i) j
            * DeltaX m.dx (errCa ex S (k + 1)) j
            * (muC m pm S k j * dtErrCa m ex S k j) := by ring
      rw [hEq]
      have := abs_mul3_le hEsc (abs_nonneg (DeltaX m.dx (errCa ex S (k + 1)) j))
        (abs_nonneg (muC m pm S k j * dtErrCa m ex S k j)) hDivD le_rfl le_rfl
      simpa [mul_assoc] using this
    have h2' : |divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j|
        ≤ slopeEc m pm hyp ex reg *
            (|DeltaX m.dx (errW ex S (k + 1)) j| * |dtErrW m ex S k j|) := by
      simpa [mul_assoc] using h2
    have ht := abs_add_le
      (a := divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j)
      (b := divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j)
    linarith [ht, h1', h2']
  unfold J3diff
  rw [abs_mul, abs_of_pos m.dx_pos]
  have hsum := Finset.abs_sum_le_sum_abs
    (s := Finset.Icc 1 (m.M - 1))
    (f := fun j => divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j)
  have hbound := hsum.trans (Finset.sum_le_sum hterm)
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt m.dx_pos)
  refine hmul.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Young absorption of a centered interior difference against a pointwise
bounded vector.  The gradient term is paid by `H`; only the `L²` norm of `v`
remains on the time side. -/
theorem center_diff_young (m : MeshSpec) {v w u : Grid} {b κ H δ : ℝ}
    (hδ : 0 < δ) (hb : 0 ≤ b) (hκ : 0 < κ)
    (hu : ∀ j ∈ Finset.Icc 1 (m.M - 1), |u j| ≤ b * |w j|)
    (hgrad : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (DeltaX m.dx v j) ^ 2) ≤ (2 / κ) * H) :
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        |DeltaX m.dx v j| * |u j|)
      ≤ (δ / κ) * H + (b ^ 2 / δ) * normL2Sq m w := by
  have hterm : ∀ j ∈ Finset.Icc 1 (m.M - 1),
      |DeltaX m.dx v j| * |u j|
        ≤ (δ / 2) * (DeltaX m.dx v j) ^ 2 + (u j) ^ 2 / (2 * δ) := by
    intro j hj
    have hY := abs_mul_le_weighted_young (δ := δ) (w := 1)
      (a := DeltaX m.dx v j) (b := u j) hδ one_pos
    simpa using hY
  have hs := Finset.sum_le_sum hterm
  have hms := mul_le_mul_of_nonneg_left hs (le_of_lt m.dx_pos)
  have hsplit : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        ((δ / 2) * (DeltaX m.dx v j) ^ 2 + (u j) ^ 2 / (2 * δ)))
      = (δ / 2) * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
            (DeltaX m.dx v j) ^ 2))
        + (1 / (2 * δ)) * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2)) := by
    have hA : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (δ / 2) * (DeltaX m.dx v j) ^ 2)
        = (δ / 2) * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
            (DeltaX m.dx v j) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hB : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2 / (2 * δ))
        = (1 / (2 * δ)) * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [Finset.sum_add_distrib, mul_add, hA, hB]
  have hfirst : (δ / 2) * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (DeltaX m.dx v j) ^ 2)) ≤ (δ / κ) * H := by
    have h := mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ δ / 2)
    refine h.trans (le_of_eq ?_)
    field_simp [ne_of_gt hδ, ne_of_gt hκ]
  have hptu : ∀ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2 ≤ b ^ 2 * (w j) ^ 2 := by
    intro j hj
    have hsq := pow_le_pow_left₀ (abs_nonneg (u j)) (hu j hj) 2
    have hu2 : |u j| ^ 2 = (u j) ^ 2 := sq_abs (u j)
    have hv2 : |w j| ^ 2 = (w j) ^ 2 := sq_abs (w j)
    nlinarith [hsq, hu2, hv2]
  have hsu := Finset.sum_le_sum hptu
  have hsu' : (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2)
      ≤ b ^ 2 * (∑ j ∈ Finset.Icc 1 (m.M - 1), (w j) ^ 2) := by
    simpa [Finset.mul_sum] using hsu
  have hsu2 := mul_le_mul_of_nonneg_left hsu' (le_of_lt m.dx_pos)
  have hsubset : Finset.Icc 1 (m.M - 1) ⊆ Finset.range (m.M + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun i _ _ => sq_nonneg (w i))
  have hsum_scale := mul_le_mul_of_nonneg_left hsum_sub (le_of_lt m.dx_pos)
  have hraw := dx_sum_sq_le_two_norm m w
  have hvnorm : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (w j) ^ 2)
      ≤ 2 * normL2Sq m w := hsum_scale.trans hraw
  have hsecond : (1 / (2 * δ)) * (m.dx *
        (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2))
      ≤ (b ^ 2 / δ) * normL2Sq m w := by
    have h1 := mul_le_mul_of_nonneg_left hvnorm (sq_nonneg b)
    have h2 : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2)
        ≤ b ^ 2 * (2 * normL2Sq m w) := by
      calc m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (u j) ^ 2)
          ≤ m.dx * (b ^ 2 * (∑ j ∈ Finset.Icc 1 (m.M - 1), (w j) ^ 2)) := hsu2
        _ = b ^ 2 * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), (w j) ^ 2)) := by ring
        _ ≤ b ^ 2 * (2 * normL2Sq m w) := h1
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 1 / (2 * δ))
    refine h3.trans (le_of_eq ?_)
    field_simp [ne_of_gt hδ]
  rw [hsplit] at hms
  linarith [hms, hfirst, hsecond]

/-- **Clean `J_3` estimate.**  It uses only layer-`k` slope and box data,
never a future-layer `MainH1Bound`, and its final bound contains no negative
power of `dx` or `sqrt (2 / dx)`.  All gradient dependence is absorbed into
`HmacroNext`, and the remaining time terms are controlled by the three
time-difference `L²` norms. -/
theorem abs_J3_clean (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {δ : ℝ} (hδ : 0 < δ) :
    |J3 m pm ex S k|
      ≤ slopeEc m pm hyp ex reg *
          ((2 * δ + δ / j3KappaC (m := m) (pm := pm) hyp + δ / hyp.DwMin)
              * HmacroNext m pm ex S k
            + (j3AT (m := m) (pm := pm) hyp) ^ 2
                / (δ * j3KappaT (m := m) (pm := pm) hyp)
                * normL2Sq m (dtErrT m ex S k)
            + (j3AC (m := m) (pm := pm) hyp) ^ 2
                / (δ * j3KappaC (m := m) (pm := pm) hyp)
                * normL2Sq m (dtErrCa m ex S k)
            + (j3AC (m := m) (pm := pm) hyp) ^ 2 / δ
                * normL2Sq m (dtErrCa m ex S k)
            + (1 / δ) * normL2Sq m (dtErrW m ex S k)) := by
  let M : ℝ := slopeEc m pm hyp ex reg
  let HT : ℝ := HmacroNext m pm ex S k
  let NT : ℝ := normL2Sq m (dtErrT m ex S k)
  let NC : ℝ := normL2Sq m (dtErrCa m ex S k)
  let NW : ℝ := normL2Sq m (dtErrW m ex S k)
  have hEsc : 0 ≤ M := slopeEc_nonneg m pm hyp ex reg
  have hκT : 0 < j3KappaT (m := m) (pm := pm) hyp := j3KappaT_pos hyp
  have hκC : 0 < j3KappaC (m := m) (pm := pm) hyp := j3KappaC_pos hyp
  have hκW : 0 < hyp.DwMin := hyp.DwMin_pos
  have haT : 0 ≤ j3AT (m := m) (pm := pm) hyp := by
    unfold j3AT
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    · exact mul_nonneg (le_of_lt hyp.lamMin_pos)
        (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have haC : 0 ≤ j3AC (m := m) (pm := pm) hyp := by
    unfold j3AC
    exact div_nonneg (le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le)
      (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hxfun : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L :=
    fun i hi => ⟨hx0 i hi, hxL i hi⟩
  have hrawConv := abs_J3conv_le_raw hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk
  have hrawDiff := abs_J3diff_le_raw hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk

  -- Convective temperature contribution.
  have hTsum : m.dx * (∑ j ∈ Finset.range m.M,
        |dxDiff m.dx (errT ex S (k + 1)) j|
          * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|)
      ≤ δ * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
          j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2)
        + (j3AT (m := m) (pm := pm) hyp) ^ 2
            / (δ * j3KappaT (m := m) (pm := pm) hyp) * NT := by
    have h := weighted_face_young (m := m)
      (w := j3WeightT hyp S k)
      (D := fun j => avg (fun i => muT m pm S k i * dtErrT m ex S k i) j)
      (E := fun j => dxDiff m.dx (errT ex S (k + 1)) j)
      (v := dtErrT m ex S k)
      (κ := j3KappaT (m := m) (pm := pm) hyp)
      (a := j3AT (m := m) (pm := pm) hyp) (δ := δ) hδ hκT
      (fun j hj => j3WeightT_ge hyp S hbox hj hxfun ht0 htTe)
      (fun j hj => by
        simpa only [j3AT] using
          avg_muT_dtErrT_sq_le (m := m) (pm := pm) hyp ex S k j hbox hj
            hxfun ht0 htTe)
    simpa only [NT] using h
  have hTgrad : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightT hyp S k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2 ≤ HT := by
    simpa only [HT] using HmacroNext_ge_Tgrad (m := m) (pm := pm) hyp ex S hbox hxfun ht0 htTe
  have hTbound : m.dx * (∑ j ∈ Finset.range m.M,
        |dxDiff m.dx (errT ex S (k + 1)) j|
          * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|)
      ≤ δ * HT + (j3AT (m := m) (pm := pm) hyp) ^ 2
            / (δ * j3KappaT (m := m) (pm := pm) hyp) * NT := by
    have hg := mul_le_mul_of_nonneg_left hTgrad hδ.le
    linarith [hTsum, hg]

  -- Convective vapor contribution.
  have hCsum : m.dx * (∑ j ∈ Finset.range m.M,
        |dxDiff m.dx (errCa ex S (k + 1)) j|
          * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|)
      ≤ δ * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
          j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2)
        + (j3AC (m := m) (pm := pm) hyp) ^ 2
            / (δ * j3KappaC (m := m) (pm := pm) hyp) * NC := by
    have h := weighted_face_young (m := m)
      (w := j3WeightC hyp S k)
      (D := fun j => avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
      (E := fun j => dxDiff m.dx (errCa ex S (k + 1)) j)
      (v := dtErrCa m ex S k)
      (κ := j3KappaC (m := m) (pm := pm) hyp)
      (a := j3AC (m := m) (pm := pm) hyp) (δ := δ) hδ hκC
      (fun j hj => j3WeightC_ge (m := m) (pm := pm) hyp S hbox hj)
      (fun j hj => by
        simpa only [j3AC] using
          avg_muC_dtErrCa_sq_le (m := m) (pm := pm) hyp ex S k j hbox hj)
    simpa only [NC] using h
  have hCgrad : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        j3WeightC hyp S k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2 ≤ HT := by
    simpa only [HT] using HmacroNext_ge_Cgrad (m := m) (pm := pm) hyp ex S hbox hxfun ht0 htTe
  have hCbound : m.dx * (∑ j ∈ Finset.range m.M,
        |dxDiff m.dx (errCa ex S (k + 1)) j|
          * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|)
      ≤ δ * HT + (j3AC (m := m) (pm := pm) hyp) ^ 2
            / (δ * j3KappaC (m := m) (pm := pm) hyp) * NC := by
    have hg := mul_le_mul_of_nonneg_left hCgrad hδ.le
    linarith [hCsum, hg]

  have hconvBound : |J3conv m pm ex S k|
      ≤ M * (2 * δ * HT
          + (j3AT (m := m) (pm := pm) hyp) ^ 2
              / (δ * j3KappaT (m := m) (pm := pm) hyp) * NT
          + (j3AC (m := m) (pm := pm) hyp) ^ 2
              / (δ * j3KappaC (m := m) (pm := pm) hyp) * NC) := by
    have hsplit : |J3conv m pm ex S k|
        ≤ M * (m.dx * (∑ j ∈ Finset.range m.M,
              |dxDiff m.dx (errT ex S (k + 1)) j|
                * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|)
            + m.dx * (∑ j ∈ Finset.range m.M,
              |dxDiff m.dx (errCa ex S (k + 1)) j|
                * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|)) := by
      refine hrawConv.trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      dsimp only [M]
      ring
    have hsum := add_le_add hTbound hCbound
    have hm := mul_le_mul_of_nonneg_left hsum hEsc
    refine hsplit.trans (hm.trans (le_of_eq ?_))
    ring

  -- Centered diffusive contribution: vapor.
  have hmuCb : ∀ j ∈ Finset.Icc 1 (m.M - 1),
      |muC m pm S k j| ≤ j3AC (m := m) (pm := pm) hyp := by
    intro j hj
    have hjle : j ≤ m.M := by
      rw [Finset.mem_Icc] at hj
      omega
    simpa only [j3AC] using abs_muC_le (m := m) (pm := pm) hyp S k j
      (hbox.T_low j hjle) (hbox.T_high j hjle)
      (hbox.Ca_low j hjle) (hbox.Ca_high j hjle)
      (hbox.W_low j hjle) (hbox.W_high j hjle)
  have hgradCcenter : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (DeltaX m.dx (errCa ex S (k + 1)) j) ^ 2) ≤ (2 / j3KappaC hyp) * HT := by
    simpa only [HT] using dx_center_sq_le_of_grad_bound (m := m)
      (v := errCa ex S (k + 1)) hκC
      (dx_gradC_sq_le_HmacroNext (m := m) (pm := pm) hyp ex S hbox hxfun ht0 htTe)
  have hCcenter := center_diff_young (m := m)
    (v := errCa ex S (k + 1))
    (w := dtErrCa m ex S k)
    (u := fun j => muC m pm S k j * dtErrCa m ex S k j)
    (b := j3AC (m := m) (pm := pm) hyp)
    (κ := j3KappaC (m := m) (pm := pm) hyp) (H := HT) (δ := δ)
    hδ haC hκC
    (fun j hj => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hmuCb j hj) (abs_nonneg _))
    hgradCcenter
  have hCcenter' : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        |DeltaX m.dx (errCa ex S (k + 1)) j|
          * |muC m pm S k j * dtErrCa m ex S k j|)
      ≤ (δ / j3KappaC (m := m) (pm := pm) hyp) * HT
        + (j3AC (m := m) (pm := pm) hyp) ^ 2 / δ * NC := by
    simpa only [NC] using hCcenter

  -- Centered diffusive contribution: free water.
  have hgradWcenter : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (DeltaX m.dx (errW ex S (k + 1)) j) ^ 2) ≤ (2 / hyp.DwMin) * HT := by
    simpa only [HT] using dx_center_sq_le_of_grad_bound (m := m)
      (v := errW ex S (k + 1)) hκW
      (dx_gradW_sq_le_HmacroNext (m := m) (pm := pm) hyp ex S hbox hxfun ht0 htTe)
  have hWcenter := center_diff_young (m := m)
    (v := errW ex S (k + 1))
    (w := dtErrW m ex S k) (u := dtErrW m ex S k)
    (b := 1) (κ := hyp.DwMin) (H := HT) (δ := δ)
    hδ zero_le_one hκW
    (fun j hj => by rw [one_mul])
    hgradWcenter
  have hWcenter' : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        |DeltaX m.dx (errW ex S (k + 1)) j| * |dtErrW m ex S k j|)
      ≤ (δ / hyp.DwMin) * HT + (1 / δ) * NW := by
    simpa only [NW, one_pow, one_mul] using hWcenter

  have hdiffBound : |J3diff m pm ex S k|
      ≤ M * ((δ / j3KappaC (m := m) (pm := pm) hyp + δ / hyp.DwMin) * HT
          + (j3AC (m := m) (pm := pm) hyp) ^ 2 / δ * NC
          + (1 / δ) * NW) := by
    have hsplit : |J3diff m pm ex S k|
        ≤ M * (m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
              |DeltaX m.dx (errCa ex S (k + 1)) j|
                * |muC m pm S k j * dtErrCa m ex S k j|)
            + m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
              |DeltaX m.dx (errW ex S (k + 1)) j| * |dtErrW m ex S k j|)) := by
      refine hrawDiff.trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      dsimp only [M]
      ring
    have hsum := add_le_add hCcenter' hWcenter'
    have hm := mul_le_mul_of_nonneg_left hsum hEsc
    refine hsplit.trans (hm.trans (le_of_eq ?_))
    ring

  have htri := abs_J3_le (m := m) (pm := pm) ex S k
  have htotal := htri.trans (add_le_add hconvBound hdiffBound)
  refine htotal.trans (le_of_eq ?_)
  dsimp only [M, HT, NT, NC, NW]
  ring

/-- Absorption-form corollary of `abs_J3_clean`: for every `ε > 0`, `J3` is
bounded by `(E_c ε) * Tdiss + (E_c ε / ε) * HmacroNext`, with no future-layer
assumption and no inverse powers of the mesh sizes. -/
theorem abs_J3_clean_eps (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    |J3 m pm ex S k|
      ≤ (slopeEc m pm hyp ex reg * ε) * Tdiss m ex S k
        + (slopeEc m pm hyp ex reg * j3CH (m := m) (pm := pm) hyp
              * j3CT (m := m) (pm := pm) hyp / ε) * HmacroNext m pm ex S k := by
  let M : ℝ := slopeEc m pm hyp ex reg
  let HT : ℝ := HmacroNext m pm ex S k
  let NT : ℝ := normL2Sq m (dtErrT m ex S k)
  let NC : ℝ := normL2Sq m (dtErrCa m ex S k)
  let NW : ℝ := normL2Sq m (dtErrW m ex S k)
  let CH : ℝ := j3CH (m := m) (pm := pm) hyp
  let CT : ℝ := j3CT (m := m) (pm := pm) hyp
  let d : ℝ := CT / ε
  have hM : 0 ≤ M := slopeEc_nonneg m pm hyp ex reg
  have hCH : 0 ≤ CH := j3CH_nonneg (m := m) (pm := pm) hyp
  have hCT : 0 < CT := j3CT_pos (m := m) (pm := pm) hyp
  have hd : 0 < d := div_pos hCT hε
  have hclean := abs_J3_clean (m := m) (pm := pm) hyp tb ex S reg hrange hE0 hmain
    hcond hdx1 hk hbox hx0 hxL ht0 htTe (δ := d) hd

  let cT0 : ℝ := (j3AT (m := m) (pm := pm) hyp) ^ 2
    / j3KappaT (m := m) (pm := pm) hyp
  let cC0 : ℝ := (j3AC (m := m) (pm := pm) hyp) ^ 2
    / j3KappaC (m := m) (pm := pm) hyp
  let cC2 : ℝ := (j3AC (m := m) (pm := pm) hyp) ^ 2
  let W : ℝ := cT0 * NT + cC0 * NC + cC2 * NC + NW
  have hcT0 : 0 ≤ cT0 := div_nonneg (sq_nonneg _) (j3KappaT_pos hyp).le
  have hcC0 : 0 ≤ cC0 := div_nonneg (sq_nonneg _) (j3KappaC_pos hyp).le
  have hcC2 : 0 ≤ cC2 := sq_nonneg _
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hWle : W ≤ CT * (NT + NC + NW) := by
    dsimp only [W, CT, j3CT, cT0, cC0, cC2]
    nlinarith [mul_nonneg hcT0 hNC, mul_nonneg hcT0 hNW,
      mul_nonneg hcC0 hNT, mul_nonneg hcC0 hNW,
      mul_nonneg hcC2 hNT, mul_nonneg hcC2 hNW, hNT, hNC, hNW]

  have hclean' : |J3 m pm ex S k| ≤ M * (d * CH * HT + (1 / d) * W) := by
    refine hclean.trans (le_of_eq ?_)
    dsimp only [M, HT, NT, NC, NW, CH, W, cT0, cC0, cC2, d]
    unfold j3CH
    field_simp [ne_of_gt hε]
    ring

  have htime : (1 / d) * W ≤ ε * Tdiss m ex S k := by
    have h0 := mul_le_mul_of_nonneg_left hWle (div_nonneg zero_le_one hd.le)
    have hEq : (1 / d) * (CT * (NT + NC + NW)) = ε * (NT + NC + NW) := by
      dsimp only [d]
      field_simp [ne_of_gt hε, ne_of_gt hCT]
    have h1 : (1 / d) * W ≤ ε * (NT + NC + NW) := h0.trans (le_of_eq hEq)
    have hSle : NT + NC + NW ≤ Tdiss m ex S k := by
      dsimp only [NT, NC, NW]
      unfold Tdiss
      have hr := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
      have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      nlinarith [mul_nonneg hc hr]
    have h2 := mul_le_mul_of_nonneg_left hSle (le_of_lt hε)
    linarith

  have hcombine : M * (d * CH * HT + (1 / d) * W)
      ≤ M * (d * CH * HT + ε * Tdiss m ex S k) := by
    exact mul_le_mul_of_nonneg_left (by linarith [htime]) hM
  refine hclean'.trans (hcombine.trans (le_of_eq ?_))
  dsimp only [M, HT, CH, CT, d]
  field_simp [ne_of_gt hε, ne_of_gt hCT]
  ring


end E2E
end FVMNew
