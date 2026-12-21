import FVMNew.E2E.«11_LocalSchemeRows»
import FVMNew.E2E.«11_LocalSchemeTangent»
import FVMNew.E2E.«09c_J1Closed»

/-! Local-time form of the tested scheme. All constants and time steps refer
to the original mesh; no equations on unconstructed future layers are assumed. -/
set_option maxHeartbeats 1000000
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
namespace PrefixRows
variable {m : MeshSpec} {pm : PhysModel} {r : ℕ}
variable {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}

theorem abs_J1rad_add_tangent_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) {k : ℕ} (hk : k < m.N) {ε : ℝ} (hε : 0 < ε) (hkr : k ≤ r := by omega) :
    |J1rad m pm ex S k + m.dx * ∑ j ∈ Finset.range (m.M + 1), trapW m.M j *
        (qEta m pm ex S k j * Rtan m pm ex S k j)|
      ≤ (2 * ε) * ((2 / m.Rf ^ 2) * normXRSq m (dtErrEta m ex S k))
        + (ε + 1 / (4 * ε)) * j1RadResidualSq m pm ex k
        + (1 / (2 * ε)) * normL2Sq m (Rtan m pm ex S k) := by
  let c : ℝ := 2 / m.Rf ^ 2
  let D := dtErrEta m ex S k
  let R := R4exInt m pm ex k
  let r : Grid := fun j => ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R j i) ^ 2
  let p : Grid := fun j => ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R j i * D j i)
  let U := Rtan m pm ex S k
  let V := qEta m pm ex S k
  let T : Grid → ℝ := fun f => m.dx * ∑ j ∈ Finset.range (m.M + 1), trapW m.M j * f j
  have hTadd (f g : Grid) : T (fun j => f j + g j) = T f + T g := by
    simp only [T, mul_add, Finset.sum_add_distrib]
  have hTmul (a : ℝ) (f : Grid) : T (fun j => a * f j) = a * T f := by
    unfold T
    rw [← mul_assoc]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hU : normL2Sq m U = T (fun j => U j ^ 2) := by
    simp only [normL2Sq, ip, T, pow_two, mul_assoc]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hRad (j : ℕ) : |p j| ≤ ε * normRadSq m (D j) + (1 / (4 * ε)) * r j := by
    have hnon (i : ℕ) (hi : i ∈ Finset.range m.Mr) : 0 ≤ e2eRadW m i :=
      e2eRadW_nonneg m (Nat.le_of_lt (Finset.mem_range.mp hi))
    calc
      |p j| ≤ ∑ i ∈ Finset.range m.Mr, |e2eRadW m i * (R j i * D j i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m.Mr, e2eRadW m i *
          (ε * (D j i) ^ 2 + (R j i) ^ 2 / (4 * ε)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hnon i hi), mul_comm (R j i)]
        exact mul_le_mul_of_nonneg_left (young_abs_le hε) (hnon i hi)
      _ = ε * (∑ i ∈ Finset.range m.Mr, e2eRadW m i * (D j i) ^ 2)
          + (1 / (4 * ε)) * r j := by
        simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_left _ hε.le
        rw [normRadSq, Finset.sum_range_succ]
        exact le_add_of_nonneg_right (mul_nonneg (e2eRadW_nonneg m le_rfl) (sq_nonneg _))
  have hFlux (j : ℕ) (hj : j ≤ m.M) :
      |V j * U j| ≤ ε * c * (normRadSq m (D j) + r j) + (1 / (2 * ε)) * (U j) ^ 2 := by
    calc
      _ ≤ (ε / 2) * (V j) ^ 2 + (U j) ^ 2 / (4 * (ε / 2)) := young_abs_le (by positivity)
      _ ≤ (ε / 2) * (2 * c * (normRadSq m (D j) + r j)) + (U j) ^ 2 / (4 * (ε / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left (qEta_sq_le_radial ex S hs hk hj) (by positivity)) le_rfl
      _ = _ := by ring
  have hmain : |T (fun j => c * p j + V j * U j)| ≤ T (fun j =>
      ((2 * ε) * c) * normRadSq m (D j) + ((ε + 1 / (4 * ε)) * c) * r j
        + (1 / (2 * ε)) * (U j) ^ 2) := by
    unfold T
    rw [abs_mul, abs_of_pos m.dx_pos]
    apply mul_le_mul_of_nonneg_left _ m.dx_pos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    have hw := trapW_nonneg m.M j
    rw [abs_mul, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    calc
      _ ≤ |c * p j| + |V j * U j| := abs_add_le _ _
      _ ≤ c * (ε * normRadSq m (D j) + (1 / (4 * ε)) * r j)
          + (ε * c * (normRadSq m (D j) + r j) + (1 / (2 * ε)) * (U j) ^ 2) := by
        rw [abs_mul, abs_of_nonneg hc]
        exact add_le_add (mul_le_mul_of_nonneg_left (hRad j) hc)
          (hFlux j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = _ := by ring
  rw [hTadd (fun j => c * p j) (fun j => V j * U j), hTmul c p,
    hTadd, hTadd, hTmul, hTmul, hTmul] at hmain
  have hrad : J1rad m pm ex S k = c * T p := by
    simp only [J1rad, T, c, p, R, D, mul_assoc]
  change |J1rad m pm ex S k + T (fun j => V j * U j)|
    ≤ (2 * ε) * (c * T (fun j => normRadSq m (D j)))
      + (ε + 1 / (4 * ε)) * (c * T r) + (1 / (2 * ε)) * normL2Sq m U
  rw [hrad, hU]
  simpa only [mul_assoc] using hmain

private def j1MacroSum (m : MeshSpec) (v : Grid) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), trapW m.M j * v j

private theorem j1MacroSum_mono (v w : Grid) (h : ∀ j ≤ m.M, v j ≤ w j) :
    j1MacroSum m v ≤ j1MacroSum m w := by
  unfold j1MacroSum
  apply mul_le_mul_of_nonneg_left _ m.dx_pos.le
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (trapW_nonneg m.M j)

private theorem j1MacroSum_add (v w : Grid) :
    j1MacroSum m (fun j => v j + w j) = j1MacroSum m v + j1MacroSum m w := by
  simp only [j1MacroSum, mul_add, Finset.sum_add_distrib]

private theorem j1MacroSum_mul (a : ℝ) (v : Grid) :
    j1MacroSum m (fun j => a * v j) = a * j1MacroSum m v := by
  unfold j1MacroSum
  rw [← mul_assoc]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem j1MacroSum_one : j1MacroSum m (fun _ => 1) = m.L := by
  rw [j1MacroSum, Finset.mul_sum]
  rw [← sum_wMac_mesh m]
  apply Finset.sum_congr rfl
  intro j hj
  unfold FVMNew.wMac FVM.trapW
  by_cases h : j = 0 ∨ j = m.M
  · simp [h]
    ring
  · simp [h]

private theorem normL2Sq_eq_j1MacroSum (v : Grid) :
    normL2Sq m v = j1MacroSum m (fun j => v j ^ 2) := by
  simp only [normL2Sq, FVM.ip, j1MacroSum, pow_two, mul_assoc]

theorem normL2Sq_Rtan_zero_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hmatch : InitialMatch ex S) (hbox : LayerInExpanded m pm hyp S 0) :
    normL2Sq m (Rtan m pm ex S 0)
      ≤ (hyp.Cg2 * m.dt * (reg.ETt + reg.ECat) ^ 2) ^ 2 * m.L := by
  let A := hyp.Cg2 * m.dt * (reg.ETt + reg.ECat) ^ 2
  rw [normL2Sq_eq_j1MacroSum]
  change _ ≤ A ^ 2 * m.L
  rw [← j1MacroSum_one (m := m), ← j1MacroSum_mul]
  apply j1MacroSum_mono
  intro j hj
  simp only [mul_one]
  rw [← sq_abs (Rtan m pm ex S 0 j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (lemma3_tan_dt_bound_zero hyp ex S hs reg hrange
    hmatch hj (hbox.T_low j hj) (hbox.T_high j hj) (hbox.Ca_low j hj) (hbox.Ca_high j hj)) 2

theorem normL2Sq_Rtan_pos_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E : ℝ} {k : ℕ}
    (hk : k < m.N) (hk1 : 1 ≤ k) (hE : 0 ≤ E)
    (hmain : MainH1Bound m pm ex S E k) (hprev : MainH1Bound m pm ex S E (k - 1))
    (hcond : AprioriStepCond m pm hyp tb E) (hbox : LayerInExpanded m pm hyp S k)
    (hboxPrev : LayerInExpanded m pm hyp S (k - 1)) (hkr : k ≤ r := by omega) :
    normL2Sq m (Rtan m pm ex S k)
      ≤ (3 * (3 * hyp.Cg2 * m.dt * (reg.ETt ^ 2 + reg.ECat ^ 2)) ^ 2) * m.L
        + (6 * (hyp.Cg3 * (reg.ETt + reg.ECat)) ^ 2) *
          (normL2Sq m (errT ex S k) + normL2Sq m (errCa ex S k))
        + (6 * (4 * hyp.Cg2 * deltaA m pm hyp) ^ 2 * m.dx) *
          (normL2Sq m (dtErrT m ex S (k - 1)) + normL2Sq m (dtErrCa m ex S (k - 1))) := by
  let A := 3 * hyp.Cg2 * m.dt * (reg.ETt ^ 2 + reg.ECat ^ 2)
  let B := hyp.Cg3 * (reg.ETt + reg.ECat)
  let C := 4 * hyp.Cg2 * deltaA m pm hyp
  let F := errT ex S k
  let G := errCa ex S k
  let U := dtErrT m ex S (k - 1)
  let V := dtErrCa m ex S (k - 1)
  have hlin (j : ℕ) (hj : j ≤ m.M) :
      |Rtan m pm ex S k j| ≤ A + B * (|F j| + |G j|)
        + C * Real.sqrt m.dx * (|U j| + |V j|) := by
    have h := lemma3_tan_dt_bound_linear hyp tb ex S hs reg hrange hk hk1 hj hE hmain hprev hcond
      (hbox.T_low j hj) (hbox.T_high j hj) (hbox.Ca_low j hj) (hbox.Ca_high j hj)
      (hboxPrev.T_low j hj) (hboxPrev.T_high j hj) (hboxPrev.Ca_low j hj) (hboxPrev.Ca_high j hj)
    refine h.trans_eq ?_
    dsimp only [A, B, C, F, G, U, V]
    field_simp [m.dt_pos.ne']
    ring
  have hp (j : ℕ) (hj : j ≤ m.M) : (Rtan m pm ex S k j) ^ 2 ≤ 3 * A ^ 2
      + (6 * B ^ 2) * ((F j) ^ 2 + (G j) ^ 2)
      + (6 * C ^ 2 * m.dx) * ((U j) ^ 2 + (V j) ^ 2) := by
    let b := B * (|F j| + |G j|)
    let c := C * Real.sqrt m.dx * (|U j| + |V j|)
    have hb : b ^ 2 ≤ 2 * B ^ 2 * ((F j) ^ 2 + (G j) ^ 2) := by
      dsimp only [b]
      rw [mul_pow]
      calc
        _ ≤ B ^ 2 * (2 * ((F j) ^ 2 + (G j) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith [sq_abs (F j), sq_abs (G j), sq_nonneg (|F j| - |G j|)]
        _ = _ := by ring
    have hc : c ^ 2 ≤ 2 * C ^ 2 * m.dx * ((U j) ^ 2 + (V j) ^ 2) := by
      dsimp only [c]
      rw [mul_pow, mul_pow, Real.sq_sqrt m.dx_pos.le]
      calc
        _ ≤ (C ^ 2 * m.dx) * (2 * ((U j) ^ 2 + (V j) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) m.dx_pos.le)
          nlinarith [sq_abs (U j), sq_abs (V j), sq_nonneg (|U j| - |V j|)]
        _ = _ := by ring
    calc
      _ ≤ (A + b + c) ^ 2 := by
        rw [← sq_abs (Rtan m pm ex S k j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlin j hj) 2
      _ ≤ 3 * (A ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith only [sq_nonneg (A - b), sq_nonneg (A - c), sq_nonneg (b - c)]
      _ ≤ _ := by linarith only [hb, hc]
  have hsum := j1MacroSum_mono _ _ hp
  change normL2Sq m (Rtan m pm ex S k) ≤ (3 * A ^ 2) * m.L
    + (6 * B ^ 2) * (normL2Sq m F + normL2Sq m G)
    + (6 * C ^ 2 * m.dx) * (normL2Sq m U + normL2Sq m V)
  rw [j1MacroSum_add, j1MacroSum_add] at hsum
  have hconst : j1MacroSum m (fun _ => 3 * A ^ 2) = (3 * A ^ 2) * m.L := by
    rw [← j1MacroSum_one (m := m), ← j1MacroSum_mul]
    simp only [mul_one]
  rw [hconst, j1MacroSum_mul, j1MacroSum_mul, j1MacroSum_add, j1MacroSum_add] at hsum
  simpa only [normL2Sq_eq_j1MacroSum] using hsum

theorem abs_J1_le_tdiss (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    {Q : ℝ} (hQ : ∀ j ≤ m.M, |qHat m pm ex.Cfex k j| ≤ Q) {ε : ℝ} (hε : 0 < ε) (hkr : k ≤ r := by omega) :
    |J1 m pm ex S k| ≤ (2 * ε) * Tdiss m ex S k
      + (ε + 1 / (4 * ε)) * j1RadResidualSq m pm ex k
      + (1 / (2 * ε)) * normL2Sq m (Rtan m pm ex S k)
      + ((hyp.alphaTMax ^ 2 + hyp.alphaCaMax ^ 2) * (hyp.epsLip * Q / (1 - pm.eps0)) ^ 2
          / (4 * ε)) * normL2Sq m (errW ex S k) := by
  have hx0 (j : ℕ) (_ : j ≤ m.M) : 0 ≤ (j : ℝ) * m.dx :=
    mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le
  have hxL (j : ℕ) (hj : j ≤ m.M) : (j : ℝ) * m.dx ≤ m.L := by
    rw [← mesh_dx_mul_M m]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) m.dx_pos.le
  rw [J1_eq_radial_add_surface_remainders hyp ex S k hbox hx0 hxL
    (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hk.le)]
  rw [← j1MacroSum, j1MacroSum_add, ← add_assoc]
  refine (abs_add_le _ _).trans ?_
  have hrad := abs_J1rad_add_tangent_le ex S hs hk hε
  have hp := abs_J1porosity_le hyp ex S hrange hk.le hbox hQ hε
  change _ + |J1porosity m pm ex S k| ≤ _
  refine (add_le_add hrad hp).trans ?_
  unfold Tdiss
  have hT := mul_nonneg hε.le (normL2Sq_nonneg m (dtErrT m ex S k))
  have hC := mul_nonneg hε.le (normL2Sq_nonneg m (dtErrCa m ex S k))
  have hW := mul_nonneg hε.le (normL2Sq_nonneg m (dtErrW m ex S k))
  linarith only [hT, hC, hW]

theorem abs_J1_le_of_radial_consistency (hyp : H1H2H3 m pm) {c4 : ℝ} (hc4 : 0 ≤ c4)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) {k : ℕ}
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ j ≤ m.M, ∀ i < m.Mr,
      |R4exInt m pm ex k j i| ≤ c4 * (m.dr ^ 2 + m.dt)) (hkr : k ≤ r := by omega) :
    |J1 m pm ex S k| ≤ (2 * ε) * Tdiss m ex S k
      + (ε + 1 / (4 * ε)) * (m.L * (c4 * (m.dr ^ 2 + m.dt)) ^ 2)
      + (1 / (2 * ε)) * normL2Sq m (Rtan m pm ex S k)
      + ((hyp.alphaTMax ^ 2 + hyp.alphaCaMax ^ 2) *
          (hyp.epsLip * (reg.ECradt + c4 * (m.Rf ^ 2 + m.Te)) / (1 - pm.eps0)) ^ 2
          / (4 * ε)) * normL2Sq m (errW ex S k) := by
  have hMr : (1 : ℝ) ≤ m.Mr := by exact_mod_cast (show 1 ≤ m.Mr from by have := m.hMr; omega)
  have hdr : m.dr ≤ m.Rf := by
    change m.Rf / (m.Mr : ℝ) ≤ m.Rf
    exact div_le_self m.hRf.le hMr
  have hdt : m.dt ≤ m.Te := by
    have h := node_t_le m (k := 1) (by have := m.hN; omega)
    simpa using h
  have hB : 0 ≤ c4 * (m.dr ^ 2 + m.dt) :=
    mul_nonneg hc4 (add_nonneg (sq_nonneg _) m.dt_pos.le)
  obtain ⟨hQ, hsq⟩ := j1_radial_consistency_consequences ex reg hk hB hR
  have hQ' (j : ℕ) (hj : j ≤ m.M) :
      |qHat m pm ex.Cfex k j| ≤ reg.ECradt + c4 * (m.Rf ^ 2 + m.Te) :=
    (hQ j hj).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ m.dr_pos.le hdr 2) hdt) hc4))
  have h := abs_J1_le_tdiss hyp ex S hs hrange hk hbox hQ' hε
  exact h.trans (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hsq (by positivity))) le_rfl) le_rfl)

theorem abs_J1_le_of_radialPDE (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (d : ExactRadialPDEData m pm ex)
    (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) {k : ℕ}
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε) (hkr : k ≤ r := by omega) :
    |J1 m pm ex S k| ≤ (2 * ε) * Tdiss m ex S k
      + (ε + 1 / (4 * ε)) * (m.L * (d.c4 * (m.dr ^ 2 + m.dt)) ^ 2)
      + (1 / (2 * ε)) * normL2Sq m (Rtan m pm ex S k)
      + ((hyp.alphaTMax ^ 2 + hyp.alphaCaMax ^ 2) *
          (hyp.epsLip * (reg.ECradt + d.c4 * (m.Rf ^ 2 + m.Te)) / (1 - pm.eps0)) ^ 2
          / (4 * ε)) * normL2Sq m (errW ex S k) :=
  abs_J1_le_of_radial_consistency hyp d.c4_nonneg ex S hs reg hrange hk hbox hε
    (fun _ hj _ hi => abs_R4exInt_le_of_radialPDE d hk hj hi)

private theorem j1_energy_parts (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    0 ≤ E0 m ex S k ∧ normL2Sq m (errT ex S k) + normL2Sq m (errCa ex S k) ≤ E0 m ex S k ∧
    normL2Sq m (errW ex S k) ≤ E0 m ex S k := by
  have hT := normL2Sq_nonneg m (errT ex S k)
  have hC := normL2Sq_nonneg m (errCa ex S k)
  have hW := normL2Sq_nonneg m (errW ex S k)
  have he := normXRSq_nonneg m (fun j => errEta ex S k j)
  unfold E0
  exact ⟨by linarith, by linarith, by linarith⟩

theorem normL2Sq_Rtan_le_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) (hmatch : InitialMatch ex S)
    {E : ℝ} {k : ℕ} (hk : k < m.N) (hE : 0 ≤ E)
    (hmain : MainH1Bound m pm ex S E k) (hprev : MainH1Bound m pm ex S E (k-1))
    (hcond : AprioriStepCond m pm hyp tb E) (hbox : LayerInExpanded m pm hyp S k)
    (hboxPrev : LayerInExpanded m pm hyp S (k-1)) (hkr : k ≤ r := by omega) :
    normL2Sq m (Rtan m pm ex S k) ≤ j1TanTime hyp reg * m.dt^2 + j1TanState hyp reg * E0 m ex S k
        + (j1TanLag hyp * m.dx) * j1LagDiss ex S k := by
  obtain ⟨he, he', _⟩ := j1_energy_parts ex S k
  have hB : 0 ≤ j1TanState hyp reg := by unfold j1TanState; positivity
  have hK : 0 ≤ j1TanLag hyp * m.dx := by unfold j1TanLag; positivity [m.dx_pos]
  have hL := m.hL.le
  by_cases hz : k = 0
  · subst k
    have h := normL2Sq_Rtan_zero_le hyp ex S hs reg hrange hmatch hbox
    simp only [j1LagDiss, ite_true, mul_zero, add_zero]
    have hc := mul_nonneg hB he
    unfold j1TanTime
    have hp := mul_nonneg (mul_nonneg hL (sq_nonneg (3*hyp.Cg2*(reg.ETt^2+reg.ECat^2)))) (sq_nonneg m.dt)
    linarith only [h, hc, hp]
  · have h := normL2Sq_Rtan_pos_le hyp tb ex S hs reg hrange hk (by omega) hE hmain hprev hcond hbox hboxPrev
    have hpart : normL2Sq m (dtErrT m ex S (k-1)) + normL2Sq m (dtErrCa m ex S (k-1)) ≤ Tdiss m ex S (k-1) := by
      have hw := normL2Sq_nonneg m (dtErrW m ex S (k-1))
      have hr := mul_nonneg (show 0 ≤ 2 / m.Rf^2 by positivity) (normXRSq_nonneg m (fun j => dtErrEta m ex S (k-1) j))
      unfold Tdiss
      linarith
    have hs1 := mul_le_mul_of_nonneg_left he' hB
    have hs2 := mul_le_mul_of_nonneg_left hpart hK
    simp only [j1LagDiss, ite_eq_right hz]
    unfold j1TanState at hs1 ⊢
    unfold j1TanLag at hs2 ⊢
    unfold j1TanTime
    have hp := mul_nonneg (mul_nonneg hL (sq_nonneg (hyp.Cg2 * (reg.ETt+reg.ECat)^2))) (sq_nonneg m.dt)
    linarith only [h, hp, hs1, hs2]

/- Fixed-mesh prefix version of 09c_J1Closed.abs_J1_le_closed. -/
theorem abs_J1_le_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (d : ExactRadialPDEData m pm ex)
    (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) (hmatch : InitialMatch ex S)
    {E ε : ℝ} {k : ℕ} (hk : k < m.N) (hE : 0 ≤ E) (hε : 0 < ε)
    (hmain : MainH1Bound m pm ex S E k) (hprev : MainH1Bound m pm ex S E (k-1))
    (hcond : AprioriStepCond m pm hyp tb E) (hbox : LayerInExpanded m pm hyp S k)
    (hboxPrev : LayerInExpanded m pm hyp S (k-1)) (hsmall : j1TanLag hyp * m.dx ≤ ε^2) (hkr : k ≤ r := by omega) :
    |J1 m pm ex S k| ≤ ε * (Tdiss m ex S k + j1LagDiss ex S k) +
      j1ClosedCoeff hyp d reg ε * (E0 m ex S k + (m.dr^2 + m.dt)^2) := by
  have hbase := abs_J1_le_of_radialPDE hyp ex d S hs reg hrange hk hbox (show 0 < ε/2 by positivity)
  have ht := normL2Sq_Rtan_le_closed hyp tb ex S hs reg hrange hmatch hk hE hmain hprev hcond hbox hboxPrev
  have hi : 0 ≤ 1/ε := by positivity
  have lag0 : 0 ≤ j1LagDiss ex S k := by unfold j1LagDiss; split <;> simp [Tdiss_nonneg]
  have hlag : 1/ε * ((j1TanLag hyp * m.dx) * j1LagDiss ex S k) ≤ ε * j1LagDiss ex S k := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ lag0
    calc (1/ε)*(j1TanLag hyp * m.dx) ≤ (1/ε)*ε^2 := mul_le_mul_of_nonneg_left hsmall hi
         _ = ε := by field_simp
  obtain ⟨he, _, hw⟩ := j1_energy_parts ex S k
  let H := (m.dr^2 + m.dt)^2
  have hd : m.dt^2 ≤ H := pow_le_pow_left₀ m.dt_pos.le (le_add_of_nonneg_left (sq_nonneg _)) 2
  have hH : 0 ≤ H := sq_nonneg _
  let a := (ε/2 + 1/(4*(ε/2))) * m.L * d.c4^2
  let b := (1/ε)*j1TanTime hyp reg
  let c := (1/ε)*j1TanState hyp reg
  let p := j1WaterCoeff hyp d reg ε
  have hL := m.hL
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b,j1TanTime]; positivity
  have hc : 0 ≤ c := by dsimp [c,j1TanState]; positivity
  have hp : 0 ≤ p := by dsimp [p,j1WaterCoeff]; positivity
  have h1 := mul_le_mul_of_nonneg_left (show H ≤ E0 m ex S k + H by linarith) ha
  have h2 := mul_le_mul_of_nonneg_left (show m.dt^2 ≤ E0 m ex S k + H by linarith) hb
  have h3 := mul_le_mul_of_nonneg_left (show E0 m ex S k ≤ E0 m ex S k + H by linarith) hc
  have h4 := mul_le_mul_of_nonneg_left (hw.trans (show E0 m ex S k ≤ E0 m ex S k + H by linarith)) hp
  have htan := mul_le_mul_of_nonneg_left ht hi
  change _ ≤ ε * _ + (a+b+c+p)*(E0 m ex S k + H)
  have hbase' : |J1 m pm ex S k| ≤ ε * Tdiss m ex S k + a*H + (1/ε)*normL2Sq m (Rtan m pm ex S k) + p * normL2Sq m (errW ex S k) := by
    convert hbase using 1
    dsimp only [a,H,p,j1WaterCoeff]
    ring
  dsimp only [b,c] at h2 h3 ⊢
  linarith only [hbase', htan, hlag, h1, h2, h3, h4]
end PrefixRows
end FVMNew.E2E
