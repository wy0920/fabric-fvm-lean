import FVMNew.E2E.«11_LocalSchemeError»
import FVMNew.E2E.«08b_MasterAssembly»

/-! Local-time form of the tested scheme. All constants and time steps refer
to the original mesh; no equations on unconstructed future layers are assumed. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
namespace PrefixRows
variable {m : MeshSpec} {pm : PhysModel} {r : ℕ}
variable {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}

theorem cfAvg_step (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    {k j : ℕ} (_hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j
      = m.dt * qHat m pm S.Cfp k j := by
  let Ssum : ℝ := ∑ i ∈ Finset.range (m.Mr + 1),
    e2eRadW m i * ((S.Cfp (k + 1) j i - S.Cfp k j i) / m.dt)
  have hsum := radialWeightedStep_of_rows (Rf := m.Rf) (df := pm.df)
    (dt := m.dt) m.hMr (ne_of_gt m.dr_pos) (S.Cfp k j) (S.Cfp (k + 1) j)
    (by simpa [StepActual.radial_center, radOp0, dtDiff] using (hs k hkr).radial_center j hj)
    (fun i hi1 hiM => by
      have h := (hs k hkr).radial_interior j i hj hi1 hiM
      unfold StepActual.radial_interior at h
      simpa [radLap, dtDiff] using h)
  have hsum' : Ssum = pm.df * (((m.Mr : ℝ) - 1 / 2) * m.dr) *
        ((S.Cfp (k + 1) j m.Mr - S.Cfp (k + 1) j (m.Mr - 1)) / m.dr)
      + e2eRadW m m.Mr *
        ((S.Cfp (k + 1) j m.Mr - S.Cfp k j m.Mr) / m.dt) := by
    simpa [Ssum, e2eRadW, e2eRadWAt] using hsum
  have hsub : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp (k + 1) j i)
      - (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp k j i)
      = ∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hdtSum : (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)) = m.dt * Ssum := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      field_simp [ne_of_gt m.dt_pos])
  calc cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j
      = (2 / m.Rf ^ 2) *
          ((∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp (k + 1) j i)
            - (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp k j i)) := by
          unfold cfAvg
          ring
    _ = (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1),
            e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)) := by rw [hsub]
    _ = (2 / m.Rf ^ 2) * (m.dt * Ssum) := by rw [hdtSum]
    _ = m.dt * ((2 / m.Rf ^ 2) * Ssum) := by ring
    _ = m.dt * qHat m pm S.Cfp k j := by
          rw [show Ssum = _ from hsum']
          unfold qHat radDiff
          have hidx : (m.Mr - 1) + 1 = m.Mr := by
            have := m.hMr
            omega
          rw [hidx]

theorem qEta_rep (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    qEta m pm ex S k j
      = (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
            ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt))
        - (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
  have hex := cfAvg_exact_step (m := m) (pm := pm) ex k j
  have hnum := cfAvg_step (m := m) (pm := pm) S hs hk hj
  have hlin1 := cfAvg_sub (m := m) (pm := pm) ex S (k + 1) j
  have hlin0 := cfAvg_sub (m := m) (pm := pm) ex S k j
  have hdt : m.dt ≠ 0 := ne_of_gt m.dt_pos
  have hc := congrArg (fun x => x) hex
  have hdifference :
      (cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) (k + 1) j
        - cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) k j)
        = m.dt * qEta m pm ex S k j
          + m.dt * ((2 / m.Rf ^ 2) *
              ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
    rw [hlin1, hlin0]
    unfold qEta
    linear_combination hex - hnum
  have hformula :
      cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) (k + 1) j
        - cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) k j
        = m.dt * ((2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
            ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt))) := by
    have hsum : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
          (errEta ex S (k + 1) j i - errEta ex S k j i))
        = m.dt * (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
          ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hdt]
    unfold cfAvg
    change (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * errEta ex S (k + 1) j i)
      - (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * errEta ex S k j i) =
      m.dt * ((2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt)))
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hrearr : (∑ x ∈ Finset.range (m.Mr + 1),
          (e2eRadW m x * errEta ex S (k + 1) j x - e2eRadW m x * errEta ex S k j x))
        = ∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * (errEta ex S (k + 1) j i - errEta ex S k j i) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrearr]
    rw [hsum]
    ring
  have hEq : m.dt * ((2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
            ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt)))
      = m.dt * (qEta m pm ex S k j
          + (2 / m.Rf ^ 2) *
              ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
    rw [← hformula, hdifference]
    ring
  have hA := mul_left_cancel₀ hdt hEq
  rw [hA]
  ring

theorem lemma3_q_eta_bound (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    |qEta m pm ex S k j|
      ≤ (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) *
          (Real.sqrt (normRadSq m (dtErrEta m ex S k j))
            + Real.sqrt (∑ i ∈ Finset.range m.Mr,
                e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)) := by
  let w : ℕ → ℝ := e2eRadW m
  let sAll : Finset ℕ := Finset.range (m.Mr + 1)
  let sInt : Finset ℕ := Finset.range m.Mr
  let a : ℕ → ℝ := dtErrEta m ex S k j
  let b : ℕ → ℝ := fun i => R4exInt m pm ex k j i
  have hw : ∀ i ∈ sAll, 0 ≤ w i := by
    intro i hi
    have hiM : i ≤ m.Mr := by
      have := Finset.mem_range.mp hi
      omega
    exact e2eRadW_nonneg m hiM
  have hwInt : ∀ i ∈ sInt, 0 ≤ w i := by
    intro i hi
    have hiM : i ≤ m.Mr := by
      have := Finset.mem_range.mp hi
      omega
    exact e2eRadW_nonneg m hiM
  have hWAll_nn : 0 ≤ ∑ i ∈ sAll, w i := by
    dsimp only [sAll, w]
    rw [e2eRadW_sum m]
    positivity
  have hWInt_nn : 0 ≤ ∑ i ∈ sInt, w i := by
    dsimp only [sInt, w]
    exact Finset.sum_nonneg (fun i hi => e2eRadW_nonneg m (by
      have := Finset.mem_range.mp hi
      omega))
  have hA_nn : 0 ≤ ∑ i ∈ sAll, w i * a i ^ 2 := by
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hB_nn : 0 ≤ ∑ i ∈ sInt, w i * b i ^ 2 := by
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hwInt i hi) (sq_nonneg _))
  have hAcs := weighted_cs_abs sAll w a hw hWAll_nn hA_nn
  have hBcs := weighted_cs_abs sInt w b hwInt hWInt_nn hB_nn
  have hWInt_le : (∑ i ∈ sInt, w i) ≤ (∑ i ∈ sAll, w i) := by
    dsimp only [sInt, sAll]
    rw [Finset.sum_range_succ (fun i => w i) m.Mr]
    exact le_add_of_nonneg_right (e2eRadW_nonneg m (le_refl _))
  have hWAll_eq : (∑ i ∈ sAll, w i) = m.Rf ^ 2 / 2 := by
    dsimp only [sAll, w]
    exact e2eRadW_sum m
  have hA_bound : |∑ i ∈ sAll, w i * a i|
      ≤ Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (normRadSq m a) := by
    rw [← hWAll_eq]
    exact hAcs
  have hB_bound : |∑ i ∈ sInt, w i * b i|
      ≤ Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2) := by
    have hsqrtle : Real.sqrt (∑ i ∈ sInt, w i) ≤ Real.sqrt (m.Rf ^ 2 / 2) := by
      apply Real.sqrt_le_sqrt
      rw [← hWAll_eq]
      exact hWInt_le
    calc |∑ i ∈ sInt, w i * b i|
        ≤ Real.sqrt (∑ i ∈ sInt, w i) * Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2) := hBcs
      _ ≤ Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2) := by
        exact mul_le_mul_of_nonneg_right hsqrtle (Real.sqrt_nonneg _)
  have hc : 0 ≤ 2 / m.Rf ^ 2 := by positivity
  calc |qEta m pm ex S k j|
      = |(2 / m.Rf ^ 2) * (∑ i ∈ sAll, w i * a i) -
          (2 / m.Rf ^ 2) * (∑ i ∈ sInt, w i * b i)| := by
        rw [qEta_rep S hs ex hk hj]
        rfl
    _ = |(2 / m.Rf ^ 2) *
          ((∑ i ∈ sAll, w i * a i) - (∑ i ∈ sInt, w i * b i))| := by ring_nf
    _ = (2 / m.Rf ^ 2) *
          |(∑ i ∈ sAll, w i * a i) - (∑ i ∈ sInt, w i * b i)| :=
        by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ (2 / m.Rf ^ 2) *
          (|∑ i ∈ sAll, w i * a i| + |∑ i ∈ sInt, w i * b i|) := by
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc
    _ ≤ (2 / m.Rf ^ 2) *
          (Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (normRadSq m a)
            + Real.sqrt (m.Rf ^ 2 / 2) *
                Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hA_bound hB_bound) hc
    _ = (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) *
          (Real.sqrt (normRadSq m a)
            + Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2)) := by ring
    _ = (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) *
          (Real.sqrt (normRadSq m (dtErrEta m ex S k j))
            + Real.sqrt (∑ i ∈ Finset.range m.Mr,
                e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)) := by rfl

theorem lemma3_q_eta_bound_sqrt2 (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    |qEta m pm ex S k j|
      ≤ Real.sqrt 2 / m.Rf *
          (Real.sqrt (normRadSq m (dtErrEta m ex S k j))
            + Real.sqrt (∑ i ∈ Finset.range m.Mr,
                e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)) := by
  have h := lemma3_q_eta_bound S hs ex hk hj
  rw [q_coeff_sqrt2 m] at h
  exact h

theorem radial_error_test_sum (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    (∑ i ∈ Finset.range m.Mr, e2eRadW m i *
        (dtErrEta m ex S k j i) ^ 2)
      = (pm.df * ((m.Mr : ℝ) - 1 / 2) *
            (errEta ex S (k + 1) j m.Mr - errEta ex S (k + 1) j (m.Mr - 1))
            * dtErrEta m ex S k j m.Mr)
        - pm.df * radGradBilin m (dtErrEta m ex S k j) (errEta ex S (k + 1) j)
        + (∑ i ∈ Finset.range m.Mr,
            e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i) := by
  let a : Grid := dtErrEta m ex S k j
  let u : Grid := errEta ex S (k + 1) j
  have hpoint : ∀ i < m.Mr, a i = radLap pm.df m.dr u i + R4exInt m pm ex k j i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      have h0 := radial_center_error S hs ex hk hj
      dsimp only [a, u]
      rw [h0]
      have hRL : radLap pm.df m.dr (errEta ex S (k + 1) j) 0
          = radOp0 pm.df m.dr (errEta ex S (k + 1) j) := by
        unfold radLap
        simp
      rw [hRL]
      unfold R4exInt R4exCenter
      simp [radLap]
    · have hi1 : 1 ≤ i := by omega
      have hiM : i ≤ m.Mr - 1 := by omega
      exact radial_interior_error S hs ex hk hj hi1 hiM
  have hreplace : (∑ i ∈ Finset.range m.Mr, e2eRadW m i * a i ^ 2)
      = (∑ i ∈ Finset.range m.Mr, e2eRadW m i * a i * radLap pm.df m.dr u i)
        + (∑ i ∈ Finset.range m.Mr,
            e2eRadW m i * R4exInt m pm ex k j i * a i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiM : i < m.Mr := Finset.mem_range.mp hi
    have hp := hpoint i hiM
    rw [show a i ^ 2 = a i * (radLap pm.df m.dr u i + R4exInt m pm ex k j i) by
      rw [← hp]; ring]
    ring
  have hsbp := radialSBP_bilinear_at (Rf := m.Rf) (df := pm.df) (dr := m.dr)
    m.hMr (ne_of_gt m.dr_pos) a u
  have hsbp' : (∑ i ∈ Finset.range m.Mr,
        e2eRadW m i * a i * radLap pm.df m.dr u i)
      = pm.df * a m.Mr * (((m.Mr : ℝ) - 1 / 2) *
          (u m.Mr - u (m.Mr - 1))) - pm.df * radGradBilin m a u := by
    simpa [e2eRadW, e2eRadWAt, radGradBilin, e2eRadGradBilinAt] using hsbp
  rw [hreplace, hsbp']
  dsimp only [a, u]
  ring

/- Fixed-mesh prefix version of 06_RadialLemma3.lemma3_radial_dt_eng. -/
theorem lemma3_radial_dt_eng (S : FourVarSolution m pm)
    (hyp : H1H2H3 m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    (2 / m.Rf ^ 2) *
        normRadSq m (dtErrEta m ex S k j)
      + (pm.df / (m.Rf ^ 2 * m.dt)) *
        (normDrRadSq m (errEta ex S (k + 1) j)
          - normDrRadSq m (errEta ex S k j))
      ≤ qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
        + (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range m.Mr,
            e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i) := by
  let a : Grid := dtErrEta m ex S k j
  let u : Grid := errEta ex S (k + 1) j
  let v : Grid := errEta ex S k j
  let G : ℝ := radGradBilin m u u
  let H : ℝ := radGradBilin m v v
  let C : ℝ := radGradBilin m a u
  let Sint : ℝ := ∑ i ∈ Finset.range m.Mr, e2eRadW m i * a i ^ 2
  let Rsum : ℝ := ∑ i ∈ Finset.range m.Mr,
    e2eRadW m i * R4exInt m pm ex k j i * a i
  have hsum := radial_error_test_sum S hs ex hk hj
  have hnormSplit : normRadSq m a =
      Sint + e2eRadW m m.Mr * a m.Mr ^ 2 := by
    unfold normRadSq
    rw [Finset.sum_range_succ]
  have hq : qEta m pm ex S k j
      = (2 / m.Rf ^ 2) *
          (pm.df * (((m.Mr : ℝ) - 1 / 2) * (u m.Mr - u (m.Mr - 1)))
            + e2eRadW m m.Mr * a m.Mr) := by
    rw [qEta_eq_qHat_errEta ex S k j]
    unfold qHat radDiff
    dsimp only [a, u, v, errEta, dtErrEta]
    field_simp [ne_of_gt m.dt_pos]
    have hidx : (m.Mr - 1) + 1 = m.Mr := by
      have := m.hMr
      omega
    rw [hidx]
    field_simp [ne_of_gt m.dr_pos]
  have hgradScaled : m.dt * C = G - radGradBilin m u v := by
    have ha : a = fun i => m.dt⁻¹ * (u i - v i) := by
      funext i
      dsimp only [a, u, v, dtErrEta, errEta]
      ring
    dsimp only [C, G]
    rw [ha, radGradBilin_smul_left, radGradBilin_sub_left]
    field_simp [ne_of_gt m.dt_pos]
    rw [radGradBilin_comm m v u]
  have hcrossNonneg : 0 ≤ G - 2 * radGradBilin m u v + H := by
    have hnn := radGradBilin_self_nonneg m (fun i => u i - v i)
    have hexpand : radGradBilin m (fun i => u i - v i) (fun i => u i - v i)
        = G - 2 * radGradBilin m u v + H := by
      dsimp only [G, H]
      rw [radGradBilin_sub_left, radGradBilin_sub_right,
        radGradBilin_sub_right]
      have hc := radGradBilin_comm m v u
      linarith
    linarith
  have hgradIneq : (2 * pm.df / m.Rf ^ 2) * C
      ≥ (pm.df / (m.Rf ^ 2 * m.dt)) * (G - H) := by
    have hdt : 0 < m.dt := m.dt_pos
    have hRf : 0 < m.Rf ^ 2 := sq_pos_of_ne_zero (ne_of_gt m.hRf)
    have hdf : 0 ≤ pm.df := le_of_lt hyp.df_pos
    have h2 : 2 * (m.dt * C) ≥ G - H := by
      dsimp only [G, H, C] at *
      linarith [hcrossNonneg, hgradScaled]
    have hgoal : pm.df * (G - H) ≤ 2 * pm.df * (m.dt * C) := by
      nlinarith [h2, hdf]
    have hL : (2 * pm.df / m.Rf ^ 2) * C
        = (2 * pm.df * (m.dt * C)) / (m.Rf ^ 2 * m.dt) := by
      field_simp [ne_of_gt hdt, ne_of_gt hRf]
    have hR : (pm.df / (m.Rf ^ 2 * m.dt)) * (G - H)
        = (pm.df * (G - H)) / (m.Rf ^ 2 * m.dt) := by
      ring
    rw [hL, hR]
    exact div_le_div_of_nonneg_right hgoal (le_of_lt (mul_pos hRf hdt))
  have hbase : Sint = pm.df * ((m.Mr : ℝ) - 1 / 2) *
        (u m.Mr - u (m.Mr - 1)) * a m.Mr - pm.df * C + Rsum := by
    simpa [Sint, Rsum, C, a, u, v] using hsum
  have hqmul : qEta m pm ex S k j * a m.Mr
      = (2 / m.Rf ^ 2) * (pm.df * (((m.Mr : ℝ) - 1 / 2) *
          (u m.Mr - u (m.Mr - 1))) * a m.Mr
        + e2eRadW m m.Mr * a m.Mr ^ 2) := by
    rw [hq]
    ring
  dsimp only [Sint, Rsum, C, G, H, a, u, v] at hbase hgradIneq hqmul hnormSplit
  rw [hnormSplit, hbase, hqmul]
  have hmain : (2 / m.Rf ^ 2) * (-pm.df * C)
      + (pm.df / (m.Rf ^ 2 * m.dt)) * (G - H) ≤ 0 := by
    have h := hgradIneq
    have heq : (2 / m.Rf ^ 2) * (-pm.df * C)
        = -((2 * pm.df / m.Rf ^ 2) * C) := by ring
    linarith [h, heq]
  dsimp only [C, G, H] at hmain
  rw [normDrRadSq_eq_radGradBilin m (errEta ex S (k + 1) j),
    normDrRadSq_eq_radGradBilin m (errEta ex S k j)]
  ring_nf at hmain
  rw [inv_pow] at hmain
  dsimp only [a, u, v] at hmain
  ring_nf at hmain
  ring_nf
  linarith [hmain]

/- Fixed-mesh prefix version of 08b_MasterAssembly.qEta_sq_le_radial. -/
theorem qEta_sq_le_radial (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) (hkr : k ≤ r := by omega) :
    (qEta m pm ex S k j) ^ 2 ≤ 2 * (2 / m.Rf ^ 2) *
      (normRadSq m (dtErrEta m ex S k j) +
        ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R4exInt m pm ex k j i) ^ 2) := by
  let A := normRadSq m (dtErrEta m ex S k j)
  let B := ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R4exInt m pm ex k j i) ^ 2
  let c : ℝ := 2 / m.Rf ^ 2
  have hA : 0 ≤ A := normRadSq_nonneg m _
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (e2eRadW_nonneg m (Nat.le_of_lt (Finset.mem_range.mp hi))) (sq_nonneg _)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h := lemma3_q_eta_bound_sqrt2 S hs ex hk hj
  have hsquares : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ 2 * (A + B) := by
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, sq_nonneg (Real.sqrt A - Real.sqrt B)]
  have hcoeff : (Real.sqrt 2 / m.Rf) ^ 2 = c := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (Real.sqrt 2 / m.Rf * (Real.sqrt A + Real.sqrt B)) ^ 2 := by
      rw [← sq_abs (qEta m pm ex S k j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = c * (Real.sqrt A + Real.sqrt B) ^ 2 := by rw [mul_pow, hcoeff]
    _ ≤ c * (2 * (A + B)) := mul_le_mul_of_nonneg_left hsquares hc
    _ = _ := by ring
end PrefixRows
end FVMNew.E2E
