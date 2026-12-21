import FVMNew.E2E.«08a_SBPAndEnergy»
import FVMNew.E2E.«09a_CleanJ3»
import FVMNew.E2E.«06b_RadialConsistency»

set_option maxHeartbeats 1000000

/-!
# E2E master tested inequality: assembly interface

This file begins the post-audit rebuild of the master assembly.  The
`J5` contribution is written directly in the E2E variables, with no
legacy `Params` or extra unknown functions.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Macroscopic weighted surface-flux term in `J1`. -/
def J1flux (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr)

/-- Radial truncation-residual part of `J1`, including the centre equation. -/
def J1rad (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (2 / m.Rf ^ 2) * m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (∑ i ∈ Finset.range m.Mr,
        e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)

theorem R4exInt_zero (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (k j : ℕ) :
    R4exInt m pm ex k j 0 = R4exCenter m pm ex k j := by
  unfold R4exInt R4exCenter radLap
  simp

theorem J1rad_eq_center_form (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J1rad m pm ex S k =
      (2 / m.Rf ^ 2) * m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (e2eRadW m 0 * R4exCenter m pm ex k j * dtErrEta m ex S k j 0
          + ∑ i ∈ Finset.Icc 1 (m.Mr - 1),
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i) := by
  unfold J1rad
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hset : Finset.range m.Mr
      = insert 0 (Finset.Icc 1 (m.Mr - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have hMr := m.hMr
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (m.Mr - 1) := by simp
  rw [hset, Finset.sum_insert h0not, R4exInt_zero]

/-- Sampled exact-minus-discrete surface sorption rate entering `J1`.
The exact side is the sampled `qHat` data, not the continuous `Γ_s(t)`.
Their difference is controlled by `abs_gamS_sub_surfaceSorption_le` under
the continuous radial and surface hypotheses. -/
def gamSErr (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  gamS m pm ex.Wex ex.Cfex k j - gamS m pm S.W S.Cfp k j

theorem gamSErr_decomp (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) :
    gamSErr m pm ex S k j
      = (1 - epsN pm S.W k j) * qEta m pm ex S k j
        + (epsN pm S.W k j - epsN pm ex.Wex k j)
            * qHat m pm ex.Cfex k j := by
  unfold gamSErr gamS qEta
  ring

/-- Surface-sorption/phase-change part of `J1`. -/
def J1gam (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * ((pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * muT m pm S k j
          * dtErrT m ex S k j
        - muC m pm S k j * dtErrCa m ex S k j)
      * gamSErr m pm ex S k j)

/-- `J_1^k` of `eq:master_tested`, in E2E notation. -/
def J1 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J1flux m pm ex S k + J1rad m pm ex S k + J1gam m pm ex S k

theorem J1_eq_components (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J1 m pm ex S k = J1flux m pm ex S k + J1rad m pm ex S k + J1gam m pm ex S k :=
  rfl

/-- The exact-flux correction from freezing the solid fraction at the numerical
water content. The denominator comes from the numerical test weights. -/
def sorptionPorosityDefect (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  (epsN pm S.W k j - epsN pm ex.Wex k j) * qHat m pm ex.Cfex k j
    / (1 - epsN pm S.W k j)

/-- The `qEta` part of the sorption term cancels the tangent part of the radial
boundary flux; no trace estimate on `dtErrEta` is needed for this cancellation. -/
theorem J1_surface_cancel (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k j : ℕ) (hlam : pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) ≠ 0)
    (heps : 1 - epsN pm S.W k j ≠ 0) :
    qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
      + (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * muT m pm S k j
            * dtErrT m ex S k j - muC m pm S k j * dtErrCa m ex S k j)
          * gamSErr m pm ex S k j
      = qEta m pm ex S k j * Rtan m pm ex S k j
        + (pm.alphaT (S.T k j) (S.Ca k j) * dtErrT m ex S k j
            - pm.alphaCa (S.T k j) (S.Ca k j) * dtErrCa m ex S k j)
          * sorptionPorosityDefect m pm ex S k j := by
  rw [gamSErr_decomp]
  unfold Rtan muT muC sorptionPorosityDefect
  field_simp [hlam, heps]
  ring

/-- Apply the surface cancellation at all macro nodes. The interior radial
truncation term is unchanged. -/
theorem J1_eq_radial_add_surface_remainders (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    J1 m pm ex S k = J1rad m pm ex S k
      + m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j *
          (qEta m pm ex S k j * Rtan m pm ex S k j
            + (pm.alphaT (S.T k j) (S.Ca k j) * dtErrT m ex S k j
                - pm.alphaCa (S.T k j) (S.Ca k j) * dtErrCa m ex S k j)
              * sorptionPorosityDefect m pm ex S k j) := by
  unfold J1 J1flux J1gam
  rw [add_right_comm, add_comm _ (J1rad m pm ex S k), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply congrArg (fun x : ℝ => m.dx * x)
  apply Finset.sum_congr rfl
  intro j hj
  have hjM : j ≤ m.M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hlam := hyp.lamMin_pos.trans_le
    (hyp.lam_ge ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) (hx0 j hjM) (hxL j hjM) ht0 htTe)
  have heps := one_sub_epsN_pos hyp S k j (hbox.W_low j hjM) (hbox.W_high j hjM)
  rw [← mul_add, J1_surface_cancel ex S k j hlam.ne' heps.ne']

/-- The defect is of the size of the current water error, provided the sampled
exact flux is bounded. No future-layer numerical range hypothesis is used. -/
theorem abs_sorptionPorosityDefect_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) {k j : ℕ}
    (hk : k ≤ m.N) (hj : j ≤ m.M) (hbox : LayerInExpanded m pm hyp S k)
    {Q : ℝ} (hQ : |qHat m pm ex.Cfex k j| ≤ Q) :
    |sorptionPorosityDefect m pm ex S k j|
      ≤ (hyp.epsLip * Q / (1 - pm.eps0)) * |errW ex S k j| := by
  have hw1 := hbox.W_low j hj
  have hw2 := hbox.W_high j hj
  have hwex := hrange.W_mem k hk j hj
  have hdelta := hyp.delta_pos
  have hdiff : |epsN pm S.W k j - epsN pm ex.Wex k j|
      ≤ hyp.epsLip * |errW ex S k j| := by
    simpa only [epsN, errW, abs_sub_comm (S.W k j) (ex.Wex k j)] using
      hyp.eps_lip (S.W k j) (ex.Wex k j) hw1 hw2
        (by linarith [hwex.1]) (by linarith [hwex.2])
  have heps := (epsN_bounds_of_mem hyp S k j hw1 hw2).2.trans hyp.epsMax_le_eps0
  have hd0 : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hd : 1 - pm.eps0 ≤ 1 - epsN pm S.W k j := sub_le_sub_left heps 1
  unfold sorptionPorosityDefect
  rw [abs_div, abs_mul, abs_of_pos (hd0.trans_le hd)]
  calc
    _ ≤ (hyp.epsLip * |errW ex S k j| * Q) / (1 - pm.eps0) :=
      div_le_div₀ (mul_nonneg (mul_nonneg hyp.epsLip_nonneg (abs_nonneg _))
          ((abs_nonneg _).trans hQ))
        (mul_le_mul hdiff hQ (abs_nonneg _)
          (mul_nonneg hyp.epsLip_nonneg (abs_nonneg _))) hd0 hd
    _ = _ := by ring

/-- Bound the sampled exact flux by the regularity of the exact radial samples
and the actual radial residual. Bounding that residual uniformly is separate. -/
theorem abs_qHat_exact_le (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    |qHat m pm ex.Cfex k j| ≤ reg.ECradt
      + |(2 / m.Rf ^ 2) * ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i| := by
  let r := (2 / m.Rf ^ 2) * ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i
  let a := cfAvg m ex.Cfex (k + 1) j - cfAvg m ex.Cfex k j
  let d : Grid := fun i => ex.Cfex (k + 1) j i - ex.Cfex k j i
  have hc : 0 ≤ 2 / m.Rf ^ 2 := by positivity
  have ha : |a| ≤ m.dt * reg.ECradt := by
    have heq : a = (2 / m.Rf ^ 2) * ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * d i := by
      dsimp only [a, d]
      simp only [cfAvg, mul_sub, Finset.sum_sub_distrib]
    have hsum : |∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * d i|
        ≤ (m.Rf ^ 2 / 2) * (m.dt * reg.ECradt) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← e2eRadW_sum m, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hiM : i ≤ m.Mr := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hw := e2eRadW_nonneg m hiM
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (reg.Cf_rad_time k hk j hj i hiM) hw
    rw [heq, abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ (2 / m.Rf ^ 2) * ((m.Rf ^ 2 / 2) * (m.dt * reg.ECradt)) :=
        mul_le_mul_of_nonneg_left hsum hc
      _ = _ := by field_simp [m.hRf.ne']
  have hf : qHat m pm ex.Cfex k j = a / m.dt - r := by
    apply eq_sub_of_add_eq
    apply (eq_div_iff m.dt_pos.ne').2
    dsimp only [a, r]
    linear_combination -(cfAvg_exact_step ex k j)
  rw [hf]
  refine (abs_sub _ _).trans (add_le_add ?_ (le_refl |r|))
  rw [abs_div, abs_of_pos m.dt_pos]
  exact (div_le_iff₀ m.dt_pos).2 (by simpa only [mul_comm] using ha)

/-- Normalized space-radius square of the actual radial truncation residual,
including the centre and excluding the surface equation. -/
def j1RadResidualSq (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k : ℕ) : ℝ :=
  (2 / m.Rf ^ 2) * (m.dx * ∑ j ∈ Finset.range (m.M + 1), trapW m.M j *
    ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)

/-- Square the flux-error bound with the same radial normalization as `Tdiss`. -/
theorem qEta_sq_le_radial (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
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

/-- Absorb the radial truncation and the cancelled surface flux together.
The explicit `Rtan` norm is to be bounded using the current and previous layers. -/
theorem abs_J1rad_add_tangent_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) {ε : ℝ} (hε : 0 < ε) :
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
  by_cases h : j = 0 ∨ j = m.M <;> simp [h] <;> ring

private theorem normL2Sq_eq_j1MacroSum (v : Grid) :
    normL2Sq m v = j1MacroSum m (fun j => v j ^ 2) := by
  simp only [normL2Sq, FVM.ip, j1MacroSum, pow_two, mul_assoc]

/-- At the initial step the squared tangent error is bounded by a fixed
constant times `dt²`, using exact initial matching. -/
theorem normL2Sq_Rtan_zero_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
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

/-- Squared tangent remainder at positive steps. The only time-difference
norms on the right are from step `k-1`, and their coefficient is `O(dx)`. -/
theorem normL2Sq_Rtan_pos_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E : ℝ} {k : ℕ}
    (hk : k < m.N) (hk1 : 1 ≤ k) (hE : 0 ≤ E)
    (hmain : MainH1Bound m pm ex S E k) (hprev : MainH1Bound m pm ex S E (k - 1))
    (hcond : AprioriStepCond m pm hyp tb E) (hbox : LayerInExpanded m pm hyp S k)
    (hboxPrev : LayerInExpanded m pm hyp S (k - 1)) :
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

/-- The porosity correction left after the exact cancellation in `J1`. -/
def J1porosity (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  j1MacroSum m (fun j => (pm.alphaT (S.T k j) (S.Ca k j) * dtErrT m ex S k j
      - pm.alphaCa (S.T k j) (S.Ca k j) * dtErrCa m ex S k j)
    * sorptionPorosityDefect m pm ex S k j)

/-- A uniform-in-node exact flux majorant suffices to absorb the porosity
correction without an inverse estimate or any future-layer range input. -/
theorem abs_J1porosity_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex) {k : ℕ}
    (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {Q : ℝ} (hQ : ∀ j ≤ m.M, |qHat m pm ex.Cfex k j| ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    |J1porosity m pm ex S k| ≤ ε * (normL2Sq m (dtErrT m ex S k) + normL2Sq m (dtErrCa m ex S k))
      + ((hyp.alphaTMax ^ 2 + hyp.alphaCaMax ^ 2) * (hyp.epsLip * Q / (1 - pm.eps0)) ^ 2
          / (4 * ε)) * normL2Sq m (errW ex S k) := by
  let T := dtErrT m ex S k
  let C := dtErrCa m ex S k
  let W := errW ex S k
  let F := sorptionPorosityDefect m pm ex S k
  let a : Grid := fun j => pm.alphaT (S.T k j) (S.Ca k j)
  let b : Grid := fun j => pm.alphaCa (S.T k j) (S.Ca k j)
  let K := hyp.epsLip * Q / (1 - pm.eps0)
  let D := (hyp.alphaTMax ^ 2 + hyp.alphaCaMax ^ 2) * K ^ 2 / (4 * ε)
  have hy (x y f w A : ℝ) (hx : 0 ≤ x) (hA : x ≤ A) (hf : |f| ≤ K * |w|) :
      |(x * y) * f| ≤ ε * y ^ 2 + (A * K) ^ 2 / (4 * ε) * w ^ 2 := by
    have habs : |x * f| ≤ (A * K) * |w| := by
      rw [abs_mul, abs_of_nonneg hx, mul_assoc]
      exact mul_le_mul hA hf (abs_nonneg _) (hx.trans hA)
    have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, sq_abs, sq_abs] at hs
    calc
      _ = |y * (x * f)| := by rw [mul_comm x y, mul_assoc]
      _ ≤ ε * y ^ 2 + (x * f) ^ 2 / (4 * ε) := young_abs_le hε
      _ ≤ ε * y ^ 2 + ((A * K) ^ 2 * w ^ 2) / (4 * ε) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hs (by positivity))
      _ = _ := by ring
  have hpoint (j : ℕ) (hj : j ≤ m.M) :
      |(a j * T j - b j * C j) * F j|
        ≤ ε * (T j ^ 2 + C j ^ 2) + D * W j ^ 2 := by
    have hT := alphaT_bounds hyp S k j (hbox.T_low j hj) (hbox.T_high j hj)
      (hbox.Ca_low j hj) (hbox.Ca_high j hj)
    have hC := alphaCa_bounds hyp S k j (hbox.T_low j hj) (hbox.T_high j hj)
      (hbox.Ca_low j hj) (hbox.Ca_high j hj)
    have hf := abs_sorptionPorosityDefect_le hyp ex S hrange hk hj hbox (hQ j hj)
    rw [sub_mul]
    refine (abs_sub _ _).trans ((add_le_add
      (hy (a j) (T j) (F j) (W j) _ (hyp.alphaTMin_pos.le.trans hT.1) hT.2 hf)
      (hy (b j) (C j) (F j) (W j) _ (hyp.alphaCaMin_pos.le.trans hC.1) hC.2 hf)).trans_eq ?_)
    dsimp only [D]
    ring
  have hsum := j1MacroSum_mono _ _ hpoint
  rw [j1MacroSum_add, j1MacroSum_mul, j1MacroSum_mul, j1MacroSum_add] at hsum
  simp only [← normL2Sq_eq_j1MacroSum] at hsum
  refine le_trans ?_ hsum
  unfold J1porosity j1MacroSum
  rw [abs_mul, abs_of_pos m.dx_pos]
  apply mul_le_mul_of_nonneg_left _ m.dx_pos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [abs_mul, abs_of_nonneg (trapW_nonneg m.M j)]

/-- The full sampled `J1` after Young absorption. The actual truncation and
tangent squares remain visible so their different analytic bounds can be used. -/
theorem abs_J1_le_tdiss (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    {Q : ℝ} (hQ : ∀ j ≤ m.M, |qHat m pm ex.Cfex k j| ≤ Q) {ε : ℝ} (hε : 0 < ε) :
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

private theorem j1RadAverage_le (f : Grid) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i < m.Mr, f i ≤ B) :
    (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range m.Mr, e2eRadW m i * f i) ≤ B := by
  calc
    _ ≤ (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range m.Mr, e2eRadW m i * B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hf i (Finset.mem_range.mp hi)) (e2eRadW_nonneg m (Finset.mem_range.mp hi).le)
    _ ≤ (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * B) := by
      rw [Finset.sum_range_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (e2eRadW_nonneg m le_rfl) hB)) (by positivity)
    _ = B := by
      rw [← Finset.sum_mul, e2eRadW_sum]
      field_simp [m.hRf.ne']
      <;> ring

/-- A pointwise bound on the actual interior residual (including the centre)
yields a flux bound and a bound on the normalized residual energy. -/
theorem j1_radial_consistency_consequences (ex : ExactSolutionData m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ j ≤ m.M, ∀ i < m.Mr, |R4exInt m pm ex k j i| ≤ B) :
    (∀ j ≤ m.M, |qHat m pm ex.Cfex k j| ≤ reg.ECradt + B) ∧
      j1RadResidualSq m pm ex k ≤ m.L * B ^ 2 := by
  constructor
  · intro j hj
    refine (abs_qHat_exact_le ex reg hk hj).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / m.Rf ^ 2)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    refine le_trans ?_ (j1RadAverage_le (fun i => |R4exInt m pm ex k j i|) hB (hR j hj))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (e2eRadW_nonneg m (Finset.mem_range.mp hi).le)]
  · have hs := j1MacroSum_mono (m := m)
        (fun j => (2 / m.Rf ^ 2) * ∑ i ∈ Finset.range m.Mr,
          e2eRadW m i * (R4exInt m pm ex k j i) ^ 2) (fun _ => B ^ 2)
        (fun j hj => j1RadAverage_le _ (sq_nonneg _) (fun i hi => by
          rw [← sq_abs (R4exInt m pm ex k j i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hR j hj i hi) 2))
    have hc : j1MacroSum m (fun _ => B ^ 2) = B ^ 2 * m.L := by
      rw [← j1MacroSum_one (m := m), ← j1MacroSum_mul]
      simp only [mul_one]
    rw [j1MacroSum_mul, hc] at hs
    change (2 / m.Rf ^ 2) * j1MacroSum m (fun j => ∑ i ∈ Finset.range m.Mr,
      e2eRadW m i * (R4exInt m pm ex k j i) ^ 2) ≤ m.L * B ^ 2
    simpa only [mul_comm m.L] using hs

/-- A mesh-independent *choice* of the exact flux coefficient, conditional on
the actual radial consistency estimate. The radial square retains its order. -/
theorem abs_J1_le_of_radial_consistency (hyp : H1H2H3 m pm) {c4 : ℝ} (hc4 : 0 ≤ c4)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) {k : ℕ}
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ j ≤ m.M, ∀ i < m.Mr,
      |R4exInt m pm ex k j i| ≤ c4 * (m.dr ^ 2 + m.dt)) :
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

/-- The complete sampled J1 estimate using consistency derived from the
continuous radial PDE rather than a hypothesis on the discrete residual. -/
theorem abs_J1_le_of_radialPDE (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (d : ExactRadialPDEData m pm ex)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex) {k : ℕ}
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε) :
    |J1 m pm ex S k| ≤ (2 * ε) * Tdiss m ex S k
      + (ε + 1 / (4 * ε)) * (m.L * (d.c4 * (m.dr ^ 2 + m.dt)) ^ 2)
      + (1 / (2 * ε)) * normL2Sq m (Rtan m pm ex S k)
      + ((hyp.alphaTMax ^ 2 + hyp.alphaCaMax ^ 2) *
          (hyp.epsLip * (reg.ECradt + d.c4 * (m.Rf ^ 2 + m.Te)) / (1 - pm.eps0)) ^ 2
          / (4 * ε)) * normL2Sq m (errW ex S k) :=
  abs_J1_le_of_radial_consistency hyp d.c4_nonneg ex S hs reg hrange hk hbox hε
    (fun _ hj _ hi => abs_R4exInt_le_of_radialPDE d hk hj hi)

theorem range_weighted_combination (N : ℕ) (w A B C : ℕ → ℝ) (α β : ℝ) :
    (∑ i ∈ Finset.range N, w i * (α * A i + β * (B i - C i)))
      = α * (∑ i ∈ Finset.range N, w i * A i)
        + β * ((∑ i ∈ Finset.range N, w i * B i)
          - ∑ i ∈ Finset.range N, w i * C i) := by
  simp_rw [mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have h1 : (∑ x ∈ Finset.range N, w x * (α * A x))
      = ∑ x ∈ Finset.range N, α * (w x * A x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have h2 : (∑ x ∈ Finset.range N, w x * (β * B x))
      = ∑ x ∈ Finset.range N, β * (w x * B x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have h3 : (∑ x ∈ Finset.range N, w x * (β * C x))
      = ∑ x ∈ Finset.range N, β * (w x * C x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [h1, h2, h3]

theorem radial_master_terms_le_J1 (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) :
    (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
      + (pm.df / (m.Rf ^ 2 * m.dt)) *
          (normDrXRSq m (fun j => errEta ex S (k + 1) j)
            - normDrXRSq m (fun j => errEta ex S k j))
      ≤ J1flux m pm ex S k + J1rad m pm ex S k := by
  let α : ℝ := 2 / m.Rf ^ 2
  let β : ℝ := pm.df / (m.Rf ^ 2 * m.dt)
  let A : ℕ → ℝ := fun j => normRadSq m (dtErrEta m ex S k j)
  let B : ℕ → ℝ := fun j => normDrRadSq m (errEta ex S (k + 1) j)
  let C : ℕ → ℝ := fun j => normDrRadSq m (errEta ex S k j)
  have hsum := Finset.sum_le_sum (s := Finset.range (m.M + 1)) (fun j hj => by
    have hjle : j ≤ m.M := by
      have := Finset.mem_range.mp hj
      omega
    have h := lemma3_radial_dt_eng (m := m) (pm := pm) S hyp hs ex hk hjle
    exact mul_le_mul_of_nonneg_left h
      (mul_nonneg m.dx_pos.le (FVM.trapW_nonneg m.M j)))
  have hsum' : m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (α * A j + β * (B j - C j)))
      ≤ m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
          + α * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i))) := by
    simpa [α, β, A, B, C, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hsum
  have hEq := range_weighted_combination (m.M + 1) (fun j => FVM.trapW m.M j)
    A B C α β
  have hEqdx := congrArg (fun t => m.dx * t) hEq
  have hEqdx' : m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (α * A j + β * (B j - C j)))
      = α * (m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * A j)
        + β * ((m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * B j)
          - m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * C j) := by
    calc
      m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
          * (α * A j + β * (B j - C j)))
          = m.dx * (α * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * A j)
              + β * ((∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * B j)
                - ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * C j)) := hEqdx
      _ = _ := by ring
  have hL : α * normXRSq m (fun j => dtErrEta m ex S k j)
        + β * (normDrXRSq m (fun j => errEta ex S (k + 1) j)
            - normDrXRSq m (fun j => errEta ex S k j))
      = m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (α * A j + β * (B j - C j))) := by
    simp only [normXRSq, normDrXRSq, A, B, C]
    exact hEqdx'.symm
  have hsplit : (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
          + α * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)))
      = (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
          * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr))
        + α * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
          * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hR : m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
          + α * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)))
      = J1flux m pm ex S k + J1rad m pm ex S k := by
    unfold J1flux J1rad
    rw [hsplit]
    ring
  change α * normXRSq m (fun j => dtErrEta m ex S k j)
      + β * (normDrXRSq m (fun j => errEta ex S (k + 1) j)
        - normDrXRSq m (fun j => errEta ex S k j)) ≤ _
  rw [hL]
  exact hsum'.trans_eq hR

/-- Tangent phase-change error of `eq:Gce_err_def`.  It is the exact-sample
linearization residual, not the difference between two numerical
linearizations. -/
def gamResidual (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  (gamN pm ex.Tex ex.Caex ex.Wex k j - gamN pm S.T S.Ca S.W k j)
    + m.dt * dTGamN pm S.T S.Ca S.W k j * dtErrT m ex S k j
    + m.dt * HGamN pm S.T S.Ca S.W k j * dtErrCa m ex S k j
    + (dTGamN pm ex.Tex ex.Caex ex.Wex k j
        - dTGamN pm S.T S.Ca S.W k j)
      * (ex.Tex (k + 1) j - ex.Tex k j)
    + (HGamN pm ex.Tex ex.Caex ex.Wex k j
        - HGamN pm S.T S.Ca S.W k j)
      * (ex.Caex (k + 1) j - ex.Caex k j)

/-- Tangent-linearization part of `J5`. -/
def J5tan (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * (gamResidual m pm ex S k j
        * (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
              * muT m pm S k j * dtErrT m ex S k j
          - muC m pm S k j * dtErrCa m ex S k j
          + dtErrW m ex S k j))

/-- Lagged-coefficient part of `J5`. -/
def J5lag (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
    * ((cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
          * dtDiff m.dt ex.Tex k j * muT m pm S k j * dtErrT m ex S k j
        + (epsN pm S.W k j - epsN pm ex.Wex k j)
          * dtDiff m.dt ex.Caex k j * muC m pm S k j * dtErrCa m ex S k j
        + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
          * dtDiff m.dt ex.Wex k j * dtErrW m ex S k j)

/-- Interior truncation-residual part of `J5` (no trapezoid at interior nodes). -/
def J5res (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1),
    (R1ex m pm ex k j * muT m pm S k j * dtErrT m ex S k j
      + R2ex m pm ex k j * muC m pm S k j * dtErrCa m ex S k j
      + R3ex m pm ex k j * dtErrW m ex S k j)

/-- `J_5^k` of `eq:master_tested`, in E2E notation. -/
def J5 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J5tan m pm ex S k + J5lag m pm ex S k + J5res m pm ex S k

theorem J5_eq_components (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J5 m pm ex S k = J5tan m pm ex S k + J5lag m pm ex S k + J5res m pm ex S k :=
  rfl

/-! ## Weighted interior error equations -/

/-- Weighted interior temperature storage identity. -/
theorem weighted_energy_interior_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * muT m pm S k j * dtErrT m ex S k j
        * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
            + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                * dtDiff m.dt ex.Tex k j
            + R1ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (muT m pm S k j * dtErrT m ex S k j
              * (cvN m pm S.W S.Cfp k j * dtErrT m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * muT m pm S k j * dtErrT m ex S k j
          * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
              - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
              + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                  * dtDiff m.dt ex.Tex k j
              + R1ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [energy_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

/-- Weighted interior vapor storage identity. -/
theorem weighted_vapor_interior_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * muC m pm S k j * dtErrCa m ex S k j
        * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
            + (epsN pm S.W k j - epsN pm ex.Wex k j)
                * dtDiff m.dt ex.Caex k j
            + R2ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (muC m pm S k j * dtErrCa m ex S k j
              * (epsN pm S.W k j * dtErrCa m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * muC m pm S k j * dtErrCa m ex S k j
          * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
              - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
              + (epsN pm S.W k j - epsN pm ex.Wex k j)
                  * dtDiff m.dt ex.Caex k j
              + R2ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [vapor_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

/-- Weighted interior free-water storage identity. -/
theorem weighted_water_interior_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * dtErrW m ex S k j
        * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
            - rhsWInt m pm S.T S.Ca S.W k j
            + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                * dtDiff m.dt ex.Wex k j
            + R3ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (dtErrW m ex S k j
              * (rhoSN pm S.W k j * dtErrW m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * dtErrW m ex S k j
          * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
              - rhsWInt m pm S.T S.Ca S.W k j
              + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                  * dtDiff m.dt ex.Wex k j
              + R3ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [free_water_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

/-! ## Weighted boundary error equations -/

theorem weighted_energy_left_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0
        * (dtErrT m ex S k 0) ^ 2)
      = m.dx / 2 * muT m pm S k 0 * dtErrT m ex S k 0
        * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                * dtDiff m.dt ex.Tex k 0
            + R1Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0 * x)
    (energy_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0
        * (dtErrT m ex S k 0) ^ 2)
        = (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0
            * (cvN m pm S.W S.Cfp k 0 * dtErrT m ex S k 0) := by ring
    _ = (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0
          * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
              + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                  * dtDiff m.dt ex.Tex k 0
              + R1Lex m pm ex k) := h

theorem weighted_energy_right_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M
        * (dtErrT m ex S k m.M) ^ 2)
      = m.dx / 2 * muT m pm S k m.M * dtErrT m ex S k m.M
        * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTRight m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                * dtDiff m.dt ex.Tex k m.M
            + R1Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M * x)
    (energy_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M
        * (dtErrT m ex S k m.M) ^ 2)
        = (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M
            * (cvN m pm S.W S.Cfp k m.M * dtErrT m ex S k m.M) := by ring
    _ = (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M
          * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsTRight m pm S.T S.Ca S.W S.Cfp k
              + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                  * dtDiff m.dt ex.Tex k m.M
              + R1Rex m pm ex k) := h

theorem weighted_vapor_left_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (epsN pm S.W k 0 * muC m pm S k 0
        * (dtErrCa m ex S k 0) ^ 2)
      = m.dx / 2 * muC m pm S k 0 * dtErrCa m ex S k 0
        * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                * dtDiff m.dt ex.Caex k 0
            + R2Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0 * x)
    (vapor_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (epsN pm S.W k 0 * muC m pm S k 0
        * (dtErrCa m ex S k 0) ^ 2)
        = (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0
            * (epsN pm S.W k 0 * dtErrCa m ex S k 0) := by ring
    _ = (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0
          * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
              + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                  * dtDiff m.dt ex.Caex k 0
              + R2Lex m pm ex k) := h

theorem weighted_vapor_right_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (epsN pm S.W k m.M * muC m pm S k m.M
        * (dtErrCa m ex S k m.M) ^ 2)
      = m.dx / 2 * muC m pm S k m.M * dtErrCa m ex S k m.M
        * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Caex k m.M
            + R2Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M * x)
    (vapor_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (epsN pm S.W k m.M * muC m pm S k m.M
        * (dtErrCa m ex S k m.M) ^ 2)
        = (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M
            * (epsN pm S.W k m.M * dtErrCa m ex S k m.M) := by ring
    _ = (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M
          * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
              + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                  * dtDiff m.dt ex.Caex k m.M
              + R2Rex m pm ex k) := h

theorem weighted_water_left_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2)
      = m.dx / 2 * dtErrW m ex S k 0
        * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
            - rhsWLeft m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                * dtDiff m.dt ex.Wex k 0
            + R3Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * dtErrW m ex S k 0 * x)
    (free_water_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2)
        = (m.dx / 2) * dtErrW m ex S k 0
            * (rhoSN pm S.W k 0 * dtErrW m ex S k 0) := by ring
    _ = (m.dx / 2) * dtErrW m ex S k 0
          * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
              - rhsWLeft m pm S.T S.Ca S.W k
              + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                  * dtDiff m.dt ex.Wex k 0
              + R3Lex m pm ex k) := h

theorem weighted_water_right_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    m.dx / 2 * (rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)
      = m.dx / 2 * dtErrW m ex S k m.M
        * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
            - rhsWRight m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Wex k m.M
            + R3Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * dtErrW m ex S k m.M * x)
    (free_water_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)
        = (m.dx / 2) * dtErrW m ex S k m.M
            * (rhoSN pm S.W k m.M * dtErrW m ex S k m.M) := by ring
    _ = (m.dx / 2) * dtErrW m ex S k m.M
          * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
              - rhsWRight m pm S.T S.Ca S.W k
              + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                  * dtDiff m.dt ex.Wex k m.M
              + R3Rex m pm ex k) := h

/-! ## Endpoint weight absorption retaining one error factor -/

/-- Corrected endpoint weight-difference absorption.

Only one copy of `|e|` is replaced by the a-priori endpoint bound
`deltaA * sqrt dx`.  The second copy is retained as `e ^ 2` so that it can be
absorbed into the Robin boundary energy instead of producing an `O(dx)`
error-independent remainder. -/
theorem endpoint_weight_retain
    {A0 aT aC aW deltaA dx den eta : ℝ}
    {NT NC NW e vT vC vW : ℝ}
    (hA0 : 0 ≤ A0) (haT : 0 ≤ aT) (haC : 0 ≤ aC) (haW : 0 ≤ aW)
    (hdeltaA : 0 ≤ deltaA) (hdx : 0 < dx) (hden : 0 < den) (heta : 0 < eta)
    (hNT : 0 ≤ NT) (hNC : 0 ≤ NC) (hNW : 0 ≤ NW)
    (he : |e| ≤ deltaA * Real.sqrt dx)
    (hvT : |vT| ≤ Real.sqrt (2 / dx) * Real.sqrt NT)
    (hvC : |vC| ≤ Real.sqrt (2 / dx) * Real.sqrt NC)
    (hvW : |vW| ≤ Real.sqrt (2 / dx) * Real.sqrt NW) :
    (A0 + aT * |vT| + aC * |vC| + aW * |vW|) * e ^ 2 / den
      ≤ eta * (NT + NC + NW)
        + (A0 / den
            + deltaA ^ 2 * (aT ^ 2 + aC ^ 2 + aW ^ 2)
              / (2 * eta * den ^ 2)) * e ^ 2 := by
  let D : ℝ := deltaA * Real.sqrt dx
  let s : ℝ := Real.sqrt (2 / dx)
  have hD : 0 ≤ D := mul_nonneg hdeltaA (Real.sqrt_nonneg dx)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 / dx := Real.sq_sqrt (div_nonneg (by norm_num) hdx.le)
  have hD2 : D ^ 2 = deltaA ^ 2 * dx := by
    dsimp only [D]
    rw [mul_pow, Real.sq_sqrt hdx.le]
  have he2 : e ^ 2 ≤ D * |e| := by
    calc
      e ^ 2 = |e| ^ 2 := (sq_abs e).symm
      _ = |e| * |e| := sq |e|
      _ ≤ D * |e| := mul_le_mul_of_nonneg_right he (abs_nonneg e)
  have hsingle : ∀ (a v N : ℝ), 0 ≤ a → 0 ≤ N →
      |v| ≤ s * Real.sqrt N →
      a * |v| * e ^ 2 / den
        ≤ eta * N
          + deltaA ^ 2 * a ^ 2 / (2 * eta * den ^ 2) * e ^ 2 := by
    intro a v N ha hN hv
    let B : ℝ := a / den
    let C : ℝ := B * s * (D * |e|)
    have hB : 0 ≤ B := div_nonneg ha hden.le
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB hs) (mul_nonneg hD (abs_nonneg e))
    have h1 : a * |v| * e ^ 2 / den ≤ Real.sqrt N * C := by
      calc
        a * |v| * e ^ 2 / den = (a / den) * |v| * e ^ 2 := by ring
        _ ≤ B * (s * Real.sqrt N) * e ^ 2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hB) (sq_nonneg e)
        _ ≤ B * (s * Real.sqrt N) * (D * |e|) :=
            mul_le_mul_of_nonneg_left he2
              (mul_nonneg hB (mul_nonneg hs (Real.sqrt_nonneg N)))
        _ = Real.sqrt N * C := by
            dsimp only [C]
            ring
    have hy := young_abs_le (eps := eta) heta
      (a := Real.sqrt N) (b := C)
    have hprodAbs : |Real.sqrt N * C| = Real.sqrt N * C := by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg N) hC)]
    have hNval : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
    have hBval : C ^ 2
        = deltaA ^ 2 * a ^ 2 / (2 * eta * den ^ 2) * e ^ 2 * (4 * eta) := by
      have hee : |e| ^ 2 = e ^ 2 := sq_abs e
      dsimp only [C, B]
      rw [show (a / den * s * (D * |e|)) ^ 2
          = a ^ 2 * s ^ 2 * D ^ 2 * |e| ^ 2 / den ^ 2 by ring]
      rw [hs2, hD2, hee]
      field_simp [hdx.ne', hden.ne', heta.ne']
      ring
    calc
      a * |v| * e ^ 2 / den ≤ Real.sqrt N * C := h1
      _ = |Real.sqrt N * C| := hprodAbs.symm
      _ ≤ eta * (Real.sqrt N) ^ 2 + C ^ 2 / (4 * eta) := hy
      _ = eta * N + C ^ 2 / (4 * eta) := by rw [hNval]
      _ = eta * N
            + deltaA ^ 2 * a ^ 2 / (2 * eta * den ^ 2) * e ^ 2 := by
            rw [hBval]
            field_simp [heta.ne']
  have hT := hsingle aT vT NT haT hNT hvT
  have hC := hsingle aC vC NC haC hNC hvC
  have hW := hsingle aW vW NW haW hNW hvW
  have hA0 : A0 * e ^ 2 / den = A0 / den * e ^ 2 := by ring
  have hsum := add_le_add (add_le_add hT hC) hW
  have hsum' : aT * |vT| * e ^ 2 / den + aC * |vC| * e ^ 2 / den
        + aW * |vW| * e ^ 2 / den
      ≤ eta * (NT + NC + NW)
        + (deltaA ^ 2 * aT ^ 2 / (2 * eta * den ^ 2)
          + deltaA ^ 2 * aC ^ 2 / (2 * eta * den ^ 2)
          + deltaA ^ 2 * aW ^ 2 / (2 * eta * den ^ 2)) * e ^ 2 := by
    calc
      aT * |vT| * e ^ 2 / den + aC * |vC| * e ^ 2 / den
          + aW * |vW| * e ^ 2 / den
          ≤ eta * NT
              + deltaA ^ 2 * aT ^ 2 / (2 * eta * den ^ 2) * e ^ 2
              + (eta * NC
                  + deltaA ^ 2 * aC ^ 2 / (2 * eta * den ^ 2) * e ^ 2)
              + (eta * NW
                  + deltaA ^ 2 * aW ^ 2 / (2 * eta * den ^ 2) * e ^ 2) := hsum
      _ = eta * (NT + NC + NW)
            + (deltaA ^ 2 * aT ^ 2 / (2 * eta * den ^ 2)
              + deltaA ^ 2 * aC ^ 2 / (2 * eta * den ^ 2)
              + deltaA ^ 2 * aW ^ 2 / (2 * eta * den ^ 2)) * e ^ 2 := by ring
  have hcoef : (deltaA ^ 2 * aT ^ 2 / (2 * eta * den ^ 2)
          + deltaA ^ 2 * aC ^ 2 / (2 * eta * den ^ 2)
          + deltaA ^ 2 * aW ^ 2 / (2 * eta * den ^ 2)) * e ^ 2
      = deltaA ^ 2 * (aT ^ 2 + aC ^ 2 + aW ^ 2)
          / (2 * eta * den ^ 2) * e ^ 2 := by ring
  have hleft : (A0 + aT * |vT| + aC * |vC| + aW * |vW|) * e ^ 2 / den
      = A0 * e ^ 2 / den + aT * |vT| * e ^ 2 / den
        + aC * |vC| * e ^ 2 / den + aW * |vW| * e ^ 2 / den := by ring
  rw [hleft]
  nlinarith [hsum', hA0, hcoef]

/-! ## Splitting the trapezoidal storage functional -/

/-- Interior-node part of the tested macro storage. -/
def storageInterior (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1),
    (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
      + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
      + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)

/-- Endpoint part of the tested macro storage (the two half trapezoid cells). -/
def storageBoundary (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx / 2 *
    (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0 * (dtErrT m ex S k 0) ^ 2
      + epsN pm S.W k 0 * muC m pm S k 0 * (dtErrCa m ex S k 0) ^ 2
      + rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2
      + cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M * (dtErrT m ex S k m.M) ^ 2
      + epsN pm S.W k m.M * muC m pm S k m.M * (dtErrCa m ex S k m.M) ^ 2
      + rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)

theorem storageLhs_eq_interior_add_boundary (S : FourVarSolution m pm)
    (ex : ExactSolutionData m pm) (k : ℕ) :
    storageLhs m pm ex S k
      = storageInterior m pm ex S k + storageBoundary m pm ex S k := by
  let F : ℕ → ℝ := fun j =>
    cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
    + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
    + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2
  have hMtwo : 2 ≤ m.M := m.hM
  have h0 : FVM.trapW m.M 0 * F 0 = (1 / 2 : ℝ) * F 0 := by
    simp [FVM.trapW]
  have hM : FVM.trapW m.M m.M * F m.M = (1 / 2 : ℝ) * F m.M := by
    simp [FVM.trapW]
  have hsplit : (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * F j)
      = (1 / 2 : ℝ) * F 0
        + (∑ x ∈ Finset.range (m.M - 1),
            FVM.trapW m.M (x + 1) * F (x + 1))
        + (1 / 2 : ℝ) * F m.M := by
    have hMsub : m.M - 1 + 1 = m.M := Nat.sub_add_cancel (by omega)
    have hlast := Finset.sum_range_succ
      (fun x => FVM.trapW m.M (x + 1) * F (x + 1)) (m.M - 1)
    rw [hMsub] at hlast
    calc
      ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * F j
          = (∑ x ∈ Finset.range m.M,
                FVM.trapW m.M (x + 1) * F (x + 1))
              + FVM.trapW m.M 0 * F 0 :=
            Finset.sum_range_succ' (fun j => FVM.trapW m.M j * F j) m.M
      _ = ((∑ x ∈ Finset.range (m.M - 1),
                FVM.trapW m.M (x + 1) * F (x + 1))
              + FVM.trapW m.M m.M * F m.M)
            + FVM.trapW m.M 0 * F 0 := by
            rw [hlast]
      _ = (1 / 2 : ℝ) * F 0
            + (∑ x ∈ Finset.range (m.M - 1),
                FVM.trapW m.M (x + 1) * F (x + 1))
            + (1 / 2 : ℝ) * F m.M := by
            rw [h0, hM]
            ring
  have hinter : (∑ x ∈ Finset.range (m.M - 1), FVM.trapW m.M (x + 1) * F (x + 1))
      = ∑ j ∈ Finset.Icc 1 (m.M - 1), F j := by
    rw [show Finset.Icc 1 (m.M - 1) = Finset.Ico 1 m.M by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega]
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [Nat.add_comm 1]
    apply Finset.sum_congr rfl
    intro x hx
    have hxr := Finset.mem_range.mp hx
    have hne : ¬ (x + 1 = 0 ∨ x + 1 = m.M) := by omega
    unfold FVM.trapW
    rw [if_neg hne]
    ring
  have hboundary : storageBoundary m pm ex S k = m.dx / 2 * (F 0 + F m.M) := by
    unfold storageBoundary
    dsimp only [F]
    ring
  unfold storageLhs storageInterior
  rw [hboundary]
  change m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * F j)
    = m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), F j)
      + m.dx / 2 * (F 0 + F m.M)
  rw [hsplit, ← hinter]
  ring

/-- Raw weighted right-hand side at interior macro nodes. -/
def storageInteriorRaw (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
    * (muT m pm S k j * dtErrT m ex S k j
        * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
            + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                * dtDiff m.dt ex.Tex k j
            + R1ex m pm ex k j)
      + muC m pm S k j * dtErrCa m ex S k j
        * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
            + (epsN pm S.W k j - epsN pm ex.Wex k j)
                * dtDiff m.dt ex.Caex k j
            + R2ex m pm ex k j)
      + dtErrW m ex S k j
        * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
            - rhsWInt m pm S.T S.Ca S.W k j
            + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                * dtDiff m.dt ex.Wex k j
            + R3ex m pm ex k j))

/-- Raw weighted right-hand side at the two macro endpoints. -/
def storageBoundaryRaw (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx / 2 *
    (muT m pm S k 0 * dtErrT m ex S k 0
        * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                * dtDiff m.dt ex.Tex k 0
            + R1Lex m pm ex k)
      + muT m pm S k m.M * dtErrT m ex S k m.M
        * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTRight m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                * dtDiff m.dt ex.Tex k m.M
            + R1Rex m pm ex k)
      + muC m pm S k 0 * dtErrCa m ex S k 0
        * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                * dtDiff m.dt ex.Caex k 0
            + R2Lex m pm ex k)
      + muC m pm S k m.M * dtErrCa m ex S k m.M
        * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Caex k m.M
            + R2Rex m pm ex k)
      + dtErrW m ex S k 0
        * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
            - rhsWLeft m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                * dtDiff m.dt ex.Wex k 0
            + R3Lex m pm ex k)
      + dtErrW m ex S k m.M
        * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
            - rhsWRight m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Wex k m.M
            + R3Rex m pm ex k))

/-- Exact aggregation of all nine weighted error equations. -/
theorem storage_raw_eq (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    storageInterior m pm ex S k + storageBoundary m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k := by
  have htw : ∀ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j = 1 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hne : ¬ (j = 0 ∨ j = m.M) := by omega
    unfold FVM.trapW
    rw [if_neg hne]
  have hI : storageInterior m pm ex S k
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
        + m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
        + m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
    unfold storageInterior
    have hsum : (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
            + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
            + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2))
        = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
      conv_lhs => rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hA : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      have hB : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      have hC : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      rw [hA, hB, hC]
    rw [hsum]
    ring
  have hE := weighted_energy_interior_eq (m := m) (pm := pm) S hs ex hk
  have hC := weighted_vapor_interior_eq (m := m) (pm := pm) S hs ex hk
  have hW := weighted_water_interior_eq (m := m) (pm := pm) S hs ex hk
  have hIraw : storageInterior m pm ex S k = storageInteriorRaw m pm ex S k := by
    rw [hI, hE, hC, hW]
    unfold storageInteriorRaw
    simp_rw [Finset.mul_sum]
    simp_rw [mul_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hB : storageBoundary m pm ex S k = storageBoundaryRaw m pm ex S k := by
    have hEL := weighted_energy_left_eq (m := m) (pm := pm) S hs ex hk
    have hER := weighted_energy_right_eq (m := m) (pm := pm) S hs ex hk
    have hCL := weighted_vapor_left_eq (m := m) (pm := pm) S hs ex hk
    have hCR := weighted_vapor_right_eq (m := m) (pm := pm) S hs ex hk
    have hWL := weighted_water_left_eq (m := m) (pm := pm) S hs ex hk
    have hWR := weighted_water_right_eq (m := m) (pm := pm) S hs ex hk
    unfold storageBoundary storageBoundaryRaw
    linear_combination hEL + hER + hCL + hCR + hWL + hWR
  rw [hIraw, hB]

theorem storageLhs_eq_raw (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) :
    storageLhs m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k := by
  rw [storageLhs_eq_interior_add_boundary S ex k]
  exact storage_raw_eq S hs ex hk

/-- Master left side reduced to the three raw residual aggregates without
any SBP-to-`J` rearrangement yet. -/
theorem masterLHS_le_storage_raw_add_J1flux_rad (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) :
    masterLHS m pm ex S k
      ≤ storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + (J1flux m pm ex S k + J1rad m pm ex S k) := by
  have hrad := radial_master_terms_le_J1 (m := m) (pm := pm) hyp ex S hs hk
  rw [masterLHS_eq, storageLhs_eq_raw S hs ex hk]
  linarith

/-- Exact expansion of the master left side into the two raw storage residual
aggregates plus the two radial terms, before applying the radial estimate. -/
theorem masterLHS_eq_storage_raw_add_radial (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) :
    masterLHS m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + ((2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
          + (pm.df / (m.Rf ^ 2 * m.dt)) *
              (normDrXRSq m (fun j => errEta ex S (k + 1) j)
                - normDrXRSq m (fun j => errEta ex S k j))) := by
  rw [masterLHS_eq, storageLhs_eq_raw S hs ex hk]
  ring

/-- Equivalent form separating the still-unestimated phase-change part
`J1gam` from `J1`. -/
theorem masterLHS_add_J1gam_le_storage_raw_add_J1 (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) :
    masterLHS m pm ex S k + J1gam m pm ex S k
      ≤ storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + J1 m pm ex S k := by
  have h := masterLHS_le_storage_raw_add_J1flux_rad (m := m) (pm := pm)
    hyp ex S hs hk
  rw [J1_eq_components]
  linarith

theorem masterLHS_le_storage_raw_add_J1_sub_J1gam (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) :
    masterLHS m pm ex S k
      ≤ storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + (J1 m pm ex S k - J1gam m pm ex S k) := by
  have h := masterLHS_add_J1gam_le_storage_raw_add_J1 (m := m) (pm := pm)
    hyp ex S hs hk
  linarith

theorem masterLHS_le_storage_raw_add_J1_of_J1gam_nonneg (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N)
    (hJ1gam : 0 ≤ J1gam m pm ex S k) :
    masterLHS m pm ex S k
      ≤ storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + J1 m pm ex S k := by
  have h := masterLHS_le_storage_raw_add_J1_sub_J1gam (m := m) (pm := pm)
    hyp ex S hs hk
  linarith

/-! ## Actual left temperature boundary-weight term -/

/-- Coefficient constants of the affine `muTTimeBound` at any endpoint. -/
noncomputable def muTTimeA0 (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  let dT := hyp.lamMin * (1 - pm.eps0)
  hyp.Cg3 * (reg.ETt + reg.ECat) / dT
    + hyp.alphaTMax * ((1 + hyp.epsMax) * hyp.lamLip
        + hyp.lamMax * hyp.epsLip * reg.EWt) / dT ^ 2

noncomputable def muTTimeAT (hyp : H1H2H3 m pm) : ℝ :=
  hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0))

noncomputable def muTTimeAW (hyp : H1H2H3 m pm) : ℝ :=
  hyp.alphaTMax * hyp.lamMax * hyp.epsLip
    / (hyp.lamMin * (1 - pm.eps0)) ^ 2

/-- Coefficient constants of the affine `muCTimeBound` at any endpoint. -/
noncomputable def muCTimeA0 (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  let dC := 1 - pm.eps0
  hyp.Cg3 * (reg.ETt + reg.ECat) / dC
    + hyp.alphaCaMax * hyp.epsLip * reg.EWt / dC ^ 2

noncomputable def muCTimeACT (hyp : H1H2H3 m pm) : ℝ :=
  hyp.Cg3 / (1 - pm.eps0)

noncomputable def muCTimeACW (hyp : H1H2H3 m pm) : ℝ :=
  hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2

/-- Vapor left-endpoint weight-rate estimate with the retained error. -/
theorem bndWeight_C0_rate_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ}
    (hsmall : |errCa ex S (k + 1) 0| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    {η : ℝ} (hη : 0 < η) :
    muCTimeBound hyp ex S reg k 0 * (errCa ex S (k + 1) 0) ^ 2
        / (2 * pm.Rd0 * m.dt)
      ≤ η * Tdiss m ex S k
        + (muCTimeA0 (m := m) (pm := pm) hyp reg / (2 * pm.Rd0)
            + deltaA m pm hyp ^ 2
                * (muCTimeACT hyp ^ 2 + muCTimeACT hyp ^ 2 + muCTimeACW hyp ^ 2)
              / (2 * η * (2 * pm.Rd0) ^ 2))
          * (errCa ex S (k + 1) 0) ^ 2 := by
  let A0 : ℝ := muCTimeA0 (m := m) (pm := pm) hyp reg
  let aT : ℝ := muCTimeACT hyp
  let aW : ℝ := muCTimeACW hyp
  let den : ℝ := 2 * pm.Rd0
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  let NW := normL2Sq m (dtErrW m ex S k)
  have hA0 : 0 ≤ A0 := by
    dsimp only [A0, muCTimeA0]
    have hdC : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
    have hCmax : 0 ≤ hyp.alphaCaMax :=
      le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hdC.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg)
        reg.EWt_nonneg) (sq_nonneg _)
  have haT : 0 ≤ aT := by
    dsimp only [aT, muCTimeACT]
    exact div_nonneg hyp.Cg3_nonneg
      (sub_nonneg.mpr hyp.eps0_lt_one.le)
  have haW : 0 ≤ aW := by
    dsimp only [aW, muCTimeACW]
    have hCmax : 0 ≤ hyp.alphaCaMax :=
      le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
    exact div_nonneg
      (mul_nonneg hCmax hyp.epsLip_nonneg) (sq_nonneg _)
  have hden : 0 < den := by
    dsimp only [den]
    exact mul_pos (by norm_num) hyp.Rd0_pos
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hvT : |dtErrT m ex S k 0| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NT := by
    simpa only [NT] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrT m ex S k) (j := 0) (Nat.zero_le _)
  have hvC : |dtErrCa m ex S k 0| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NC := by
    simpa only [NC] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrCa m ex S k) (j := 0) (Nat.zero_le _)
  have hvW : |dtErrW m ex S k 0| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NW := by
    simpa only [NW] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrW m ex S k) (j := 0) (Nat.zero_le _)
  have hbase := muCTimeBound_eq_dt_affine hyp ex S reg k 0
  have hEq : muCTimeBound hyp ex S reg k 0 * (errCa ex S (k + 1) 0) ^ 2
        / (2 * pm.Rd0 * m.dt)
      = (A0 + aT * |dtErrT m ex S k 0| + aT * |dtErrCa m ex S k 0|
          + aW * |dtErrW m ex S k 0|) * (errCa ex S (k + 1) 0) ^ 2 / den := by
    dsimp only [A0, aT, aW, den, muCTimeA0, muCTimeACT, muCTimeACW]
    rw [hbase]
    field_simp [ne_of_gt m.dt_pos]
  rw [hEq]
  have hkey := endpoint_weight_retain (A0 := A0) (aT := aT) (aC := aT) (aW := aW)
    (deltaA := deltaA m pm hyp) (dx := m.dx) (den := den) (eta := η)
    (NT := NT) (NC := NC) (NW := NW) (e := errCa ex S (k + 1) 0)
    (vT := dtErrT m ex S k 0) (vC := dtErrCa m ex S k 0)
    (vW := dtErrW m ex S k 0)
    hA0 haT haT haW (deltaA_pos m pm hyp).le m.dx_pos hden hη
    hNT hNC hNW hsmall hvT hvC hvW
  have hTle : NT + NC + NW ≤ Tdiss m ex S k := by
    dsimp only [NT, NC, NW]
    unfold Tdiss
    have hx := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc hx]
  have hη := mul_le_mul_of_nonneg_left hTle hη.le
  dsimp only [A0, aT, aW, den, muCTimeA0, muCTimeACT, muCTimeACW] at hkey
  dsimp only [A0, aT, aW, den, muCTimeA0, muCTimeACT, muCTimeACW]
  nlinarith [hkey, hη]

/-- Vapor right-endpoint weight-rate estimate with the retained error. -/
theorem bndWeight_CM_rate_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ}
    (hsmall : |errCa ex S (k + 1) m.M| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    {η : ℝ} (hη : 0 < η) :
    muCTimeBound hyp ex S reg k m.M * (errCa ex S (k + 1) m.M) ^ 2
        / (2 * (pm.Rd1 + 1 / pm.hc) * m.dt)
      ≤ η * Tdiss m ex S k
        + (muCTimeA0 (m := m) (pm := pm) hyp reg / (2 * (pm.Rd1 + 1 / pm.hc))
            + deltaA m pm hyp ^ 2
                * (muCTimeACT hyp ^ 2 + muCTimeACT hyp ^ 2 + muCTimeACW hyp ^ 2)
              / (2 * η * (2 * (pm.Rd1 + 1 / pm.hc)) ^ 2))
          * (errCa ex S (k + 1) m.M) ^ 2 := by
  let A0 : ℝ := muCTimeA0 (m := m) (pm := pm) hyp reg
  let aT : ℝ := muCTimeACT hyp
  let aW : ℝ := muCTimeACW hyp
  let den : ℝ := 2 * (pm.Rd1 + 1 / pm.hc)
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  let NW := normL2Sq m (dtErrW m ex S k)
  have hA0 : 0 ≤ A0 := by
    dsimp only [A0, muCTimeA0]
    have hdC : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
    have hCmax : 0 ≤ hyp.alphaCaMax :=
      le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hdC.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hCmax hyp.epsLip_nonneg)
        reg.EWt_nonneg) (sq_nonneg _)
  have haT : 0 ≤ aT := by
    dsimp only [aT, muCTimeACT]
    exact div_nonneg hyp.Cg3_nonneg
      (sub_nonneg.mpr hyp.eps0_lt_one.le)
  have haW : 0 ≤ aW := by
    dsimp only [aW, muCTimeACW]
    have hCmax : 0 ≤ hyp.alphaCaMax :=
      le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le
    exact div_nonneg
      (mul_nonneg hCmax hyp.epsLip_nonneg) (sq_nonneg _)
  have hden : 0 < den := by
    dsimp only [den]
    exact mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hvT : |dtErrT m ex S k m.M| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NT := by
    simpa only [NT] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrT m ex S k) (j := m.M) le_rfl
  have hvC : |dtErrCa m ex S k m.M| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NC := by
    simpa only [NC] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrCa m ex S k) (j := m.M) le_rfl
  have hvW : |dtErrW m ex S k m.M| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NW := by
    simpa only [NW] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrW m ex S k) (j := m.M) le_rfl
  have hbase := muCTimeBound_eq_dt_affine hyp ex S reg k m.M
  have hEq : muCTimeBound hyp ex S reg k m.M * (errCa ex S (k + 1) m.M) ^ 2
        / (2 * (pm.Rd1 + 1 / pm.hc) * m.dt)
      = (A0 + aT * |dtErrT m ex S k m.M| + aT * |dtErrCa m ex S k m.M|
          + aW * |dtErrW m ex S k m.M|) * (errCa ex S (k + 1) m.M) ^ 2 / den := by
    dsimp only [A0, aT, aW, den, muCTimeA0, muCTimeACT, muCTimeACW]
    rw [hbase]
    field_simp [ne_of_gt m.dt_pos]
  rw [hEq]
  have hkey := endpoint_weight_retain (A0 := A0) (aT := aT) (aC := aT) (aW := aW)
    (deltaA := deltaA m pm hyp) (dx := m.dx) (den := den) (eta := η)
    (NT := NT) (NC := NC) (NW := NW) (e := errCa ex S (k + 1) m.M)
    (vT := dtErrT m ex S k m.M) (vC := dtErrCa m ex S k m.M)
    (vW := dtErrW m ex S k m.M)
    hA0 haT haT haW (deltaA_pos m pm hyp).le m.dx_pos hden hη
    hNT hNC hNW hsmall hvT hvC hvW
  have hTle : NT + NC + NW ≤ Tdiss m ex S k := by
    dsimp only [NT, NC, NW]
    unfold Tdiss
    have hx := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc hx]
  have hη := mul_le_mul_of_nonneg_left hTle hη.le
  dsimp only [A0, aT, aW, den, muCTimeA0, muCTimeACT, muCTimeACW] at hkey
  dsimp only [A0, aT, aW, den, muCTimeA0, muCTimeACT, muCTimeACW]
  nlinarith [hkey, hη]

/-- The actual temperature left-endpoint weight rate after the affine expansion,
with only one endpoint error factor absorbed by the a-priori trace bound. -/
theorem bndWeight_T0_rate_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ}
    (hsmall : |errT ex S (k + 1) 0| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    {η : ℝ} (hη : 0 < η) :
    muTTimeBound hyp ex S reg k 0 * (errT ex S (k + 1) 0) ^ 2
        / (2 * pm.Rt0 * m.dt)
      ≤ η * Tdiss m ex S k
        + (muTTimeA0 (m := m) (pm := pm) hyp reg / (2 * pm.Rt0)
            + deltaA m pm hyp ^ 2
                * (muTTimeAT hyp ^ 2 + muTTimeAT hyp ^ 2 + muTTimeAW hyp ^ 2)
              / (2 * η * (2 * pm.Rt0) ^ 2))
          * (errT ex S (k + 1) 0) ^ 2 := by
  let A0 : ℝ := muTTimeA0 (m := m) (pm := pm) hyp reg
  let aT : ℝ := muTTimeAT hyp
  let aW : ℝ := muTTimeAW hyp
  let den : ℝ := 2 * pm.Rt0
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  let NW := normL2Sq m (dtErrW m ex S k)
  have hA0 : 0 ≤ A0 := by
    dsimp only [A0, muTTimeA0]
    have hdT : 0 < hyp.lamMin * (1 - pm.eps0) :=
      mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
    have hTmax : 0 ≤ hyp.alphaTMax :=
      le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
    have heps : 0 ≤ hyp.epsMax := le_trans hyp.epsMin_pos.le hyp.epsMin_le
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hdT.le
    · apply div_nonneg
      · apply mul_nonneg hTmax
        exact add_nonneg (mul_nonneg (by linarith) hyp.lamLip_nonneg)
          (mul_nonneg (mul_nonneg (le_trans hyp.lamMin_pos.le hyp.lamMin_le)
            hyp.epsLip_nonneg) reg.EWt_nonneg)
      · positivity
  have haT : 0 ≤ aT := by
    dsimp only [aT, muTTimeAT]
    exact div_nonneg hyp.Cg3_nonneg
      (mul_nonneg hyp.lamMin_pos.le (sub_nonneg.mpr hyp.eps0_lt_one.le))
  have haW : 0 ≤ aW := by
    dsimp only [aW, muTTimeAW]
    have hTmax : 0 ≤ hyp.alphaTMax := le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
    have hdT : 0 < hyp.lamMin * (1 - pm.eps0) :=
      mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
    exact div_nonneg
      (mul_nonneg (mul_nonneg hTmax
        (le_trans hyp.lamMin_pos.le hyp.lamMin_le)) hyp.epsLip_nonneg)
      (sq_pos_of_pos hdT).le
  have hden : 0 < den := by
    dsimp only [den]
    exact mul_pos (by norm_num) hyp.Rt0_pos
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hvT : |dtErrT m ex S k 0| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NT := by
    simpa only [NT] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrT m ex S k) (j := 0) (Nat.zero_le _)
  have hvC : |dtErrCa m ex S k 0| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NC := by
    simpa only [NC] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrCa m ex S k) (j := 0) (Nat.zero_le _)
  have hvW : |dtErrW m ex S k 0| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NW := by
    simpa only [NW] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrW m ex S k) (j := 0) (Nat.zero_le _)
  have hbase := muTTimeBound_eq_dt_affine hyp ex S reg k 0
  have hEq : muTTimeBound hyp ex S reg k 0 * (errT ex S (k + 1) 0) ^ 2
        / (2 * pm.Rt0 * m.dt)
      = (A0 + aT * |dtErrT m ex S k 0| + aT * |dtErrCa m ex S k 0|
          + aW * |dtErrW m ex S k 0|) * (errT ex S (k + 1) 0) ^ 2 / den := by
    dsimp only [A0, aT, aW, den, muTTimeA0, muTTimeAT, muTTimeAW]
    rw [hbase]
    field_simp [ne_of_gt m.dt_pos]
  rw [hEq]
  have hkey := endpoint_weight_retain (A0 := A0) (aT := aT) (aC := aT) (aW := aW)
    (deltaA := deltaA m pm hyp) (dx := m.dx) (den := den) (eta := η)
    (NT := NT) (NC := NC) (NW := NW) (e := errT ex S (k + 1) 0)
    (vT := dtErrT m ex S k 0) (vC := dtErrCa m ex S k 0)
    (vW := dtErrW m ex S k 0)
    hA0 haT haT haW (deltaA_pos m pm hyp).le m.dx_pos hden hη
    hNT hNC hNW hsmall hvT hvC hvW
  have hTle : NT + NC + NW ≤ Tdiss m ex S k := by
    dsimp only [NT, NC, NW]
    unfold Tdiss
    have hx := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc hx]
  have hη := mul_le_mul_of_nonneg_left hTle hη.le
  dsimp only [A0, aT, aW, den, muTTimeA0, muTTimeAT, muTTimeAW] at hkey
  dsimp only [A0, aT, aW, den, muTTimeA0, muTTimeAT, muTTimeAW]
  nlinarith [hkey, hη]

/-- Temperature right-endpoint weight-rate estimate with the retained error. -/
theorem bndWeight_TM_rate_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k : ℕ}
    (hsmall : |errT ex S (k + 1) m.M| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    {η : ℝ} (hη : 0 < η) :
    muTTimeBound hyp ex S reg k m.M * (errT ex S (k + 1) m.M) ^ 2
        / (2 * (pm.Rt1 + 1 / pm.ht) * m.dt)
      ≤ η * Tdiss m ex S k
        + (muTTimeA0 (m := m) (pm := pm) hyp reg / (2 * (pm.Rt1 + 1 / pm.ht))
            + deltaA m pm hyp ^ 2
                * (muTTimeAT hyp ^ 2 + muTTimeAT hyp ^ 2 + muTTimeAW hyp ^ 2)
              / (2 * η * (2 * (pm.Rt1 + 1 / pm.ht)) ^ 2))
          * (errT ex S (k + 1) m.M) ^ 2 := by
  let A0 : ℝ := muTTimeA0 (m := m) (pm := pm) hyp reg
  let aT : ℝ := muTTimeAT hyp
  let aW : ℝ := muTTimeAW hyp
  let den : ℝ := 2 * (pm.Rt1 + 1 / pm.ht)
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  let NW := normL2Sq m (dtErrW m ex S k)
  have hA0 : 0 ≤ A0 := by
    dsimp only [A0, muTTimeA0]
    have hdT : 0 < hyp.lamMin * (1 - pm.eps0) :=
      mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
    have hTmax : 0 ≤ hyp.alphaTMax :=
      le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
    have heps : 0 ≤ hyp.epsMax := le_trans hyp.epsMin_pos.le hyp.epsMin_le
    apply add_nonneg
    · exact div_nonneg (mul_nonneg hyp.Cg3_nonneg
        (add_nonneg reg.ETt_nonneg reg.ECat_nonneg)) hdT.le
    · apply div_nonneg
      · apply mul_nonneg hTmax
        exact add_nonneg (mul_nonneg (by linarith) hyp.lamLip_nonneg)
          (mul_nonneg (mul_nonneg (le_trans hyp.lamMin_pos.le hyp.lamMin_le)
            hyp.epsLip_nonneg) reg.EWt_nonneg)
      · positivity
  have haT : 0 ≤ aT := by
    dsimp only [aT, muTTimeAT]
    exact div_nonneg hyp.Cg3_nonneg
      (mul_nonneg hyp.lamMin_pos.le (sub_nonneg.mpr hyp.eps0_lt_one.le))
  have haW : 0 ≤ aW := by
    dsimp only [aW, muTTimeAW]
    have hTmax : 0 ≤ hyp.alphaTMax := le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le
    have hdT : 0 < hyp.lamMin * (1 - pm.eps0) :=
      mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
    exact div_nonneg
      (mul_nonneg (mul_nonneg hTmax
        (le_trans hyp.lamMin_pos.le hyp.lamMin_le)) hyp.epsLip_nonneg)
      (sq_pos_of_pos hdT).le
  have hden : 0 < den := by
    dsimp only [den]
    exact mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hvT : |dtErrT m ex S k m.M| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NT := by
    simpa only [NT] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrT m ex S k) (j := m.M) le_rfl
  have hvC : |dtErrCa m ex S k m.M| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NC := by
    simpa only [NC] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrCa m ex S k) (j := m.M) le_rfl
  have hvW : |dtErrW m ex S k m.M| ≤ Real.sqrt (2 / m.dx) * Real.sqrt NW := by
    simpa only [NW] using abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m
      (v := dtErrW m ex S k) (j := m.M) le_rfl
  have hbase := muTTimeBound_eq_dt_affine hyp ex S reg k m.M
  have hEq : muTTimeBound hyp ex S reg k m.M * (errT ex S (k + 1) m.M) ^ 2
        / (2 * (pm.Rt1 + 1 / pm.ht) * m.dt)
      = (A0 + aT * |dtErrT m ex S k m.M| + aT * |dtErrCa m ex S k m.M|
          + aW * |dtErrW m ex S k m.M|) * (errT ex S (k + 1) m.M) ^ 2 / den := by
    dsimp only [A0, aT, aW, den, muTTimeA0, muTTimeAT, muTTimeAW]
    rw [hbase]
    field_simp [ne_of_gt m.dt_pos]
  rw [hEq]
  have hkey := endpoint_weight_retain (A0 := A0) (aT := aT) (aC := aT) (aW := aW)
    (deltaA := deltaA m pm hyp) (dx := m.dx) (den := den) (eta := η)
    (NT := NT) (NC := NC) (NW := NW) (e := errT ex S (k + 1) m.M)
    (vT := dtErrT m ex S k m.M) (vC := dtErrCa m ex S k m.M)
    (vW := dtErrW m ex S k m.M)
    hA0 haT haT haW (deltaA_pos m pm hyp).le m.dx_pos hden hη
    hNT hNC hNW hsmall hvT hvC hvW
  have hTle : NT + NC + NW ≤ Tdiss m ex S k := by
    dsimp only [NT, NC, NW]
    unfold Tdiss
    have hx := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc hx]
  have hη := mul_le_mul_of_nonneg_left hTle hη.le
  dsimp only [A0, aT, aW, den, muTTimeA0, muTTimeAT, muTTimeAW] at hkey
  dsimp only [A0, aT, aW, den, muTTimeA0, muTTimeAT, muTTimeAW]
  nlinarith [hkey, hη]

/-- Boundary weight-difference majorant (the four endpoint weight-rate terms). -/
noncomputable def bndWeightDiffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  muTTimeBound hyp ex S reg k 0 / (2 * pm.Rt0)
      * (errT ex S (k + 1) 0) ^ 2
    + muTTimeBound hyp ex S reg k m.M
      / (2 * (pm.Rt1 + 1 / pm.ht)) * (errT ex S (k + 1) m.M) ^ 2
    + muCTimeBound hyp ex S reg k 0 / (2 * pm.Rd0)
      * (errCa ex S (k + 1) 0) ^ 2
    + muCTimeBound hyp ex S reg k m.M
      / (2 * (pm.Rd1 + 1 / pm.hc)) * (errCa ex S (k + 1) m.M) ^ 2

/-- Explicit total coefficient produced by the four retained-error endpoint
estimates at a common Young parameter `eta`. -/
noncomputable def bndWeightCoeff (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  (muTTimeA0 (m := m) (pm := pm) hyp reg / (2 * pm.Rt0)
      + deltaA m pm hyp ^ 2
          * (muTTimeAT hyp ^ 2 + muTTimeAT hyp ^ 2 + muTTimeAW hyp ^ 2)
        / (2 * η * (2 * pm.Rt0) ^ 2))
    + (muTTimeA0 (m := m) (pm := pm) hyp reg / (2 * (pm.Rt1 + 1 / pm.ht))
        + deltaA m pm hyp ^ 2
            * (muTTimeAT hyp ^ 2 + muTTimeAT hyp ^ 2 + muTTimeAW hyp ^ 2)
          / (2 * η * (2 * (pm.Rt1 + 1 / pm.ht)) ^ 2))
    + (muCTimeA0 (m := m) (pm := pm) hyp reg / (2 * pm.Rd0)
        + deltaA m pm hyp ^ 2
            * (muCTimeACT hyp ^ 2 + muCTimeACT hyp ^ 2 + muCTimeACW hyp ^ 2)
          / (2 * η * (2 * pm.Rd0) ^ 2))
    + (muCTimeA0 (m := m) (pm := pm) hyp reg / (2 * (pm.Rd1 + 1 / pm.hc))
        + deltaA m pm hyp ^ 2
            * (muCTimeACT hyp ^ 2 + muCTimeACT hyp ^ 2 + muCTimeACW hyp ^ 2)
          / (2 * η * (2 * (pm.Rd1 + 1 / pm.hc)) ^ 2))

/-- The four endpoint coefficient blocks, kept separately so that the
four-term summation identity is definitional. -/
noncomputable def bndWeightCoeffT0 (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  muTTimeA0 (m := m) (pm := pm) hyp reg / (2 * pm.Rt0)
    + deltaA m pm hyp ^ 2
        * (muTTimeAT hyp ^ 2 + muTTimeAT hyp ^ 2 + muTTimeAW hyp ^ 2)
      / (2 * η * (2 * pm.Rt0) ^ 2)

noncomputable def bndWeightCoeffTM (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  muTTimeA0 (m := m) (pm := pm) hyp reg / (2 * (pm.Rt1 + 1 / pm.ht))
    + deltaA m pm hyp ^ 2
        * (muTTimeAT hyp ^ 2 + muTTimeAT hyp ^ 2 + muTTimeAW hyp ^ 2)
      / (2 * η * (2 * (pm.Rt1 + 1 / pm.ht)) ^ 2)

noncomputable def bndWeightCoeffC0 (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  muCTimeA0 (m := m) (pm := pm) hyp reg / (2 * pm.Rd0)
    + deltaA m pm hyp ^ 2
        * (muCTimeACT hyp ^ 2 + muCTimeACT hyp ^ 2 + muCTimeACW hyp ^ 2)
      / (2 * η * (2 * pm.Rd0) ^ 2)

noncomputable def bndWeightCoeffCM (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  muCTimeA0 (m := m) (pm := pm) hyp reg / (2 * (pm.Rd1 + 1 / pm.hc))
    + deltaA m pm hyp ^ 2
        * (muCTimeACT hyp ^ 2 + muCTimeACT hyp ^ 2 + muCTimeACW hyp ^ 2)
      / (2 * η * (2 * (pm.Rd1 + 1 / pm.hc)) ^ 2)

/-- Combined four-endpoint boundary weight-difference estimate, apart from
absorbing the retained endpoint squares into `HmacroNext`. -/
theorem bndWeightDiffBound_div_dt_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ}
    (hT0 : |errT ex S (k + 1) 0| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    (hTM : |errT ex S (k + 1) m.M| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    (hC0 : |errCa ex S (k + 1) 0| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    (hCM : |errCa ex S (k + 1) m.M| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    {η : ℝ} (hη : 0 < η) :
    bndWeightDiffBound hyp ex S reg k / m.dt
      ≤ (η * Tdiss m ex S k
            + bndWeightCoeffT0 (m := m) (pm := pm) hyp reg η
              * (errT ex S (k + 1) 0) ^ 2)
        + (η * Tdiss m ex S k
            + bndWeightCoeffTM (m := m) (pm := pm) hyp reg η
              * (errT ex S (k + 1) m.M) ^ 2)
        + (η * Tdiss m ex S k
            + bndWeightCoeffC0 (m := m) (pm := pm) hyp reg η
              * (errCa ex S (k + 1) 0) ^ 2)
        + (η * Tdiss m ex S k
            + bndWeightCoeffCM (m := m) (pm := pm) hyp reg η
              * (errCa ex S (k + 1) m.M) ^ 2) := by
  have hT0' := bndWeight_T0_rate_le (m := m) (pm := pm) hyp ex S reg hT0 hη
  have hTM' := bndWeight_TM_rate_le (m := m) (pm := pm) hyp ex S reg hTM hη
  have hC0' := bndWeight_C0_rate_le (m := m) (pm := pm) hyp ex S reg hC0 hη
  have hCM' := bndWeight_CM_rate_le (m := m) (pm := pm) hyp ex S reg hCM hη
  unfold bndWeightDiffBound bndWeightCoeffT0 bndWeightCoeffTM
    bndWeightCoeffC0 bndWeightCoeffCM
  have hsum := add_le_add (add_le_add (add_le_add hT0' hTM') hC0') hCM'
  calc
    (muTTimeBound hyp ex S reg k 0 / (2 * pm.Rt0)
          * (errT ex S (k + 1) 0) ^ 2
        + muTTimeBound hyp ex S reg k m.M / (2 * (pm.Rt1 + 1 / pm.ht))
          * (errT ex S (k + 1) m.M) ^ 2
        + muCTimeBound hyp ex S reg k 0 / (2 * pm.Rd0)
          * (errCa ex S (k + 1) 0) ^ 2
        + muCTimeBound hyp ex S reg k m.M / (2 * (pm.Rd1 + 1 / pm.hc))
          * (errCa ex S (k + 1) m.M) ^ 2) / m.dt
        = muTTimeBound hyp ex S reg k 0 * (errT ex S (k + 1) 0) ^ 2
              / (2 * pm.Rt0 * m.dt)
            + muTTimeBound hyp ex S reg k m.M * (errT ex S (k + 1) m.M) ^ 2
              / (2 * (pm.Rt1 + 1 / pm.ht) * m.dt)
            + muCTimeBound hyp ex S reg k 0 * (errCa ex S (k + 1) 0) ^ 2
              / (2 * pm.Rd0 * m.dt)
            + muCTimeBound hyp ex S reg k m.M * (errCa ex S (k + 1) m.M) ^ 2
              / (2 * (pm.Rd1 + 1 / pm.hc) * m.dt) := by
            field_simp [ne_of_gt m.dt_pos]
    _ ≤ _ := hsum

/-! ## Robin boundary energy is part of `HmacroNext` -/

theorem HmacroNext_volume_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ (m.dx / 2) * ∑ j ∈ Finset.range m.M,
      (avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
          * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        + avg (fun i => muC m pm S k i) j * Dface pm S.W k j
          * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        + dwFace pm S.W k j
          * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
  have hdx : 0 ≤ m.dx / 2 := div_nonneg m.dx_pos.le (by norm_num)
  have hsum : 0 ≤ ∑ j ∈ Finset.range m.M,
      (avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
          * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        + avg (fun i => muC m pm S k i) j * Dface pm S.W k j
          * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        + dwFace pm S.W k j
          * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2) := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' : j < m.M := Finset.mem_range.mp hj
    have hT := avg_muT_ge hyp S hbox hj' hx ht htTe
    have hC := avg_muC_ge hyp S hbox hj'
    have hKe := keFace_ge_KeMin hyp S k hbox hj'
    have hD := Dface_ge_Da_epsMin_tau hyp S k hbox hj'
    have hW := dwFace_ge_DwMin hyp S k hbox hj'
    have hTpos : 0 ≤ avg (fun i => muT m pm S k i) j :=
      le_trans (le_of_lt (div_pos hyp.alphaTMin_pos
        (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le))) hT
    have hCpos : 0 ≤ avg (fun i => muC m pm S k i) j :=
      le_trans (le_of_lt hyp.alphaCaMin_pos) hC
    have hKepos : 0 ≤ keFace m pm S.W S.Cfp k j :=
      le_trans (le_of_lt hyp.KeMin_pos) hKe
    have hDpos : 0 ≤ Dface pm S.W k j :=
      le_trans (div_nonneg (mul_nonneg hyp.Da_pos.le hyp.epsMin_pos.le)
        hyp.tau_pos.le) hD
    have hWpos : 0 ≤ dwFace pm S.W k j := le_trans (le_of_lt hyp.DwMin_pos) hW
    positivity
  exact mul_nonneg hdx hsum

theorem HmacroNext_ge_robin_all (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2
      + (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
          * (errT ex S (k + 1) m.M) ^ 2
      + (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2
      + (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
          * (errCa ex S (k + 1) m.M) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hvol := HmacroNext_volume_nonneg hyp ex S hbox hx ht htTe
  unfold HmacroNext
  linarith

theorem muT_nonneg_of_expanded (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j ≤ m.M)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ muT m pm S k j := by
  have h := muT_ge_alphaTMin_div_lamMax hyp S k j
    (hbox.T_low j hj) (hbox.T_high j hj)
    (hbox.Ca_low j hj) (hbox.Ca_high j hj)
    (hbox.W_low j hj) (hbox.W_high j hj)
    (hx j hj).1 (hx j hj).2 ht htTe
  exact le_trans (le_of_lt (div_pos hyp.alphaTMin_pos
    (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le))) h

theorem muC_nonneg_of_expanded (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hbox : LayerInExpanded m pm hyp S k) (hj : j ≤ m.M) :
    0 ≤ muC m pm S k j := by
  have h := muC_ge_alphaCaMin hyp S k j
    (hbox.T_low j hj) (hbox.T_high j hj)
    (hbox.Ca_low j hj) (hbox.Ca_high j hj)
    (hbox.W_low j hj) (hbox.W_high j hj)
  exact le_trans hyp.alphaCaMin_pos.le h

theorem HmacroNext_ge_robin_T0 (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hall := HmacroNext_ge_robin_all hyp ex S hbox hx ht htTe
  have hmuTM := muT_nonneg_of_expanded hyp S hbox (k := k) (j := m.M) le_rfl hx ht htTe
  have hmuC0 := muC_nonneg_of_expanded hyp S hbox (k := k) (j := 0) (Nat.zero_le _)
  have hmuCM := muC_nonneg_of_expanded hyp S hbox (k := k) (j := m.M) le_rfl
  have hTM : 0 ≤ muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht))
      * (errT ex S (k + 1) m.M) ^ 2 :=
    mul_nonneg (div_nonneg hmuTM ((mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))).le)) (sq_nonneg _)
  have hC0 : 0 ≤ muC m pm S k 0 / (2 * pm.Rd0)
      * (errCa ex S (k + 1) 0) ^ 2 :=
    mul_nonneg (div_nonneg hmuC0 ((mul_pos (by norm_num) hyp.Rd0_pos).le)) (sq_nonneg _)
  have hCM : 0 ≤ muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc))
      * (errCa ex S (k + 1) m.M) ^ 2 :=
    mul_nonneg (div_nonneg hmuCM ((mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))).le)) (sq_nonneg _)
  nlinarith

theorem HmacroNext_ge_robin_TM (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
        * (errT ex S (k + 1) m.M) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hall := HmacroNext_ge_robin_all hyp ex S hbox hx ht htTe
  have hmuT0 := muT_nonneg_of_expanded hyp S hbox (k := k) (j := 0) (Nat.zero_le _) hx ht htTe
  have hmuC0 := muC_nonneg_of_expanded hyp S hbox (k := k) (j := 0) (Nat.zero_le _)
  have hmuCM := muC_nonneg_of_expanded hyp S hbox (k := k) (j := m.M) le_rfl
  have hT0 : 0 ≤ muT m pm S k 0 / (2 * pm.Rt0)
      * (errT ex S (k + 1) 0) ^ 2 :=
    mul_nonneg (div_nonneg hmuT0 ((mul_pos (by norm_num) hyp.Rt0_pos).le)) (sq_nonneg _)
  have hC0 : 0 ≤ muC m pm S k 0 / (2 * pm.Rd0)
      * (errCa ex S (k + 1) 0) ^ 2 :=
    mul_nonneg (div_nonneg hmuC0 ((mul_pos (by norm_num) hyp.Rd0_pos).le)) (sq_nonneg _)
  have hCM : 0 ≤ muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc))
      * (errCa ex S (k + 1) m.M) ^ 2 :=
    mul_nonneg (div_nonneg hmuCM ((mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))).le)) (sq_nonneg _)
  nlinarith

theorem HmacroNext_ge_robin_C0 (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hall := HmacroNext_ge_robin_all hyp ex S hbox hx ht htTe
  have hmuT0 := muT_nonneg_of_expanded hyp S hbox (k := k) (j := 0) (Nat.zero_le _) hx ht htTe
  have hmuTM := muT_nonneg_of_expanded hyp S hbox (k := k) (j := m.M) le_rfl hx ht htTe
  have hmuCM := muC_nonneg_of_expanded hyp S hbox (k := k) (j := m.M) le_rfl
  have hT0 : 0 ≤ muT m pm S k 0 / (2 * pm.Rt0)
      * (errT ex S (k + 1) 0) ^ 2 :=
    mul_nonneg (div_nonneg hmuT0 ((mul_pos (by norm_num) hyp.Rt0_pos).le)) (sq_nonneg _)
  have hTM : 0 ≤ muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht))
      * (errT ex S (k + 1) m.M) ^ 2 :=
    mul_nonneg (div_nonneg hmuTM ((mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))).le)) (sq_nonneg _)
  have hCM : 0 ≤ muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc))
      * (errCa ex S (k + 1) m.M) ^ 2 :=
    mul_nonneg (div_nonneg hmuCM ((mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))).le)) (sq_nonneg _)
  nlinarith

theorem HmacroNext_ge_robin_CM (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
        * (errCa ex S (k + 1) m.M) ^ 2
      ≤ HmacroNext m pm ex S k := by
  have hall := HmacroNext_ge_robin_all hyp ex S hbox hx ht htTe
  have hmuT0 := muT_nonneg_of_expanded hyp S hbox (k := k) (j := 0) (Nat.zero_le _) hx ht htTe
  have hmuTM := muT_nonneg_of_expanded hyp S hbox (k := k) (j := m.M) le_rfl hx ht htTe
  have hmuC0 := muC_nonneg_of_expanded hyp S hbox (k := k) (j := 0) (Nat.zero_le _)
  have hT0 : 0 ≤ muT m pm S k 0 / (2 * pm.Rt0)
      * (errT ex S (k + 1) 0) ^ 2 :=
    mul_nonneg (div_nonneg hmuT0 ((mul_pos (by norm_num) hyp.Rt0_pos).le)) (sq_nonneg _)
  have hTM : 0 ≤ muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht))
      * (errT ex S (k + 1) m.M) ^ 2 :=
    mul_nonneg (div_nonneg hmuTM ((mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))).le)) (sq_nonneg _)
  have hC0 : 0 ≤ muC m pm S k 0 / (2 * pm.Rd0)
      * (errCa ex S (k + 1) 0) ^ 2 :=
    mul_nonneg (div_nonneg hmuC0 ((mul_pos (by norm_num) hyp.Rd0_pos).le)) (sq_nonneg _)
  nlinarith

theorem endpoint_coeff_absorb {C e term H m : ℝ} (hm : 0 < m)
    (hbase : m * e ^ 2 ≤ term) (hterm : term ≤ H) :
    C * e ^ 2 ≤ (max C 0 / m) * H := by
  have hCmax : C ≤ max C 0 := le_max_left _ _
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  have h1 : C * e ^ 2 ≤ max C 0 * e ^ 2 :=
    mul_le_mul_of_nonneg_right hCmax (sq_nonneg _)
  have h2 : max C 0 * e ^ 2 = (max C 0 / m) * (m * e ^ 2) := by
    field_simp [hm.ne']
  have h3 : (max C 0 / m) * (m * e ^ 2) ≤ (max C 0 / m) * term :=
    mul_le_mul_of_nonneg_left hbase (div_nonneg h0 hm.le)
  have h4 : (max C 0 / m) * term ≤ (max C 0 / m) * H :=
    mul_le_mul_of_nonneg_left hterm (div_nonneg h0 hm.le)
  linarith

/-- Explicit energy coefficient after absorbing the four retained endpoint
squares into Robin boundary energy. -/
noncomputable def bndWeightEnergyCoeff (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (η : ℝ) : ℝ :=
  max (bndWeightCoeffT0 (m := m) (pm := pm) hyp reg η) 0
      / ((hyp.alphaTMin / hyp.lamMax) / (2 * pm.Rt0))
    + max (bndWeightCoeffTM (m := m) (pm := pm) hyp reg η) 0
      / ((hyp.alphaTMin / hyp.lamMax) / (2 * (pm.Rt1 + 1 / pm.ht)))
    + max (bndWeightCoeffC0 (m := m) (pm := pm) hyp reg η) 0
      / (hyp.alphaCaMin / (2 * pm.Rd0))
    + max (bndWeightCoeffCM (m := m) (pm := pm) hyp reg η) 0
      / (hyp.alphaCaMin / (2 * (pm.Rd1 + 1 / pm.hc)))

/-- Fully absorbed boundary-weight estimate: all four retained endpoint
squares are controlled by a single `bndWeightEnergyCoeff * HmacroNext` term. -/
theorem bndWeightDiffBound_div_dt_le_energy (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ}
    (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    (hT0 : |errT ex S (k + 1) 0| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    (hTM : |errT ex S (k + 1) m.M| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    (hC0 : |errCa ex S (k + 1) 0| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    (hCM : |errCa ex S (k + 1) m.M| ≤ deltaA m pm hyp * Real.sqrt m.dx)
    {η : ℝ} (hη : 0 < η) :
    bndWeightDiffBound hyp ex S reg k / m.dt
      ≤ 4 * η * Tdiss m ex S k
        + bndWeightEnergyCoeff (m := m) (pm := pm) hyp reg η
          * HmacroNext m pm ex S k := by
  have hsum := bndWeightDiffBound_div_dt_le (m := m) (pm := pm) hyp ex S reg
    hT0 hTM hC0 hCM hη
  let mT0 : ℝ := (hyp.alphaTMin / hyp.lamMax) / (2 * pm.Rt0)
  let mTM : ℝ := (hyp.alphaTMin / hyp.lamMax) / (2 * (pm.Rt1 + 1 / pm.ht))
  let mC0 : ℝ := hyp.alphaCaMin / (2 * pm.Rd0)
  let mCM : ℝ := hyp.alphaCaMin / (2 * (pm.Rd1 + 1 / pm.hc))
  have hTbase : hyp.alphaTMin / hyp.lamMax ≤ muT m pm S k 0 :=
    muT_ge_alphaTMin_div_lamMax hyp S k 0
      (hbox.T_low 0 (Nat.zero_le _)) (hbox.T_high 0 (Nat.zero_le _))
      (hbox.Ca_low 0 (Nat.zero_le _)) (hbox.Ca_high 0 (Nat.zero_le _))
      (hbox.W_low 0 (Nat.zero_le _)) (hbox.W_high 0 (Nat.zero_le _))
      (hx 0 (Nat.zero_le _)).1 (hx 0 (Nat.zero_le _)).2 ht htTe
  have hTMbase : hyp.alphaTMin / hyp.lamMax ≤ muT m pm S k m.M :=
    muT_ge_alphaTMin_div_lamMax hyp S k m.M
      (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
      (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
      (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
      (hx m.M le_rfl).1 (hx m.M le_rfl).2 ht htTe
  have hC0base : hyp.alphaCaMin ≤ muC m pm S k 0 :=
    muC_ge_alphaCaMin hyp S k 0
      (hbox.T_low 0 (Nat.zero_le _)) (hbox.T_high 0 (Nat.zero_le _))
      (hbox.Ca_low 0 (Nat.zero_le _)) (hbox.Ca_high 0 (Nat.zero_le _))
      (hbox.W_low 0 (Nat.zero_le _)) (hbox.W_high 0 (Nat.zero_le _))
  have hCMbase : hyp.alphaCaMin ≤ muC m pm S k m.M :=
    muC_ge_alphaCaMin hyp S k m.M
      (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
      (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
      (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
  have hRT0 : 0 < 2 * pm.Rt0 := mul_pos (by norm_num) hyp.Rt0_pos
  have hRTM : 0 < 2 * (pm.Rt1 + 1 / pm.ht) :=
    mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))
  have hRC0 : 0 < 2 * pm.Rd0 := mul_pos (by norm_num) hyp.Rd0_pos
  have hRCM : 0 < 2 * (pm.Rd1 + 1 / pm.hc) :=
    mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))
  have hbaseT0 : mT0 * (errT ex S (k + 1) 0) ^ 2
      ≤ (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2 := by
    dsimp only [mT0]
    calc
      (hyp.alphaTMin / hyp.lamMax) / (2 * pm.Rt0)
            * (errT ex S (k + 1) 0) ^ 2
          = (hyp.alphaTMin / hyp.lamMax * (errT ex S (k + 1) 0) ^ 2)
              / (2 * pm.Rt0) := by ring
      _ ≤ (muT m pm S k 0 * (errT ex S (k + 1) 0) ^ 2)
              / (2 * pm.Rt0) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hTbase (sq_nonneg _)) hRT0.le
      _ = (muT m pm S k 0 / (2 * pm.Rt0))
            * (errT ex S (k + 1) 0) ^ 2 := by ring
  have hbaseTM : mTM * (errT ex S (k + 1) m.M) ^ 2
      ≤ (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
          * (errT ex S (k + 1) m.M) ^ 2 := by
    dsimp only [mTM]
    calc
      (hyp.alphaTMin / hyp.lamMax) / (2 * (pm.Rt1 + 1 / pm.ht))
            * (errT ex S (k + 1) m.M) ^ 2
          = (hyp.alphaTMin / hyp.lamMax * (errT ex S (k + 1) m.M) ^ 2)
              / (2 * (pm.Rt1 + 1 / pm.ht)) := by ring
      _ ≤ (muT m pm S k m.M * (errT ex S (k + 1) m.M) ^ 2)
              / (2 * (pm.Rt1 + 1 / pm.ht)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hTMbase (sq_nonneg _)) hRTM.le
      _ = (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
            * (errT ex S (k + 1) m.M) ^ 2 := by ring
  have hbaseC0 : mC0 * (errCa ex S (k + 1) 0) ^ 2
      ≤ (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2 := by
    dsimp only [mC0]
    calc
      hyp.alphaCaMin / (2 * pm.Rd0) * (errCa ex S (k + 1) 0) ^ 2
          = (hyp.alphaCaMin * (errCa ex S (k + 1) 0) ^ 2) / (2 * pm.Rd0) := by ring
      _ ≤ (muC m pm S k 0 * (errCa ex S (k + 1) 0) ^ 2) / (2 * pm.Rd0) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC0base (sq_nonneg _)) hRC0.le
      _ = (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2 := by ring
  have hbaseCM : mCM * (errCa ex S (k + 1) m.M) ^ 2
      ≤ (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
          * (errCa ex S (k + 1) m.M) ^ 2 := by
    dsimp only [mCM]
    calc
      hyp.alphaCaMin / (2 * (pm.Rd1 + 1 / pm.hc))
            * (errCa ex S (k + 1) m.M) ^ 2
          = (hyp.alphaCaMin * (errCa ex S (k + 1) m.M) ^ 2)
              / (2 * (pm.Rd1 + 1 / pm.hc)) := by ring
      _ ≤ (muC m pm S k m.M * (errCa ex S (k + 1) m.M) ^ 2)
              / (2 * (pm.Rd1 + 1 / pm.hc)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCMbase (sq_nonneg _)) hRCM.le
      _ = (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
            * (errCa ex S (k + 1) m.M) ^ 2 := by ring
  have hmT0 : 0 < mT0 := by
    dsimp only [mT0]
    exact div_pos (div_pos hyp.alphaTMin_pos
      (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)) hRT0
  have hmTM : 0 < mTM := by
    dsimp only [mTM]
    exact div_pos (div_pos hyp.alphaTMin_pos
      (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)) hRTM
  have hmC0 : 0 < mC0 := by dsimp only [mC0]; exact div_pos hyp.alphaCaMin_pos hRC0
  have hmCM : 0 < mCM := by dsimp only [mCM]; exact div_pos hyp.alphaCaMin_pos hRCM
  have havT0 := endpoint_coeff_absorb
    (C := bndWeightCoeffT0 (m := m) (pm := pm) hyp reg η) hmT0 hbaseT0
    (HmacroNext_ge_robin_T0 hyp ex S hbox hx ht htTe)
  have havTM := endpoint_coeff_absorb
    (C := bndWeightCoeffTM (m := m) (pm := pm) hyp reg η) hmTM hbaseTM
    (HmacroNext_ge_robin_TM hyp ex S hbox hx ht htTe)
  have havC0 := endpoint_coeff_absorb
    (C := bndWeightCoeffC0 (m := m) (pm := pm) hyp reg η) hmC0 hbaseC0
    (HmacroNext_ge_robin_C0 hyp ex S hbox hx ht htTe)
  have havCM := endpoint_coeff_absorb
    (C := bndWeightCoeffCM (m := m) (pm := pm) hyp reg η) hmCM hbaseCM
    (HmacroNext_ge_robin_CM hyp ex S hbox hx ht htTe)
  dsimp only [bndWeightEnergyCoeff, mT0, mTM, mC0, mCM] at havT0 havTM havC0 havCM ⊢
  nlinarith [hsum, havT0, havTM, havC0, havCM]

theorem bndWeightEnergyCoeff_nonneg (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) {η : ℝ} (hη : 0 < η) :
    0 ≤ bndWeightEnergyCoeff (m := m) (pm := pm) hyp reg η := by
  have hTbase : 0 < hyp.alphaTMin / hyp.lamMax :=
    div_pos hyp.alphaTMin_pos (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)
  have hRT0 : 0 < 2 * pm.Rt0 := mul_pos (by norm_num) hyp.Rt0_pos
  have hRTM : 0 < 2 * (pm.Rt1 + 1 / pm.ht) :=
    mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))
  have hRC0 : 0 < 2 * pm.Rd0 := mul_pos (by norm_num) hyp.Rd0_pos
  have hRCM : 0 < 2 * (pm.Rd1 + 1 / pm.hc) :=
    mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))
  unfold bndWeightEnergyCoeff
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · exact div_nonneg (le_max_right _ _) (div_pos hTbase hRT0).le
      · exact div_nonneg (le_max_right _ _) (div_pos hTbase hRTM).le
    · exact div_nonneg (le_max_right _ _) (div_pos hyp.alphaCaMin_pos hRC0).le
  · exact div_nonneg (le_max_right _ _) (div_pos hyp.alphaCaMin_pos hRCM).le

theorem bndWeightDiffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) :
    0 ≤ bndWeightDiffBound hyp ex S reg k := by
  unfold bndWeightDiffBound
  have hT0 := muTTimeBound_nonneg hyp ex S reg k 0
  have hTM := muTTimeBound_nonneg hyp ex S reg k m.M
  have hC0 := muCTimeBound_nonneg hyp ex S reg k 0
  have hCM := muCTimeBound_nonneg hyp ex S reg k m.M
  have hRT0 : 0 < 2 * pm.Rt0 := mul_pos (by norm_num) hyp.Rt0_pos
  have hRTM : 0 < 2 * (pm.Rt1 + 1 / pm.ht) :=
    mul_pos (by norm_num) (add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos))
  have hRC0 : 0 < 2 * pm.Rd0 := mul_pos (by norm_num) hyp.Rd0_pos
  have hRCM : 0 < 2 * (pm.Rd1 + 1 / pm.hc) :=
    mul_pos (by norm_num) (add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos))
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (div_nonneg hT0 hRT0.le) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg hTM hRTM.le) (sq_nonneg _)
    · exact mul_nonneg (div_nonneg hC0 hRC0.le) (sq_nonneg _)
  · exact mul_nonneg (div_nonneg hCM hRCM.le) (sq_nonneg _)

/-- Same absorbed boundary estimate with the four endpoint-smallness premises
obtained from `apriori_Linf_all`.  This still uses the future-layer hypothesis
`MainH1Bound ... (k + 1)`; it does not resolve the no-future-layer audit issue. -/
theorem bndWeightDiffBound_div_dt_le_energy_of_hmain (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {E0 : ℝ}
    (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {η : ℝ} (hη : 0 < η) :
    bndWeightDiffBound hyp ex S reg k / m.dt
      ≤ 4 * η * Tdiss m ex S k
        + bndWeightEnergyCoeff (m := m) (pm := pm) hyp reg η
          * HmacroNext m pm ex S k := by
  have hlin := apriori_Linf_all (m := m) (pm := pm) hyp tb ex S hE0 hmain hcond
  exact bndWeightDiffBound_div_dt_le_energy (m := m) (pm := pm) hyp ex S reg
    hbox hx ht htTe (hlin.1 0 (Nat.zero_le _)) (hlin.1 m.M le_rfl)
    (hlin.2.1 0 (Nat.zero_le _)) (hlin.2.1 m.M le_rfl) hη

/-- Paper-sign coefficient-error part of `J4`.

The existing `DeltaAcoef`, `DeltaBcoef`, `DeltaDface`, `DeltaDwFace` are
defined numerical-minus-exact, whereas the paper writes
`Delta f = f(exact) - f(numerical)`.  Hence the paper-sign `J4` is the
negative of the old compact definition. -/
def J4Master (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  -J4 m pm ex S k

/-- Paper-sign diffusivity-error part of `J6`; see `J4Master` for the sign
convention. -/
def J6Master (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  -J6 m pm ex S k

/-! ## Paper-sign coefficient errors for the master `J4` -/

def DeltaAcoefPaper (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  AcoefEx m pm ex k j - Acoef m pm S.T S.Ca S.W S.Cfp k j

def DeltaBcoefPaper (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  BcoefEx m pm ex k j - Bcoef m pm S.T S.Ca S.W k j

def DeltaDfacePaper (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  DfaceEx m pm ex k j - Dface pm S.W k j

def DeltaDwFacePaper (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  dwFaceEx m pm ex k j - dwFace pm S.W k j

theorem divX_neg_fun (a : Grid) (j : ℕ) :
    divX m.dx (fun i => -a i) j = -divX m.dx a j := by
  unfold divX
  ring

/-- Paper-sign version of `J4`, written with `Delta = exact - numerical`. -/
def J4MasterDirect (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.range m.M,
      (DeltaAcoefPaper m pm ex S k j
          * dxDiff m.dx (ex.Tex (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + DeltaBcoefPaper m pm ex S k j
          * dxDiff m.dx (ex.Caex (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j))
    - m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
      (divX m.dx (fun i => DeltaDfacePaper m pm ex S k i) j
          * DeltaX m.dx (ex.Caex (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => DeltaDwFacePaper m pm ex S k i) j
          * DeltaX m.dx (ex.Wex (k + 1)) j
          * dtErrW m ex S k j))

theorem J4Master_eq_direct (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J4Master m pm ex S k = J4MasterDirect m pm ex S k := by
  have hA : ∀ j, DeltaAcoefPaper m pm ex S k j
      = -DeltaAcoef m pm ex S k j := by
    intro j
    unfold DeltaAcoefPaper DeltaAcoef
    ring
  have hB : ∀ j, DeltaBcoefPaper m pm ex S k j
      = -DeltaBcoef m pm ex S k j := by
    intro j
    unfold DeltaBcoefPaper DeltaBcoef
    ring
  have hDface : (fun i => DeltaDfacePaper m pm ex S k i)
      = fun i => -DeltaDface m pm ex S k i := by
    funext i
    unfold DeltaDfacePaper DeltaDface
    ring
  have hDw : (fun i => DeltaDwFacePaper m pm ex S k i)
      = fun i => -DeltaDwFace m pm ex S k i := by
    funext i
    unfold DeltaDwFacePaper DeltaDwFace
    ring
  have hS1 : (∑ j ∈ Finset.range m.M,
        (DeltaAcoefPaper m pm ex S k j
            * dxDiff m.dx (ex.Tex (k + 1)) j
            * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
          + DeltaBcoefPaper m pm ex S k j
            * dxDiff m.dx (ex.Caex (k + 1)) j
            * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j))
      = -(∑ j ∈ Finset.range m.M,
        (DeltaAcoef m pm ex S k j
            * dxDiff m.dx (ex.Tex (k + 1)) j
            * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
          + DeltaBcoef m pm ex S k j
            * dxDiff m.dx (ex.Caex (k + 1)) j
            * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hA j, hB j]
    ring
  have hS2 : (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (divX m.dx (fun i => DeltaDfacePaper m pm ex S k i) j
            * DeltaX m.dx (ex.Caex (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + divX m.dx (fun i => DeltaDwFacePaper m pm ex S k i) j
              * DeltaX m.dx (ex.Wex (k + 1)) j
              * dtErrW m ex S k j))
      = -(∑ j ∈ Finset.Icc 1 (m.M - 1),
        (divX m.dx (fun i => DeltaDface m pm ex S k i) j
            * DeltaX m.dx (ex.Caex (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + divX m.dx (fun i => DeltaDwFace m pm ex S k i) j
              * DeltaX m.dx (ex.Wex (k + 1)) j
              * dtErrW m ex S k j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hDface, hDw]
    simp_rw [divX_neg_fun]
    ring
  unfold J4Master J4 J4MasterDirect
  rw [hS1, hS2]
  ring


/-! ## Paper-sign coefficient errors for the master `J6` -/

def DeltaKeFacePaper (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  keFaceEx m pm ex k j - keFace m pm S.W S.Cfp k j

theorem LxDiff_neg_fun (a v : ℕ → ℝ) (j : ℕ) :
    LxDiff m (fun i => -a i) v j = -LxDiff m a v j := by
  unfold LxDiff
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases hM : j = m.M
    · have hM0 : m.M ≠ 0 := by omega
      simp [h0, hM, hM0]
    · simp [h0, hM, diffDiv, divX]
      ring

/-- Paper-sign version of `J6`, written with `Delta = exact - numerical`. -/
def J6MasterDirect (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1),
      FVM.trapW m.M j
        * (LxDiff m (fun i => DeltaKeFacePaper m pm ex S k i) (ex.Tex (k + 1)) j
            * muT m pm S k j * dtErrT m ex S k j
          + LxDiff m (fun i => DeltaDfacePaper m pm ex S k i) (ex.Caex (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + LxDiff m (fun i => DeltaDwFacePaper m pm ex S k i) (ex.Wex (k + 1)) j
            * dtErrW m ex S k j)
    + ((Dnode pm ex.Wex k 0 - Dnode pm S.W k 0)
          - (Dface pm ex.Wex k 0 - Dface pm S.W k 0))
        * dxDiff m.dx (ex.Caex (k + 1)) 0
        * muC m pm S k 0 * dtErrCa m ex S k 0
    - ((Dnode pm ex.Wex k m.M - Dnode pm S.W k m.M)
          - (Dface pm ex.Wex k (m.M - 1) - Dface pm S.W k (m.M - 1)))
        * dxDiff m.dx (ex.Caex (k + 1)) (m.M - 1)
        * muC m pm S k m.M * dtErrCa m ex S k m.M

theorem J6Master_eq_direct (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J6Master m pm ex S k = J6MasterDirect m pm ex S k := by
  have hK : ∀ j, DeltaKeFacePaper m pm ex S k j
      = -DeltaKeFace m pm ex S k j := by
    intro j
    unfold DeltaKeFacePaper DeltaKeFace
    ring
  have hDface : ∀ j, DeltaDfacePaper m pm ex S k j
      = -DeltaDface m pm ex S k j := by
    intro j
    unfold DeltaDfacePaper DeltaDface
    ring
  have hDw : ∀ j, DeltaDwFacePaper m pm ex S k j
      = -DeltaDwFace m pm ex S k j := by
    intro j
    unfold DeltaDwFacePaper DeltaDwFace
    ring
  have hKf : (fun i => DeltaKeFacePaper m pm ex S k i)
      = fun i => -DeltaKeFace m pm ex S k i := by
    funext i
    exact hK i
  have hDfacef : (fun i => DeltaDfacePaper m pm ex S k i)
      = fun i => -DeltaDface m pm ex S k i := by
    funext i
    exact hDface i
  have hDwf : (fun i => DeltaDwFacePaper m pm ex S k i)
      = fun i => -DeltaDwFace m pm ex S k i := by
    funext i
    exact hDw i
  have hS : (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (LxDiff m (fun i => DeltaKeFacePaper m pm ex S k i) (ex.Tex (k + 1)) j
              * muT m pm S k j * dtErrT m ex S k j
            + LxDiff m (fun i => DeltaDfacePaper m pm ex S k i) (ex.Caex (k + 1)) j
              * muC m pm S k j * dtErrCa m ex S k j
            + LxDiff m (fun i => DeltaDwFacePaper m pm ex S k i) (ex.Wex (k + 1)) j
              * dtErrW m ex S k j))
      = -(∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (LxDiff m (fun i => DeltaKeFace m pm ex S k i) (ex.Tex (k + 1)) j
              * muT m pm S k j * dtErrT m ex S k j
            + LxDiff m (fun i => DeltaDface m pm ex S k i) (ex.Caex (k + 1)) j
              * muC m pm S k j * dtErrCa m ex S k j
            + LxDiff m (fun i => DeltaDwFace m pm ex S k i) (ex.Wex (k + 1)) j
              * dtErrW m ex S k j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hKf, hDfacef, hDwf]
    simp_rw [LxDiff_neg_fun]
    ring
  unfold J6Master J6 J6MasterDirect
  rw [hS]
  ring

/-- The seven right-hand-side contributions, with the active E2E definitions
and the paper signs restored for `J4` and `J6`. -/
def Jsum7 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J1 m pm ex S k + J2 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k
    + J5 m pm ex S k + J6Master m pm ex S k + J7 m pm ex S k

/-- The same sum with `J4MasterDirect` and `J6MasterDirect`, i.e. written
entirely with `Delta = exact - numerical` coefficient errors. -/
def Jsum7Paper (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  J1 m pm ex S k + J2 m pm ex S k + J3 m pm ex S k
    + J4MasterDirect m pm ex S k + J5 m pm ex S k
    + J6MasterDirect m pm ex S k + J7 m pm ex S k

theorem Jsum7_eq_paper (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    Jsum7 m pm ex S k = Jsum7Paper m pm ex S k := by
  unfold Jsum7 Jsum7Paper
  rw [J4Master_eq_direct, J6Master_eq_direct]

/-- Proposition proved by `master_tested_ineq` below. -/
def MasterInequalityTarget (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) : Prop :=
  masterLHS m pm ex S k ≤ Jsum7 m pm ex S k

/-! ## Exact assembly of the nine macroscopic rows -/

private def centeredRaw (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  (divX m.dx (Dface pm S.W k) j * DeltaX m.dx (S.Ca (k+1)) j -
   divX m.dx (Dface pm ex.Wex k) j * DeltaX m.dx (ex.Caex (k+1)) j) *
    muC m pm S k j * dtErrCa m ex S k j +
  (divX m.dx (dwFace pm S.W k) j * DeltaX m.dx (S.W (k+1)) j -
   divX m.dx (dwFace pm ex.Wex k) j * DeltaX m.dx (ex.Wex (k+1)) j) * dtErrW m ex S k j

private theorem centeredRaw_sum (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), centeredRaw m pm ex S k j =
    J4diff m pm ex S k - J3diff m pm ex S k := by
  unfold J4diff J3diff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [centeredRaw, divX, DeltaX, DeltaDface, DeltaDwFace, DfaceEx, dwFaceEx, errCa, errW]
  ring

private theorem master_trap_split (m : MeshSpec) (f : Grid) :
    m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * f j =
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), f j) + m.dx / 2 * (f 0 + f m.M) := by
  have hM := m.hM
  have hset : Finset.range (m.M + 1) = insert 0 (insert m.M (Finset.Icc 1 (m.M - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hz : 0 ∉ insert m.M (Finset.Icc 1 (m.M - 1)) := by simp; omega
  have hm : m.M ∉ Finset.Icc 1 (m.M - 1) := by simp; omega
  rw [hset, Finset.sum_insert hz, Finset.sum_insert hm]
  have hi : (∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j * f j) =
      ∑ j ∈ Finset.Icc 1 (m.M - 1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    simp [FVM.trapW, show j ≠ 0 by omega, show j ≠ m.M by omega]
  rw [hi]
  simp only [FVM.trapW, true_or, or_true, ite_true]
  ring

private def lagRaw (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j) * dtDiff m.dt ex.Tex k j * muT m pm S k j * dtErrT m ex S k j +
  (epsN pm S.W k j - epsN pm ex.Wex k j) * dtDiff m.dt ex.Caex k j * muC m pm S k j * dtErrCa m ex S k j +
  (rhoSN pm S.W k j - rhoSN pm ex.Wex k j) * dtDiff m.dt ex.Wex k j * dtErrW m ex S k j

variable {m : MeshSpec} {pm : PhysModel}

/-- The scheme's full tangent source error, with exact-minus-numerical orientation. -/
theorem gamLin_sub_eq_gamResidual (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    gamLin pm ex.Tex ex.Caex ex.Wex k j - gamLin pm S.T S.Ca S.W k j =
      gamResidual m pm ex S k j := by
  unfold gamLin gamResidual dtErrT dtErrCa errT errCa
  field_simp [m.dt_pos.ne']
  ring

/-- The three RHS phase contributions before collecting common factors.  The
water equation has the tangent source, but no surface sorption source. -/
def rawSourceNode (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  let L := pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
  let Ge := gamLin pm ex.Tex ex.Caex ex.Wex k j
  let Gn := gamLin pm S.T S.Ca S.W k j
  let Qe := gamS m pm ex.Wex ex.Cfex k j
  let Qn := gamS m pm S.W S.Cfp k j
  (L * (Ge + Qe) - L * (Gn + Qn)) * muT m pm S k j * dtErrT m ex S k j
    + (-(Ge + Qe) - (-(Gn + Qn))) * muC m pm S k j * dtErrCa m ex S k j
    + (Ge - Gn) * dtErrW m ex S k j

/-- Nodewise identity valid also at the two endpoints. -/
theorem rawSourceNode_eq (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    rawSourceNode m pm ex S k j =
      (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * muT m pm S k j * dtErrT m ex S k j
        - muC m pm S k j * dtErrCa m ex S k j) * gamSErr m pm ex S k j +
      gamResidual m pm ex S k j *
        (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * muT m pm S k j * dtErrT m ex S k j
          - muC m pm S k j * dtErrCa m ex S k j + dtErrW m ex S k j) := by
  rw [← gamLin_sub_eq_gamResidual]
  unfold rawSourceNode gamSErr
  ring

/-- Regroup the full trapezoid-weighted phase source without any estimates. -/
theorem testedPhaseRaw_eq_J1gam_add_J5tan (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    m.dx * ∑ j ∈ Finset.range (m.M+1), trapW m.M j * rawSourceNode m pm ex S k j =
      J1gam m pm ex S k + J5tan m pm ex S k := by
  unfold J1gam J5tan
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (fun a : ℝ => m.dx * a)
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, rawSourceNode_eq]

/-- Averaging from faces to interior nodes is adjoint to averaging the test
function to faces, provided the one-sided endpoint rows have half volume. -/
theorem conv_weighted_nodes_to_faces (m : MeshSpec) (f w : Grid) :
    m.dx / 2 * f 0 * w 0 + m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1),
        ((f j + f (j-1))/2) * w j) + m.dx / 2 * f (m.M-1) * w m.M =
      m.dx * ∑ j ∈ Finset.range m.M, f j * avg w j := by
  have hM : 1 ≤ m.M := by have := m.hM; omega
  have hset : Finset.range m.M = insert 0 (Finset.Icc 1 (m.M-1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hleft : (∑ j ∈ Finset.range m.M, f j * w j) = f 0 * w 0 + ∑ j ∈ Finset.Icc 1 (m.M-1), f j * w j := by
    rw [hset, Finset.sum_insert (by simp)]
  let g : Grid := fun j => f j * w (j+1)
  have hright : (∑ j ∈ Finset.range m.M, g j) =
      (∑ j ∈ Finset.Icc 1 (m.M-1), f (j-1) * w j) + f (m.M-1) * w m.M := by
    have hN : m.M - 1 + 1 = m.M := Nat.sub_add_cancel hM
    conv_lhs => rw [← hN, Finset.sum_range_succ]
    rw [show Finset.Icc 1 (m.M-1) = Finset.Ico 1 m.M by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_comm 1, Nat.add_sub_cancel, g, hN]
  have hf : (∑ j ∈ Finset.range m.M, f j * avg w j) =
      ((∑ j ∈ Finset.range m.M, f j * w j) + ∑ j ∈ Finset.range m.M, g j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold avg g
    ring
  have hn : (∑ j ∈ Finset.Icc 1 (m.M-1), ((f j + f (j-1))/2) * w j) =
      ((∑ j ∈ Finset.Icc 1 (m.M-1), f j * w j) + ∑ j ∈ Finset.Icc 1 (m.M-1), f (j-1) * w j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, hleft, hright, hn]
  ring

/-- The exact convection contribution of one tested stencil, left through right. -/
def convTestRaw (m : MeshSpec) (a u w : Grid) : ℝ :=
  m.dx / 2 * (a 0 * dxDiff m.dx u 0) * w 0 + m.dx *
    (∑ j ∈ Finset.Icc 1 (m.M-1), (fluxDiv m.dx a u j - u j * divX m.dx a j) * w j)
    + m.dx / 2 * (a (m.M-1) * dxDiff m.dx u (m.M-1)) * w m.M

theorem convTestRaw_eq_faces (m : MeshSpec) (a u w : Grid) :
    convTestRaw m a u w = m.dx * ∑ j ∈ Finset.range m.M, a j * dxDiff m.dx u j * avg w j := by
  rw [← conv_weighted_nodes_to_faces m (fun j => a j * dxDiff m.dx u j) w]
  unfold convTestRaw
  congr 2
  apply congrArg (fun x : ℝ => m.dx * x)
  apply Finset.sum_congr rfl
  intro j hj
  rw [FVM.fluxDiv_sub_mul_divX _ _ _ (Finset.mem_Icc.mp hj).1]
  ring

/-- Face coefficient contribution with the paper sign, excluding diffusivity slopes. -/
def J4MasterConv (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range m.M,
    (DeltaAcoefPaper m pm ex S k j * dxDiff m.dx (ex.Tex (k+1)) j * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j +
    DeltaBcoefPaper m pm ex S k j * dxDiff m.dx (ex.Caex (k+1)) j * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)

theorem convection_raw_eq_J3conv_add_J4MasterConv (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    let t := fun i => muT m pm S k i * dtErrT m ex S k i
    let c := fun i => muC m pm S k i * dtErrCa m ex S k i
    convTestRaw m (AcoefEx m pm ex k) (ex.Tex (k+1)) t -
    convTestRaw m (Acoef m pm S.T S.Ca S.W S.Cfp k) (S.T (k+1)) t +
    (convTestRaw m (BcoefEx m pm ex k) (ex.Caex (k+1)) c -
    convTestRaw m (Bcoef m pm S.T S.Ca S.W k) (S.Ca (k+1)) c) =
        J3conv m pm ex S k + J4MasterConv m pm ex S k := by
  dsimp only
  simp only [convTestRaw_eq_faces, J3conv, J4MasterConv, ← mul_sub, ← mul_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply congrArg (fun x : ℝ => m.dx * x)
  apply Finset.sum_congr rfl
  intro j hj
  unfold DeltaAcoefPaper DeltaBcoefPaper dxDiff errT errCa
  ring

section
variable (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)

/-- Apply the temperature and vapour test factors to an exact-minus-numerical stencil. -/
def testedConvRow (j : ℕ) (row : Grid → Grid → ℝ) : ℝ :=
  muT m pm S k j * dtErrT m ex S k j *
    (row (AcoefEx m pm ex k) (ex.Tex (k+1)) - row (Acoef m pm S.T S.Ca S.W S.Cfp k) (S.T (k+1))) +
  muC m pm S k j * dtErrCa m ex S k j *
    (row (BcoefEx m pm ex k) (ex.Caex (k+1)) - row (Bcoef m pm S.T S.Ca S.W k) (S.Ca (k+1)))

def testedConvInt (j : ℕ) : ℝ := testedConvRow m pm ex S k j (fun a u => fluxDiv m.dx a u j - u j * divX m.dx a j)
def testedConvLeft : ℝ := testedConvRow m pm ex S k 0 (fun a u => a 0 * dxDiff m.dx u 0)
def testedConvRight : ℝ := testedConvRow m pm ex S k m.M (fun a u => a (m.M-1) * dxDiff m.dx u (m.M-1))

theorem testedConv_aggregate :
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), testedConvInt m pm ex S k j) +
    m.dx / 2 * (testedConvLeft m pm ex S k + testedConvRight m pm ex S k) =
     J3conv m pm ex S k - J4conv m pm ex S k := by
  have h := convection_raw_eq_J3conv_add_J4MasterConv m pm ex S k
  dsimp only at h
  have hJ : J4MasterConv m pm ex S k = - J4conv m pm ex S k := by
    unfold J4MasterConv J4conv
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    apply congrArg (fun x : ℝ => m.dx * x)
    apply Finset.sum_congr rfl
    intro j hj
    unfold DeltaAcoefPaper DeltaBcoefPaper DeltaAcoef DeltaBcoef
    ring
  rw [hJ, ← sub_eq_add_neg] at h
  rw [← h]
  unfold convTestRaw testedConvInt testedConvLeft testedConvRight testedConvRow
  have hterm (x y a b : ℝ) : x * y * (a-b) = a * (x*y) - b * (x*y) := by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
end

section
variable (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
  (S : FourVarSolution m pm) (k : ℕ)

/-- The raw interior diffusion difference (excluding the nondivergence cross term). -/
def testedDiffInt (j : ℕ) : ℝ :=
  (diffDiv m.dx (keFace m pm ex.Wex ex.Cfex k) (ex.Tex (k+1)) j -
    diffDiv m.dx (keFace m pm S.W S.Cfp k) (S.T (k+1)) j) * muT m pm S k j * dtErrT m ex S k j +
  (diffDiv m.dx (Dface pm ex.Wex k) (ex.Caex (k+1)) j -
    diffDiv m.dx (Dface pm S.W k) (S.Ca (k+1)) j) * muC m pm S k j * dtErrCa m ex S k j +
  (diffDiv m.dx (dwFace pm ex.Wex k) (ex.Wex (k+1)) j -
    diffDiv m.dx (dwFace pm S.W k) (S.W (k+1)) j) * dtErrW m ex S k j

/-- Raw left diffusion and Robin differences, before testing by the half-cell measure. -/
def testedDiffLeft : ℝ :=
  (2 / m.dx) * ((keFace m pm ex.Wex ex.Cfex k 0 * dxDiff m.dx (ex.Tex (k+1)) 0 -
      keFace m pm S.W S.Cfp k 0 * dxDiff m.dx (S.T (k+1)) 0 - errT ex S (k+1) 0 / pm.Rt0) * muT m pm S k 0 * dtErrT m ex S k 0 +
    (Dnode pm ex.Wex k 0 * dxDiff m.dx (ex.Caex (k+1)) 0 -
      Dnode pm S.W k 0 * dxDiff m.dx (S.Ca (k+1)) 0 - errCa ex S (k+1) 0 / pm.Rd0) * muC m pm S k 0 * dtErrCa m ex S k 0 +
    (dwFace pm ex.Wex k 0 * dxDiff m.dx (ex.Wex (k+1)) 0 -
      dwFace pm S.W k 0 * dxDiff m.dx (S.W (k+1)) 0) * dtErrW m ex S k 0)

/-- Raw right diffusion and Robin differences, before testing by the half-cell measure. -/
def testedDiffRight : ℝ :=
  -(2 / m.dx) * ((keFace m pm ex.Wex ex.Cfex k (m.M-1) * dxDiff m.dx (ex.Tex (k+1)) (m.M-1) -
      keFace m pm S.W S.Cfp k (m.M-1) * dxDiff m.dx (S.T (k+1)) (m.M-1) + errT ex S (k+1) m.M / (pm.Rt1 + 1 / pm.ht)) * muT m pm S k m.M * dtErrT m ex S k m.M +
    (Dnode pm ex.Wex k m.M * dxDiff m.dx (ex.Caex (k+1)) (m.M-1) -
      Dnode pm S.W k m.M * dxDiff m.dx (S.Ca (k+1)) (m.M-1) + errCa ex S (k+1) m.M / (pm.Rd1 + 1 / pm.hc)) * muC m pm S k m.M * dtErrCa m ex S k m.M +
    (dwFace pm ex.Wex k (m.M-1) * dxDiff m.dx (ex.Wex (k+1)) (m.M-1) -
      dwFace pm S.W k (m.M-1) * dxDiff m.dx (S.W (k+1)) (m.M-1)) * dtErrW m ex S k m.M)

theorem LxDiff_freeze_split (a b u v : Grid) (j : ℕ) :
    LxDiff m a u j - LxDiff m b v j =
      LxDiff m b (fun i => u i - v i) j + LxDiff m (fun i => a i - b i) u j := by
  unfold LxDiff
  split <;> (try split) <;> simp only [diffDiv, divX, dxDiff] <;> ring

private def testedDiffVol (j : ℕ) : ℝ :=
  (LxDiff m (keFace m pm ex.Wex ex.Cfex k) (ex.Tex (k+1)) j -
    LxDiff m (keFace m pm S.W S.Cfp k) (S.T (k+1)) j) * muT m pm S k j * dtErrT m ex S k j +
  (LxDiff m (Dface pm ex.Wex k) (ex.Caex (k+1)) j -
    LxDiff m (Dface pm S.W k) (S.Ca (k+1)) j) * muC m pm S k j * dtErrCa m ex S k j +
  (LxDiff m (dwFace pm ex.Wex k) (ex.Wex (k+1)) j -
    LxDiff m (dwFace pm S.W k) (S.W (k+1)) j) * dtErrW m ex S k j

private def testedDiffCorr : ℝ :=
    ((Dnode pm ex.Wex k 0 - Dnode pm S.W k 0) - (Dface pm ex.Wex k 0 - Dface pm S.W k 0)) * dxDiff m.dx (ex.Caex (k+1)) 0 * muC m pm S k 0 * dtErrCa m ex S k 0 -
    ((Dnode pm ex.Wex k m.M - Dnode pm S.W k m.M) - (Dface pm ex.Wex k (m.M-1) - Dface pm S.W k (m.M-1))) * dxDiff m.dx (ex.Caex (k+1)) (m.M-1) * muC m pm S k m.M * dtErrCa m ex S k m.M

private theorem testedDiffVol_eq :
    m.dx * (∑ j ∈ Finset.range (m.M+1), trapW m.M j * testedDiffVol m pm ex S k j) +
      J2bnd m pm ex S k + testedDiffCorr m pm ex S k = J2 m pm ex S k + J6Master m pm ex S k := by
  rw [J2_eq_vol_add_bnd, J6Master_eq_direct]
  unfold J2vol J6MasterDirect testedDiffCorr
  unfold errT errCa errW
  simp only [DeltaKeFacePaper, DeltaDfacePaper, DeltaDwFacePaper, keFaceEx, DfaceEx, dwFaceEx]
  have h (j : ℕ) := LxDiff_freeze_split m (keFace m pm ex.Wex ex.Cfex k) (keFace m pm S.W S.Cfp k) (ex.Tex (k+1)) (S.T (k+1)) j
  have hC (j : ℕ) := LxDiff_freeze_split m (Dface pm ex.Wex k) (Dface pm S.W k) (ex.Caex (k+1)) (S.Ca (k+1)) j
  have hW (j : ℕ) := LxDiff_freeze_split m (dwFace pm ex.Wex k) (dwFace pm S.W k) (ex.Wex (k+1)) (S.W (k+1)) j
  simp only [testedDiffVol, h, hC, hW, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem testedDiff_sum_eq_J2_add_J6Master :
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), testedDiffInt m pm ex S k j) +
      m.dx / 2 * (testedDiffLeft m pm ex S k + testedDiffRight m pm ex S k) =
      J2 m pm ex S k + J6Master m pm ex S k := by
  rw [← testedDiffVol_eq, master_trap_split]
  have h : (∑ j ∈ Finset.Icc 1 (m.M-1), testedDiffVol m pm ex S k j) = ∑ j ∈ Finset.Icc 1 (m.M-1), testedDiffInt m pm ex S k j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    have := m.hM
    simp only [testedDiffVol, testedDiffInt, LxDiff_interior m _ _ h1 (by omega)]
  rw [h]
  have hgrad (u v : Grid) (j : ℕ) : dxDiff m.dx (fun i => u i - v i) j = dxDiff m.dx u j - dxDiff m.dx v j := by unfold dxDiff; ring
  unfold testedDiffLeft testedDiffRight testedDiffVol J2bnd testedDiffCorr
  unfold errCa
  simp only [LxDiff_zero, LxDiff_top, hgrad]
  have hAB : m.dx / 2 * (2 / m.dx) = 1 := by field_simp [m.dx_pos.ne']
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, ← mul_assoc, hAB, one_mul]
  ring
end

section
variable (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)

private def testedIntResidual (j : ℕ) : ℝ :=
  R1ex m pm ex k j * muT m pm S k j * dtErrT m ex S k j +
  R2ex m pm ex k j * muC m pm S k j * dtErrCa m ex S k j + R3ex m pm ex k j * dtErrW m ex S k j

private theorem master_raw_int_split :
    storageInteriorRaw m pm ex S k = m.dx * ∑ j ∈ Finset.Icc 1 (m.M-1),
      (testedConvInt m pm ex S k j + testedDiffInt m pm ex S k j + centeredRaw m pm ex S k j +
       rawSourceNode m pm ex S k j + lagRaw m pm ex S k j + testedIntResidual m pm ex S k j) := by
  unfold storageInteriorRaw
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
  have := m.hM
  simp only [FVM.trapW, if_neg (show ¬ (j = 0 ∨ j = m.M) by omega), one_mul,
    rhsTInt, rhsTIntWithSorption, rhsCaInt, rhsCaIntWithSorption, rhsWInt,
    testedConvInt, testedConvRow, testedDiffInt, centeredRaw, rawSourceNode,
    lagRaw, testedIntResidual]
  unfold AcoefEx BcoefEx
  ring

private theorem master_raw_bnd_split :
    storageBoundaryRaw m pm ex S k = m.dx / 2 * (
      testedConvLeft m pm ex S k + testedConvRight m pm ex S k +
      (testedDiffLeft m pm ex S k + testedDiffRight m pm ex S k) +
      (rawSourceNode m pm ex S k 0 + rawSourceNode m pm ex S k m.M) +
      (lagRaw m pm ex S k 0 + lagRaw m pm ex S k m.M)) + J7 m pm ex S k := by
  simp only [storageBoundaryRaw, rhsTLeft, rhsTLeftWithSorption, rhsTRight, rhsTRightWithSorption,
    rhsCaLeft, rhsCaLeftWithSorption, rhsCaRight, rhsCaRightWithSorption, rhsWLeft, rhsWRight,
    testedConvLeft, testedConvRight, testedConvRow, AcoefEx, BcoefEx, testedDiffLeft, testedDiffRight,
    errT, errCa, rawSourceNode, lagRaw, J7, Nat.cast_zero, zero_mul]
  ring

/-- The nine tested macro rows, regrouped with the exact-minus-numerical signs of the paper.
No scheme equation or truncation estimate is needed for this algebraic identity. -/
theorem storage_raw_eq_master_terms :
    storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k =
      J1gam m pm ex S k + J2 m pm ex S k + J3 m pm ex S k + J4Master m pm ex S k +
        J5 m pm ex S k + J6Master m pm ex S k + J7 m pm ex S k := by
  have hc := testedConv_aggregate m pm ex S k
  have hd := testedDiff_sum_eq_J2_add_J6Master m pm ex S k
  have hx := centeredRaw_sum m pm ex S k
  have hs := testedPhaseRaw_eq_J1gam_add_J5tan ex S k
  rw [master_trap_split] at hs
  have hl := master_trap_split m (lagRaw m pm ex S k)
  change J5lag m pm ex S k = _ at hl
  rw [master_raw_int_split, master_raw_bnd_split, J3_eq_sub, J4Master, J4_eq_sub, J5]
  simp only [Finset.sum_add_distrib, mul_add] at hc hd hs hl ⊢
  unfold J5res
  unfold testedIntResidual
  linear_combination hc + hd + hx + hs - hl
end

/-- Sampled four-variable master tested inequality. The radial energy inequality is the only
inequality in the assembly; all macro terms above were collected by exact identities. -/
theorem master_tested_ineq (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S) {k : ℕ} (hk : k < m.N) :
    MasterInequalityTarget m pm ex S k := by
  have h := masterLHS_add_J1gam_le_storage_raw_add_J1 hyp ex S hs hk
  rw [storage_raw_eq_master_terms] at h
  unfold MasterInequalityTarget Jsum7
  linarith only [h]

end E2E
end FVMNew
