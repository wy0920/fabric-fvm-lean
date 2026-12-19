import FVMNew.E2E.«05b_SobolevSigma»
import FVMNew.E2E.«06_RadialLemma3»

/-!
# E2E 05c: consequences of the inductive H1 bound (Lemma 2)

Nonnegativity of every term in `MainH1Bound`, extraction of each macro
`H^1` error term, and application of the sharp discrete Sobolev bound.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem normRadSq_nonneg (m : MeshSpec) (u : Grid) : 0 ≤ normRadSq m u := by
  unfold normRadSq
  apply Finset.sum_nonneg
  intro i hi
  have hiM : i ≤ m.Mr := by
    have := Finset.mem_range.mp hi
    omega
  exact mul_nonneg (e2eRadW_nonneg m hiM) (sq_nonneg _)

theorem normXRSq_nonneg (m : MeshSpec) (U : ℕ → Grid) : 0 ≤ normXRSq m U := by
  unfold normXRSq
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (FVM.trapW_nonneg m.M j) (normRadSq_nonneg m (U j))

theorem normDrXRSq_nonneg (m : MeshSpec) (U : ℕ → Grid) : 0 ≤ normDrXRSq m U := by
  unfold normDrXRSq
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j _
  have hrd : 0 ≤ normDrRadSq m (U j) := by
    rw [normDrRadSq_eq_radGradBilin]
    exact radGradBilin_self_nonneg m (U j)
  exact mul_nonneg (FVM.trapW_nonneg m.M j)
    hrd

theorem Tdiss_nonneg (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k : ℕ) : 0 ≤ Tdiss m ex S k := by
  unfold Tdiss
  have h1 := normL2Sq_nonneg m (dtErrT m ex S k)
  have h2 := normL2Sq_nonneg m (dtErrCa m ex S k)
  have h3 := normL2Sq_nonneg m (dtErrW m ex S k)
  have h4 := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hc : 0 ≤ 2 / m.Rf ^ 2 := by positivity
  have h5 := mul_nonneg hc h4
  linarith

/-- The temperature `H¹` energy is bounded by the right side of `MainH1Bound`. -/
theorem MainH1Bound_errT (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normH1Sq m (errT ex S n) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hCa := normH1Sq_nonneg m (errCa ex S n)
  have hW := normH1Sq_nonneg m (errW ex S n)
  have hη := normXRSq_nonneg m (fun j => errEta ex S n j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hT := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

theorem MainH1Bound_errCa (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normH1Sq m (errCa ex S n) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hT := normH1Sq_nonneg m (errT ex S n)
  have hW := normH1Sq_nonneg m (errW ex S n)
  have hη := normXRSq_nonneg m (fun j => errEta ex S n j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hTk := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

theorem MainH1Bound_errW (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normH1Sq m (errW ex S n) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hT := normH1Sq_nonneg m (errT ex S n)
  have hCa := normH1Sq_nonneg m (errCa ex S n)
  have hη := normXRSq_nonneg m (fun j => errEta ex S n j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hTk := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

/-- Squared `L^infty` bound from an `H¹` bound equal to `mainRHS`. -/
theorem linf_sq_of_mainH1Sq_le (m : MeshSpec) {v : Grid} {E0 : ℝ}
    (hE0 : 0 ≤ E0) (hv : normH1Sq m v ≤ mainRHS m E0) {j : ℕ} (hj : j ≤ m.M) :
    v j ^ 2 ≤ (1 + 1 / m.L) * s0 m E0 ^ 2 := by
  rw [s0_sq_eq_mainRHS m hE0]
  exact linf_sq_of_normH1Sq_le m hv hj

/-- Taking square roots in the sharp `L^infty` energy bound. -/
theorem abs_le_sqrt_mul_of_sq_le {c s x : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : x ^ 2 ≤ c * s ^ 2) :
    |x| ≤ Real.sqrt c * s := by
  calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (c * s ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt c * Real.sqrt (s ^ 2) := Real.sqrt_mul hc _
    _ = Real.sqrt c * s := by rw [Real.sqrt_sq hs]

/-- Multiplying the apriori condition by `sqrt(1+1/L) sqrt(dx)`. -/
theorem apriori_Linf_scale (hyp : H1H2H3 m pm) {E0 : ℝ}
    (tb : TruncationBounds) (hE0 : 0 ≤ E0)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    Real.sqrt (1 + 1 / m.L) * s0 m E0
      ≤ deltaA m pm hyp * Real.sqrt m.dx := by
  have hcpos : 0 < 1 + 1 / m.L := by
    have : 0 < 1 / m.L := one_div_pos.mpr m.hL
    linarith
  let c : ℝ := 1 + 1 / m.L
  have hdxpos : 0 < Real.sqrt m.dx := Real.sqrt_pos.mpr m.dx_pos
  have hcsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
  have h1 : s0 m E0 / Real.sqrt m.dx
      ≤ deltaA m pm hyp / Real.sqrt c := by
    dsimp only [c]
    exact le_trans hcond.1 (min_le_left _ _)
  have hmul := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (le_of_lt hcsqrt) (le_of_lt hdxpos))
  have hleft : (s0 m E0 / Real.sqrt m.dx) * (Real.sqrt c * Real.sqrt m.dx)
      = Real.sqrt c * s0 m E0 := by
    field_simp [ne_of_gt hdxpos, ne_of_gt hcsqrt]
  have hright : (deltaA m pm hyp / Real.sqrt c) *
        (Real.sqrt c * Real.sqrt m.dx)
      = deltaA m pm hyp * Real.sqrt m.dx := by
    field_simp [ne_of_gt hcsqrt]
  rw [hleft, hright] at hmul
  simpa [c] using hmul

theorem abs_errT_le_delta (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    |errT ex S n j| ≤ deltaA m pm hyp * Real.sqrt m.dx := by
  have hc : 0 ≤ 1 + 1 / m.L := by
    have hL : 0 < m.L := m.hL
    have : 0 < 1 / m.L := one_div_pos.mpr hL
    linarith
  have hsq := linf_sq_of_mainH1Sq_le m hE0 (MainH1Bound_errT ex S hmain) hj
  have habs := abs_le_sqrt_mul_of_sq_le hc (s0_nonneg m hE0) hsq
  exact habs.trans (apriori_Linf_scale hyp tb hE0 hcond)

theorem abs_errCa_le_delta (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    |errCa ex S n j| ≤ deltaA m pm hyp * Real.sqrt m.dx := by
  have hc : 0 ≤ 1 + 1 / m.L := by
    have hL : 0 < m.L := m.hL
    have : 0 < 1 / m.L := one_div_pos.mpr hL
    linarith
  have hsq := linf_sq_of_mainH1Sq_le m hE0 (MainH1Bound_errCa ex S hmain) hj
  have habs := abs_le_sqrt_mul_of_sq_le hc (s0_nonneg m hE0) hsq
  exact habs.trans (apriori_Linf_scale hyp tb hE0 hcond)

theorem abs_errW_le_delta (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    |errW ex S n j| ≤ deltaA m pm hyp * Real.sqrt m.dx := by
  have hc : 0 ≤ 1 + 1 / m.L := by
    have hL : 0 < m.L := m.hL
    have : 0 < 1 / m.L := one_div_pos.mpr hL
    linarith
  have hsq := linf_sq_of_mainH1Sq_le m hE0 (MainH1Bound_errW ex S hmain) hj
  have habs := abs_le_sqrt_mul_of_sq_le hc (s0_nonneg m hE0) hsq
  exact habs.trans (apriori_Linf_scale hyp tb hE0 hcond)

/-- The gradient energy is bounded by the whole `H¹` energy. -/
theorem normDxSq_le_normH1Sq (m : MeshSpec) (v : Grid) :
    normDxSq m v ≤ normH1Sq m v := by
  unfold normH1Sq
  linarith [normL2Sq_nonneg m v]

/-- `s_0²/Δx ≤ 1` follows from the first apriori step condition. -/
theorem s0_sq_div_dx_le_one (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    {E0 : ℝ} (hE0 : 0 ≤ E0) (hcond : AprioriStepCond m pm hyp tb E0) :
    s0 m E0 ^ 2 / m.dx ≤ 1 := by
  have hdxpos : 0 < m.dx := m.dx_pos
  have hsqrtpos : 0 < Real.sqrt m.dx := Real.sqrt_pos.mpr hdxpos
  have hs0 := s0_nonneg m hE0
  have hle : s0 m E0 / Real.sqrt m.dx ≤ 1 :=
    le_trans hcond.1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hnonneg : 0 ≤ s0 m E0 / Real.sqrt m.dx := div_nonneg hs0 (le_of_lt hsqrtpos)
  have hsq' : (s0 m E0 / Real.sqrt m.dx) ^ 2 ≤ 1 := by nlinarith [hnonneg, hle]
  have hrew : (s0 m E0 / Real.sqrt m.dx) ^ 2 = s0 m E0 ^ 2 / m.dx := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hdxpos)]
  rwa [hrew] at hsq'

/-- Generic pointwise slope bound `|δ_x v| ≤ 1` for a grid satisfying the apriori condition. -/
theorem abs_dxDiff_le_one_of_mainH1_bound (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    {v : Grid} {E0 : ℝ} (hE0 : 0 ≤ E0)
    (hv : normH1Sq m v ≤ mainRHS m E0) (hcond : AprioriStepCond m pm hyp tb E0)
    {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx v j| ≤ 1 := by
  have hdx := normDxSq_le_normH1Sq m v
  have hDB : normDxSq m v ≤ mainRHS m E0 := hdx.trans hv
  have hle := s0_sq_div_dx_le_one hyp tb hE0 hcond
  have hx2 : (dxDiff m.dx v j) ^ 2 ≤ 1 := by
    calc (dxDiff m.dx v j) ^ 2
        ≤ mainRHS m E0 / m.dx := dxDiff_sq_of_normDxSq_le m hDB hj
      _ = s0 m E0 ^ 2 / m.dx := by rw [s0_sq_eq_mainRHS m hE0]
      _ ≤ 1 := hle
  have hxabs : |dxDiff m.dx v j| ^ 2 ≤ 1 := by simpa [sq_abs] using hx2
  nlinarith [abs_nonneg (dxDiff m.dx v j)]

theorem abs_dxDiff_errT_le_one (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n)
    (hcond : AprioriStepCond m pm hyp tb E0) {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx (errT ex S n) j| ≤ 1 :=
  abs_dxDiff_le_one_of_mainH1_bound hyp tb hE0 (MainH1Bound_errT ex S hmain) hcond hj

theorem abs_dxDiff_errCa_le_one (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n)
    (hcond : AprioriStepCond m pm hyp tb E0) {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx (errCa ex S n) j| ≤ 1 :=
  abs_dxDiff_le_one_of_mainH1_bound hyp tb hE0 (MainH1Bound_errCa ex S hmain) hcond hj

theorem abs_dxDiff_errW_le_one (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n)
    (hcond : AprioriStepCond m pm hyp tb E0) {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx (errW ex S n) j| ≤ 1 :=
  abs_dxDiff_le_one_of_mainH1_bound hyp tb hE0 (MainH1Bound_errW ex S hmain) hcond hj

/-- The sampled exact solution lies in the paper's physical ranges (H1). -/
structure ExactInRanges (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) : Prop where
  T_mem : ∀ k ≤ m.N, ∀ j ≤ m.M,
    hyp.Tmin ≤ ex.Tex k j ∧ ex.Tex k j ≤ hyp.Tmax
  Ca_mem : ∀ k ≤ m.N, ∀ j ≤ m.M,
    hyp.Camin ≤ ex.Caex k j ∧ ex.Caex k j ≤ hyp.Camax
  W_mem : ∀ k ≤ m.N, ∀ j ≤ m.M,
    hyp.Wmin ≤ ex.Wex k j ∧ ex.Wex k j ≤ hyp.Wmax
  Cf_mem : ∀ k ≤ m.N, ∀ j ≤ m.M,
    hyp.Cfmin ≤ ex.CfMeanEx k j ∧ ex.CfMeanEx k j ≤ hyp.Cfmax

/-- Exact-solution spatial regularity bounds assumed by (H1)/(H3). -/
structure ExactRegularity (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) where
  ET : ℝ
  ECa : ℝ
  EW : ℝ
  ETt : ℝ
  ECat : ℝ
  EWt : ℝ
  ECft : ℝ
  ETxt : ℝ
  ECaxt : ℝ
  EWxt : ℝ
  ECradt : ℝ
  ET_nonneg : 0 ≤ ET
  ECa_nonneg : 0 ≤ ECa
  EW_nonneg : 0 ≤ EW
  ETt_nonneg : 0 ≤ ETt
  ECat_nonneg : 0 ≤ ECat
  EWt_nonneg : 0 ≤ EWt
  ECft_nonneg : 0 ≤ ECft
  ETxt_nonneg : 0 ≤ ETxt
  ECaxt_nonneg : 0 ≤ ECaxt
  EWxt_nonneg : 0 ≤ EWxt
  ECradt_nonneg : 0 ≤ ECradt
  T_slope : ∀ k ≤ m.N, ∀ j < m.M,
    |dxDiff m.dx (ex.Tex k) j| ≤ ET
  Ca_slope : ∀ k ≤ m.N, ∀ j < m.M,
    |dxDiff m.dx (ex.Caex k) j| ≤ ECa
  W_slope : ∀ k ≤ m.N, ∀ j < m.M,
    |dxDiff m.dx (ex.Wex k) j| ≤ EW
  T_time : ∀ k < m.N, ∀ j ≤ m.M,
    |ex.Tex (k + 1) j - ex.Tex k j| ≤ m.dt * ETt
  Ca_time : ∀ k < m.N, ∀ j ≤ m.M,
    |ex.Caex (k + 1) j - ex.Caex k j| ≤ m.dt * ECat
  W_time : ∀ k < m.N, ∀ j ≤ m.M,
    |ex.Wex (k + 1) j - ex.Wex k j| ≤ m.dt * EWt
  Cf_time : ∀ k < m.N, ∀ j ≤ m.M,
    |ex.CfMeanEx (k + 1) j - ex.CfMeanEx k j| ≤ m.dt * ECft
  T_slope_time : ∀ k < m.N, ∀ j < m.M,
    |dxDiff m.dx (ex.Tex (k + 1)) j - dxDiff m.dx (ex.Tex k) j|
      ≤ m.dt * ETxt
  Ca_slope_time : ∀ k < m.N, ∀ j < m.M,
    |dxDiff m.dx (ex.Caex (k + 1)) j - dxDiff m.dx (ex.Caex k) j|
      ≤ m.dt * ECaxt
  W_slope_time : ∀ k < m.N, ∀ j < m.M,
    |dxDiff m.dx (ex.Wex (k + 1)) j - dxDiff m.dx (ex.Wex k) j|
      ≤ m.dt * EWxt
  Cf_rad_time : ∀ k < m.N, ∀ j ≤ m.M, ∀ i ≤ m.Mr,
    |ex.Cfex (k + 1) j i - ex.Cfex k j i| ≤ m.dt * ECradt

theorem delta_mul_sqrt_le_delta (m : MeshSpec) {hyp : H1H2H3 m pm}
    (hdx1 : m.dx ≤ 1) :
    deltaA m pm hyp * Real.sqrt m.dx ≤ deltaA m pm hyp := by
  have hδ : 0 ≤ deltaA m pm hyp := le_of_lt (deltaA_pos m pm hyp)
  have hsqrt : Real.sqrt m.dx ≤ 1 := by
    have hsq := Real.sq_sqrt (le_of_lt m.dx_pos)
    nlinarith [Real.sqrt_nonneg m.dx]
  exact mul_le_of_le_one_right hδ hsqrt

theorem apriori_domain_T (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hn : n ≤ m.N) :
    hyp.Tmin - deltaA m pm hyp ≤ S.T n j
      ∧ S.T n j ≤ hyp.Tmax + deltaA m pm hyp := by
  have h := abs_errT_le_delta hyp tb ex S hE0 hmain hj hcond
  have h' : |ex.Tex n j - S.T n j| ≤ deltaA m pm hyp * Real.sqrt m.dx := by
    simpa [errT] using h
  have hle := delta_mul_sqrt_le_delta (hyp := hyp) (pm := pm) m hdx1
  have hrange' := hrange.T_mem n hn j hj
  have herr := abs_le.mp (h'.trans hle)
  constructor <;> linarith

theorem apriori_domain_Ca (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hn : n ≤ m.N) :
    hyp.Camin - deltaA m pm hyp ≤ S.Ca n j
      ∧ S.Ca n j ≤ hyp.Camax + deltaA m pm hyp := by
  have h := abs_errCa_le_delta hyp tb ex S hE0 hmain hj hcond
  have h' : |ex.Caex n j - S.Ca n j| ≤ deltaA m pm hyp * Real.sqrt m.dx := by
    simpa [errCa] using h
  have hle := delta_mul_sqrt_le_delta (hyp := hyp) (pm := pm) m hdx1
  have hrange' := hrange.Ca_mem n hn j hj
  have herr := abs_le.mp (h'.trans hle)
  constructor <;> linarith

theorem apriori_domain_W (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hn : n ≤ m.N) :
    hyp.Wmin - deltaA m pm hyp ≤ S.W n j
      ∧ S.W n j ≤ hyp.Wmax + deltaA m pm hyp := by
  have h := abs_errW_le_delta hyp tb ex S hE0 hmain hj hcond
  have h' : |ex.Wex n j - S.W n j| ≤ deltaA m pm hyp * Real.sqrt m.dx := by
    simpa [errW] using h
  have hle := delta_mul_sqrt_le_delta (hyp := hyp) (pm := pm) m hdx1
  have hrange' := hrange.W_mem n hn j hj
  have herr := abs_le.mp (h'.trans hle)
  constructor <;> linarith

/-- A single-grid radial average with the paper weights. -/
def radAvgGrid (m : MeshSpec) (u : Grid) : ℝ :=
  (2 / m.Rf ^ 2) * ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * u i

theorem cfAvg_eq_radAvgGrid_err (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    cfAvg m (fun l j i => errEta ex S l j i) k j
      = radAvgGrid m (errEta ex S k j) := by
  unfold cfAvg radAvgGrid errEta
  rfl

theorem radAvgGrid_abs_le (m : MeshSpec) (u : Grid) :
    |radAvgGrid m u| ≤ Real.sqrt 2 / m.Rf * Real.sqrt (normRadSq m u) := by
  have hw : ∀ i ∈ Finset.range (m.Mr + 1), 0 ≤ e2eRadW m i := by
    intro i hi
    exact e2eRadW_nonneg m (by
      have := Finset.mem_range.mp hi
      omega)
  have hW_nn : 0 ≤ ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i := by
    apply Finset.sum_nonneg
    intro i hi
    exact hw i hi
  have hA_nn : 0 ≤ ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * u i ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs := weighted_cs_abs (Finset.range (m.Mr + 1)) (fun i => e2eRadW m i) u hw hW_nn hA_nn
  have hsumW : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i) = m.Rf ^ 2 / 2 :=
    e2eRadW_sum m
  have hcoef : 0 ≤ 2 / m.Rf ^ 2 := by positivity
  have hQ : (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) = Real.sqrt 2 / m.Rf :=
    q_coeff_sqrt2 m
  unfold radAvgGrid
  rw [abs_mul, abs_of_nonneg hcoef]
  have hmul := mul_le_mul_of_nonneg_left hcs hcoef
  rw [hsumW] at hmul
  rw [← mul_assoc, hQ] at hmul
  simpa [normRadSq] using hmul

theorem normRadSq_le_of_normXRSq (m : MeshSpec) (U : ℕ → Grid) (j : ℕ) (hj : j ≤ m.M) :
    normRadSq m (U j) ≤ 2 / m.dx * normXRSq m U := by
  unfold normXRSq
  have hdx := m.dx_pos
  have hterm : FVM.trapW m.M j * normRadSq m (U j)
      ≤ FVM.trapW m.M j * normRadSq m (U j) := le_rfl
  have hhalf := FVM.trapW_ge_half m.M j
  have hhalf' : (1 / 2 : ℝ) ≤ FVM.trapW m.M j := by simpa using hhalf
  have hnonneg : ∀ k ∈ Finset.range (m.M + 1),
      0 ≤ FVM.trapW m.M k * normRadSq m (U k) := by
    intro k _
    exact mul_nonneg (FVM.trapW_nonneg m.M k) (normRadSq_nonneg m (U k))
  have hmem : j ∈ Finset.range (m.M + 1) := by
    rw [Finset.mem_range]
    omega
  have hsingle : FVM.trapW m.M j * normRadSq m (U j)
      ≤ ∑ k ∈ Finset.range (m.M + 1), FVM.trapW m.M k * normRadSq m (U k) :=
    Finset.single_le_sum hnonneg hmem
  have hsum : (1 / 2) * normRadSq m (U j)
      ≤ ∑ k ∈ Finset.range (m.M + 1), FVM.trapW m.M k * normRadSq m (U k) := by
    apply le_trans ?_ hsingle
    exact mul_le_mul_of_nonneg_right hhalf' (normRadSq_nonneg m (U j))
  have hsum' := mul_le_mul_of_nonneg_left hsum (le_of_lt hdx)
  have hhalfN : (1 / 2) * normRadSq m (U j)
      ≤ ∑ k ∈ Finset.range (m.M + 1), FVM.trapW m.M k * normRadSq m (U k) := by
    nlinarith [hsum', hdx]
  have htwice : normRadSq m (U j)
      ≤ 2 * ∑ k ∈ Finset.range (m.M + 1), FVM.trapW m.M k * normRadSq m (U k) := by
    linarith
  rw [show (2 / m.dx) * (m.dx * ∑ k ∈ Finset.range (m.M + 1),
      FVM.trapW m.M k * normRadSq m (U k))
      = 2 * ∑ k ∈ Finset.range (m.M + 1),
        FVM.trapW m.M k * normRadSq m (U k) by field_simp [ne_of_gt hdx]]
  exact htwice

/-- The `x,r` radial error energy is bounded by the right side of `MainH1Bound`. -/
theorem MainH1Bound_eta_XR (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normXRSq m (fun j => errEta ex S n j) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hT := normH1Sq_nonneg m (errT ex S n)
  have hCa := normH1Sq_nonneg m (errCa ex S n)
  have hW := normH1Sq_nonneg m (errW ex S n)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hTk := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

/-- Pointwise radial-average error bound in terms of `mainRHS`. -/
theorem cfAvg_error_abs_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M) :
    |cfAvg m (fun l j i => errEta ex S l j i) n j|
      ≤ Real.sqrt 2 / m.Rf * Real.sqrt (2 / m.dx * mainRHS m E0) := by
  rw [cfAvg_eq_radAvgGrid_err]
  have h1 := radAvgGrid_abs_le m (errEta ex S n j)
  have h2 := normRadSq_le_of_normXRSq m (fun j => errEta ex S n j) j hj
  have h3 := MainH1Bound_eta_XR ex S h
  have hcoef : 0 ≤ Real.sqrt 2 / m.Rf :=
    div_nonneg (Real.sqrt_nonneg 2) (le_of_lt m.hRf)
  have h4 := mul_le_mul_of_nonneg_left h3
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt m.dx_pos))
  have hsqrtle := Real.sqrt_le_sqrt (h2.trans h4)
  exact h1.trans (mul_le_mul_of_nonneg_left hsqrtle hcoef)

theorem cfAvg_error_abs_le_deltaF (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    |cfAvg m (fun l j i => errEta ex S l j i) n j| ≤ deltaF hyp / 2 := by
  have h := cfAvg_error_abs_le ex S hmain hj
  have hstep : s0 m E0 / Real.sqrt m.dx ≤ m.Rf * deltaF hyp / 4 := by
    exact le_trans hcond.1 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hdxpos : 0 < m.dx := m.dx_pos
  have hRfpos : 0 < m.Rf := m.hRf
  have hsqrtpos : 0 < Real.sqrt m.dx := Real.sqrt_pos.mpr hdxpos
  have hs0 := s0_nonneg m hE0
  have hsqrtEq : Real.sqrt (2 / m.dx * mainRHS m E0)
      = Real.sqrt 2 * s0 m E0 / Real.sqrt m.dx := by
    rw [← s0_sq_eq_mainRHS m hE0]
    have hrad : 0 ≤ Real.sqrt 2 * s0 m E0 / Real.sqrt m.dx :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hs0) (le_of_lt hsqrtpos)
    rw [show 2 / m.dx * s0 m E0 ^ 2
        = (Real.sqrt 2 * s0 m E0 / Real.sqrt m.dx) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (le_of_lt hdxpos)]
      field_simp [ne_of_gt hdxpos]
      ]
    exact Real.sqrt_sq hrad
  have hbound := h.trans (by rw [hsqrtEq])
  have hrewrite : Real.sqrt 2 / m.Rf *
        (Real.sqrt 2 * s0 m E0 / Real.sqrt m.dx)
      = (2 / m.Rf) * (s0 m E0 / Real.sqrt m.dx) := by
    field_simp [ne_of_gt hRfpos, ne_of_gt hsqrtpos]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hrewrite] at hbound
  have hfac : 0 ≤ 2 / m.Rf :=
    div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt m.hRf)
  have hscaled := mul_le_mul_of_nonneg_left hstep hfac
  have hright : (2 / m.Rf) * (m.Rf * deltaF hyp / 4) = deltaF hyp / 2 := by
    field_simp [ne_of_gt hRfpos]
    ring
  rw [hright] at hscaled
  exact hbound.trans hscaled

theorem apriori_domain_Cf (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} {n j : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n) (hj : j ≤ m.M)
    (hcond : AprioriStepCond m pm hyp tb E0) (hquad : ExactCfQuad m pm ex tb)
    (hn : n ≤ m.N) :
    hyp.Cfmin - deltaF hyp ≤ cfAvg m S.Cfp n j
      ∧ cfAvg m S.Cfp n j ≤ hyp.Cfmax + deltaF hyp := by
  have h := cfAvg_error_abs_le_deltaF hyp tb ex S hE0 hmain hj hcond
  have hquad' := hquad n hn j hj
  have hquad_le : |cfAvg m ex.Cfex n j - ex.CfMeanEx n j| ≤ deltaF hyp / 2 := by
    rw [abs_sub_comm]
    exact hquad'.trans hcond.2
  have hdiff : |cfAvg m S.Cfp n j - ex.CfMeanEx n j| ≤ deltaF hyp := by
    have hlin := cfAvg_sub (m := m) (pm := pm) ex S n j
    have hdecomp : cfAvg m S.Cfp n j - ex.CfMeanEx n j
        = -(cfAvg m (fun l j i => errEta ex S l j i) n j)
          + (cfAvg m ex.Cfex n j - ex.CfMeanEx n j) := by
      change cfAvg m (fun l j i => ex.Cfex l j i - S.Cfp l j i) n j
        = cfAvg m ex.Cfex n j - cfAvg m S.Cfp n j at hlin
      rw [show (fun l j i => ex.Cfex l j i - S.Cfp l j i)
          = (fun l j i => errEta ex S l j i) by rfl] at hlin
      linarith
    rw [hdecomp]
    calc |-(cfAvg m (fun l j i => errEta ex S l j i) n j)
            + (cfAvg m ex.Cfex n j - ex.CfMeanEx n j)|
        ≤ |cfAvg m (fun l j i => errEta ex S l j i) n j|
            + |cfAvg m ex.Cfex n j - ex.CfMeanEx n j| := by
          simpa [abs_neg] using abs_add_le
            (-(cfAvg m (fun l j i => errEta ex S l j i) n j))
            (cfAvg m ex.Cfex n j - ex.CfMeanEx n j)
      _ ≤ deltaF hyp / 2 + deltaF hyp / 2 := add_le_add h hquad_le
      _ = deltaF hyp := by ring
  have hrange' := hrange.Cf_mem n hn j hj
  have herr := abs_le.mp hdiff
  constructor <;> linarith

/-- Combined macro `apriori_Linf` of Lemma 2. -/
theorem apriori_Linf_all (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    (∀ j ≤ m.M, |errT ex S n j| ≤ deltaA m pm hyp * Real.sqrt m.dx)
      ∧ (∀ j ≤ m.M, |errCa ex S n j| ≤ deltaA m pm hyp * Real.sqrt m.dx)
      ∧ (∀ j ≤ m.M, |errW ex S n j| ≤ deltaA m pm hyp * Real.sqrt m.dx) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact abs_errT_le_delta hyp tb ex S hE0 hmain hj hcond
  · intro j hj
    exact abs_errCa_le_delta hyp tb ex S hE0 hmain hj hcond
  · intro j hj
    exact abs_errW_le_delta hyp tb ex S hE0 hmain hj hcond

/-- Combined macro `apriori_slope` of Lemma 2. -/
theorem apriori_slope_all (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 n)
    (hcond : AprioriStepCond m pm hyp tb E0) :
    (∀ j < m.M, |dxDiff m.dx (errT ex S n) j| ≤ 1)
      ∧ (∀ j < m.M, |dxDiff m.dx (errCa ex S n) j| ≤ 1)
      ∧ (∀ j < m.M, |dxDiff m.dx (errW ex S n) j| ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact abs_dxDiff_errT_le_one hyp tb ex S hE0 hmain hcond hj
  · intro j hj
    exact abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmain hcond hj
  · intro j hj
    exact abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hj

theorem abs_dxDiff_S_T_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hs : |dxDiff m.dx (errT ex S k) j| ≤ 1) :
    |dxDiff m.dx (S.T k) j| ≤ reg.ET + 1 := by
  have hlin : dxDiff m.dx (errT ex S k) j
      = dxDiff m.dx (ex.Tex k) j - dxDiff m.dx (S.T k) j := by
    simp [errT, dxDiff]
    ring
  have hreg := reg.T_slope k hk j hj
  have h : dxDiff m.dx (S.T k) j
      = dxDiff m.dx (ex.Tex k) j - dxDiff m.dx (errT ex S k) j := by linarith
  rw [h]
  calc |dxDiff m.dx (ex.Tex k) j - dxDiff m.dx (errT ex S k) j|
      ≤ |dxDiff m.dx (ex.Tex k) j| + |dxDiff m.dx (errT ex S k) j| := abs_sub _ _
    _ ≤ reg.ET + 1 := add_le_add hreg hs

theorem abs_dxDiff_S_Ca_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hs : |dxDiff m.dx (errCa ex S k) j| ≤ 1) :
    |dxDiff m.dx (S.Ca k) j| ≤ reg.ECa + 1 := by
  have hlin : dxDiff m.dx (errCa ex S k) j
      = dxDiff m.dx (ex.Caex k) j - dxDiff m.dx (S.Ca k) j := by
    simp [errCa, dxDiff]
    ring
  have hreg := reg.Ca_slope k hk j hj
  have h : dxDiff m.dx (S.Ca k) j
      = dxDiff m.dx (ex.Caex k) j - dxDiff m.dx (errCa ex S k) j := by linarith
  rw [h]
  calc |dxDiff m.dx (ex.Caex k) j - dxDiff m.dx (errCa ex S k) j|
      ≤ |dxDiff m.dx (ex.Caex k) j| + |dxDiff m.dx (errCa ex S k) j| := abs_sub _ _
    _ ≤ reg.ECa + 1 := add_le_add hreg hs

theorem abs_dxDiff_S_W_le (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hs : |dxDiff m.dx (errW ex S k) j| ≤ 1) :
    |dxDiff m.dx (S.W k) j| ≤ reg.EW + 1 := by
  have hlin : dxDiff m.dx (errW ex S k) j
      = dxDiff m.dx (ex.Wex k) j - dxDiff m.dx (S.W k) j := by
    simp [errW, dxDiff]
    ring
  have hreg := reg.W_slope k hk j hj
  have h : dxDiff m.dx (S.W k) j
      = dxDiff m.dx (ex.Wex k) j - dxDiff m.dx (errW ex S k) j := by linarith
  rw [h]
  calc |dxDiff m.dx (ex.Wex k) j - dxDiff m.dx (errW ex S k) j|
      ≤ |dxDiff m.dx (ex.Wex k) j| + |dxDiff m.dx (errW ex S k) j| := abs_sub _ _
    _ ≤ reg.EW + 1 := add_le_add hreg hs

/-- Discrete product rule for the numerical vapor-temperature product. -/
theorem dxDiff_mul_eq (dx : ℝ) (f g : Grid) (j : ℕ) :
    dxDiff dx (fun i => f i * g i) j
      = avg g j * dxDiff dx f j + avg f j * dxDiff dx g j := by
  unfold dxDiff avg
  ring

/-- A priori bound for the real Darcy velocity. -/
theorem abs_uDisc_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hTs : |dxDiff m.dx (errT ex S k) j| ≤ 1)
    (hCas : |dxDiff m.dx (errCa ex S k) j| ≤ 1)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp) :
    |uDisc m pm S.T S.Ca k j|
      ≤ pm.Kx_mu * pm.Rv *
        ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
          + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1)) := by
  have hprod := dxDiff_mul_eq m.dx (fun i => S.Ca k i) (fun i => S.T k i) j
  have hu : uDisc m pm S.T S.Ca k j
      = -(pm.Kx_mu * pm.Rv) *
          (avg (fun i => S.T k i) j * dxDiff m.dx (S.Ca k) j
            + avg (fun i => S.Ca k i) j * dxDiff m.dx (S.T k) j) := by
    unfold uDisc
    rw [show (fun i => S.Ca k i * S.T k i)
        = (fun i => S.Ca k i * S.T k i) by rfl, hprod]
  have hTs' := abs_dxDiff_S_T_le ex S reg hk hj hTs
  have hCas' := abs_dxDiff_S_Ca_le ex S reg hk hj hCas
  have hTavg : |avg (fun i => S.T k i) j| ≤ hyp.Tmax + deltaA m pm hyp := by
    unfold avg
    have hlow : 0 ≤ S.T k j := by
      have hdeltaT : deltaA m pm hyp ≤ hyp.Tmin / 2 := by
        rw [deltaA, hyp.delta_eq]
        unfold deltaVal
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hyp.Tmin_pos]
    have hlow' : 0 ≤ S.T k (j + 1) := by
      have hdeltaT : deltaA m pm hyp ≤ hyp.Tmin / 2 := by
        rw [deltaA, hyp.delta_eq]
        unfold deltaVal
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hyp.Tmin_pos]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hCavg : |avg (fun i => S.Ca k i) j| ≤ hyp.Camax + deltaA m pm hyp := by
    unfold avg
    have hlow : 0 ≤ S.Ca k j := by
      have hdeltaC : deltaA m pm hyp ≤ hyp.Camin / 2 := by
        rw [deltaA, hyp.delta_eq]
        unfold deltaVal
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [hyp.Camin_pos]
    have hlow' : 0 ≤ S.Ca k (j + 1) := by
      have hdeltaC : deltaA m pm hyp ≤ hyp.Camin / 2 := by
        rw [deltaA, hyp.delta_eq]
        unfold deltaVal
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [hyp.Camin_pos]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hterm1 : |avg (fun i => S.T k i) j * dxDiff m.dx (S.Ca k) j|
      ≤ (hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1) := by
    rw [abs_mul]
    exact mul_le_mul hTavg hCas' (abs_nonneg _) (le_trans (abs_nonneg _) hTavg)
  have hterm2 : |avg (fun i => S.Ca k i) j * dxDiff m.dx (S.T k) j|
      ≤ (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1) := by
    rw [abs_mul]
    exact mul_le_mul hCavg hTs' (abs_nonneg _) (le_trans (abs_nonneg _) hCavg)
  have hmain : |avg (fun i => S.T k i) j * dxDiff m.dx (S.Ca k) j
      + avg (fun i => S.Ca k i) j * dxDiff m.dx (S.T k) j|
      ≤ (hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
        + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1) :=
    (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  rw [hu, abs_mul]
  have hcoef : 0 ≤ pm.Kx_mu * pm.Rv := mul_nonneg (le_of_lt hyp.Kx_mu_pos) (le_of_lt hyp.Rv_pos)
  have hneg : |-(pm.Kx_mu * pm.Rv)| = pm.Kx_mu * pm.Rv := by
    rw [abs_neg, abs_of_nonneg hcoef]
  rw [hneg]
  exact mul_le_mul_of_nonneg_left hmain hcoef

theorem abs_epsN_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    |epsN pm S.W k j| ≤ hyp.epsMax := by
  have hge := hyp.eps_ge (S.W k j) hW1 hW2
  have hle := hyp.eps_le (S.W k j) hW1 hW2
  have hnn : 0 ≤ epsN pm S.W k j := le_trans (le_of_lt hyp.epsMin_pos) hge
  rw [abs_of_nonneg hnn]
  exact hle

theorem abs_Dnode_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    |Dnode pm S.W k j| ≤ pm.Da / pm.tau * hyp.epsMax := by
  have hb := abs_epsN_le (m := m) (pm := pm) hyp S k j hW1 hW2
  have hc : 0 ≤ pm.Da / pm.tau := div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos)
  unfold Dnode
  rw [abs_div, abs_mul, abs_of_nonneg (le_of_lt hyp.Da_pos),
    abs_of_nonneg (le_of_lt hyp.tau_pos)]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (le_of_lt hyp.Da_pos)) (le_of_lt hyp.tau_pos)

theorem abs_dwN_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    |dwN pm S.W k j| ≤ hyp.DwMax := by
  have hg := hyp.Dw_ge (S.W k j) hW1 hW2
  have hl := hyp.Dw_le (S.W k j) hW1 hW2
  unfold dwN
  rw [abs_of_nonneg (le_trans (le_of_lt hyp.DwMin_pos) hg)]
  exact hl

theorem abs_dxDiff_Dnode_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} {EW : ℝ}
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp)
    (hslope : |dxDiff m.dx (S.W k) j| ≤ EW + 1) :
    |dxDiff m.dx (fun i => Dnode pm S.W k i) j|
      ≤ pm.Da / pm.tau * hyp.epsLip * (EW + 1) := by
  have hdx : 0 < m.dx := m.dx_pos
  have hrepr : dxDiff m.dx (fun i => Dnode pm S.W k i) j
      = (pm.Da / pm.tau) *
          ((pm.eps (S.W k (j + 1)) - pm.eps (S.W k j)) / m.dx) := by
    unfold dxDiff Dnode epsN
    field_simp [ne_of_gt hdx]
  have hlip0 := hyp.eps_lip (S.W k j) (S.W k (j + 1)) hW1j hW2j hW1n hW2n
  have hlip : |pm.eps (S.W k (j + 1)) - pm.eps (S.W k j)|
      ≤ hyp.epsLip * |S.W k (j + 1) - S.W k j| := by
    rw [abs_sub_comm (pm.eps (S.W k (j + 1))) (pm.eps (S.W k j)),
      abs_sub_comm (S.W k (j + 1)) (S.W k j)]
    exact hlip0
  have hdiveq : |S.W k (j + 1) - S.W k j| / m.dx
      = |dxDiff m.dx (S.W k) j| := by
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
  have hepsdiv : |(pm.eps (S.W k (j + 1)) - pm.eps (S.W k j)) / m.dx|
      ≤ hyp.epsLip * |dxDiff m.dx (S.W k) j| := by
    rw [abs_div, abs_of_pos hdx]
    calc |pm.eps (S.W k (j + 1)) - pm.eps (S.W k j)| / m.dx
        ≤ (hyp.epsLip * |S.W k (j + 1) - S.W k j|) / m.dx :=
          div_le_div_of_nonneg_right hlip (le_of_lt hdx)
      _ = hyp.epsLip * (|S.W k (j + 1) - S.W k j| / m.dx) := by ring
      _ = hyp.epsLip * |dxDiff m.dx (S.W k) j| := by rw [hdiveq]
  have hc : 0 ≤ pm.Da / pm.tau := div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos)
  rw [hrepr, abs_mul, abs_of_nonneg hc]
  have hb := mul_le_mul_of_nonneg_left hepsdiv hc
  calc (pm.Da / pm.tau) * |(pm.eps (S.W k (j + 1)) - pm.eps (S.W k j)) / m.dx|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip * |dxDiff m.dx (S.W k) j|) := hb
    _ ≤ (pm.Da / pm.tau) * (hyp.epsLip * (EW + 1)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hslope hyp.epsLip_nonneg) hc
    _ = pm.Da / pm.tau * hyp.epsLip * (EW + 1) := by ring

theorem abs_dxDiff_dwN_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    {k j : ℕ} {EW : ℝ}
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp)
    (hslope : |dxDiff m.dx (S.W k) j| ≤ EW + 1) :
    |dxDiff m.dx (fun i => dwN pm S.W k i) j|
      ≤ hyp.DwLip * (EW + 1) := by
  have hdx : 0 < m.dx := m.dx_pos
  have hrepr : dxDiff m.dx (fun i => dwN pm S.W k i) j
      = (pm.Dw (S.W k (j + 1)) - pm.Dw (S.W k j)) / m.dx := by
    unfold dxDiff dwN
    rfl
  have hlip0 := hyp.Dw_lip (S.W k j) (S.W k (j + 1)) hW1j hW2j hW1n hW2n
  have hlip : |pm.Dw (S.W k (j + 1)) - pm.Dw (S.W k j)|
      ≤ hyp.DwLip * |S.W k (j + 1) - S.W k j| := by
    rw [abs_sub_comm (pm.Dw (S.W k (j + 1))) (pm.Dw (S.W k j)),
      abs_sub_comm (S.W k (j + 1)) (S.W k j)]
    exact hlip0
  have hdiveq : |S.W k (j + 1) - S.W k j| / m.dx
      = |dxDiff m.dx (S.W k) j| := by
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
  rw [hrepr, abs_div, abs_of_pos hdx]
  calc |pm.Dw (S.W k (j + 1)) - pm.Dw (S.W k j)| / m.dx
      ≤ (hyp.DwLip * |S.W k (j + 1) - S.W k j|) / m.dx :=
        div_le_div_of_nonneg_right hlip (le_of_lt hdx)
    _ = hyp.DwLip * (|S.W k (j + 1) - S.W k j| / m.dx) := by ring
    _ = hyp.DwLip * |dxDiff m.dx (S.W k) j| := by rw [hdiveq]
    _ ≤ hyp.DwLip * (EW + 1) :=
      mul_le_mul_of_nonneg_left hslope hyp.DwLip_nonneg

theorem abs_epsFace_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp) :
    |epsFace pm S.W k j| ≤ hyp.epsMax := by
  have h1 := abs_epsN_le (m := m) (pm := pm) hyp S k j hW1j hW2j
  have h2 := abs_epsN_le (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n
  have hge1 := hyp.eps_ge (S.W k j) hW1j hW2j
  have hge2 := hyp.eps_ge (S.W k (j + 1)) hW1n hW2n
  have hnn : 0 ≤ epsFace pm S.W k j := by
    unfold epsFace avg
    have h1' : 0 ≤ epsN pm S.W k j := le_trans (le_of_lt hyp.epsMin_pos) hge1
    have h2' : 0 ≤ epsN pm S.W k (j + 1) := le_trans (le_of_lt hyp.epsMin_pos) hge2
    positivity
  unfold epsFace avg
  dsimp only [epsFace, avg] at hnn
  rw [abs_of_nonneg hnn]
  have hx := le_of_lt hyp.epsMin_pos
  have hh1 : epsN pm S.W k j ≤ hyp.epsMax := by
    exact (abs_le.mp h1).2
  have hh2 : epsN pm S.W k (j + 1) ≤ hyp.epsMax := by
    exact (abs_le.mp h2).2
  linarith

theorem abs_Dface_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp) :
    |Dface pm S.W k j| ≤ pm.Da / pm.tau * hyp.epsMax := by
  have h1 := abs_Dnode_le (m := m) (pm := pm) hyp S k j hW1j hW2j
  have h2 := abs_Dnode_le (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n
  unfold Dface avg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |Dnode pm S.W k j + Dnode pm S.W k (j + 1)| / 2
      ≤ (|Dnode pm S.W k j| + |Dnode pm S.W k (j + 1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (pm.Da / pm.tau * hyp.epsMax + pm.Da / pm.tau * hyp.epsMax) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    _ = pm.Da / pm.tau * hyp.epsMax := by ring

theorem abs_dwFace_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp) :
    |dwFace pm S.W k j| ≤ hyp.DwMax := by
  have h1 := abs_dwN_le (m := m) (pm := pm) hyp S k j hW1j hW2j
  have h2 := abs_dwN_le (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n
  unfold dwFace avg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |dwN pm S.W k j + dwN pm S.W k (j + 1)| / 2
      ≤ (|dwN pm S.W k j| + |dwN pm S.W k (j + 1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (hyp.DwMax + hyp.DwMax) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    _ = hyp.DwMax := by ring

theorem abs_Bcoef_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hTs : |dxDiff m.dx (errT ex S k) j| ≤ 1)
    (hCas : |dxDiff m.dx (errCa ex S k) j| ≤ 1)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp) :
    |Bcoef m pm S.T S.Ca S.W k j|
      ≤ hyp.epsMax * (pm.Kx_mu * pm.Rv *
        ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
          + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1))) := by
  have he := abs_epsFace_le (m := m) (pm := pm) hyp S k j hW1j hW2j hW1n hW2n
  have hu := abs_uDisc_le hyp ex S reg hk hj hTs hCas hT1j hT2j hT1n hT2n
    hC1j hC2j hC1n hC2n
  unfold Bcoef
  rw [show -epsFace pm S.W k j * uDisc m pm S.T S.Ca k j
      = -(epsFace pm S.W k j * uDisc m pm S.T S.Ca k j) by ring,
    abs_neg, abs_mul]
  exact mul_le_mul he hu (abs_nonneg _) (le_trans (abs_nonneg _) he)

theorem abs_Acoef_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hTs : |dxDiff m.dx (errT ex S k) j| ≤ 1)
    (hCas : |dxDiff m.dx (errCa ex S k) j| ≤ 1)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp) :
    |Acoef m pm S.T S.Ca S.W S.Cfp k j|
      ≤ pm.Cva * (hyp.epsMax * (pm.Kx_mu * pm.Rv *
        ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
          + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1)))) := by
  have hB := abs_Bcoef_le (m := m) (pm := pm) hyp ex S reg hk hj hTs hCas
    hT1j hT2j hT1n hT2n hC1j hC2j hC1n hC2n hW1j hW2j hW1n hW2n
  have hCva : 0 ≤ pm.Cva := le_of_lt hyp.Cva_pos
  unfold Acoef
  rw [show -epsFace pm S.W k j * uDisc m pm S.T S.Ca k j * pm.Cva
      = -(epsFace pm S.W k j * uDisc m pm S.T S.Ca k j) * pm.Cva by ring,
    abs_mul, abs_neg]
  have hfac : |epsFace pm S.W k j * uDisc m pm S.T S.Ca k j|
      ≤ hyp.epsMax * (pm.Kx_mu * pm.Rv *
        ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
          + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1))) := by
    have he := abs_epsFace_le (m := m) (pm := pm) hyp S k j hW1j hW2j hW1n hW2n
    have hu := abs_uDisc_le hyp ex S reg hk hj hTs hCas hT1j hT2j hT1n hT2n
      hC1j hC2j hC1n hC2n
    rw [abs_mul]
    exact mul_le_mul he hu (abs_nonneg _) (le_trans (abs_nonneg _) he)
  calc |epsFace pm S.W k j * uDisc m pm S.T S.Ca k j| * |pm.Cva|
      ≤ (hyp.epsMax * (pm.Kx_mu * pm.Rv *
        ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
          + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1)))) * pm.Cva :=
        mul_le_mul hfac (by rw [abs_of_nonneg hCva]) (abs_nonneg _)
          (le_trans (abs_nonneg _) hfac)
    _ = pm.Cva * (hyp.epsMax * (pm.Kx_mu * pm.Rv *
        ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
          + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1)))) := by ring

section CoefficientBounds

variable (hyp : H1H2H3 m pm)

theorem epsN_bounds_of_mem (S : FourVarSolution m pm) (k j : ℕ)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    hyp.epsMin ≤ epsN pm S.W k j ∧ hyp.epsMax ≥ epsN pm S.W k j := by
  constructor
  · exact hyp.eps_ge (S.W k j) hW1 hW2
  · exact hyp.eps_le (S.W k j) hW1 hW2

theorem one_sub_epsN_pos (S : FourVarSolution m pm) (k j : ℕ)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    0 < 1 - epsN pm S.W k j := by
  have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).2
  have hle : epsN pm S.W k j ≤ pm.eps0 := hb.trans hyp.epsMax_le_eps0
  linarith [hyp.eps0_lt_one]

theorem one_sub_epsN_ge (S : FourVarSolution m pm) (k j : ℕ)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    1 - epsN pm S.W k j ≤ 1 - hyp.epsMin := by
  have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).1
  linarith

theorem alphaCa_bounds (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp) :
    hyp.alphaCaMin ≤ pm.alphaCa (S.T k j) (S.Ca k j)
      ∧ pm.alphaCa (S.T k j) (S.Ca k j) ≤ hyp.alphaCaMax := by
  constructor
  · exact hyp.alphaCa_ge (S.T k j) (S.Ca k j) hT1 hT2 hC1 hC2
  · exact hyp.alphaCa_le (S.T k j) (S.Ca k j) hT1 hT2 hC1 hC2

theorem alphaT_bounds (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp) :
    hyp.alphaTMin ≤ pm.alphaT (S.T k j) (S.Ca k j)
      ∧ pm.alphaT (S.T k j) (S.Ca k j) ≤ hyp.alphaTMax := by
  constructor
  · exact hyp.alphaT_ge (S.T k j) (S.Ca k j) hT1 hT2 hC1 hC2
  · exact hyp.alphaT_le (S.T k j) (S.Ca k j) hT1 hT2 hC1 hC2

theorem muC_pos (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    0 < muC m pm S k j := by
  have ha := (alphaCa_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).1
  have he := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  unfold muC
  exact div_pos (lt_of_lt_of_le hyp.alphaCaMin_pos ha) he

theorem muT_pos (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hx : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 < muT m pm S k j := by
  have ha := (alphaT_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).1
  have he := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  have hlam := hyp.lam_ge ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  unfold muT
  exact div_pos (lt_of_lt_of_le hyp.alphaTMin_pos ha)
    (mul_pos (lt_of_lt_of_le hyp.lamMin_pos hlam) he)

theorem abs_muC_le (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp) :
    |muC m pm S k j| ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
  have ha := (alphaCa_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).2
  have hd := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  have hdD : 1 - pm.eps0 ≤ 1 - epsN pm S.W k j := by
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).2
    have hle : epsN pm S.W k j ≤ pm.eps0 := hb.trans hyp.epsMax_le_eps0
    linarith
  have hD0 : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hann : 0 ≤ muC m pm S k j := le_of_lt (muC_pos (m := m) (pm := pm) hyp S k j
    hT1 hT2 hC1 hC2 hW1 hW2)
  rw [abs_of_nonneg hann]
  unfold muC
  calc pm.alphaCa (S.T k j) (S.Ca k j) / (1 - epsN pm S.W k j)
      ≤ hyp.alphaCaMax / (1 - epsN pm S.W k j) :=
        div_le_div_of_nonneg_right ha (le_of_lt hd)
    _ ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
      have hmaxnn : 0 ≤ hyp.alphaCaMax :=
        le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
      exact div_le_div_of_nonneg_left hmaxnn hD0 hdD

theorem abs_muT_le (S : FourVarSolution m pm) (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hx : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |muT m pm S k j|
      ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
  have ha := (alphaT_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).2
  have he := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).2
  have hle : epsN pm S.W k j ≤ pm.eps0 := hb.trans hyp.epsMax_le_eps0
  have hdD : 1 - pm.eps0 ≤ 1 - epsN pm S.W k j := by linarith
  have hD0 : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hlam := hyp.lam_ge ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  have hlamle := hyp.lam_le ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  have hminpos : 0 < hyp.lamMin := hyp.lamMin_pos
  have hden1 : 0 < pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
      * (1 - epsN pm S.W k j) := mul_pos (lt_of_lt_of_le hminpos hlam) he
  have hden2 : 0 < hyp.lamMin * (1 - pm.eps0) := mul_pos hminpos hD0
  have hann : 0 ≤ muT m pm S k j := le_of_lt (muT_pos (m := m) (pm := pm) hyp S k j
    hT1 hT2 hC1 hC2 hW1 hW2 hx hxL ht htTe)
  rw [abs_of_nonneg hann]
  unfold muT
  have hmaxnn : 0 ≤ hyp.alphaTMax :=
    le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hdenle : hyp.lamMin * (1 - pm.eps0)
      ≤ pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * (1 - epsN pm S.W k j) :=
    mul_le_mul hlam hdD (le_of_lt hD0) (le_trans (le_of_lt hminpos) hlam)
  calc pm.alphaT (S.T k j) (S.Ca k j)
        / (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
          * (1 - epsN pm S.W k j))
      ≤ hyp.alphaTMax / (pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
          * (1 - epsN pm S.W k j)) :=
        div_le_div_of_nonneg_right ha (le_of_lt hden1)
    _ ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) :=
        div_le_div_of_nonneg_left hmaxnn hden2 hdenle

theorem abs_muC_sub_le (S : FourVarSolution m pm) (k j : ℕ)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp) :
    |muC m pm S k j - muC m pm S k (j + 1)|
      ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)|
            / (1 - pm.eps0) ^ 2 := by
  let d : ℝ := 1 - epsN pm S.W k j
  let e : ℝ := 1 - epsN pm S.W k (j + 1)
  let a : ℝ := pm.alphaCa (S.T k j) (S.Ca k j)
  let b : ℝ := pm.alphaCa (S.T k (j + 1)) (S.Ca k (j + 1))
  let D0 : ℝ := 1 - pm.eps0
  have hD0 : 0 < D0 := sub_pos.mpr hyp.eps0_lt_one
  have hd : 0 < d := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1j hW2j
  have he : 0 < e := one_sub_epsN_pos (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n
  have hdD : D0 ≤ d := by
    dsimp only [d, D0]
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1j hW2j).2
    have hle : epsN pm S.W k j ≤ pm.eps0 := hb.trans hyp.epsMax_le_eps0
    linarith
  have heD : D0 ≤ e := by
    dsimp only [e, D0]
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n).2
    have hle : epsN pm S.W k (j + 1) ≤ pm.eps0 := hb.trans hyp.epsMax_le_eps0
    linarith
  have ha := alphaCa_bounds (m := m) (pm := pm) hyp S k j hT1j hT2j hC1j hC2j
  have hb := alphaCa_bounds (m := m) (pm := pm) hyp S k (j + 1) hT1n hT2n hC1n hC2n
  have hann : 0 ≤ a := le_trans (le_of_lt hyp.alphaCaMin_pos) ha.1
  have hbnn : 0 ≤ b := le_trans (le_of_lt hyp.alphaCaMin_pos) hb.1
  have habs : |b| ≤ hyp.alphaCaMax := by
    rw [abs_of_nonneg hbnn]
    exact hb.2
  have hlipal := hyp.alphaCa_lip (S.T k j) (S.Ca k j)
    (S.T k (j + 1)) (S.Ca k (j + 1)) hT1j hT2j hC1j hC2j hT1n hT2n hC1n hC2n
  have hlip : |a - b| ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
      + |S.Ca k j - S.Ca k (j + 1)|) := by
    simpa [a, b] using hlipal
  have hlipW0 := hyp.eps_lip (S.W k j) (S.W k (j + 1)) hW1j hW2j hW1n hW2n
  have hlipW : |pm.eps (S.W k j) - pm.eps (S.W k (j + 1))|
      ≤ hyp.epsLip * |S.W k j - S.W k (j + 1)| := hlipW0
  have hid : muC m pm S k j - muC m pm S k (j + 1)
      = (a - b) / d + b * (1 / d - 1 / e) := by
    unfold muC
    dsimp only [a, b, d, e, epsN]
    field_simp [ne_of_gt hd, ne_of_gt he]
    ring
  have hd1 : 1 / d ≤ 1 / D0 := one_div_le_one_div_of_le hD0 hdD
  have hde : 1 / d - 1 / e = (e - d) / (d * e) := by
    field_simp [ne_of_gt hd, ne_of_gt he]
  have hpart1 : |(a - b) / d| ≤
      hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
        + |S.Ca k j - S.Ca k (j + 1)|) / D0 := by
    rw [abs_div, abs_of_pos hd]
    have hB : 0 ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
        + |S.Ca k j - S.Ca k (j + 1)|) :=
      mul_nonneg hyp.Cg3_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hm := mul_le_mul hlip hd1 (le_of_lt (one_div_pos.mpr hd)) hB
    calc |a - b| / d = |a - b| * (1 / d) := by ring
      _ ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) * (1 / D0) := hm
      _ = hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) / D0 := by ring
  have hpart2 : |b * (1 / d - 1 / e)|
      ≤ hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| / D0 ^ 2 := by
    rw [abs_mul, hde, abs_div, abs_of_pos (mul_pos hd he)]
    have hden : D0 ^ 2 ≤ d * e := by
      have hm := mul_le_mul hdD heD (le_of_lt hD0) (le_trans (le_of_lt hD0) hdD)
      nlinarith [hm]
    have hdenpos : 0 < D0 ^ 2 := sq_pos_of_ne_zero (ne_of_gt hD0)
    have h1 : |b| * |e - d| / (d * e) ≤ |b| * |e - d| / D0 ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg b) (abs_nonneg (e - d)))
        hdenpos hden
    have hed : |e - d| = |pm.eps (S.W k j) - pm.eps (S.W k (j + 1))| := by
      congr 1
      dsimp only [e, d, epsN]
      ring
    have hle2 : |b| * |e - d| / D0 ^ 2
        ≤ hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| / D0 ^ 2 := by
      rw [hed]
      have hstep1 := mul_le_mul_of_nonneg_left hlipW (abs_nonneg b)
      have hstep2 := mul_le_mul_of_nonneg_right habs
        (mul_nonneg hyp.epsLip_nonneg (abs_nonneg (S.W k j - S.W k (j + 1))))
      have hstep2' : |b| * (hyp.epsLip * |S.W k j - S.W k (j + 1)|)
          ≤ hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| := by
        simpa [mul_assoc] using hstep2
      exact div_le_div_of_nonneg_right (hstep1.trans hstep2') (le_of_lt hdenpos)
    calc |b| * (|e - d| / (d * e))
        = |b| * |e - d| / (d * e) := by ring
      _ ≤ |b| * |e - d| / D0 ^ 2 := h1
      _ ≤ hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| / D0 ^ 2 := hle2
  have hsum := add_le_add hpart1 hpart2
  calc |muC m pm S k j - muC m pm S k (j + 1)|
      = |(a - b) / d + b * (1 / d - 1 / e)| := by rw [hid]
    _ ≤ |(a - b) / d| + |b * (1 / d - 1 / e)| := abs_add_le _ _
    _ ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
          + |S.Ca k j - S.Ca k (j + 1)|) / D0
        + hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| / D0 ^ 2 := hsum
    _ = hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
          + |S.Ca k j - S.Ca k (j + 1)|) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * |S.W k j - S.W k (j + 1)|
            / (1 - pm.eps0) ^ 2 := by rfl

/-- Difference-quotient bound for the vapor chemical-potential weight. -/
theorem abs_dxDiff_muC_le (S : FourVarSolution m pm) (k j : ℕ)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp)
    (hST : |dxDiff m.dx (S.T k) j| ≤ ET + 1)
    (hSCa : |dxDiff m.dx (S.Ca k) j| ≤ ECa + 1)
    (hSW : |dxDiff m.dx (S.W k) j| ≤ EW + 1) :
    |dxDiff m.dx (fun i => muC m pm S k i) j|
      ≤ hyp.Cg3 * ((ET + 1) + (ECa + 1)) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * (EW + 1) / (1 - pm.eps0) ^ 2 := by
  have hdx : 0 < m.dx := m.dx_pos
  have hsub := abs_muC_sub_le (m := m) (pm := pm) hyp S k j
    hT1j hT2j hC1j hC2j hW1j hW2j hT1n hT2n hC1n hC2n hW1n hW2n
  have hdiffT : |S.T k j - S.T k (j + 1)| = m.dx * |dxDiff m.dx (S.T k) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  have hdiffCa : |S.Ca k j - S.Ca k (j + 1)|
      = m.dx * |dxDiff m.dx (S.Ca k) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  have hdiffW : |S.W k j - S.W k (j + 1)|
      = m.dx * |dxDiff m.dx (S.W k) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  rw [hdiffT, hdiffCa, hdiffW] at hsub
  have hTs : |dxDiff m.dx (S.T k) j| ≤ ET + 1 := hST
  have hCas : |dxDiff m.dx (S.Ca k) j| ≤ ECa + 1 := hSCa
  have hWs : |dxDiff m.dx (S.W k) j| ≤ EW + 1 := hSW
  have hD0 : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hsumdiff : m.dx * |dxDiff m.dx (S.T k) j|
      + m.dx * |dxDiff m.dx (S.Ca k) j|
      ≤ m.dx * ((ET + 1) + (ECa + 1)) := by
    calc m.dx * |dxDiff m.dx (S.T k) j| + m.dx * |dxDiff m.dx (S.Ca k) j|
        = m.dx * (|dxDiff m.dx (S.T k) j| + |dxDiff m.dx (S.Ca k) j|) := by ring
      _ ≤ m.dx * ((ET + 1) + (ECa + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hTs hCas) (le_of_lt hdx)
  have hpartT : hyp.Cg3 * (m.dx * |dxDiff m.dx (S.T k) j|
        + m.dx * |dxDiff m.dx (S.Ca k) j|) / (1 - pm.eps0)
      ≤ hyp.Cg3 * (m.dx * ((ET + 1) + (ECa + 1))) / (1 - pm.eps0) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumdiff hyp.Cg3_nonneg) (le_of_lt hD0)
  have hpartW : hyp.alphaCaMax * hyp.epsLip
        * (m.dx * |dxDiff m.dx (S.W k) j|) / (1 - pm.eps0) ^ 2
      ≤ hyp.alphaCaMax * hyp.epsLip * (m.dx * (EW + 1))
          / (1 - pm.eps0) ^ 2 := by
    have hmaxnn : 0 ≤ hyp.alphaCaMax :=
      le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    have hcoef : 0 ≤ hyp.alphaCaMax * hyp.epsLip :=
      mul_nonneg hmaxnn hyp.epsLip_nonneg
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWs (le_of_lt hdx)) hcoef)
      (sq_nonneg (1 - pm.eps0))
  have hbound := hsub.trans (add_le_add hpartT hpartW)
  have hdived := div_le_div_of_nonneg_right hbound (le_of_lt hdx)
  have hleft : |muC m pm S k j - muC m pm S k (j + 1)| / m.dx
      = |dxDiff m.dx (fun i => muC m pm S k i) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
  rw [hleft] at hdived
  have hright : (hyp.Cg3 * (m.dx * ((ET + 1) + (ECa + 1))) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * (m.dx * (EW + 1)) / (1 - pm.eps0) ^ 2)
        / m.dx
      = hyp.Cg3 * ((ET + 1) + (ECa + 1)) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * (EW + 1) / (1 - pm.eps0) ^ 2 := by
    field_simp [ne_of_gt hdx, ne_of_gt hD0]
  rwa [hright] at hdived

end CoefficientBounds

/-- Algebraic comparison of two quotients with positive denominators. -/
theorem abs_div_sub_div_le {a b c f : ℝ} (hc : 0 < c) (hf : 0 < f) :
    |a / c - b / f| ≤ |a - b| / c + |b| * |f - c| / (c * f) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hf0 : f ≠ 0 := ne_of_gt hf
  have hid : a / c - b / f = (a - b) / c + b * ((f - c) / (c * f)) := by
    field_simp [hc0, hf0]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_div, abs_of_pos hc, abs_mul, abs_div, abs_of_pos (mul_pos hc hf)]
  ring_nf

end E2E
end FVMNew
