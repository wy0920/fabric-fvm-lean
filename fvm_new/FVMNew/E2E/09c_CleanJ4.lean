import FVMNew.E2E.«09b_CleanJ2weight»

set_option maxHeartbeats 1000000

/-!
# Clean `J4` identities and `C²` quotient interface

The audited `J4` estimate differentiated a triangle-inequality bound on
`DeltaDface` / `DeltaDwFace` and thereby introduced `1 / dx²` after Young
absorption.  Here the finite-difference identities are taken *before* any
absolute-value bound:

* `divX (DeltaDface) = ((Da / tau) * epsSlope) * DeltaX (errW k)` (uses the
  affine porosity law);
* `divX (DeltaDwFace) = DeltaX (dwN(S.W k) - dwN(ex.Wex k))` (uses linearity
  of face averaging);
* the edge difference quotient of the latter is controlled by
  `c2_diff_quotient` with a local `C²` data package.

The local `DwC2Local` package is the explicit analytic hypothesis layer, in
the same spirit as the existing `FVMNew.c2_diff_quotient` kernel.  It keeps
the error-dependent bound `d0` explicit; treating `d0` as a mesh-independent
constant would leave a non-vanishing constant and is not claimed here.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Affine porosity difference across the numerical and exact water contents. -/
theorem epsN_sub_ex_eq (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {i : ℕ} (hi : i ≤ m.M) :
    epsN pm S.W k i - epsN pm ex.Wex k i = hyp.epsSlope * errW ex S k i := by
  have hex := hrange.W_mem k hk i hi
  have haff := hyp.eps_affine (S.W k i) (ex.Wex k i)
    (hbox.W_low i hi) (hbox.W_high i hi)
    (by linarith [hex.1, hyp.delta_pos])
    (by linarith [hex.2, hyp.delta_pos])
  unfold epsN errW
  nlinarith [haff]

/-- Nodal diffusivity difference is an affine multiple of `errW`. -/
theorem Dnode_sub_ex_eq (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {i : ℕ} (hi : i ≤ m.M) :
    Dnode pm S.W k i - Dnode pm ex.Wex k i
      = (pm.Da / pm.tau) * hyp.epsSlope * errW ex S k i := by
  unfold Dnode
  have he := epsN_sub_ex_eq hyp ex S hrange hk hbox hi
  calc pm.Da * epsN pm S.W k i / pm.tau - pm.Da * epsN pm ex.Wex k i / pm.tau
      = (pm.Da / pm.tau) * (epsN pm S.W k i - epsN pm ex.Wex k i) := by ring
    _ = (pm.Da / pm.tau) * hyp.epsSlope * errW ex S k i := by rw [he]; ring

/-- Exact face representation of `DeltaDface` under the affine porosity law. -/
theorem DeltaDface_eq_avg_errW (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {j : ℕ} (hj : j < m.M) :
    DeltaDface m pm ex S k j
      = (pm.Da / pm.tau) * hyp.epsSlope * avg (errW ex S k) j := by
  have hEq : DeltaDface m pm ex S k j
      = avg (fun i => Dnode pm S.W k i - Dnode pm ex.Wex k i) j := by
    unfold DeltaDface DfaceEx Dface avg
    ring
  rw [hEq]
  have h0 := Dnode_sub_ex_eq hyp ex S hrange hk hbox
    (i := j) (le_of_lt hj)
  have h1 := Dnode_sub_ex_eq hyp ex S hrange hk hbox
    (i := j + 1) (Nat.succ_le_of_lt hj)
  unfold avg
  dsimp only
  rw [h0, h1]
  ring

/-- **No `1 / dx²` identity**: the divergence of `DeltaDface` is a centered
difference of the water-content error, times the fixed slope constant. -/
theorem divX_DeltaDface_eq_DeltaX_errW (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (m.M - 1)) :
    divX m.dx (fun i => DeltaDface m pm ex S k i) j
      = (pm.Da / pm.tau) * hyp.epsSlope * DeltaX m.dx (errW ex S k) j := by
  have hjlo : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjhi : j ≤ m.M - 1 := (Finset.mem_Icc.mp hj).2
  have hjM : j < m.M := by omega
  have hjm : j - 1 < m.M := by omega
  have h0 := DeltaDface_eq_avg_errW hyp ex S hrange hk hbox hjM
  have h1 := DeltaDface_eq_avg_errW hyp ex S hrange hk hbox hjm
  unfold divX DeltaX
  dsimp only
  rw [h0, h1]
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hjlo
  unfold avg
  rw [hsub]
  field_simp [ne_of_gt m.dx_pos]
  ring

/-- `DeltaDwFace` is the face average of the nodal `Dw` errors. -/
theorem DeltaDwFace_eq_avg (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k j : ℕ) :
    DeltaDwFace m pm ex S k j
      = avg (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) j := by
  unfold DeltaDwFace dwFaceEx dwFace avg
  ring

/-- **No `1 / dx²` identity**: differentiating the averaged `Dw` error is the
centered difference of the nodal `Dw` error. -/
theorem divX_DeltaDwFace_eq_DeltaX (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) {k j : ℕ}
    (hj : j ∈ Finset.Icc 1 (m.M - 1)) :
    divX m.dx (fun i => DeltaDwFace m pm ex S k i) j
      = DeltaX m.dx (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) j := by
  have hjlo : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  unfold divX DeltaX
  dsimp only
  rw [DeltaDwFace_eq_avg m pm ex S k j, DeltaDwFace_eq_avg m pm ex S k (j - 1)]
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hjlo
  unfold avg
  rw [hsub]
  field_simp [ne_of_gt m.dx_pos]
  ring

/-- Local `C²` data for the nodal `Dw` coefficient difference at layer `k`.

The fields `P2 i`, `DP i` are the mean derivative and derivative-difference
terms in the decomposition used by `c2_diff_quotient`; `d0` is an explicit
error-dependent majorant of `|errW k|`. -/
structure DwC2Local (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) where
  M1 : ℝ
  M2 : ℝ
  d0 : ℝ
  M1_nonneg : 0 ≤ M1
  M2_nonneg : 0 ≤ M2
  d0_nonneg : 0 ≤ d0
  err_bound : ∀ i ≤ m.M, |errW ex S k i| ≤ d0
  P2 : ℕ → ℝ
  DP : ℕ → ℝ
  P2_bound : ∀ i < m.M, |P2 i| ≤ M1
  DP_bound : ∀ i < m.M, |DP i| ≤ M2 *
    (|S.W k (i + 1) - S.W k i|
      + |(S.W k (i + 1) - ex.Wex k (i + 1)) - (S.W k i - ex.Wex k i)|)
  decomp : ∀ i < m.M,
    (dwN pm S.W k (i + 1) - dwN pm ex.Wex k (i + 1))
      - (dwN pm S.W k i - dwN pm ex.Wex k i)
    = P2 i * ((S.W k (i + 1) - ex.Wex k (i + 1)) - (S.W k i - ex.Wex k i))
      + DP i * (S.W k i - ex.Wex k i)

/-- Edge quotient of the nodal `Dw` error, proved from the local `C²` package
by the existing algebraic kernel `c2_diff_quotient`. -/
theorem DwC2Local.dxDiffY_bound {hyp : H1H2H3 m pm}
    {ex : ExactSolutionData m pm} {S : FourVarSolution m pm} {k : ℕ}
    (data : DwC2Local m pm hyp ex S k) {i : ℕ} (hi : i < m.M) :
    |dxDiff m.dx (fun j => dwN pm S.W k j - dwN pm ex.Wex k j) i|
      ≤ (data.M1 + data.M2 * data.d0) * |dxDiff m.dx (errW ex S k) i|
        + data.M2 * |dxDiff m.dx (S.W k) i| * data.d0 := by
  let Y : ℕ → ℝ := fun j => dwN pm S.W k j - dwN pm ex.Wex k j
  have hd0 : |S.W k i - ex.Wex k i| ≤ data.d0 := by
    have hneg : S.W k i - ex.Wex k i = -errW ex S k i := by
      unfold errW
      ring
    rw [hneg, abs_neg]
    exact data.err_bound i (le_of_lt hi)
  have h := c2_diff_quotient (h := m.dx) (M1 := data.M1) (M2 := data.M2)
    (d0 := data.d0)
    (A1 := S.W k i) (A2 := S.W k (i + 1))
    (B1 := ex.Wex k i) (B2 := ex.Wex k (i + 1))
    (P2 := data.P2 i) (DP := data.DP i)
    (Y2 := Y (i + 1)) (Y1 := Y i)
    m.dx_pos data.M2_nonneg (data.P2_bound i hi) (data.DP_bound i hi) hd0
    (data.decomp i hi)
  have hY : (Y (i + 1) - Y i) / m.dx
      = dxDiff m.dx Y i := by
    unfold dxDiff
    rfl
  have hE : ((S.W k (i + 1) - ex.Wex k (i + 1))
        - (S.W k i - ex.Wex k i)) / m.dx
      = -dxDiff m.dx (errW ex S k) i := by
    unfold dxDiff errW
    ring
  have hS : (S.W k (i + 1) - S.W k i) / m.dx
      = dxDiff m.dx (S.W k) i := rfl
  rw [hY, hE, abs_neg, hS] at h
  simpa only [Y] using h

/-- Centered exact vapor gradient is bounded by `reg.ECa`. -/
theorem abs_DeltaX_ex_Ca_le (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k + 1 ≤ m.N) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < m.M) :
    |DeltaX m.dx (ex.Caex (k + 1)) j| ≤ reg.ECa := by
  have h := abs_DeltaX_le m (ex.Caex (k + 1)) hj1
  have h0 := reg.Ca_slope (k + 1) hk j hjM
  have h1 := reg.Ca_slope (k + 1) hk (j - 1) (by omega)
  linarith

/-- Centered exact water gradient is bounded by `reg.EW`. -/
theorem abs_DeltaX_ex_W_le (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k + 1 ≤ m.N) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < m.M) :
    |DeltaX m.dx (ex.Wex (k + 1)) j| ≤ reg.EW := by
  have h := abs_DeltaX_le m (ex.Wex (k + 1)) hj1
  have h0 := reg.W_slope (k + 1) hk j hjM
  have h1 := reg.W_slope (k + 1) hk (j - 1) (by omega)
  linarith

/-- Sum of squared absolute edge averages is controlled by the edge-difference
squared sum, with no boundary slope loss. -/
theorem sum_absEdgeAvg_sq_le_grad (m : MeshSpec) (E : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (m.M - 1),
        ((|E j| + |E (j - 1)|) / 2) ^ 2)
      ≤ ∑ i ∈ Finset.range m.M, E i ^ 2 := by
  have hpt : ∀ j ∈ Finset.Icc 1 (m.M - 1),
      ((|E j| + |E (j - 1)|) / 2) ^ 2 ≤ (E j ^ 2 + E (j - 1) ^ 2) / 2 :=
    fun j _ => sq_half_sum_abs_le (E j) (E (j - 1))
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
  have hsplit : (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (E j ^ 2 + E (j - 1) ^ 2) / 2)
      = (1 / 2 : ℝ) * ((∑ j ∈ Finset.Icc 1 (m.M - 1), E j ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), E (j - 1) ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring
  rw [hsplit] at hs
  linarith [hs, hsum1, hsum2]

/-- The `dx`-weighted squared values on interior nodes are controlled by the
trapezoidal `L²` norm squared. -/
theorem dx_sum_Icc_sq_le_normL2Sq (m : MeshSpec) (v : Grid) :
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), v j ^ 2) ≤ normL2Sq m v := by
  have hsub : Finset.Icc 1 (m.M - 1) ⊆ Finset.range (m.M + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  have hinner : (∑ j ∈ Finset.Icc 1 (m.M - 1), v j ^ 2)
      ≤ ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * v j ^ 2 := by
    calc (∑ j ∈ Finset.Icc 1 (m.M - 1), v j ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j * v j ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hjI := Finset.mem_Icc.mp hj
          have hw : FVM.trapW m.M j = 1 := by
            unfold FVM.trapW
            rw [if_neg]
            omega
          rw [hw, one_mul]
      _ ≤ ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * v j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i _ _ => mul_nonneg (FVM.trapW_nonneg m.M i) (sq_nonneg (v i)))
  have hs := mul_le_mul_of_nonneg_left hinner (le_of_lt m.dx_pos)
  unfold normL2Sq FVM.ip
  simpa only [pow_two, mul_assoc] using hs

/-- The number of interior nodes times `dx` is at most `L`. -/
theorem dx_card_Icc_le_L (m : MeshSpec) :
    m.dx * ((Finset.Icc 1 (m.M - 1)).card : ℝ) ≤ m.L := by
  have hsub : Finset.Icc 1 (m.M - 1) ⊆ Finset.range m.M := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  have hc : (Finset.Icc 1 (m.M - 1)).card ≤ m.M := by
    have := Finset.card_le_card hsub
    simpa using this
  have hcR : ((Finset.Icc 1 (m.M - 1)).card : ℝ) ≤ (m.M : ℝ) := by exact_mod_cast hc
  have hdx := mul_le_mul_of_nonneg_left hcR (le_of_lt m.dx_pos)
  rw [mul_comm m.dx (m.M : ℝ), mesh_dx_mul_M] at hdx
  exact hdx

/-- **Clean raw `J4diff` bound.**  The divergence is first differentiated via
the identities `divX_DeltaDface_eq_DeltaX_errW` and
`divX_DeltaDwFace_eq_DeltaX`; the resulting bound contains only centered
differences and edge difference quotients, never `1 / dx` or `1 / dx²`.

The `d0` supplied by `data : DwC2Local` must remain error-dependent in later
absorption; no mesh-independent `O(1)` remainder is asserted here. -/
theorem abs_J4diff_le_clean_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (data : DwC2Local m pm hyp ex S k) :
    |J4diff m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
          ((pm.Da / pm.tau) * hyp.epsSlope * reg.ECa
              * (hyp.alphaCaMax / (1 - pm.eps0))
              * |DeltaX m.dx (errW ex S k) j| * |dtErrCa m ex S k j|
            + reg.EW * (data.M1 + data.M2 * data.d0)
                * ((|dxDiff m.dx (errW ex S k) j|
                    + |dxDiff m.dx (errW ex S k) (j - 1)|) / 2)
                * |dtErrW m ex S k j|
            + reg.EW * (data.M2 * data.d0 * (reg.EW + 1))
                * |dtErrW m ex S k j|)) := by
  have hk0 : k ≤ m.N := by omega
  have hk1 : k + 1 ≤ m.N := by omega
  have hdiff : |J4diff m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (|divX m.dx (fun i => DeltaDface m pm ex S k i) j|
              * |DeltaX m.dx (ex.Caex (k + 1)) j|
              * |muC m pm S k j * dtErrCa m ex S k j|
            + |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
              * |DeltaX m.dx (ex.Wex (k + 1)) j|
              * |dtErrW m ex S k j|)) := by
    unfold J4diff
    rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, mul_assoc]
    rfl
  refine hdiff.trans ?_
  apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
  apply Finset.sum_le_sum
  intro j hjIcc
  have hjlo : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
  have hjhi : j ≤ m.M - 1 := (Finset.mem_Icc.mp hjIcc).2
  have hjM : j < m.M := by omega
  have hjm : j - 1 < m.M := by omega
  have hjl : j - 1 ≤ m.M := by omega
  -- Vapor divergence: affine porosity identity.
  have hD_eq := divX_DeltaDface_eq_DeltaX_errW hyp ex S hrange hk0 hbox hjIcc
  have hcD : 0 ≤ (pm.Da / pm.tau) * hyp.epsSlope :=
    mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le) hyp.epsSlope_nonneg
  have hD_abs : |divX m.dx (fun i => DeltaDface m pm ex S k i) j|
      ≤ ((pm.Da / pm.tau) * hyp.epsSlope) * |DeltaX m.dx (errW ex S k) j| := by
    rw [hD_eq, abs_mul, abs_of_nonneg hcD]
  have hXCa := abs_DeltaX_ex_Ca_le m pm ex reg hk1 hjlo hjM
  have haC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
      (sub_nonneg.mpr hyp.eps0_lt_one.le)
  have hmuCa := abs_muC_le (m := m) (pm := pm) hyp S k j
    (hbox.T_low j (le_of_lt hjM)) (hbox.T_high j (le_of_lt hjM))
    (hbox.Ca_low j (le_of_lt hjM)) (hbox.Ca_high j (le_of_lt hjM))
    (hbox.W_low j (le_of_lt hjM)) (hbox.W_high j (le_of_lt hjM))
  have hmuCa' : |muC m pm S k j * dtErrCa m ex S k j|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * |dtErrCa m ex S k j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hmuCa (abs_nonneg _)
  have hca1 : |divX m.dx (fun i => DeltaDface m pm ex S k i) j|
        * |DeltaX m.dx (ex.Caex (k + 1)) j|
      ≤ (((pm.Da / pm.tau) * hyp.epsSlope) * |DeltaX m.dx (errW ex S k) j|)
          * reg.ECa :=
    mul_le_mul hD_abs hXCa (abs_nonneg _) (mul_nonneg hcD (abs_nonneg _))
  have hca2 : |divX m.dx (fun i => DeltaDface m pm ex S k i) j|
        * |DeltaX m.dx (ex.Caex (k + 1)) j|
        * |muC m pm S k j * dtErrCa m ex S k j|
      ≤ ((((pm.Da / pm.tau) * hyp.epsSlope) * |DeltaX m.dx (errW ex S k) j|)
            * reg.ECa)
          * ((hyp.alphaCaMax / (1 - pm.eps0)) * |dtErrCa m ex S k j|) :=
    mul_le_mul hca1 hmuCa' (abs_nonneg _)
      (mul_nonneg (mul_nonneg hcD (abs_nonneg _)) reg.ECa_nonneg)
  -- Water divergence: C2 edge quotient, then average of two adjacent edges.
  have hYj := data.dxDiffY_bound hjM
  have hYjm := data.dxDiffY_bound hjm
  let C1 : ℝ := data.M1 + data.M2 * data.d0
  have hC1 : 0 ≤ C1 := by
    dsimp only [C1]
    linarith [data.M1_nonneg,
      mul_nonneg data.M2_nonneg data.d0_nonneg]
  have hYj' : |dxDiff m.dx (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) j|
      ≤ C1 * |dxDiff m.dx (errW ex S k) j|
        + data.M2 * |dxDiff m.dx (S.W k) j| * data.d0 := by
    simpa only [C1] using hYj
  have hYjm' : |dxDiff m.dx (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) (j - 1)|
      ≤ C1 * |dxDiff m.dx (errW ex S k) (j - 1)|
        + data.M2 * |dxDiff m.dx (S.W k) (j - 1)| * data.d0 := by
    simpa only [C1] using hYjm
  have hSle_j : |dxDiff m.dx (S.W k) j| ≤ reg.EW + 1 :=
    abs_dxDiff_S_W_le ex S reg hk0 hjM
      (abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hjM)
  have hSle_jm : |dxDiff m.dx (S.W k) (j - 1)| ≤ reg.EW + 1 :=
    abs_dxDiff_S_W_le ex S reg hk0 hjm
      (abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hjm)
  have hDeltaY : |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
      ≤ C1 * ((|dxDiff m.dx (errW ex S k) j|
            + |dxDiff m.dx (errW ex S k) (j - 1)|) / 2)
        + data.M2 * data.d0 * (reg.EW + 1) := by
    rw [divX_DeltaDwFace_eq_DeltaX m pm ex S (k := k) hjIcc]
    have hXavg := abs_DeltaX_le m
      (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) hjlo
    have hsum := add_le_add hYj' hYjm'
    have hsum2 : (|dxDiff m.dx (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) j|
          + |dxDiff m.dx (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) (j - 1)|) / 2
        ≤ C1 * ((|dxDiff m.dx (errW ex S k) j|
              + |dxDiff m.dx (errW ex S k) (j - 1)|) / 2)
          + data.M2 * data.d0 * (reg.EW + 1) := by
      have hSavg : (|dxDiff m.dx (S.W k) j| + |dxDiff m.dx (S.W k) (j - 1)|) / 2
          ≤ reg.EW + 1 := by linarith
      have hM2 : 0 ≤ data.M2 * data.d0 := mul_nonneg data.M2_nonneg data.d0_nonneg
      have := mul_le_mul_of_nonneg_left hSavg hM2
      nlinarith [hsum, hXavg, hM2, this]
    exact hXavg.trans hsum2
  have hXW := abs_DeltaX_ex_W_le m pm ex reg hk1 hjlo hjM
  have hw1 : |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
        * |DeltaX m.dx (ex.Wex (k + 1)) j|
      ≤ (C1 * ((|dxDiff m.dx (errW ex S k) j|
            + |dxDiff m.dx (errW ex S k) (j - 1)|) / 2)
          + data.M2 * data.d0 * (reg.EW + 1)) * reg.EW :=
    mul_le_mul hDeltaY hXW (abs_nonneg _)
      (add_nonneg (mul_nonneg hC1 (by positivity))
        (mul_nonneg (mul_nonneg data.M2_nonneg data.d0_nonneg)
          (by linarith [reg.EW_nonneg])))
  have hw2 : |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
        * |DeltaX m.dx (ex.Wex (k + 1)) j| * |dtErrW m ex S k j|
      ≤ ((C1 * ((|dxDiff m.dx (errW ex S k) j|
            + |dxDiff m.dx (errW ex S k) (j - 1)|) / 2)
          + data.M2 * data.d0 * (reg.EW + 1)) * reg.EW)
        * |dtErrW m ex S k j| :=
    mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
  have hsum := add_le_add hca2 hw2
  refine hsum.trans (le_of_eq ?_)
  dsimp only [C1]
  ring

end E2E
end FVMNew
