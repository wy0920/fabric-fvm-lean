import FVMNew.E2E.«09a_CleanJ3»

set_option maxHeartbeats 1000000

/-!
# Clean `J2weight` estimate (audit rewrite)

The audited estimate bounded the future-layer gradient
`dxDiff (errT (k+1))` by `1` using `MainH1Bound (k+1)`, and then paid for
the missing gradient with `sqrt (2 / dx)`.  This file keeps the future
gradient explicitly and absorbs it into the layer-`k` weighted energy
`HmacroNext`, using only `MainH1Bound ... k`.  No negative power of `dx` or
`dt` occurs in the resulting bound.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Squared face average of a grid is bounded by the adjacent nodal squares. -/
theorem sq_avg_le (v : Grid) (j : ℕ) :
    (avg v j) ^ 2 ≤ (v j ^ 2 + v (j + 1) ^ 2) / 2 := by
  have h := abs_avg_le v j
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  calc (avg v j) ^ 2 = |avg v j| ^ 2 := (sq_abs _).symm
    _ ≤ ((|v j| + |v (j + 1)|) / 2) ^ 2 := hsq
    _ ≤ (v j ^ 2 + v (j + 1) ^ 2) / 2 :=
      sq_half_sum_abs_le (v j) (v (j + 1))

/-- Raw temperature term of `J2weight`, with the future gradient retained. -/
theorem abs_J2weight_T_term_le_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    |keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j
          * dxDiff m.dx (fun i => muT m pm S k i) j)|
      ≤ slopeEc m pm hyp ex reg *
          (keFace m pm S.W S.Cfp k j
            * |dxDiff m.dx (errT ex S (k + 1)) j|
            * |avg (dtErrT m ex S k) j|) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hke_pos : 0 < keFace m pm S.W S.Cfp k j :=
    lt_of_lt_of_le hyp.KeMin_pos (keFace_ge_KeMin hyp S k hbox hj)
  have hμ := abs_dxDiff_muT_le_slopeEc hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe hj
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hke_pos]
  have h1 : |avg (dtErrT m ex S k) j|
      * |dxDiff m.dx (fun i => muT m pm S k i) j|
      ≤ |avg (dtErrT m ex S k) j| * slopeEc m pm hyp ex reg :=
    mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
  have h2 : keFace m pm S.W S.Cfp k j
        * |dxDiff m.dx (errT ex S (k + 1)) j|
        * (|avg (dtErrT m ex S k) j|
          * |dxDiff m.dx (fun i => muT m pm S k i) j|)
      ≤ keFace m pm S.W S.Cfp k j
        * |dxDiff m.dx (errT ex S (k + 1)) j|
        * (|avg (dtErrT m ex S k) j| * slopeEc m pm hyp ex reg) :=
    mul_le_mul_of_nonneg_left h1
      (mul_nonneg hke_pos.le (abs_nonneg _))
  exact h2.trans (le_of_eq (by ring))

/-- Raw vapor term of `J2weight`, with the future gradient retained. -/
theorem abs_J2weight_C_term_le_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    |Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j
          * dxDiff m.dx (fun i => muC m pm S k i) j)|
      ≤ slopeEc m pm hyp ex reg *
          (Dface pm S.W k j
            * |dxDiff m.dx (errCa ex S (k + 1)) j|
            * |avg (dtErrCa m ex S k) j|) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hDmin_pos : 0 < pm.Da * hyp.epsMin / pm.tau :=
    div_pos (mul_pos hyp.Da_pos hyp.epsMin_pos) hyp.tau_pos
  have hD_pos : 0 < Dface pm S.W k j :=
    lt_of_lt_of_le hDmin_pos (Dface_ge_Da_epsMin_tau hyp S k hbox hj)
  have hμ := abs_dxDiff_muC_le_slopeEc hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe hj
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hD_pos]
  have h1 : |avg (dtErrCa m ex S k) j|
      * |dxDiff m.dx (fun i => muC m pm S k i) j|
      ≤ |avg (dtErrCa m ex S k) j| * slopeEc m pm hyp ex reg :=
    mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
  have h2 : Dface pm S.W k j
        * |dxDiff m.dx (errCa ex S (k + 1)) j|
        * (|avg (dtErrCa m ex S k) j|
          * |dxDiff m.dx (fun i => muC m pm S k i) j|)
      ≤ Dface pm S.W k j
        * |dxDiff m.dx (errCa ex S (k + 1)) j|
        * (|avg (dtErrCa m ex S k) j| * slopeEc m pm hyp ex reg) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hD_pos.le (abs_nonneg _))
  exact h2.trans (le_of_eq (by ring))

/-- Raw `J2weight` bound using only the layer-`k` slope bounds. -/
theorem abs_J2weight_le_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) :
    |J2weight m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          (∑ j ∈ Finset.range m.M,
              keFace m pm S.W S.Cfp k j
                * |dxDiff m.dx (errT ex S (k + 1)) j|
                * |avg (dtErrT m ex S k) j|
            + ∑ j ∈ Finset.range m.M,
              Dface pm S.W k j
                * |dxDiff m.dx (errCa ex S (k + 1)) j|
                * |avg (dtErrCa m ex S k) j|) := by
  let Tf : ℕ → ℝ := fun j => keFace m pm S.W S.Cfp k j
    * dxDiff m.dx (errT ex S (k + 1)) j
    * (avg (dtErrT m ex S k) j * dxDiff m.dx (fun i => muT m pm S k i) j)
  let Cf : ℕ → ℝ := fun j => Dface pm S.W k j
    * dxDiff m.dx (errCa ex S (k + 1)) j
    * (avg (dtErrCa m ex S k) j * dxDiff m.dx (fun i => muC m pm S k i) j)
  let Tb : ℕ → ℝ := fun j => keFace m pm S.W S.Cfp k j
    * |dxDiff m.dx (errT ex S (k + 1)) j|
    * |avg (dtErrT m ex S k) j|
  let Cb : ℕ → ℝ := fun j => Dface pm S.W k j
    * |dxDiff m.dx (errCa ex S (k + 1)) j|
    * |avg (dtErrCa m ex S k) j|
  let Mslope := slopeEc m pm hyp ex reg
  have hEsc : 0 ≤ Mslope := slopeEc_nonneg m pm hyp ex reg
  have hT : (∑ j ∈ Finset.range m.M, |Tf j|) ≤ Mslope * (∑ j ∈ Finset.range m.M, Tb j) := by
    have hpt : ∀ j ∈ Finset.range m.M, |Tf j| ≤ Mslope * Tb j := by
      intro j hj
      exact abs_J2weight_T_term_le_raw hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk hbox
        (Finset.mem_range.mp hj)
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
  have hC : (∑ j ∈ Finset.range m.M, |Cf j|) ≤ Mslope * (∑ j ∈ Finset.range m.M, Cb j) := by
    have hpt : ∀ j ∈ Finset.range m.M, |Cf j| ≤ Mslope * Cb j := by
      intro j hj
      exact abs_J2weight_C_term_le_raw hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk hbox
        (Finset.mem_range.mp hj)
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
  have hTeq : J2weight m pm ex S k
      = -(m.dx * (∑ j ∈ Finset.range m.M, Tf j)
          + m.dx * (∑ j ∈ Finset.range m.M, Cf j)) := by
    unfold J2weight
    dsimp only [Tf, Cf]
    ring
  rw [hTeq, abs_neg]
  have htri := abs_add_le
    (m.dx * (∑ j ∈ Finset.range m.M, Tf j))
    (m.dx * (∑ j ∈ Finset.range m.M, Cf j))
  refine htri.trans ?_
  simp_rw [abs_mul, abs_of_pos m.dx_pos]
  have hTdx := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _ |>.trans hT)
    (le_of_lt m.dx_pos)
  have hCdx := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _ |>.trans hC)
    (le_of_lt m.dx_pos)
  have hsum := add_le_add hTdx hCdx
  refine hsum.trans (le_of_eq ?_)
  dsimp only [Tb, Cb, Mslope]
  ring

/-- Lower-bound constant for `avg (muT)` in the clean `J2weight` weight. -/
noncomputable def j2WeightKappaT (hyp : H1H2H3 m pm) : ℝ :=
  hyp.alphaTMin / hyp.lamMax

/-- Lower-bound constant for `Dface`. -/
noncomputable def j2WeightDmin (hyp : H1H2H3 m pm) : ℝ :=
  pm.Da * hyp.epsMin / pm.tau

/-- Upper-bound constant for `Dface`. -/
noncomputable def j2WeightDmax (hyp : H1H2H3 m pm) : ℝ :=
  pm.Da / pm.tau * hyp.epsMax

/-- Coefficient multiplying `HmacroNext` in the explicit-`δ` clean
`J2weight` bound. -/
noncomputable def j2WeightCH (hyp : H1H2H3 m pm) : ℝ :=
  1 / j2WeightKappaT (m := m) (pm := pm) hyp + 1 / hyp.alphaCaMin

/-- Coefficient multiplying the time-difference norms in the explicit-`δ`
clean `J2weight` bound. -/
noncomputable def j2WeightCT (hyp : H1H2H3 m pm) : ℝ :=
  hyp.KeMax ^ 2 / hyp.KeMin
    + (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
      / j2WeightDmin (m := m) (pm := pm) hyp

theorem j2WeightKappaT_pos (hyp : H1H2H3 m pm) :
    0 < j2WeightKappaT (m := m) (pm := pm) hyp :=
  div_pos hyp.alphaTMin_pos (lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le)

theorem j2WeightDmin_pos (hyp : H1H2H3 m pm) :
    0 < j2WeightDmin (m := m) (pm := pm) hyp :=
  div_pos (mul_pos hyp.Da_pos hyp.epsMin_pos) hyp.tau_pos

theorem j2WeightDmax_nonneg (hyp : H1H2H3 m pm) :
    0 ≤ j2WeightDmax (m := m) (pm := pm) hyp :=
  mul_nonneg (div_nonneg hyp.Da_pos.le hyp.tau_pos.le)
    (le_trans hyp.epsMin_pos.le hyp.epsMin_le)

theorem j2WeightCH_nonneg (hyp : H1H2H3 m pm) :
    0 ≤ j2WeightCH (m := m) (pm := pm) hyp := by
  unfold j2WeightCH
  have h1 : 0 ≤ 1 / j2WeightKappaT (m := m) (pm := pm) hyp :=
    div_nonneg zero_le_one (j2WeightKappaT_pos hyp).le
  have h2 : 0 ≤ 1 / hyp.alphaCaMin := div_nonneg zero_le_one hyp.alphaCaMin_pos.le
  linarith

theorem j2WeightCT_pos (hyp : H1H2H3 m pm) :
    0 < j2WeightCT (m := m) (pm := pm) hyp := by
  unfold j2WeightCT
  have h1 : 0 ≤ hyp.KeMax ^ 2 / hyp.KeMin :=
    div_nonneg (sq_nonneg _) hyp.KeMin_pos.le
  have hDmaxpos : 0 < j2WeightDmax (m := m) (pm := pm) hyp :=
    mul_pos (div_pos hyp.Da_pos hyp.tau_pos)
      (lt_of_lt_of_le hyp.epsMin_pos hyp.epsMin_le)
  have h2 : 0 < (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
      / j2WeightDmin (m := m) (pm := pm) hyp :=
    div_pos (sq_pos_of_pos hDmaxpos) (j2WeightDmin_pos hyp)
  linarith

/-- `HmacroNext` controls the unweighted-by-`muT` temperature gradient with
weight `keFace`. -/
theorem HmacroNext_ge_keFace_grad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        keFace m pm S.W S.Cfp k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2)
      ≤ (1 / j2WeightKappaT (m := m) (pm := pm) hyp) * HmacroNext m pm ex S k := by
  let H := HmacroNext m pm ex S k
  let Sx : ℝ := ∑ j ∈ Finset.range m.M,
    keFace m pm S.W S.Cfp k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
  have hκ := j2WeightKappaT_pos (m := m) (pm := pm) hyp
  have hgrad := HmacroNext_ge_Tgrad (m := m) (pm := pm) hyp ex S hbox hx ht htTe
  have hpoint : ∀ j ∈ Finset.range m.M,
      j2WeightKappaT (m := m) (pm := pm) hyp
          * (keFace m pm S.W S.Cfp k j
            * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2)
        ≤ avg (fun i => muT m pm S k i) j
            * keFace m pm S.W S.Cfp k j
            * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2 := by
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hm := avg_muT_ge (m := m) (pm := pm) hyp S hbox hjM hx ht htTe
    have hke := le_trans hyp.KeMin_pos.le (keFace_ge_KeMin hyp S k hbox hjM)
    have hsq := sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg hke hsq)
    dsimp only [j2WeightKappaT]
    nlinarith [hmul]
  have hsum : j2WeightKappaT (m := m) (pm := pm) hyp * Sx
      ≤ ∑ j ∈ Finset.range m.M,
          avg (fun i => muT m pm S k i) j
            * keFace m pm S.W S.Cfp k j
            * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2 := by
    dsimp only [Sx]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (div_nonneg (le_of_lt m.dx_pos) (by norm_num) : 0 ≤ m.dx / 2)
  have hbound : (m.dx / 2) * (j2WeightKappaT (m := m) (pm := pm) hyp * Sx) ≤ H := by
    dsimp only [H]
    refine hscaled.trans ?_
    simpa only [Finset.mul_sum, j3WeightT, mul_assoc] using hgrad
  calc (m.dx / 2) * Sx
      = (1 / j2WeightKappaT (m := m) (pm := pm) hyp)
          * ((m.dx / 2) * (j2WeightKappaT (m := m) (pm := pm) hyp * Sx)) := by
        field_simp [ne_of_gt hκ]
    _ ≤ (1 / j2WeightKappaT (m := m) (pm := pm) hyp) * H :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hκ.le)

/-- `HmacroNext` controls the unweighted-by-`muC` vapor gradient with weight
`Dface`. -/
theorem HmacroNext_ge_Dface_grad (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        Dface pm S.W k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2)
      ≤ (1 / hyp.alphaCaMin) * HmacroNext m pm ex S k := by
  let H := HmacroNext m pm ex S k
  let Sx : ℝ := ∑ j ∈ Finset.range m.M,
    Dface pm S.W k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
  have hκ : 0 < hyp.alphaCaMin := hyp.alphaCaMin_pos
  have hgrad := HmacroNext_ge_Cgrad (m := m) (pm := pm) hyp ex S hbox hx ht htTe
  have hpoint : ∀ j ∈ Finset.range m.M,
      hyp.alphaCaMin * (Dface pm S.W k j
            * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2)
        ≤ avg (fun i => muC m pm S k i) j * Dface pm S.W k j
            * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2 := by
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hm := avg_muC_ge (m := m) (pm := pm) hyp S hbox hjM
    have hD := le_trans (j2WeightDmin_pos (m := m) (pm := pm) hyp).le
      (Dface_ge_Da_epsMin_tau hyp S k hbox hjM)
    have hsq := sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j)
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg hD hsq)
    nlinarith [hmul]
  have hsum : hyp.alphaCaMin * Sx
      ≤ ∑ j ∈ Finset.range m.M,
          avg (fun i => muC m pm S k i) j * Dface pm S.W k j
            * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2 := by
    dsimp only [Sx]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (div_nonneg (le_of_lt m.dx_pos) (by norm_num) : 0 ≤ m.dx / 2)
  have hbound : (m.dx / 2) * (hyp.alphaCaMin * Sx) ≤ H := by
    dsimp only [H]
    refine hscaled.trans ?_
    simpa only [Finset.mul_sum, j3WeightC, mul_assoc] using hgrad
  calc (m.dx / 2) * Sx
      = (1 / hyp.alphaCaMin) * ((m.dx / 2) * (hyp.alphaCaMin * Sx)) := by
        field_simp [ne_of_gt hκ]
    _ ≤ (1 / hyp.alphaCaMin) * H :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hκ.le)

theorem keFace_mul_avg_dtErrT_sq_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    {j : ℕ} (hj : j < m.M) :
    (keFace m pm S.W S.Cfp k j * avg (dtErrT m ex S k) j) ^ 2
      ≤ hyp.KeMax ^ 2
          * (dtErrT m ex S k j ^ 2 + dtErrT m ex S k (j + 1) ^ 2) / 2 := by
  have hK := abs_keFace_le_KeMax hyp S k hbox hj
  have hKsq : (keFace m pm S.W S.Cfp k j) ^ 2 ≤ hyp.KeMax ^ 2 := by
    calc (keFace m pm S.W S.Cfp k j) ^ 2 = |keFace m pm S.W S.Cfp k j| ^ 2 :=
          (sq_abs _).symm
      _ ≤ hyp.KeMax ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hK 2
  have hV := sq_avg_le (dtErrT m ex S k) j
  calc (keFace m pm S.W S.Cfp k j * avg (dtErrT m ex S k) j) ^ 2
      = (keFace m pm S.W S.Cfp k j) ^ 2 * (avg (dtErrT m ex S k) j) ^ 2 := by ring
    _ ≤ hyp.KeMax ^ 2
          * ((dtErrT m ex S k j ^ 2 + dtErrT m ex S k (j + 1) ^ 2) / 2) :=
        mul_le_mul hKsq hV (sq_nonneg _) (sq_nonneg _)
    _ = hyp.KeMax ^ 2
          * (dtErrT m ex S k j ^ 2 + dtErrT m ex S k (j + 1) ^ 2) / 2 := by ring

theorem Dface_mul_avg_dtErrCa_sq_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {k : ℕ} (hbox : LayerInExpanded m pm hyp S k)
    {j : ℕ} (hj : j < m.M) :
    (Dface pm S.W k j * avg (dtErrCa m ex S k) j) ^ 2
      ≤ (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
          * (dtErrCa m ex S k j ^ 2 + dtErrCa m ex S k (j + 1) ^ 2) / 2 := by
  have hD := abs_Dface_le (m := m) (pm := pm) hyp S k j
    (hbox.W_low j (le_of_lt hj)) (hbox.W_high j (le_of_lt hj))
    (hbox.W_low (j + 1) (Nat.succ_le_of_lt hj))
    (hbox.W_high (j + 1) (Nat.succ_le_of_lt hj))
  have hDsq : (Dface pm S.W k j) ^ 2
      ≤ (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2 := by
    calc (Dface pm S.W k j) ^ 2 = |Dface pm S.W k j| ^ 2 := (sq_abs _).symm
      _ ≤ (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hV := sq_avg_le (dtErrCa m ex S k) j
  calc (Dface pm S.W k j * avg (dtErrCa m ex S k) j) ^ 2
      = (Dface pm S.W k j) ^ 2 * (avg (dtErrCa m ex S k) j) ^ 2 := by ring
    _ ≤ (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
          * ((dtErrCa m ex S k j ^ 2 + dtErrCa m ex S k (j + 1) ^ 2) / 2) :=
        mul_le_mul hDsq hV (sq_nonneg _) (sq_nonneg _)
    _ = (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
          * (dtErrCa m ex S k j ^ 2 + dtErrCa m ex S k (j + 1) ^ 2) / 2 := by ring

/-- **Clean `J2weight` estimate.**  It uses only `MainH1Bound ... k`, keeps the
layer-`(k+1)` gradient explicit, and absorbs it into `HmacroNext`.  The right
side has no `sqrt (2 / dx)`, no inverse power of `dx` or `dt`, and no
future-layer hypothesis. -/
theorem abs_J2weight_clean (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {δ : ℝ} (hδ : 0 < δ) :
    |J2weight m pm ex S k|
      ≤ slopeEc m pm hyp ex reg *
          (δ * j2WeightCH (m := m) (pm := pm) hyp * HmacroNext m pm ex S k
            + (hyp.KeMax ^ 2 / (δ * hyp.KeMin)) * normL2Sq m (dtErrT m ex S k)
            + ((j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
                / (δ * j2WeightDmin (m := m) (pm := pm) hyp))
                * normL2Sq m (dtErrCa m ex S k)) := by
  let M : ℝ := slopeEc m pm hyp ex reg
  let HT : ℝ := HmacroNext m pm ex S k
  let NT : ℝ := normL2Sq m (dtErrT m ex S k)
  let NC : ℝ := normL2Sq m (dtErrCa m ex S k)
  let κT : ℝ := j2WeightKappaT (m := m) (pm := pm) hyp
  let Dmin : ℝ := j2WeightDmin (m := m) (pm := pm) hyp
  have hM := slopeEc_nonneg m pm hyp ex reg
  have hκT := j2WeightKappaT_pos (m := m) (pm := pm) hyp
  have hDmin := j2WeightDmin_pos (m := m) (pm := pm) hyp
  have hKe := hyp.KeMin_pos
  have hxfun : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L :=
    fun i hi => ⟨hx0 i hi, hxL i hi⟩
  have hraw := abs_J2weight_le_raw (m := m) (pm := pm) hyp tb ex S reg hrange hE0
    hmain hcond hdx1 hk hbox

  -- Temperature part.
  have hTyoung := weighted_face_young (m := m)
    (w := fun j => keFace m pm S.W S.Cfp k j)
    (D := fun j => keFace m pm S.W S.Cfp k j * avg (dtErrT m ex S k) j)
    (E := fun j => dxDiff m.dx (errT ex S (k + 1)) j)
    (v := dtErrT m ex S k) (κ := hyp.KeMin) (a := hyp.KeMax) (δ := δ)
    hδ hKe
    (fun j hj => keFace_ge_KeMin hyp S k hbox hj)
    (fun j hj => keFace_mul_avg_dtErrT_sq_le hyp ex S hbox hj)
  have hTgradKe := HmacroNext_ge_keFace_grad (m := m) (pm := pm) hyp ex S hbox
    hxfun ht0 htTe
  have hTgrad' : δ * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
        keFace m pm S.W S.Cfp k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2))
      ≤ δ * ((1 / κT) * HT) := by
    have hh : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2)
        ≤ (1 / κT) * HT := by
      simpa only [κT, HT] using hTgradKe
    exact mul_le_mul_of_nonneg_left hh hδ.le
  have hTbound : m.dx * (∑ j ∈ Finset.range m.M,
        keFace m pm S.W S.Cfp k j * |dxDiff m.dx (errT ex S (k + 1)) j|
          * |avg (dtErrT m ex S k) j|)
      ≤ δ * ((1 / κT) * HT)
        + (hyp.KeMax ^ 2 / (δ * hyp.KeMin)) * NT := by
    have h : m.dx * (∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j * |dxDiff m.dx (errT ex S (k + 1)) j|
            * |avg (dtErrT m ex S k) j|)
        ≤ δ * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            keFace m pm S.W S.Cfp k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2))
          + (hyp.KeMax ^ 2 / (δ * hyp.KeMin)) * NT := by
      have hTeq : m.dx * (∑ j ∈ Finset.range m.M,
            |dxDiff m.dx (errT ex S (k + 1)) j|
              * |keFace m pm S.W S.Cfp k j * avg (dtErrT m ex S k) j|)
          = m.dx * (∑ j ∈ Finset.range m.M,
              keFace m pm S.W S.Cfp k j * |dxDiff m.dx (errT ex S (k + 1)) j|
                * |avg (dtErrT m ex S k) j|) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hke := le_trans hyp.KeMin_pos.le
          (keFace_ge_KeMin hyp S k hbox (Finset.mem_range.mp hj))
        rw [abs_mul, abs_of_nonneg hke]
        ring
      have hTyoung' : m.dx * (∑ j ∈ Finset.range m.M,
            keFace m pm S.W S.Cfp k j * |dxDiff m.dx (errT ex S (k + 1)) j|
              * |avg (dtErrT m ex S k) j|)
          ≤ δ * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
              keFace m pm S.W S.Cfp k j * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2))
            + (hyp.KeMax ^ 2 / (δ * hyp.KeMin)) * NT := by
        rw [← hTeq]
        exact hTyoung
      linarith [hTyoung', hTgrad']
    exact h.trans (add_le_add hTgrad' le_rfl)
  -- Vapor part.
  have hCyoung := weighted_face_young (m := m)
    (w := fun j => Dface pm S.W k j)
    (D := fun j => Dface pm S.W k j * avg (dtErrCa m ex S k) j)
    (E := fun j => dxDiff m.dx (errCa ex S (k + 1)) j)
    (v := dtErrCa m ex S k) (κ := Dmin) (a := j2WeightDmax (m := m) (pm := pm) hyp) (δ := δ)
    hδ hDmin
    (fun j hj => Dface_ge_Da_epsMin_tau hyp S k hbox hj)
    (fun j hj => Dface_mul_avg_dtErrCa_sq_le hyp ex S hbox hj)
  have hCgradD := HmacroNext_ge_Dface_grad (m := m) (pm := pm) hyp ex S hbox
    hxfun ht0 htTe
  have hCgrad' : δ * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
        Dface pm S.W k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2))
      ≤ δ * ((1 / hyp.alphaCaMin) * HT) := by
    have hh : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          Dface pm S.W k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2)
        ≤ (1 / hyp.alphaCaMin) * HT := by
      simpa only [HT] using hCgradD
    exact mul_le_mul_of_nonneg_left hh hδ.le
  have hCbound : m.dx * (∑ j ∈ Finset.range m.M,
        Dface pm S.W k j * |dxDiff m.dx (errCa ex S (k + 1)) j|
          * |avg (dtErrCa m ex S k) j|)
      ≤ δ * ((1 / hyp.alphaCaMin) * HT)
        + ((j2WeightDmax (m := m) (pm := pm) hyp) ^ 2 / (δ * Dmin)) * NC := by
    have h : m.dx * (∑ j ∈ Finset.range m.M,
          Dface pm S.W k j * |dxDiff m.dx (errCa ex S (k + 1)) j|
            * |avg (dtErrCa m ex S k) j|)
        ≤ δ * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
            Dface pm S.W k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2))
          + ((j2WeightDmax (m := m) (pm := pm) hyp) ^ 2 / (δ * Dmin)) * NC := by
      have hCeq : m.dx * (∑ j ∈ Finset.range m.M,
            |dxDiff m.dx (errCa ex S (k + 1)) j|
              * |Dface pm S.W k j * avg (dtErrCa m ex S k) j|)
          = m.dx * (∑ j ∈ Finset.range m.M,
              Dface pm S.W k j * |dxDiff m.dx (errCa ex S (k + 1)) j|
                * |avg (dtErrCa m ex S k) j|) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hDpos : 0 < Dface pm S.W k j :=
          lt_of_lt_of_le hDmin (Dface_ge_Da_epsMin_tau hyp S k hbox (Finset.mem_range.mp hj))
        rw [abs_mul, abs_of_pos hDpos]
        ring
      have hCyoung' : m.dx * (∑ j ∈ Finset.range m.M,
            Dface pm S.W k j * |dxDiff m.dx (errCa ex S (k + 1)) j|
              * |avg (dtErrCa m ex S k) j|)
          ≤ δ * ((m.dx / 2) * (∑ j ∈ Finset.range m.M,
              Dface pm S.W k j * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2))
            + ((j2WeightDmax (m := m) (pm := pm) hyp) ^ 2 / (δ * Dmin)) * NC := by
        rw [← hCeq]
        exact hCyoung
      linarith [hCyoung', hCgrad']
    exact h.trans (add_le_add hCgrad' le_rfl)

  have hraw' : |J2weight m pm ex S k|
      ≤ M * (m.dx * (∑ j ∈ Finset.range m.M,
            keFace m pm S.W S.Cfp k j * |dxDiff m.dx (errT ex S (k + 1)) j|
              * |avg (dtErrT m ex S k) j|)
        + m.dx * (∑ j ∈ Finset.range m.M,
            Dface pm S.W k j * |dxDiff m.dx (errCa ex S (k + 1)) j|
              * |avg (dtErrCa m ex S k) j|)) := by
    refine hraw.trans (le_of_eq ?_)
    dsimp only [M]
    ring
  have hsum := add_le_add hTbound hCbound
  have hm := mul_le_mul_of_nonneg_left hsum hM
  refine hraw'.trans (hm.trans (le_of_eq ?_))
  dsimp only [M, HT, NT, NC, κT, Dmin]
  unfold j2WeightCH j2WeightKappaT j2WeightDmin
  field_simp [ne_of_gt hδ, ne_of_gt hyp.KeMin_pos, ne_of_gt hyp.alphaCaMin_pos,
    ne_of_gt (j2WeightKappaT_pos (m := m) (pm := pm) hyp),
    ne_of_gt (j2WeightDmin_pos (m := m) (pm := pm) hyp)]
  ring

/-- Absorption-form corollary of `abs_J2weight_clean`: only `HmacroNext` and
`Tdiss` appear on the right. -/
theorem abs_J2weight_clean_eps (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    |J2weight m pm ex S k|
      ≤ (slopeEc m pm hyp ex reg * ε) * Tdiss m ex S k
        + (slopeEc m pm hyp ex reg * j2WeightCH (m := m) (pm := pm) hyp
              * j2WeightCT (m := m) (pm := pm) hyp / ε) * HmacroNext m pm ex S k := by
  let M : ℝ := slopeEc m pm hyp ex reg
  let HT : ℝ := HmacroNext m pm ex S k
  let NT : ℝ := normL2Sq m (dtErrT m ex S k)
  let NC : ℝ := normL2Sq m (dtErrCa m ex S k)
  let CH : ℝ := j2WeightCH (m := m) (pm := pm) hyp
  let CT : ℝ := j2WeightCT (m := m) (pm := pm) hyp
  let d : ℝ := CT / ε
  have hM := slopeEc_nonneg m pm hyp ex reg
  have hCT : 0 < CT := j2WeightCT_pos (m := m) (pm := pm) hyp
  have hd : 0 < d := div_pos hCT hε
  have hclean := abs_J2weight_clean (m := m) (pm := pm) hyp tb ex S reg hrange hE0
    hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe (δ := d) hd
  let cT : ℝ := hyp.KeMax ^ 2 / hyp.KeMin
  let cC : ℝ := (j2WeightDmax (m := m) (pm := pm) hyp) ^ 2
    / j2WeightDmin (m := m) (pm := pm) hyp
  let W : ℝ := cT * NT + cC * NC
  have hcT : 0 ≤ cT := div_nonneg (sq_nonneg _) hyp.KeMin_pos.le
  have hcC : 0 ≤ cC := div_nonneg (sq_nonneg _) (j2WeightDmin_pos hyp).le
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hclean' : |J2weight m pm ex S k|
      ≤ M * (d * CH * HT + (1 / d) * W) := by
    refine hclean.trans (le_of_eq ?_)
    dsimp only [M, HT, NT, NC, CH, CT, cT, cC, W, d]
    unfold j2WeightCH j2WeightCT j2WeightDmax
    field_simp [ne_of_gt hε, ne_of_gt hyp.KeMin_pos,
      ne_of_gt (j2WeightDmin_pos (m := m) (pm := pm) hyp),
      ne_of_gt (div_pos hyp.Da_pos hyp.tau_pos)]
    ring
  have hWle : W ≤ CT * (NT + NC) := by
    dsimp only [W, CT, j2WeightCT, cT, cC]
    nlinarith [hNT, hNC]
  have htime : (1 / d) * W ≤ ε * Tdiss m ex S k := by
    have h0 := mul_le_mul_of_nonneg_left hWle (div_nonneg zero_le_one hd.le)
    have hEq : (1 / d) * (CT * (NT + NC)) = ε * (NT + NC) := by
      dsimp only [d]
      field_simp [ne_of_gt hε, ne_of_gt hCT]
    have h1 : (1 / d) * W ≤ ε * (NT + NC) := h0.trans (le_of_eq hEq)
    have hSle : NT + NC ≤ Tdiss m ex S k := by
      dsimp only [NT, NC]
      unfold Tdiss
      have hr := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
      have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      have hWnn := normL2Sq_nonneg m (dtErrW m ex S k)
      nlinarith [mul_nonneg hc hr, hWnn]
    have h2 := mul_le_mul_of_nonneg_left hSle (le_of_lt hε)
    linarith
  have hcombine : M * (d * CH * HT + (1 / d) * W)
      ≤ M * (d * CH * HT + ε * Tdiss m ex S k) :=
    mul_le_mul_of_nonneg_left (by linarith [htime]) hM
  refine hclean'.trans (hcombine.trans (le_of_eq ?_))
  dsimp only [M, HT, CH, CT, d]
  field_simp [ne_of_gt hε, ne_of_gt hCT]
  ring

end E2E
end FVMNew
