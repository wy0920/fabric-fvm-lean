import FVMNew.E2E.«09c_CleanJ4»

set_option maxHeartbeats 1000000

/-!
# Clean `J2corr` estimate (audit rewrite)

The audited boundary correction estimate used `MainH1Bound (k+1)` to replace
the future vapor gradient by `1`, then bounded the endpoint time difference by
`sqrt (2 / dx)`, leaving a loop and a mesh-scaled constant.  Here:

* the node-to-face diffusion gap is written exactly, using the affine
  porosity law, as `((Da/tau) * epsSlope * dx/2) * dxDiff (S.W k)`;
* `|dxDiff (S.W k)|` is bounded using only layer `k` through
  `MainH1Bound ... k`;
* the future vapor gradient stays explicit and is absorbed into
  `HmacroNext` through the layer-`k` weighted energy.

The final bound uses only `HmacroNext` and the vapor time-difference `L²`
norm; there is no future-layer premise and no `sqrt (2 / dx)`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Exact affine expression for the left node-face diffusion gap. -/
theorem Dnode_sub_Dface_eq (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    Dnode pm S.W k j - Dface pm S.W k j
      = (pm.Da / pm.tau) * hyp.epsSlope * (m.dx / 2)
          * dxDiff m.dx (S.W k) j := by
  have hjle : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hEq : Dnode pm S.W k j - Dface pm S.W k j
      = (pm.Da / pm.tau) * ((epsN pm S.W k j - epsN pm S.W k (j + 1)) / 2) := by
    simp only [Dnode, Dface, avg]
    ring
  have haff := hyp.eps_affine (S.W k j) (S.W k (j + 1))
    (hbox.W_low j hjle) (hbox.W_high j hjle)
    (hbox.W_low (j + 1) hjn) (hbox.W_high (j + 1) hjn)
  have hdiff : pm.eps (S.W k j) - pm.eps (S.W k (j + 1))
      = hyp.epsSlope * (S.W k (j + 1) - S.W k j) := by
    nlinarith [haff]
  rw [hEq]
  unfold epsN dxDiff
  rw [hdiff]
  field_simp [ne_of_gt m.dx_pos]

/-- Exact affine expression for the right node-face diffusion gap. -/
theorem Dnode_succ_sub_Dface_eq (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    Dnode pm S.W k (j + 1) - Dface pm S.W k j
      = -((pm.Da / pm.tau) * hyp.epsSlope * (m.dx / 2)
          * dxDiff m.dx (S.W k) j) := by
  have hjle : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hEq : Dnode pm S.W k (j + 1) - Dface pm S.W k j
      = (pm.Da / pm.tau) * ((epsN pm S.W k (j + 1) - epsN pm S.W k j) / 2) := by
    simp only [Dnode, Dface, avg]
    ring
  have haff := hyp.eps_affine (S.W k (j + 1)) (S.W k j)
    (hbox.W_low (j + 1) hjn) (hbox.W_high (j + 1) hjn)
    (hbox.W_low j hjle) (hbox.W_high j hjle)
  have hdiff : pm.eps (S.W k (j + 1)) - pm.eps (S.W k j)
      = -hyp.epsSlope * (S.W k (j + 1) - S.W k j) := by
    nlinarith [haff]
  rw [hEq]
  unfold epsN dxDiff
  rw [hdiff]
  field_simp [ne_of_gt m.dx_pos]

/-- Pointwise endpoint Sobolev bound multiplied by `dx` (no `1 / dx`). -/
theorem dx_mul_endpoint_sq_le_two_norm (m : MeshSpec) (v : Grid)
    {j : ℕ} (hj : j ≤ m.M) :
    m.dx * v j ^ 2 ≤ 2 * normL2Sq m v := by
  have h := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m (v := v) hj
  have hsq := pow_le_pow_left₀ (abs_nonneg (v j)) h 2
  rw [sq_abs] at hsq
  have hN := normL2Sq_nonneg m v
  have hR : (Real.sqrt (2 / m.dx) * Real.sqrt (normL2Sq m v)) ^ 2
      = (2 / m.dx) * normL2Sq m v := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) m.dx_pos.le), Real.sq_sqrt hN]
  rw [hR] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq m.dx_pos.le
  have heq : m.dx * ((2 / m.dx) * normL2Sq m v) = 2 * normL2Sq m v := by
    field_simp [ne_of_gt m.dx_pos]
  exact hmul.trans (le_of_eq heq)

/-- Clean, future-layer-free estimate of `J2corr`, retaining the layer-`k+1`
equivalent vapor gradient explicitly. -/
theorem abs_J2corr_le_grad_raw (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) :
    |J2corr m pm ex S k|
      ≤ ((pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
            * (hyp.alphaCaMax / (1 - pm.eps0)))
          * (m.dx / 2)
          * (|dxDiff m.dx (errCa ex S (k + 1)) 0| * |dtErrCa m ex S k 0|
            + |dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)|
                * |dtErrCa m ex S k m.M|) := by
  let e0 : ℝ := dxDiff m.dx (errCa ex S (k + 1)) 0
  let eM : ℝ := dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
  let v0 : ℝ := dtErrCa m ex S k 0
  let vM : ℝ := dtErrCa m ex S k m.M
  let cgap : ℝ := (pm.Da / pm.tau) * hyp.epsSlope * (m.dx / 2)
  let C0 : ℝ := (pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
    * (hyp.alphaCaMax / (1 - pm.eps0))
  have hDaTau : 0 ≤ pm.Da / pm.tau := div_nonneg hyp.Da_pos.le hyp.tau_pos.le
  have haC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
      (sub_nonneg.mpr hyp.eps0_lt_one.le)
  have hEW1 : 0 ≤ reg.EW + 1 := by linarith [reg.EW_nonneg]
  have hcgap : 0 ≤ cgap := by
    dsimp only [cgap]
    exact mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg)
      (div_nonneg m.dx_pos.le (by norm_num))
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg) hEW1) haC
  have hM2 : 2 ≤ m.M := m.hM
  have hMpos : 0 < m.M := by omega
  have hMm : m.M - 1 < m.M := by omega
  have hkLe : k ≤ m.N := le_of_lt hk
  have hS0 : |dxDiff m.dx (S.W k) 0| ≤ reg.EW + 1 :=
    abs_dxDiff_S_W_le ex S reg hkLe (by omega)
      (abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond (by omega))
  have hSM : |dxDiff m.dx (S.W k) (m.M - 1)| ≤ reg.EW + 1 :=
    abs_dxDiff_S_W_le ex S reg hkLe hMm
      (abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hMm)
  have hgapL : Dnode pm S.W k 0 - Dface pm S.W k 0
      = cgap * dxDiff m.dx (S.W k) 0 := by
    simpa only [cgap] using Dnode_sub_Dface_eq hyp S k hbox (j := 0) (by omega)
  have hgapR : Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1)
      = -(cgap * dxDiff m.dx (S.W k) (m.M - 1)) := by
    have h := Dnode_succ_sub_Dface_eq hyp S k hbox (j := m.M - 1) hMm
    have hsub : m.M - 1 + 1 = m.M := by omega
    rw [hsub] at h
    simpa only [cgap] using h
  have hmu0 := abs_muC_le (m := m) (pm := pm) hyp S k 0
    (hbox.T_low 0 (Nat.zero_le _)) (hbox.T_high 0 (Nat.zero_le _))
    (hbox.Ca_low 0 (Nat.zero_le _)) (hbox.Ca_high 0 (Nat.zero_le _))
    (hbox.W_low 0 (Nat.zero_le _)) (hbox.W_high 0 (Nat.zero_le _))
  have hmuM := abs_muC_le (m := m) (pm := pm) hyp S k m.M
    (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
    (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
    (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
  have hmu0' : |muC m pm S k 0 * v0|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * |v0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hmu0 (abs_nonneg _)
  have hmuM' : |muC m pm S k m.M * vM|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * |vM| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hmuM (abs_nonneg _)
  have hterm0 : |(Dnode pm S.W k 0 - Dface pm S.W k 0)
        * e0 * muC m pm S k 0 * v0|
      ≤ C0 * (m.dx / 2) * (|e0| * |v0|) := by
    have hgroup : (Dnode pm S.W k 0 - Dface pm S.W k 0)
          * e0 * muC m pm S k 0 * v0
        = ((Dnode pm S.W k 0 - Dface pm S.W k 0) * e0)
          * (muC m pm S k 0 * v0) := by ring
    rw [hgroup]
    have hgap_abs : |Dnode pm S.W k 0 - Dface pm S.W k 0|
        ≤ cgap * (reg.EW + 1) := by
      rw [hgapL, abs_mul, abs_of_nonneg hcgap]
      exact mul_le_mul_of_nonneg_left hS0 hcgap
    have h := abs_mul3_le
      (A := cgap * (reg.EW + 1)) (B := |e0|)
      (C := (hyp.alphaCaMax / (1 - pm.eps0)) * |v0|)
      (mul_nonneg hcgap hEW1) (abs_nonneg _)
      (mul_nonneg haC (abs_nonneg _)) hgap_abs (le_refl _) hmu0'
    refine h.trans (le_of_eq ?_)
    dsimp only [cgap, C0]
    ring
  have htermM : |(Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
        * eM * muC m pm S k m.M * vM|
      ≤ C0 * (m.dx / 2) * (|eM| * |vM|) := by
    have hgroup : (Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
          * eM * muC m pm S k m.M * vM
        = ((Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1)) * eM)
          * (muC m pm S k m.M * vM) := by ring
    rw [hgroup]
    have hgap_abs : |Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1)|
        ≤ cgap * (reg.EW + 1) := by
      rw [hgapR, abs_neg, abs_mul, abs_of_nonneg hcgap]
      exact mul_le_mul_of_nonneg_left hSM hcgap
    have h := abs_mul3_le
      (A := cgap * (reg.EW + 1)) (B := |eM|)
      (C := (hyp.alphaCaMax / (1 - pm.eps0)) * |vM|)
      (mul_nonneg hcgap hEW1) (abs_nonneg _)
      (mul_nonneg haC (abs_nonneg _)) hgap_abs (le_refl _) hmuM'
    refine h.trans (le_of_eq ?_)
    dsimp only [cgap, C0]
    ring
  unfold J2corr
  refine (abs_sub _ _).trans ?_
  have hs := add_le_add hterm0 htermM
  refine hs.trans (le_of_eq ?_)
  dsimp only [C0, e0, eM, v0, vM]
  ring

/-- Endpoint Young absorption with scaled gradient/time endpoint bounds. -/
theorem endpoint_grad_young (m : MeshSpec) {e v C H N δ κ : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hGrad : m.dx * e ^ 2 ≤ (2 / κ) * H)
    (hV : m.dx * v ^ 2 ≤ 2 * N) :
    C * (m.dx / 2) * |e| * |v|
      ≤ (2 * δ / κ) * H + (C ^ 2 / (8 * δ)) * N := by
  let A : ℝ := Real.sqrt m.dx * |e|
  let B : ℝ := (C / 2) * (Real.sqrt m.dx * |v|)
  have hA2 : A ^ 2 = m.dx * e ^ 2 := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt m.dx_pos.le, sq_abs]
  have hB2 : B ^ 2 = (C ^ 2 / 4) * (m.dx * v ^ 2) := by
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt m.dx_pos.le, sq_abs]
    ring
  have hAB : A * B = C * (m.dx / 2) * |e| * |v| := by
    dsimp only [A, B]
    have hs : Real.sqrt m.dx * Real.sqrt m.dx = m.dx := by
      rw [← pow_two, Real.sq_sqrt m.dx_pos.le]
    calc (Real.sqrt m.dx * |e|) * ((C / 2) * (Real.sqrt m.dx * |v|))
        = (C / 2) * (Real.sqrt m.dx * Real.sqrt m.dx) * |e| * |v| := by ring
      _ = C * (m.dx / 2) * |e| * |v| := by rw [hs]; ring
  have hy := (le_abs_self (A * B)).trans
    (young_abs_le (eps := δ) hδ (a := A) (b := B))
  have h1 : δ * (m.dx * e ^ 2) ≤ δ * ((2 / κ) * H) :=
    mul_le_mul_of_nonneg_left hGrad hδ.le
  have h2 : (C ^ 2 / 4) * (m.dx * v ^ 2) / (4 * δ)
      ≤ (C ^ 2 / (8 * δ)) * N := by
    calc (C ^ 2 / 4) * (m.dx * v ^ 2) / (4 * δ)
        = (C ^ 2 / (16 * δ)) * (m.dx * v ^ 2) := by ring
      _ ≤ (C ^ 2 / (16 * δ)) * (2 * N) := by
          exact mul_le_mul_of_nonneg_left hV
            (div_nonneg (sq_nonneg C) (by positivity))
      _ = (C ^ 2 / (8 * δ)) * N := by ring
  calc C * (m.dx / 2) * |e| * |v|
      = A * B := hAB.symm
    _ ≤ δ * A ^ 2 + B ^ 2 / (4 * δ) := hy
    _ ≤ δ * ((2 / κ) * H) + (C ^ 2 / (8 * δ)) * N := by
        have hb : B ^ 2 / (4 * δ) = (C ^ 2 / 4) * (m.dx * v ^ 2) / (4 * δ) := by
          rw [hB2]
        rw [hA2, hb]
        linarith [h1, h2]
    _ = (2 * δ / κ) * H + (C ^ 2 / (8 * δ)) * N := by ring

/-- **Clean absorbed `J2corr` estimate.**  No future-layer `MainH1Bound`, no
`sqrt (2 / dx)`, and no inverse power of `dx`: only `HmacroNext` and the
time-difference norm of `dtErrCa` remain. -/
theorem abs_J2corr_clean_energy (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {δ : ℝ} (hδ : 0 < δ) :
    |J2corr m pm ex S k|
      ≤ (4 * δ / j3KappaC (m := m) (pm := pm) hyp)
          * HmacroNext m pm ex S k
        + (((pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
              * (hyp.alphaCaMax / (1 - pm.eps0))) ^ 2 / (4 * δ))
            * normL2Sq m (dtErrCa m ex S k) := by
  let e0 : ℝ := dxDiff m.dx (errCa ex S (k + 1)) 0
  let eM : ℝ := dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
  let v0 : ℝ := dtErrCa m ex S k 0
  let vM : ℝ := dtErrCa m ex S k m.M
  let C0 : ℝ := (pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
    * (hyp.alphaCaMax / (1 - pm.eps0))
  let H : ℝ := HmacroNext m pm ex S k
  let N : ℝ := normL2Sq m (dtErrCa m ex S k)
  let κC : ℝ := j3KappaC (m := m) (pm := pm) hyp
  have hDaTau : 0 ≤ pm.Da / pm.tau := div_nonneg hyp.Da_pos.le hyp.tau_pos.le
  have haC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
      (sub_nonneg.mpr hyp.eps0_lt_one.le)
  have hEW1 : 0 ≤ reg.EW + 1 := by linarith [reg.EW_nonneg]
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg) hEW1) haC
  have hκ := j3KappaC_pos (m := m) (pm := pm) hyp
  have hM2 : 2 ≤ m.M := m.hM
  have hxfun : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L :=
    fun i hi => ⟨hx0 i hi, hxL i hi⟩
  have hgrad := dx_gradC_sq_le_HmacroNext (m := m) (pm := pm) hyp ex S hbox
    hxfun ht0 htTe
  let Efun : ℕ → ℝ := fun i => dxDiff m.dx (errCa ex S (k + 1)) i
  have hmem0 : (0 : ℕ) ∈ Finset.range m.M := by
    simp only [Finset.mem_range]
    omega
  have hmemM : m.M - 1 ∈ Finset.range m.M := by
    simp only [Finset.mem_range]
    omega
  have hG0 : m.dx * e0 ^ 2 ≤ (2 / κC) * H := by
    have hsingle : Efun 0 ^ 2 ≤ ∑ i ∈ Finset.range m.M, Efun i ^ 2 :=
      Finset.single_le_sum (fun i hi => sq_nonneg (Efun i)) hmem0
    have hm := mul_le_mul_of_nonneg_left hsingle m.dx_pos.le
    have hg : m.dx * (∑ i ∈ Finset.range m.M, Efun i ^ 2) ≤ (2 / κC) * H := by
      simpa only [Efun, κC, H] using hgrad
    exact hm.trans hg
  have hGM : m.dx * eM ^ 2 ≤ (2 / κC) * H := by
    have hsingle : Efun (m.M - 1) ^ 2 ≤ ∑ i ∈ Finset.range m.M, Efun i ^ 2 :=
      Finset.single_le_sum (fun i hi => sq_nonneg (Efun i)) hmemM
    have hm := mul_le_mul_of_nonneg_left hsingle m.dx_pos.le
    have hg : m.dx * (∑ i ∈ Finset.range m.M, Efun i ^ 2) ≤ (2 / κC) * H := by
      simpa only [Efun, κC, H] using hgrad
    exact hm.trans hg
  have hV0 : m.dx * v0 ^ 2 ≤ 2 * N := by
    simpa only [v0, N] using dx_mul_endpoint_sq_le_two_norm m (dtErrCa m ex S k)
      (j := 0) (Nat.zero_le _)
  have hVM : m.dx * vM ^ 2 ≤ 2 * N := by
    simpa only [vM, N] using dx_mul_endpoint_sq_le_two_norm m (dtErrCa m ex S k)
      (j := m.M) le_rfl
  have hy0 := endpoint_grad_young (m := m) (e := e0) (v := v0) (C := C0)
    (H := H) (N := N) (δ := δ) (κ := κC) hδ hC0 hκ hG0 hV0
  have hyM := endpoint_grad_young (m := m) (e := eM) (v := vM) (C := C0)
    (H := H) (N := N) (δ := δ) (κ := κC) hδ hC0 hκ hGM hVM
  have hbase := abs_J2corr_le_grad_raw (m := m) (pm := pm) hyp tb ex S reg
    hE0 hmain hcond hdx1 hk hbox
  have hbase' : |J2corr m pm ex S k|
      ≤ C0 * (m.dx / 2) * |e0| * |v0|
        + C0 * (m.dx / 2) * |eM| * |vM| := by
    refine hbase.trans (le_of_eq ?_)
    dsimp only [C0, e0, eM, v0, vM]
    ring
  refine hbase'.trans ?_
  have hsum := add_le_add hy0 hyM
  refine hsum.trans (le_of_eq ?_)
  dsimp only [H, N, κC, C0]
  ring

/-- Absorption-form corollary: `J2corr` with `ε*Tdiss` on the time side and
`E(ε)*HmacroNext` on the energy side. -/
theorem abs_J2corr_clean_tdiss (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    |J2corr m pm ex S k|
      ≤ ε * Tdiss m ex S k
        + ((((pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
              * (hyp.alphaCaMax / (1 - pm.eps0))) ^ 2 + 1)
            / (j3KappaC (m := m) (pm := pm) hyp * ε))
            * HmacroNext m pm ex S k := by
  let C0 : ℝ := (pm.Da / pm.tau) * hyp.epsSlope * (reg.EW + 1)
    * (hyp.alphaCaMax / (1 - pm.eps0))
  let κC : ℝ := j3KappaC (m := m) (pm := pm) hyp
  let H : ℝ := HmacroNext m pm ex S k
  let N : ℝ := normL2Sq m (dtErrCa m ex S k)
  let δ : ℝ := (C0 ^ 2 + 1) / (4 * ε)
  have hκ := j3KappaC_pos (m := m) (pm := pm) hyp
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    have hDaTau : 0 ≤ pm.Da / pm.tau := div_nonneg hyp.Da_pos.le hyp.tau_pos.le
    have haC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
      div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
        (sub_nonneg.mpr hyp.eps0_lt_one.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg hDaTau hyp.epsSlope_nonneg)
      (by linarith [reg.EW_nonneg])) haC
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (by nlinarith [sq_nonneg C0]) (by positivity)
  have hclean := abs_J2corr_clean_energy (m := m) (pm := pm) hyp tb ex S reg hE0
    hmain hcond hdx1 hk hbox hx0 hxL ht0 htTe (δ := δ) hδ
  have hclean' : |J2corr m pm ex S k|
      ≤ (4 * δ / κC) * H + (C0 ^ 2 / (4 * δ)) * N := by
    simpa only [κC, H, N, C0] using hclean
  have hA : (4 * δ / κC) * H = ((C0 ^ 2 + 1) / (κC * ε)) * H := by
    dsimp only [δ]
    field_simp [ne_of_gt hε, ne_of_gt hκ]
  have hcoeff : C0 ^ 2 / (4 * δ) ≤ ε := by
    have hden : 0 < C0 ^ 2 + 1 := by positivity
    have hδval : 4 * δ = (C0 ^ 2 + 1) / ε := by
      dsimp only [δ]
      field_simp [ne_of_gt hε]
    rw [hδval, div_le_iff₀ (div_pos hden hε)]
    have hmul : ε * ((C0 ^ 2 + 1) / ε) = C0 ^ 2 + 1 := by
      field_simp [ne_of_gt hε]
    rw [hmul]
    linarith
  have hB : (C0 ^ 2 / (4 * δ)) * N ≤ ε * N :=
    mul_le_mul_of_nonneg_right hcoeff (normL2Sq_nonneg m _)
  have hNT : N ≤ Tdiss m ex S k := by
    dsimp only [N]
    unfold Tdiss
    have hT := normL2Sq_nonneg m (dtErrT m ex S k)
    have hW := normL2Sq_nonneg m (dtErrW m ex S k)
    have hr := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
    have hc : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc hr, hT, hW]
  calc |J2corr m pm ex S k|
      ≤ (4 * δ / κC) * H + (C0 ^ 2 / (4 * δ)) * N := hclean'
    _ ≤ ((C0 ^ 2 + 1) / (κC * ε)) * H + ε * N := by
        rw [hA]
        linarith [hB]
    _ ≤ ((C0 ^ 2 + 1) / (κC * ε)) * H + ε * Tdiss m ex S k := by
        have := mul_le_mul_of_nonneg_left hNT hε.le
        linarith
    _ = ε * Tdiss m ex S k + ((C0 ^ 2 + 1) / (κC * ε)) * H := by ring

end E2E
end FVMNew
