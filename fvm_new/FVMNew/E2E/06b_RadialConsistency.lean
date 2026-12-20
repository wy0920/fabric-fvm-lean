import FVMNew.E2E.«04_ErrorEquations»
import FVMNew.E2E.«05e_SlopeBounds»
import FVM.Consistency.RadialTrunc
import FVM.Consistency.TaylorOrder1
import Mathlib.Analysis.Calculus.DSlope

/-! # Consistency of the sampled radial diffusion equation

The near-axis term in the interior stencil is bounded using the vanishing
third derivative at the axis, not by replacing the radius by `dr`.
-/

noncomputable section

open FVM Set

namespace FVMNew.E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- The continuous radial operator, with the regular axis value. -/
def radialPDEOp (df : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 2 * df * iteratedDeriv 2 f 0
  else df * (iteratedDeriv 2 f r + deriv f r / r)

/-- With the Neumann axis condition, the cylindrical operator has a
removable singularity at the axis and is continuous through the surface. -/
theorem continuous_radialPDEOp {df : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hz : deriv f 0 = 0) : Continuous (radialPDEOp df f) := by
  have hD : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hs : Continuous (dslope (deriv f) 0) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      exact continuousAt_dslope_same.mpr (hD 0)
    · exact (continuousAt_dslope_of_ne hr).mpr hD.continuous.continuousAt
  have hab : radialPDEOp df f = fun r => df * (iteratedDeriv 2 f r + dslope (deriv f) 0 r) := by
    funext r
    by_cases hr : r = 0
    · subst r
      simp only [radialPDEOp, eq_self, ite_true, dslope_same]
      rw [show iteratedDeriv 2 f 0 = deriv (deriv f) 0 by
        simp [iteratedDeriv_succ]]
      ring
    · rw [radialPDEOp, ite_eq_right hr, dslope_of_ne _ hr, slope_def_field, hz, sub_zero, sub_zero]
  rw [hab]
  exact continuous_const.mul ((hf.continuous_iteratedDeriv' 2).add hs)

/-- Continuous radial slices at macro nodes, tied to the actual E2E samples.
The bounds on continuous derivatives are physical constants. The smoothness
fields use global smooth extensions, but the derivative bounds are needed
only on the physical intervals. `equation` includes the regular axis PDE. -/
structure ExactRadialPDEData (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) where
  cf : ℕ → ℝ → ℝ → ℝ
  Mt2 : ℝ
  Mr4 : ℝ
  Mt2_nonneg : 0 ≤ Mt2
  Mr4_nonneg : 0 ≤ Mr4
  samples : ∀ k ≤ m.N, ∀ j ≤ m.M, ∀ i ≤ m.Mr,
    ex.Cfex k j i = cf j ((k : ℝ) * m.dt) ((i : ℝ) * m.dr)
  time_smooth : ∀ j ≤ m.M, ∀ r ∈ Icc 0 m.Rf, ContDiff ℝ 2 (fun t => cf j t r)
  time_second : ∀ j ≤ m.M, ∀ r ∈ Icc 0 m.Rf, ∀ t ∈ Icc 0 m.Te,
    |iteratedDeriv 2 (fun u => cf j u r) t| ≤ Mt2
  radius_smooth : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te, ContDiff ℝ 4 (cf j t)
  radius_fourth : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te, ∀ r ∈ Icc 0 m.Rf,
    |iteratedDeriv 4 (cf j t) r| ≤ Mr4
  axis_first : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te, deriv (cf j t) 0 = 0
  axis_third : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te, iteratedDeriv 3 (cf j t) 0 = 0
  equation : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te, ∀ r ∈ Ico 0 m.Rf,
    deriv (fun u => cf j u r) t = radialPDEOp pm.df (cf j t) r

private theorem in_Icc_of_mem_uIoo {a b x lo hi : ℝ} (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) (hx : x ∈ uIoo a b) : x ∈ Icc lo hi :=
  ⟨(le_min ha.1 hb.1).trans hx.1.le, hx.2.le.trans (max_le ha.2 hb.2)⟩

private theorem radialTaylor3 {f : ℝ → ℝ} {R M x y : ℝ} (hxy : y ≠ x)
    (hf : ContDiff ℝ 4 f) (hM : ∀ z ∈ Icc 0 R, |iteratedDeriv 4 f z| ≤ M)
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) :
    |f y - (f x + (y - x) * deriv f x + (y - x) ^ 2 / 2 * iteratedDeriv 2 f x
      + (y - x) ^ 3 / 6 * iteratedDeriv 3 f x)| ≤ M * |y - x| ^ 4 / 24 := by
  have hs : ∀ k : ℕ, k ≤ 3 → ∀ z, ContDiffAt ℝ (k : WithTop ℕ∞) f z := by
    intro k hk z
    exact hf.contDiffAt.of_le (by exact_mod_cast (show k ≤ 4 by omega))
  have h := taylorN_bound hxy hs hf.contDiffOn
    (fun z hz => hM z (in_Icc_of_mem_uIoo hx hy hz))
  have hsum : (∑ k ∈ Finset.range (3 + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (y - x) ^ k * iteratedDeriv k f x))
      = f x + (y - x) * deriv f x + (y - x) ^ 2 / 2 * iteratedDeriv 2 f x
        + (y - x) ^ 3 / 6 * iteratedDeriv 3 f x := by
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    ring
  rw [hsum] at h
  norm_num [Nat.factorial] at h
  exact h

private theorem abs_iteratedDeriv_three_le {f : ℝ → ℝ} {R M r : ℝ}
    (hf : ContDiff ℝ 4 f) (hM : ∀ z ∈ Icc 0 R, |iteratedDeriv 4 f z| ≤ M)
    (h3 : iteratedDeriv 3 f 0 = 0) (hr : r ∈ Icc 0 R) :
    |iteratedDeriv 3 f r| ≤ M * r := by
  have hd := hf.differentiable_iteratedDeriv' 3
  have hh : ∀ z ∈ Icc 0 R, HasDerivWithinAt (iteratedDeriv 3 f) (iteratedDeriv 4 f z)
      (Icc 0 R) z := by
    intro z _
    rw [show iteratedDeriv 4 f z = deriv (iteratedDeriv 3 f) z from
      congrFun (iteratedDeriv_succ (n := 3) (f := f)) z]
    exact (hd z).hasDerivAt.hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hh
    (fun z hz => by simpa only [Real.norm_eq_abs] using hM z (Ico_subset_Icc_self hz)) r hr
  simpa only [h3, sub_zero, Real.norm_eq_abs] using h

private theorem radialNode_mem (i : ℕ) (hi : i ≤ m.Mr) :
    (i : ℝ) * m.dr ∈ Icc 0 m.Rf := by
  have hMr : (0 : ℝ) < m.Mr := by exact_mod_cast (show 0 < m.Mr by have := m.hMr; omega)
  have heq : (m.Mr : ℝ) * m.dr = m.Rf := by
    unfold MeshSpec.dr
    field_simp [hMr.ne']
  exact ⟨mul_nonneg (Nat.cast_nonneg _) m.dr_pos.le, heq ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) m.dr_pos.le⟩

private theorem radialNode_lt (i : ℕ) (hi : i < m.Mr) : (i : ℝ) * m.dr < m.Rf := by
  have hMr : (0 : ℝ) < m.Mr := by exact_mod_cast (show 0 < m.Mr by have := m.hMr; omega)
  have heq : (m.Mr : ℝ) * m.dr = m.Rf := by
    unfold MeshSpec.dr
    field_simp [hMr.ne']
  exact (mul_lt_mul_of_pos_right (by exact_mod_cast hi : (i : ℝ) < m.Mr) m.dr_pos).trans_le heq.le

private theorem radial_stencil_consistency {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 4 f) (hM : ∀ z ∈ Icc 0 m.Rf, |iteratedDeriv 4 f z| ≤ M)
    (h1 : deriv f 0 = 0) (h3 : iteratedDeriv 3 f 0 = 0) {i : ℕ} (hi : i < m.Mr) :
    |radLap pm.df m.dr (fun n => f ((n : ℝ) * m.dr)) i
        - radialPDEOp pm.df f ((i : ℝ) * m.dr)| ≤ (|pm.df| * M / 4) * m.dr ^ 2 := by
  have hdr := m.dr_pos
  by_cases hz : i = 0
  · subst i
    have hr : m.dr ∈ Icc 0 m.Rf := by
      simpa using radialNode_mem (m := m) 1 (by omega)
    have ht := radialTaylor3 hdr.ne' hf hM ⟨le_rfl, m.hRf.le⟩ hr
    simp only [sub_zero, h1, h3, mul_zero, add_zero, abs_of_pos hdr] at ht
    simp [radLap, radialPDEOp, radOp0, radDiff]
    have he : 4 * pm.df / m.dr * ((f m.dr - f 0) / m.dr) - 2 * pm.df * iteratedDeriv 2 f 0
        = (4 * pm.df / m.dr ^ 2) * (f m.dr - (f 0 + m.dr ^ 2 / 2 * iteratedDeriv 2 f 0)) := by
      field_simp [hdr.ne']
      ring
    rw [he, abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow,
      abs_of_pos hdr]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    have heq : 4 * |pm.df| / m.dr ^ 2 * (M * m.dr ^ 4 / 24)
        = |pm.df| * M * m.dr ^ 2 / 6 := by field_simp [hdr.ne']; ring
    rw [heq]
    have hM0 := (abs_nonneg _).trans (hM 0 ⟨le_rfl, m.hRf.le⟩)
    nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg pm.df) hM0) (sq_nonneg m.dr)]
  · have hi1 : 1 ≤ i := by omega
    have hir : 0 < (i : ℝ) * m.dr := mul_pos (by exact_mod_cast (Nat.pos_of_ne_zero hz)) hdr
    let x : ℝ := (i : ℝ) * m.dr
    have hx : x ∈ Icc 0 m.Rf := radialNode_mem i hi.le
    have hp : ((i : ℝ) + 1) * m.dr = x + m.dr := by dsimp [x]; ring
    have hm : ((i : ℝ) - 1) * m.dr = x - m.dr := by dsimp [x]; ring
    have hxp : x + m.dr ∈ Icc 0 m.Rf := by
      rw [← hp, ← Nat.cast_succ]
      exact radialNode_mem _ hi
    have hxm : x - m.dr ∈ Icc 0 m.Rf := by
      rw [← hm, ← Nat.cast_one, ← Nat.cast_sub hi1]
      exact radialNode_mem _ (by omega)
    let Rp := f (x + m.dr) - (f x + m.dr * deriv f x + m.dr ^ 2 / 2 * iteratedDeriv 2 f x
      + m.dr ^ 3 / 6 * iteratedDeriv 3 f x)
    let Rm := f (x - m.dr) - (f x - m.dr * deriv f x + m.dr ^ 2 / 2 * iteratedDeriv 2 f x
      - m.dr ^ 3 / 6 * iteratedDeriv 3 f x)
    have hRp : |Rp| ≤ M * m.dr ^ 4 / 24 := by
      have h := radialTaylor3 (f := f) (x := x) (y := x + m.dr) (by linarith) hf hM hx hxp
      rwa [show x + m.dr - x = m.dr by ring, abs_of_pos hdr] at h
    have hRm : |Rm| ≤ M * m.dr ^ 4 / 24 := by
      have h := radialTaylor3 (f := f) (x := x) (y := x - m.dr) (by linarith) hf hM hx hxm
      rw [show x - m.dr - x = -m.dr by ring, abs_neg, abs_of_pos hdr] at h
      convert h using 2 <;> dsimp [Rm] <;> ring
    have hs := radLap_taylor_core (df := pm.df) (φ := f) hdr hi1 hRp hRm
      (φ1 := deriv f x) (φ2 := iteratedDeriv 2 f x) (φ3 := iteratedDeriv 3 f x)
      (by rw [hp]; dsimp [Rp, x]; ring) (by rw [hm]; dsimp [Rm, x]; ring)
    rw [radialPDEOp, ite_eq_right hir.ne']
    refine hs.trans ?_
    have hdiv : |iteratedDeriv 3 f x| / (6 * x) ≤ M / 6 := by
      rw [div_le_iff₀ (by exact mul_pos (by norm_num) hir)]
      convert abs_iteratedDeriv_three_le hf hM h3 hx using 1 <;> ring
    calc
      _ ≤ m.dr ^ 2 * (|pm.df| * (M / 6 + M / 12)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl)
          (abs_nonneg _)) (sq_nonneg _)
      _ = _ := by ring

/-- A uniform constant for the radial space and backward time truncation. -/
def ExactRadialPDEData.c4 {ex : ExactSolutionData m pm}
    (d : ExactRadialPDEData m pm ex) : ℝ := d.Mt2 / 2 + |pm.df| * d.Mr4 / 4

theorem ExactRadialPDEData.c4_nonneg {ex : ExactSolutionData m pm}
    (d : ExactRadialPDEData m pm ex) : 0 ≤ d.c4 := by
  unfold ExactRadialPDEData.c4
  have := d.Mt2_nonneg
  have := d.Mr4_nonneg
  positivity

private theorem abs_backwardDiff_sub_deriv_le {f : ℝ → ℝ} {x y M T : ℝ} (hxy : x < y)
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hf : ContDiff ℝ 2 f)
    (hM : ∀ z ∈ Icc 0 T, |iteratedDeriv 2 f z| ≤ M) :
    |(f y - f x) / (y - x) - deriv f y| ≤ (M / 2) * (y - x) := by
  have h := taylor1_bound (x₀ := y) (x := x) hxy.ne
    (fun _ => hf.contDiffAt.of_le (by norm_num)) hf.contDiffOn
    (fun z hz => hM z (in_Icc_of_mem_uIoo hy hx hz))
  have hd := sub_pos.mpr hxy
  have he : (f y - f x) / (y - x) - deriv f y =
      -(f x - (f y + (x - y) * deriv f y)) / (y - x) := by
    field_simp [hd.ne']
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hd, div_le_iff₀ hd]
  rw [abs_of_neg (sub_neg.mpr hxy), neg_sub] at h
  convert h using 1; ring

/-- The actual E2E radial residual has second-order spatial and first-order
time consistency throughout `i < Mr`, including `i = 0`. -/
theorem abs_R4exInt_le_of_radialPDE {ex : ExactSolutionData m pm}
    (d : ExactRadialPDEData m pm ex) {k j i : ℕ} (hk : k < m.N)
    (hj : j ≤ m.M) (hi : i < m.Mr) :
    |R4exInt m pm ex k j i| ≤ d.c4 * (m.dr ^ 2 + m.dt) := by
  let t : ℝ := (k : ℝ) * m.dt
  let u : ℝ := ((k + 1 : ℕ) : ℝ) * m.dt
  let r : ℝ := (i : ℝ) * m.dr
  let f := d.cf j u
  let g : ℝ → ℝ := fun s => d.cf j s r
  have hdu : u - t = m.dt := by dsimp [u, t]; push_cast; ring
  have htu : t < u := sub_pos.mp (hdu ▸ m.dt_pos)
  have ht : t ∈ Icc 0 m.Te := ⟨mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le, node_t_le m hk.le⟩
  have hu : u ∈ Icc 0 m.Te := ⟨ht.1.trans htu.le, node_t_le m (Nat.succ_le_of_lt hk)⟩
  have hr : r ∈ Icc 0 m.Rf := radialNode_mem i hi.le
  have htime := abs_backwardDiff_sub_deriv_le htu ht hu (d.time_smooth j hj r hr)
    (d.time_second j hj r hr)
  rw [hdu] at htime
  have hpde : deriv g u = radialPDEOp pm.df f r :=
    d.equation j hj u hu r ⟨hr.1, radialNode_lt i hi⟩
  have hspace := radial_stencil_consistency (m := m) (pm := pm)
    (d.radius_smooth j hj u hu) (d.radius_fourth j hj u hu)
    (d.axis_first j hj u hu) (d.axis_third j hj u hu) hi
  have hh (n : ℕ) (hn : n ≤ m.Mr) : ex.Cfex (k + 1) j n = f ((n : ℝ) * m.dr) :=
    d.samples (k + 1) (Nat.succ_le_of_lt hk) j hj n hn
  have hstencil : radLap pm.df m.dr (ex.Cfex (k + 1) j) i =
      radLap pm.df m.dr (fun n => f ((n : ℝ) * m.dr)) i := by
    by_cases hz : i = 0
    · subst i
      simp [radLap, radOp0, radDiff, hh 0 (by omega), hh 1 (by omega)]
    · have him : 1 ≤ i := by omega
      simp only [radLap, ite_eq_right hz, radDiv, radDiff, Nat.sub_add_cancel him]
      rw [hh (i + 1) (by omega), hh i hi.le, hh (i - 1) (by omega)]
  rw [R4exInt, hh i hi.le, d.samples k hk.le j hj i hi.le, hstencil]
  change |(g u - g t) / m.dt - radLap pm.df m.dr (fun n => f ((n : ℝ) * m.dr)) i| ≤ _
  rw [hpde] at htime
  refine (abs_sub_le _ (radialPDEOp pm.df f r) _).trans ?_
  rw [abs_sub_comm (radialPDEOp pm.df f r)]
  refine (add_le_add htime hspace).trans ?_
  unfold ExactRadialPDEData.c4
  have hA := mul_nonneg (div_nonneg d.Mt2_nonneg (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg m.dr)
  have hB := mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg pm.df) d.Mr4_nonneg)
    (by norm_num : (0 : ℝ) ≤ 4)) m.dt_pos.le
  linarith only [hA, hB]

/-- Extra continuous data used only by the surface half-cell. `equation`
is the PDE at the surface (e.g. by continuity from the interior). -/
structure ExactRadialSurfaceData {ex : ExactSolutionData m pm}
    (d : ExactRadialPDEData m pm ex) where
  Mr2 : ℝ
  Mt1 : ℝ
  Mr2_nonneg : 0 ≤ Mr2
  Mt1_nonneg : 0 ≤ Mt1
  radius_second : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te,
    |iteratedDeriv 2 (d.cf j t) m.Rf| ≤ Mr2
  time_first : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te,
    |deriv (fun s => d.cf j s m.Rf) t| ≤ Mt1
  equation : ∀ j ≤ m.M, ∀ t ∈ Icc 0 m.Te,
    deriv (fun s => d.cf j s m.Rf) t = radialPDEOp pm.df (d.cf j t) m.Rf

/-- Continuous intrinsic surface flux at the same time as the implicit
radial stencil, normalized by the fibre cross-sectional area. -/
def ExactRadialPDEData.surfaceFlux {ex : ExactSolutionData m pm}
    (d : ExactRadialPDEData m pm ex) (k j : ℕ) : ℝ :=
  (2 / m.Rf ^ 2) * (pm.df * m.Rf * deriv (d.cf j (((k + 1 : ℕ) : ℝ) * m.dt)) m.Rf)

/-- Mesh-size-independent spatial consistency coefficient for the surface flux. -/
def ExactRadialSurfaceData.spatialCoeff {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d) : ℝ :=
  (2 / m.Rf ^ 2) * (|pm.df| * m.Rf * (d.Mr4 * m.Rf / 6)
    + |pm.df| * s.Mr2 / 4 + s.Mt1 / 8)

private theorem abs_surfaceRadDiff_sub_taylor_le {f : ℝ → ℝ} {R h M : ℝ}
    (hh : 0 < h) (hhR : h ≤ R) (hf : ContDiff ℝ 4 f)
    (hM : ∀ z ∈ Icc 0 R, |iteratedDeriv 4 f z| ≤ M)
    (h3 : iteratedDeriv 3 f 0 = 0) :
    |(f R - f (R - h)) / h - (deriv f R - h / 2 * iteratedDeriv 2 f R)|
      ≤ (M * R / 6) * h ^ 2 := by
  have hR : R ∈ Icc 0 R := ⟨hh.le.trans hhR, le_rfl⟩
  have hL : R - h ∈ Icc 0 R := ⟨sub_nonneg.mpr hhR, sub_le_self _ hh.le⟩
  have hs : ∀ k : ℕ, k ≤ 2 → ∀ z, ContDiffAt ℝ (k : WithTop ℕ∞) f z := by
    intro k hk z
    exact hf.contDiffAt.of_le (by exact_mod_cast (show k ≤ 4 by omega))
  have hM0 := (abs_nonneg _).trans (hM R hR)
  have ht := taylorN_bound (f := f) (M := M * R) (x₀ := R) (x := R - h)
    (by linarith) hs ((hf.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).contDiffOn)
    (fun z hz =>
      let hzR := in_Icc_of_mem_uIoo hR hL hz
      (abs_iteratedDeriv_three_le hf hM h3 hzR).trans (mul_le_mul_of_nonneg_left hzR.2 hM0))
  have hsum : (∑ k ∈ Finset.range (2 + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (R - h - R) ^ k * iteratedDeriv k f R))
      = f R - h * deriv f R + h ^ 2 / 2 * iteratedDeriv 2 f R := by
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    ring
  rw [hsum, show R - h - R = -h by ring, abs_neg, abs_of_pos hh] at ht
  norm_num [Nat.factorial] at ht
  have he : (f R - f (R - h)) / h - (deriv f R - h / 2 * iteratedDeriv 2 f R) =
      -(f (R - h) - (f R - h * deriv f R + h ^ 2 / 2 * iteratedDeriv 2 f R)) / h := by
    field_simp [hh.ne']
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hh, div_le_iff₀ hh]
  convert ht using 1; ring

/-- The conservative surface flux is second order in radius and first order
in time. The surface PDE cancels the first-order spatial term from the
inner-face flux against the surface half-cell storage. -/
theorem abs_qHat_sub_surfaceFlux_le {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    |qHat m pm ex.Cfex k j - d.surfaceFlux k j|
      ≤ s.spatialCoeff * m.dr ^ 2 + (d.Mt2 / 2) * m.dt := by
  let R := m.Rf
  let h := m.dr
  let A := R - h / 2
  let w := (R ^ 2 - A ^ 2) / 2
  let t : ℝ := (k : ℝ) * m.dt
  let u : ℝ := ((k + 1 : ℕ) : ℝ) * m.dt
  let f := d.cf j u
  let g : ℝ → ℝ := fun v => d.cf j v R
  let F := deriv f R
  let D := iteratedDeriv 2 f R
  let G := deriv g u
  let eR := (f R - f (R - h)) / h - (F - h / 2 * D)
  let eT := (g u - g t) / m.dt - G
  have hMr : 1 ≤ m.Mr := by have := m.hMr; omega
  have hMr0 : m.Mr ≠ 0 := by omega
  have hN := Nat.succ_le_of_lt hk
  have hRh : (m.Mr : ℝ) * h = R := by
    have hne : (m.Mr : ℝ) ≠ 0 := by exact_mod_cast hMr0
    dsimp [h, R, MeshSpec.dr]
    field_simp [hne]
  have hhR : h ≤ R := by
    simpa [R, h] using (radialNode_mem (m := m) 1 hMr).2
  have hA0 : 0 ≤ A := by dsimp [A]; linarith [m.dr_pos]
  have hAR : A ≤ R := by dsimp [A]; linarith [m.dr_pos]
  have hw0 : 0 ≤ w := by
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hA0 hAR 2)) (by norm_num)
  have hwR : w ≤ R ^ 2 / 2 := by dsimp [w]; linarith [sq_nonneg A]
  have hr : R ∈ Icc 0 m.Rf := ⟨m.hRf.le, le_rfl⟩
  have hdu : u - t = m.dt := by dsimp [u, t]; push_cast; ring
  have htu : t < u := sub_pos.mp (hdu ▸ m.dt_pos)
  have ht : t ∈ Icc 0 m.Te := ⟨mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le, node_t_le m hk.le⟩
  have hu : u ∈ Icc 0 m.Te := ⟨ht.1.trans htu.le, node_t_le m hN⟩
  have hE : |eT| ≤ (d.Mt2 / 2) * m.dt := by
    have ht' := abs_backwardDiff_sub_deriv_le htu ht hu (d.time_smooth j hj R hr)
      (d.time_second j hj R hr)
    rwa [hdu] at ht'
  have hS : |eR| ≤ (d.Mr4 * R / 6) * h ^ 2 :=
    abs_surfaceRadDiff_sub_taylor_le m.dr_pos hhR (d.radius_smooth j hj u hu)
      (d.radius_fourth j hj u hu) (d.axis_third j hj u hu)
  have hG : G = pm.df * (D + F / R) := by
    have he := s.equation j hj u hu
    rw [radialPDEOp, ite_eq_right m.hRf.ne'] at he
    exact he
  have hprod : R * G = pm.df * (R * D + F) := by
    rw [hG]
    field_simp [show R ≠ 0 from m.hRf.ne']

  have heq : qHat m pm ex.Cfex k j - d.surfaceFlux k j =
      (2 / R ^ 2) * (pm.df * A * eR + w * eT + h ^ 2 * (pm.df * D / 4 - G / 8)) := by
    have hPrev : ((m.Mr - 1 : ℕ) : ℝ) * h = R - h := by
      rw [Nat.cast_sub hMr, Nat.cast_one, sub_mul, hRh, one_mul]
    have hA : ((m.Mr : ℝ) - 1 / 2) * m.dr = A := by
      change ((m.Mr : ℝ) - 1 / 2) * h = A
      rw [sub_mul, hRh]; dsimp [A]; ring
    unfold qHat ExactRadialPDEData.surfaceFlux e2eRadW radDiff
    rw [ite_eq_right hMr0, ite_eq_left (show m.Mr = m.Mr from rfl), hA, Nat.sub_add_cancel hMr,
      d.samples _ hN _ hj _ le_rfl, d.samples _ hN _ hj _ (by omega : m.Mr - 1 ≤ m.Mr),
      d.samples _ hk.le _ hj _ le_rfl, hRh, hPrev]
    change 2 / R ^ 2 * (pm.df * A * ((f R - f (R - h)) / h) + w * ((g u - g t) / m.dt))
      - 2 / R ^ 2 * (pm.df * R * F) = _
    dsimp only [eR, eT, w, A]
    linear_combination (2 / R ^ 2 * (h / 2)) * hprod
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / R ^ 2)]
  have h1 : |pm.df * A * eR| ≤ (|pm.df| * R * (d.Mr4 * R / 6)) * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hA0]
    calc
      _ ≤ (|pm.df| * R) * ((d.Mr4 * R / 6) * h ^ 2) :=
         mul_le_mul (mul_le_mul_of_nonneg_left hAR (abs_nonneg _)) hS (abs_nonneg _)
           (mul_nonneg (abs_nonneg _) m.hRf.le)
      _ = _ := by ring
  have h2 : |w * eT| ≤ (R ^ 2 / 2) * ((d.Mt2 / 2) * m.dt) := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul hwR hE (abs_nonneg _) (by positivity)
  have h3 : |h ^ 2 * (pm.df * D / 4 - G / 8)|
      ≤ h ^ 2 * (|pm.df| * s.Mr2 / 4 + s.Mt1 / 8) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
    refine (abs_sub _ _).trans ?_
    simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.radius_second j hj u hu) (abs_nonneg _)) (by norm_num))
      (div_le_div_of_nonneg_right (s.time_first j hj u hu) (by norm_num))
  calc
    _ ≤ (2 / R ^ 2) * ((|pm.df| * R * (d.Mr4 * R / 6)) * h ^ 2
        + (R ^ 2 / 2) * ((d.Mt2 / 2) * m.dt)
        + h ^ 2 * (|pm.df| * s.Mr2 / 4 + s.Mt1 / 8)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = _ := by
      unfold ExactRadialSurfaceData.spatialCoeff
      change _ = (2 / R ^ 2) * (|pm.df| * R * (d.Mr4 * R / 6) + |pm.df| * s.Mr2 / 4 + s.Mt1 / 8)
        * h ^ 2 + (d.Mt2 / 2) * m.dt
      field_simp [show R ≠ 0 from m.hRf.ne']
      ring

/-- The continuous PDE itself supplies a uniform surface flux bound. -/
theorem abs_surfaceFlux_le {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    |d.surfaceFlux k j| ≤ 2 * (s.Mt1 + |pm.df| * s.Mr2) := by
  let u : ℝ := ((k + 1 : ℕ) : ℝ) * m.dt
  let g : ℝ → ℝ := fun v => d.cf j v m.Rf
  let f := d.cf j u
  have hu : u ∈ Icc 0 m.Te :=
    ⟨mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le, node_t_le m (Nat.succ_le_of_lt hk)⟩
  have hPDE : deriv g u = pm.df * (iteratedDeriv 2 f m.Rf + deriv f m.Rf / m.Rf) := by
    have he := s.equation j hj u hu
    rwa [radialPDEOp, ite_eq_right m.hRf.ne'] at he
  have heq : d.surfaceFlux k j = 2 * (deriv g u - pm.df * iteratedDeriv 2 f m.Rf) := by
    unfold ExactRadialPDEData.surfaceFlux
    rw [hPDE]
    field_simp [m.hRf.ne']
    ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add (s.time_first j hj u hu)
    (mul_le_mul_of_nonneg_left (s.radius_second j hj u hu) (abs_nonneg _))

/-- The continuous sorption rate sampled at the implicit time layer, using
the exact water content and radial flux at that same layer. -/
def ExactRadialPDEData.surfaceSorption {ex : ExactSolutionData m pm}
    (d : ExactRadialPDEData m pm ex) (k j : ℕ) : ℝ :=
  (1 - epsN pm ex.Wex (k + 1) j) * d.surfaceFlux k j

/-- Uniform bound for replacing the continuous sorption source by the scheme
source evaluated on exact samples. -/
def ExactRadialSurfaceData.sorptionErrorBound {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d)
    (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  s.spatialCoeff * m.dr ^ 2 + (d.Mt2 / 2) * m.dt
    + (hyp.epsLip * (m.dt * reg.EWt)) * (2 * (s.Mt1 + |pm.df| * s.Mr2))

/-- Consistency of the actual exact-sample sorption formula. Freezing its
porosity at the old time incurs only `O(dt)`, with no numerical layer input. -/
theorem abs_gamS_sub_surfaceSorption_le {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d)
    (hyp : H1H2H3 m pm) (hrange : ExactInRanges m pm hyp ex) (reg : ExactRegularity m pm ex)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    |gamS m pm ex.Wex ex.Cfex k j - d.surfaceSorption k j|
      ≤ s.sorptionErrorBound hyp reg := by
  let e := epsN pm ex.Wex k j
  let e' := epsN pm ex.Wex (k + 1) j
  let q := qHat m pm ex.Cfex k j
  let Q := d.surfaceFlux k j
  have hw := hrange.W_mem k hk.le j hj
  have hw' := hrange.W_mem (k + 1) (Nat.succ_le_of_lt hk) j hj
  have hlo : hyp.Wmin - hyp.delta ≤ ex.Wex k j := by linarith [hyp.delta_pos, hw.1]
  have hhi : ex.Wex k j ≤ hyp.Wmax + hyp.delta := by linarith [hyp.delta_pos, hw.2]
  have hge : hyp.epsMin ≤ e := hyp.eps_ge _ hlo hhi
  have hle : e ≤ hyp.epsMax := hyp.eps_le _ hlo hhi
  have he0 : 0 ≤ 1 - e := by linarith [hle.trans hyp.epsMax_le_eps0, hyp.eps0_lt_one]
  have he1 : 1 - e ≤ 1 := by linarith [hyp.epsMin_pos]
  have he' : |e' - e| ≤ hyp.epsLip * (m.dt * reg.EWt) := by
    have hL := hyp.eps_lip (ex.Wex (k + 1) j) (ex.Wex k j)
      (by linarith [hyp.delta_pos, hw'.1]) (by linarith [hyp.delta_pos, hw'.2]) hlo hhi
    exact hL.trans (mul_le_mul_of_nonneg_left (reg.W_time k hk j hj) hyp.epsLip_nonneg)
  change |(1 - e) * q - (1 - e') * Q| ≤ _
  rw [show (1 - e) * q - (1 - e') * Q = (1 - e) * (q - Q) + (e' - e) * Q by ring]
  unfold ExactRadialSurfaceData.sorptionErrorBound
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg he0]
    exact (mul_le_of_le_one_left (abs_nonneg _) he1).trans (abs_qHat_sub_surfaceFlux_le s hk hj)
  · rw [abs_mul]
    exact mul_le_mul he' (abs_surfaceFlux_le s hk hj) (abs_nonneg _)
      (mul_nonneg hyp.epsLip_nonneg (mul_nonneg m.dt_pos.le reg.EWt_nonneg))

/-- Replacing the continuous surface source by the conservative scheme source
in the *actual* temperature and vapor defects costs `O(dr²+dt)`, also at
both macro boundary half-cells. All other stencil terms are unchanged. -/
theorem abs_macroDefect_sub_surfaceSorption_le {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d)
    (hyp : H1H2H3 m pm) (hrange : ExactInRanges m pm hyp ex) (reg : ExactRegularity m pm ex)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    |R1exNode m pm ex k j - R1exNodeWithSorption m pm ex k j (d.surfaceSorption k j)|
        ≤ hyp.lamMax * s.sorptionErrorBound hyp reg ∧
    |R2exNode m pm ex k j - R2exNodeWithSorption m pm ex k j (d.surfaceSorption k j)|
        ≤ s.sorptionErrorBound hyp reg := by
  have hs := abs_gamS_sub_surfaceSorption_le s hyp hrange reg hk hj
  constructor
  · have hx0 : 0 ≤ (j : ℝ) * m.dx := mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le
    have hxL : (j : ℝ) * m.dx ≤ m.L := by
      have hM : (0 : ℝ) < m.M := by exact_mod_cast (show 0 < m.M from by have := m.hM; omega)
      have hc : (j : ℝ) ≤ m.M := by exact_mod_cast hj
      unfold MeshSpec.dx
      rw [← mul_div_assoc, div_le_iff₀ hM]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hc m.hL.le
    have ht0 : 0 ≤ (k : ℝ) * m.dt := mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le
    have htTe := node_t_le m hk.le
    have hlam0 := hyp.lamMin_pos.le.trans (hyp.lam_ge _ _ hx0 hxL ht0 htTe)
    have hlam := hyp.lam_le _ _ hx0 hxL ht0 htTe
    rw [R1exNode_sub_withSorption, abs_mul, abs_neg, abs_of_nonneg hlam0]
    exact mul_le_mul hlam hs (abs_nonneg _) (hyp.lamMin_pos.le.trans hyp.lamMin_le)
  · rw [R2exNode_sub_withSorption]
    exact hs

/-- Transfer truncation bounds for the remaining macro operators to the
unmodified scheme residuals, adding only the surface-source consistency cost.
The inputs still require an independent continuous analysis. -/
theorem abs_macroDefect_le_of_surfaceSorption {ex : ExactSolutionData m pm}
    {d : ExactRadialPDEData m pm ex} (s : ExactRadialSurfaceData d)
    (hyp : H1H2H3 m pm) (hrange : ExactInRanges m pm hyp ex) (reg : ExactRegularity m pm ex)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) {B1 B2 : ℝ}
    (h1 : |R1exNodeWithSorption m pm ex k j (d.surfaceSorption k j)| ≤ B1)
    (h2 : |R2exNodeWithSorption m pm ex k j (d.surfaceSorption k j)| ≤ B2) :
    |R1exNode m pm ex k j| ≤ B1 + hyp.lamMax * s.sorptionErrorBound hyp reg ∧
    |R2exNode m pm ex k j| ≤ B2 + s.sorptionErrorBound hyp reg := by
  have h := abs_macroDefect_sub_surfaceSorption_le s hyp hrange reg hk hj
  have transfer {a b p q : ℝ} (hb : |b| ≤ p) (hab : |a - b| ≤ q) : |a| ≤ p + q := by
    calc
      |a| = |b + (a - b)| := by rw [show b + (a - b) = a by ring]
      _ ≤ |b| + |a - b| := abs_add_le _ _
      _ ≤ p + q := add_le_add hb hab
  exact ⟨transfer h1 h.1, transfer h2 h.2⟩

end FVMNew.E2E
