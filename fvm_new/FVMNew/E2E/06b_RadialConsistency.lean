import FVMNew.E2E.«04_ErrorEquations»
import FVMNew.E2E.«05e_SlopeBounds»
import FVM.Consistency.RadialTrunc
import FVM.Consistency.TaylorOrder1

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

end FVMNew.E2E
