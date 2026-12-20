import FVMNew.E2E.«06b_RadialConsistency»

/-! # From a continuous radial profile to the E2E consistency data

The physical box and the continuous profile, not the mesh sizes, determine
the four derivative bounds. The differential equation is imposed only at
positive times and strictly interior radii, as in the continuous model.
-/

noncomputable section

open Set

namespace FVMNew.E2E

/-- Compact physical box in `(x,t,r)` order. -/
def radialBox (L Te R : ℝ) : Set (ℝ × ℝ × ℝ) := Icc 0 L ×ˢ (Icc 0 Te ×ˢ Icc 0 R)

/-- Continuous radial input in the global slice-extension convention used by
the Taylor lemmas. Joint continuity of the listed derivatives is needed only
on the physical box. No derivative bounds or endpoint PDE are assumed. -/
structure ContinuousRadialProfile (L Te R df : ℝ) where
  cf : ℝ → ℝ → ℝ → ℝ
  time_smooth : ∀ x ∈ Icc 0 L, ∀ r ∈ Icc 0 R, ContDiff ℝ 2 (fun t => cf x t r)
  radius_smooth : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 Te, ContDiff ℝ 4 (cf x t)
  time_cont1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (fun t => cf p.1 t p.2.2) p.2.1)
    (radialBox L Te R)
  time_cont2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => iteratedDeriv 2 (fun t => cf p.1 t p.2.2) p.2.1)
    (radialBox L Te R)
  radius_cont1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (cf p.1 p.2.1) p.2.2) (radialBox L Te R)
  radius_cont2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => iteratedDeriv 2 (cf p.1 p.2.1) p.2.2)
    (radialBox L Te R)
  radius_cont4 : ContinuousOn (fun p : ℝ × ℝ × ℝ => iteratedDeriv 4 (cf p.1 p.2.1) p.2.2)
    (radialBox L Te R)
  axis_first : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 Te, deriv (cf x t) 0 = 0
  axis_third : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 Te, iteratedDeriv 3 (cf x t) 0 = 0
  equation_interior : ∀ x ∈ Icc 0 L, ∀ t ∈ Ioc 0 Te, ∀ r ∈ Ioo 0 R,
    deriv (fun u => cf x u r) t = df * (iteratedDeriv 2 (cf x t) r + deriv (cf x t) r / r)

namespace ContinuousRadialProfile

variable {L Te R df : ℝ}

/-- The continuous PDE extends first to the initial time at positive
interior radii, and then to the axis and fibre surface. -/
theorem equation_closed (p : ContinuousRadialProfile L Te R df) (hTe : 0 < Te) (hR : 0 < R)
    {x t r : ℝ} (hx : x ∈ Icc 0 L) (ht : t ∈ Icc 0 Te) (hr : r ∈ Icc 0 R) :
    deriv (fun u => p.cf x u r) t = radialPDEOp df (p.cf x t) r := by
  have htime {v : ℝ} (hv : v ∈ Ioo 0 R) :
      deriv (fun u => p.cf x u v) t = radialPDEOp df (p.cf x t) v := by
    have hc : Continuous (fun τ : ℝ => (x, τ, v)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hm : MapsTo (fun τ : ℝ => (x, τ, v)) (Icc 0 Te) (radialBox L Te R) :=
      fun _ hτ => ⟨hx, hτ, hv.1.le, hv.2.le⟩
    have heq : EqOn (fun τ => deriv (fun u => p.cf x u v) τ)
        (fun τ => df * (iteratedDeriv 2 (p.cf x τ) v + deriv (p.cf x τ) v / v)) (Ioc 0 Te) :=
      fun τ hτ => p.equation_interior x hx τ hτ v hv
    rw [radialPDEOp, ite_eq_right (ne_of_gt hv.1)]
    have ht1 := p.time_cont1.comp hc.continuousOn hm
    have hr1 := p.radius_cont1.comp hc.continuousOn hm
    have hr2 := p.radius_cont2.comp hc.continuousOn hm
    have hright : ContinuousOn
        (fun τ => df * (iteratedDeriv 2 (p.cf x τ) v + deriv (p.cf x τ) v / v)) (Icc 0 Te) := by
      exact ((hr2.add (hr1.div_const v)).const_mul df).congr (fun _ _ => rfl)
    exact heq.of_subset_closure (by simpa only [Function.comp_def] using ht1) hright
      (fun _ hτ => ⟨hτ.1.le, hτ.2⟩) (by rw [closure_Ioc hTe.ne]) ht
  have hc : Continuous (fun v : ℝ => (x, t, v)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hm : MapsTo (fun v : ℝ => (x, t, v)) (Icc 0 R) (radialBox L Te R) :=
    fun _ hv => ⟨hx, ht, hv⟩
  have heq : EqOn (fun v => deriv (fun u => p.cf x u v) t) (radialPDEOp df (p.cf x t)) (Ioo 0 R) :=
    fun _ hv => htime hv
  have ht1 := p.time_cont1.comp hc.continuousOn hm
  exact heq.of_subset_closure (t := Icc 0 R) (by simpa only [Function.comp_def] using ht1)
    ((continuous_radialPDEOp ((p.radius_smooth x hx t ht).of_le (by norm_num))
      (p.axis_first x hx t ht)).continuousOn)
    (fun _ hv => ⟨hv.1.le, hv.2.le⟩) (by rw [closure_Ioo hR.ne]) hr

private theorem exists_nonneg_bound {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (radialBox L Te R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ radialBox L Te R, |f y| ≤ C := by
  have hc : IsCompact (radialBox L Te R) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max 0 C, le_max_left _ _, fun y hy => ?_⟩
  exact (by simpa only [Real.norm_eq_abs] using hC y hy : |f y| ≤ C).trans (le_max_right _ _)

private def physicalBound {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (radialBox L Te R)) : ℝ := (exists_nonneg_bound hf).choose

private theorem physicalBound_spec {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (radialBox L Te R)) :
    0 ≤ physicalBound hf ∧ ∀ y ∈ radialBox L Te R, |f y| ≤ physicalBound hf :=
  (exists_nonneg_bound hf).choose_spec

variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}

private theorem macroNode_mem {j : ℕ} (hj : j ≤ m.M) : (j : ℝ) * m.dx ∈ Icc 0 m.L := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
  have hM : (0 : ℝ) < m.M := by exact_mod_cast (show 0 < m.M from by have := m.hM; omega)
  have hj' : (j : ℝ) ≤ m.M := by exact_mod_cast hj
  unfold MeshSpec.dx
  rw [← mul_div_assoc, div_le_iff₀ hM, mul_comm m.L]
  exact mul_le_mul_of_nonneg_right hj' m.hL.le

/-- Identify the grid values with the same continuous profile on every mesh. -/
def Samples (p : ContinuousRadialProfile m.L m.Te m.Rf pm.df) (ex : ExactSolutionData m pm) : Prop :=
  ∀ k ≤ m.N, ∀ j ≤ m.M, ∀ i ≤ m.Mr,
    ex.Cfex k j i = p.cf ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) ((i : ℝ) * m.dr)

/-- Construct the radial PDE data with mesh-independent derivative bounds. -/
def toPDEData (p : ContinuousRadialProfile m.L m.Te m.Rf pm.df) (hs : p.Samples ex) :
    ExactRadialPDEData m pm ex where
  cf j := p.cf ((j : ℝ) * m.dx)
  Mt2 := physicalBound p.time_cont2
  Mr4 := physicalBound p.radius_cont4
  Mt2_nonneg := (physicalBound_spec p.time_cont2).1
  Mr4_nonneg := (physicalBound_spec p.radius_cont4).1
  samples := hs
  time_smooth _ hj := p.time_smooth _ (macroNode_mem hj)
  radius_smooth _ hj := p.radius_smooth _ (macroNode_mem hj)
  time_second _ hj r hr t ht := (physicalBound_spec p.time_cont2).2 (_, t, r) ⟨macroNode_mem hj, ht, hr⟩
  radius_fourth _ hj t ht r hr := (physicalBound_spec p.radius_cont4).2 (_, t, r)
    ⟨macroNode_mem hj, ht, hr⟩
  axis_first _ hj := p.axis_first _ (macroNode_mem hj)
  axis_third _ hj := p.axis_third _ (macroNode_mem hj)
  equation _ hj _ ht _ hr := p.equation_closed m.hTe m.hRf (macroNode_mem hj) ht ⟨hr.1, hr.2.le⟩

/-- Construct the surface data using the same profile and its derived PDE. -/
def toSurfaceData (p : ContinuousRadialProfile m.L m.Te m.Rf pm.df) (hs : p.Samples ex) :
    ExactRadialSurfaceData (p.toPDEData hs) where
  Mr2 := physicalBound p.radius_cont2
  Mt1 := physicalBound p.time_cont1
  Mr2_nonneg := (physicalBound_spec p.radius_cont2).1
  Mt1_nonneg := (physicalBound_spec p.time_cont1).1
  radius_second _ hj t ht := (physicalBound_spec p.radius_cont2).2 (_, t, m.Rf)
    ⟨macroNode_mem hj, ht, m.hRf.le, le_rfl⟩
  time_first _ hj t ht := (physicalBound_spec p.time_cont1).2 (_, t, m.Rf)
    ⟨macroNode_mem hj, ht, m.hRf.le, le_rfl⟩
  equation _ hj _ ht := p.equation_closed m.hTe m.hRf (macroNode_mem hj) ht ⟨m.hRf.le, le_rfl⟩

/-- The constructed flux is exactly the normalized surface derivative of the
continuous model; no relation to the free sample array `qsex` is needed. -/
theorem surfaceFlux_toPDEData (p : ContinuousRadialProfile m.L m.Te m.Rf pm.df) (hs : p.Samples ex) (k j : ℕ) :
    (p.toPDEData hs).surfaceFlux k j =
      (2 * pm.df / m.Rf) * deriv (p.cf ((j : ℝ) * m.dx) (((k + 1 : ℕ) : ℝ) * m.dt)) m.Rf := by
  unfold ExactRadialPDEData.surfaceFlux toPDEData
  field_simp [m.hRf.ne']

end ContinuousRadialProfile

end FVMNew.E2E
