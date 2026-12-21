import FVMNew.E2E.«01_ModelData»
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Four-point increment of the conductivity on the closed state box

Both paths interpolate in physical state space. Bounds are operator-norm maxima on the
expanded constitutive rectangle, not maxima of discrete sample quotients.
-/
noncomputable section
open Set AffineMap
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def keStateBox (hyp : H1H2H3 m pm) : Set (ℝ × ℝ) :=
  Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) ×ˢ
    Icc (hyp.Cfmin - hyp.deltaF) (hyp.Cfmax + hyp.deltaF)

private abbrev conductivity (pm : PhysModel) (z : ℝ × ℝ) := pm.Ke z.1 z.2
private abbrev grad (hyp : H1H2H3 m pm) := fderivWithin ℝ (conductivity pm) (keStateBox hyp)

def keGradMax (hyp : H1H2H3 m pm) : ℝ :=
  sSup ((fun z => ‖grad hyp z‖) '' keStateBox hyp)

def keHessMax (hyp : H1H2H3 m pm) : ℝ :=
  sSup ((fun z => ‖fderivWithin ℝ (grad hyp) (keStateBox hyp) z‖) '' keStateBox hyp)

private theorem boxUnique (hyp : H1H2H3 m pm) : UniqueDiffOn ℝ (keStateBox hyp) :=
  (uniqueDiffOn_Icc (by linarith [hyp.Wmin_le, hyp.delta_pos] :
      hyp.Wmin - hyp.delta < hyp.Wmax + hyp.delta)).prod
    (uniqueDiffOn_Icc (by linarith [hyp.Cfmin_le, hyp.deltaF_pos]))

private theorem gradC1 (hyp : H1H2H3 m pm) : ContDiffOn ℝ 1 (grad hyp) (keStateBox hyp) :=
  hyp.Ke_smooth.fderivWithin (boxUnique hyp) (by norm_num)

private theorem norm_le_max {E : Type*} [NormedAddCommGroup E] {s : Set (ℝ × ℝ)}
    (hc : IsCompact s) {g : (ℝ × ℝ) → E} (hg : ContinuousOn g s) {z} (hz : z ∈ s) :
    ‖g z‖ ≤ sSup ((fun p => ‖g p‖) '' s) :=
  le_csSup (hc.image_of_continuousOn hg.norm).bddAbove ⟨_, hz, rfl⟩

private theorem keGrad_le (hyp : H1H2H3 m pm) {z} (hz : z ∈ keStateBox hyp) :
    ‖grad hyp z‖ ≤ keGradMax hyp :=
  norm_le_max (isCompact_Icc.prod isCompact_Icc) (gradC1 hyp).continuousOn hz

private theorem keHess_le (hyp : H1H2H3 m pm) {z} (hz : z ∈ keStateBox hyp) :
    ‖fderivWithin ℝ (grad hyp) (keStateBox hyp) z‖ ≤ keHessMax hyp :=
  norm_le_max (isCompact_Icc.prod isCompact_Icc)
    ((gradC1 hyp).continuousOn_fderivWithin (boxUnique hyp) (by norm_num)) hz

private theorem mid_mem (hyp : H1H2H3 m pm) : (hyp.Wmin, hyp.Cfmin) ∈ keStateBox hyp := by
  show (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
  constructor <;> constructor <;> linarith [hyp.Wmin_le, hyp.Cfmin_le, hyp.delta_pos, hyp.deltaF_pos]

theorem keGradMax_nonneg (hyp : H1H2H3 m pm) : 0 ≤ keGradMax hyp :=
  (norm_nonneg _).trans (keGrad_le hyp (mid_mem hyp))

theorem keHessMax_nonneg (hyp : H1H2H3 m pm) : 0 ≤ keHessMax hyp :=
  (norm_nonneg (fderivWithin ℝ (grad hyp) (keStateBox hyp) (hyp.Wmin, hyp.Cfmin))).trans
    (keHess_le hyp (mid_mem hyp))

/-- The unit interval interpolation stays in the closed box even at its endpoints.
`u` denotes numerical data and `x` exact data. Only the exact increment multiplies
the state error in the second term. -/
theorem ke_four_point (hyp : H1H2H3 m pm) {u₁ x₁ u₀ x₀ : ℝ × ℝ}
    (hu₁ : u₁ ∈ keStateBox hyp) (hx₁ : x₁ ∈ keStateBox hyp)
    (hu₀ : u₀ ∈ keStateBox hyp) (hx₀ : x₀ ∈ keStateBox hyp) :
    |(pm.Ke u₁.1 u₁.2 - pm.Ke x₁.1 x₁.2) - (pm.Ke u₀.1 u₀.2 - pm.Ke x₀.1 x₀.2)| ≤
      keGradMax hyp * ‖(u₁-x₁)-(u₀-x₀)‖ +
        keHessMax hyp * (‖u₁-x₁‖+‖u₀-x₀‖) * ‖x₁-x₀‖ := by
  let U := lineMap (k := ℝ) u₀ u₁
  let X := lineMap (k := ℝ) x₀ x₁
  let v := fun t : ℝ => grad hyp (U t) (u₁-u₀) - grad hyp (X t) (x₁-x₀)
  have hc : Convex ℝ (keStateBox hyp) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hU := hc.mapsTo_lineMap hu₀ hu₁
  have hX := hc.mapsTo_lineMap hx₀ hx₁
  have hf : DifferentiableOn ℝ (conductivity pm) (keStateBox hyp) :=
    hyp.Ke_smooth.differentiableOn (by norm_num)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => conductivity pm (U t) - conductivity pm (X t)) (v t) (Icc 0 1) t :=
    ((hf _ (hU ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hasDerivWithinAt_lineMap hU).sub
      ((hf _ (hX ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hasDerivWithinAt_lineMap hX)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ _ := calc
    ‖v t‖ = ‖grad hyp (U t) ((u₁-x₁)-(u₀-x₀)) + (grad hyp (U t) - grad hyp (X t)) (x₁-x₀)‖ := by
      simp only [v, map_sub, sub_apply]; abel_nf
    _ ≤ _ := norm_add_le ..
    _ ≤ ‖grad hyp (U t)‖ * ‖(u₁-x₁)-(u₀-x₀)‖ + ‖grad hyp (U t)-grad hyp (X t)‖ * ‖x₁-x₀‖ :=
      add_le_add ((grad hyp (U t)).le_opNorm _) ((grad hyp (U t)-grad hyp (X t)).le_opNorm _)
    _ ≤ keGradMax hyp * ‖(u₁-x₁)-(u₀-x₀)‖ + keHessMax hyp * (‖u₁-x₁‖+‖u₀-x₀‖) * ‖x₁-x₀‖ := by
      have hG := hc.norm_image_sub_le_of_norm_fderivWithin_le ((gradC1 hyp).differentiableOn (by norm_num))
        (fun _ hz => keHess_le hyp hz) (hX ht) (hU ht)
      have hp : U t - X t = (1-t) • (u₀-x₀) + t • (u₁-x₁) := by
        simp only [U, X, lineMap_apply_module, smul_sub]; abel
      have he : ‖U t - X t‖ ≤ ‖u₁-x₁‖+‖u₀-x₀‖ := calc
        _ ≤ ‖(1-t) • (u₀-x₀)‖ + ‖t • (u₁-x₁)‖ := hp ▸ norm_add_le ..
        _ ≤ _ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          nlinarith [mul_nonneg ht.1 (norm_nonneg (u₀-x₀)), mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg (u₁-x₁))]
      exact add_le_add (mul_le_mul_of_nonneg_right (keGrad_le hyp (hU ht)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hG.trans (mul_le_mul_of_nonneg_left he (keHessMax_nonneg hyp))) (norm_nonneg _))
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [U, X, conductivity, Real.norm_eq_abs] using h

end FVMNew.E2E
