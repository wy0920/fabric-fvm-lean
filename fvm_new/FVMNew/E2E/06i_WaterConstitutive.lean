import FVMNew.E2E.«06h_WaterBoundaryPDE»
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Mixed rates from the wet constitutive law -/

noncomputable section

open Set

namespace FVMNew.E2E

/-- The first partial derivatives and the spatial derivative of the time
partial, as supplied by a smooth physical water profile. There are no
sampled bounds in this interface. -/
structure WaterFirstPartials (Te L : ℝ) (w wt wx wtx : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry w) (waterBox Te L)
  timeContinuous : ContinuousOn (Function.uncurry wt) (waterBox Te L)
  spaceContinuous : ContinuousOn (Function.uncurry wx) (waterBox Te L)
  mixedContinuous : ContinuousOn (Function.uncurry wtx) (waterBox Te L)
  time : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (fun u => w u x) (wt t x) t
  space : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (w t) (wx t x) x
  mixed : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (wt t) (wtx t x) x

/-- Apply the scalar chain rule to the space and time derivatives of a
coefficient, then the product and chain rules to its mixed derivative.
Smoothness of the law is needed only on an open neighborhood of the
attained values; the compact rectangle provides a mesh-independent bound. -/
theorem WaterFirstPartials.exists_rectangularRate_comp
    {Te L : ℝ} {w wt wx wtx : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {U : Set ℝ}
    (p : WaterFirstPartials Te L w wt wx wtx) (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (hmap : MapsTo (Function.uncurry w) (waterBox Te L) U) :
    ∃ C, RectangularRate Te L C (fun t x => F (w t x))
      (fun t x => deriv F (w t x) * wt t x)
      (fun t x => deriv F (w t x) * wx t x)
      (fun t x => deriv (deriv F) (w t x) * wx t x * wt t x + deriv F (w t x) * wtx t x) := by
  have hF₁ : ContDiffOn ℝ 1 (deriv F) U := hF.deriv_of_isOpen hU (by norm_num)
  have hF₂ : ContinuousOn (deriv (deriv F)) U := hF₁.continuousOn_deriv_of_isOpen hU le_rfl
  have c₀ := hF.continuousOn.comp p.continuous hmap
  have c₁ := hF₁.continuousOn.comp p.continuous hmap
  have c₂ := hF₂.comp p.continuous hmap
  have hder {v : ℝ} (hv : v ∈ U) : HasDerivAt F (deriv F v) v :=
    ((hF.differentiableOn (by norm_num) v hv).differentiableAt (hU.mem_nhds hv)).hasDerivAt
  have hder₁ {v : ℝ} (hv : v ∈ U) : HasDerivAt (deriv F) (deriv (deriv F) v) v :=
    ((hF₁.differentiableOn (by norm_num) v hv).differentiableAt (hU.mem_nhds hv)).hasDerivAt
  apply RectangularRate.exists_of_continuous (Te := Te) (L := L)
    (f := fun t x => F (w t x))
    (ft := fun t x => deriv F (w t x) * wt t x)
    (fx := fun t x => deriv F (w t x) * wx t x)
    (ftx := fun t x => deriv (deriv F) (w t x) * wx t x * wt t x + deriv F (w t x) * wtx t x)
    c₀ (c₁.mul p.timeContinuous) (c₁.mul p.spaceContinuous)
    (((c₂.mul p.spaceContinuous).mul p.timeContinuous).add (c₁.mul p.mixedContinuous))
  · intro t ht x hx
    exact (hder (hmap (show (t, x) ∈ waterBox Te L from ⟨ht, hx⟩))).comp t (p.time t ht x hx)
  · intro t ht x hx
    exact (hder (hmap (show (t, x) ∈ waterBox Te L from ⟨ht, hx⟩))).comp x (p.space t ht x hx)
  · intro t ht x hx
    exact ((hder₁ (hmap (show (t, x) ∈ waterBox Te L from ⟨ht, hx⟩))).comp x (p.space t ht x hx)).mul
      (p.mixed t ht x hx)

/-- The affine porosity law of the manuscript. -/
def paperPorosity (pm : PhysModel) (v : ℝ) : ℝ :=
  pm.eps0 - pm.rho / pm.rhow * v * (1 - pm.eps0)

/-- Wet Hagen–Poiseuille law, with all water-independent factors absorbed
into `K`. Its derivative at `v=0` is not used. -/
def paperCapillary (K v : ℝ) : ℝ := K * v ^ (1 / 3 : ℝ)

def paperWaterDiffusivity (pm : PhysModel) (K v : ℝ) : ℝ :=
  pm.rho * (1 - paperPorosity pm v) * paperCapillary K v

theorem paperWaterDiffusivity_contDiffOn (pm : PhysModel) (K : ℝ) :
    ContDiffOn ℝ 2 (paperWaterDiffusivity pm K) (Ioi 0) := by
  have hp : ContDiff ℝ 2 (paperPorosity pm) := by unfold paperPorosity; fun_prop
  have hcap : ContDiffOn ℝ 2 (paperCapillary K) (Ioi 0) := by
    unfold paperCapillary
    exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne (fun _ hv => ne_of_gt hv))
  exact (contDiffOn_const.mul (contDiffOn_const.sub hp.contDiffOn)).mul hcap

/-- Bind the actual coefficient to the manuscript law on an open wet
range. This does not require either equality or smoothness at dry states.
The same two local bindings give the coefficient identity used in the
continuous-to-sampled PDE adapter. -/
theorem WaterFirstPartials.paper_dw_data
    {Te L K : ℝ} {pm : PhysModel} {w wt wx wtx : ℝ → ℝ → ℝ} {U : Set ℝ}
    (p : WaterFirstPartials Te L w wt wx wtx) (hU : IsOpen U) (hwet : U ⊆ Ioi 0)
    (hmap : MapsTo (Function.uncurry w) (waterBox Te L) U)
    (hε : EqOn pm.eps (paperPorosity pm) U)
    (hDw : ∀ v ∈ U, pm.Dw v = pm.rho * (1 - pm.eps v) * paperCapillary K v) :
    (∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L,
      pm.Dw (w t x) = pm.rho * (1 - pm.eps (w t x)) * paperCapillary K (w t x)) ∧
    ∃ C, RectangularRate Te L C (fun t x => pm.Dw (w t x))
      (fun t x => deriv pm.Dw (w t x) * wt t x)
      (fun t x => deriv pm.Dw (w t x) * wx t x)
      (fun t x => deriv (deriv pm.Dw) (w t x) * wx t x * wt t x + deriv pm.Dw (w t x) * wtx t x) := by
  refine ⟨fun t ht x hx => hDw _ (hmap (show (t, x) ∈ waterBox Te L from ⟨ht, hx⟩)), ?_⟩
  have hd : ContDiffOn ℝ 2 pm.Dw U := by
    refine ((paperWaterDiffusivity_contDiffOn pm K).mono hwet).congr (fun v hv => ?_)
    rw [hDw v hv, hε hv]
    rfl
  exact p.exists_rectangularRate_comp hU hd hmap

/-- The same affine porosity binding supplies a storage coefficient bound
uniform over spatial traces, in particular over the two boundary sides. -/
theorem WaterFirstPartials.paper_storage_data
    {Te L : ℝ} {pm : PhysModel} {w wt wx wtx : ℝ → ℝ → ℝ} {U : Set ℝ}
    (p : WaterFirstPartials Te L w wt wx wtx) (hU : IsOpen U)
    (hmap : MapsTo (Function.uncurry w) (waterBox Te L) U)
    (hε : EqOn pm.eps (paperPorosity pm) U) :
    ∃ C, ∀ x ∈ Icc 0 L,
      WaterTimeCoefficient Te C (fun t => pm.rho * (1 - pm.eps (w t x)))
        (fun t => deriv (fun v => pm.rho * (1 - pm.eps v)) (w t x) * wt t x) := by
  have hpaper : ContDiff ℝ 2 (fun v => pm.rho * (1 - paperPorosity pm v)) := by
    unfold paperPorosity
    fun_prop
  have hs : ContDiffOn ℝ 2 (fun v => pm.rho * (1 - pm.eps v)) U :=
    hpaper.contDiffOn.congr (fun v hv => by rw [hε hv])
  obtain ⟨C, d⟩ := p.exists_rectangularRate_comp hU hs hmap
  exact ⟨C, fun x hx => ⟨d.nonneg, fun t ht => d.value t ht x hx,
    fun t ht => d.time t ht x hx, fun t ht => d.timeBound t ht x hx⟩⟩

end FVMNew.E2E
