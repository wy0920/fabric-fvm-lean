import FVMNew.E2E.«06j_WaterProfileBounds»

/-! # Continuous phase-change sensitivity bounds from the material hypotheses -/

noncomputable section

open Set

namespace FVMNew.E2E

private theorem timeCoefficient_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Te L : ℝ} {z zt : ℝ → ℝ → E} {S : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hS : ContDiffOn ℝ 1 S U)
    (hz : ContinuousOn (Function.uncurry z) (waterBox Te L))
    (hzt : ContinuousOn (Function.uncurry zt) (waterBox Te L))
    (hmap : MapsTo (Function.uncurry z) (waterBox Te L) U)
    (hder : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L, HasDerivAt (fun u => z u x) (zt t x) t) :
    ∃ B, ∀ x ∈ Icc 0 L, WaterTimeCoefficient Te B (fun t => S (z t x))
      (fun t => fderiv ℝ S (z t x) (zt t x)) := by
  have hDS : ContDiffOn ℝ 0 (fderiv ℝ S) U := hS.fderiv_of_isOpen hU (by norm_num)
  have hval : ContinuousOn (Function.uncurry (fun t x => S (z t x))) (waterBox Te L) :=
    hS.continuousOn.comp hz hmap
  have hdt : ContinuousOn (Function.uncurry (fun t x => fderiv ℝ S (z t x) (zt t x))) (waterBox Te L) :=
    (hDS.continuousOn.comp hz hmap).clm_apply hzt
  obtain ⟨A, hA, ha⟩ := waterBox_exists_abs_bound hval
  obtain ⟨B, _, hb⟩ := waterBox_exists_abs_bound hdt
  refine ⟨max A B, fun x hx => ⟨hA.trans (le_max_left _ _),
    fun t ht => (ha t ht x hx).trans (le_max_left _ _), ?_,
    fun t ht => (hb t ht x hx).trans (le_max_right _ _)⟩⟩
  intro t ht
  have hu := hmap (show (t, x) ∈ waterBox Te L from ⟨ht, hx⟩)
  exact ((hS.differentiableOn (by norm_num) _ hu).differentiableAt (hU.mem_nhds hu)).hasFDerivAt.comp_hasDerivAt t
    (hder t ht x hx)

private def expandedStateInterior {m : MeshSpec} {pm : PhysModel} (hyp : H1H2H3 m pm) :
    Set (ℝ × ℝ × ℝ) :=
  Ioo (hyp.Tmin - hyp.delta) (hyp.Tmax + hyp.delta) ×ˢ
    (Ioo (hyp.Camin - hyp.delta) (hyp.Camax + hyp.delta) ×ˢ
      Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))

private theorem expandedStateInterior_open {m : MeshSpec} {pm : PhysModel} (hyp : H1H2H3 m pm) :
    IsOpen (expandedStateInterior hyp) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The H2 derivative bindings hold on an open neighborhood of the exact
range. On that neighborhood the actual sensitivity maps are evaluations
of the Fréchet derivative in the two coordinate directions. -/
private theorem phaseSensitivity_contDiffOn {m : MeshSpec} {pm : PhysModel} (hyp : H1H2H3 m pm) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => pm.dTGamCE z.1 z.2.1 z.2.2) (expandedStateInterior hyp) ∧
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => pm.HGamCE z.1 z.2.1 z.2.2) (expandedStateInterior hyp) := by
  let G : ℝ × ℝ × ℝ → ℝ := fun z => pm.GamCE z.1 z.2.1 z.2.2
  have hG : ContDiffOn ℝ 2 G (expandedStateInterior hyp) := hyp.GamCE_smooth.mono
    (fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩)
  have hDG : ContDiffOn ℝ 1 (fderiv ℝ G) (expandedStateInterior hyp) :=
    hG.fderiv_of_isOpen (expandedStateInterior_open hyp) (by norm_num)
  have hder {z} (hz : z ∈ expandedStateInterior hyp) : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hG.differentiableOn (by norm_num) z hz).differentiableAt ((expandedStateInterior_open hyp).mem_nhds hz)).hasFDerivAt
  constructor
  · refine (hDG.clm_apply (contDiffOn_const (c := ((1, 0, 0) : ℝ × ℝ × ℝ)))).congr ?_
    intro z hz
    rw [hyp.dTGamCE_eq _ _ _ hz.1.1.le hz.1.2.le hz.2.1.1.le hz.2.1.2.le hz.2.2.1.le hz.2.2.2.le]
    exact ((hder hz).comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk
      ((hasDerivAt_const z.1 z.2.1).prodMk (hasDerivAt_const z.1 z.2.2)))).deriv
  · refine (hDG.clm_apply (contDiffOn_const (c := ((0, 1, 0) : ℝ × ℝ × ℝ)))).congr ?_
    intro z hz
    rw [hyp.HGamCE_eq _ _ _ hz.1.1.le hz.1.2.le hz.2.1.1.le hz.2.1.2.le hz.2.2.1.le hz.2.2.2.le]
    exact ((hder hz).comp_hasDerivAt z.2.1 ((hasDerivAt_const z.2.1 z.1).prodMk
      ((hasDerivAt_id' z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2)))).deriv

/-- Continuous exact ranges, not numerical states or trace increments,
suffice to obtain both uniform phase-change sensitivity bounds. -/
theorem phaseSensitivity_bounds_of_H1H2H3 {m : MeshSpec} {pm : PhysModel} (hyp : H1H2H3 m pm)
    {T V w wx wtx : ℝ → ℝ → ℝ}
    (hfirst : WaterFirstPartials m.Te m.L w (macroTimeDeriv w) wx wtx)
    (hT : MacroTimeSlices m.Te m.L T) (hV : MacroTimeSlices m.Te m.L V)
    (hTc : ContinuousOn (Function.uncurry T) (waterBox m.Te m.L))
    (hVc : ContinuousOn (Function.uncurry V) (waterBox m.Te m.L))
    (hRange : MapsTo (fun q : ℝ × ℝ => (T q.1 q.2, V q.1 q.2, w q.1 q.2)) (waterBox m.Te m.L)
      (H1H2H3.tcwBox hyp.Tmin hyp.Tmax hyp.Camin hyp.Camax hyp.Wmin hyp.Wmax)) :
    ∃ (CT CC : ℝ) (dSensT dSensC : ℝ → ℝ → ℝ), ∀ x ∈ Icc 0 m.L,
      WaterTimeCoefficient m.Te CT (fun t => pm.dTGamCE (T t x) (V t x) (w t x)) (fun t => dSensT t x) ∧
      WaterTimeCoefficient m.Te CC (fun t => pm.HGamCE (T t x) (V t x) (w t x)) (fun t => dSensC t x) := by
  let Z (t x : ℝ) := (T t x, V t x, w t x)
  let Zt (t x : ℝ) := (macroTimeDeriv T t x, macroTimeDeriv V t x, macroTimeDeriv w t x)
  have hz : ContinuousOn (Function.uncurry Z) (waterBox m.Te m.L) :=
    hTc.prodMk (hVc.prodMk hfirst.continuous)
  have hzt : ContinuousOn (Function.uncurry Zt) (waterBox m.Te m.L) :=
    hT.time1Continuous.prodMk (hV.time1Continuous.prodMk hfirst.timeContinuous)
  have hmap : MapsTo (Function.uncurry Z) (waterBox m.Te m.L) (expandedStateInterior hyp) := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hRange hq
    change (hyp.Tmin - hyp.delta < T q.1 q.2 ∧ T q.1 q.2 < hyp.Tmax + hyp.delta) ∧
      (hyp.Camin - hyp.delta < V q.1 q.2 ∧ V q.1 q.2 < hyp.Camax + hyp.delta) ∧
      (hyp.Wmin - hyp.delta < w q.1 q.2 ∧ w q.1 q.2 < hyp.Wmax + hyp.delta)
    exact ⟨⟨by linarith [hyp.delta_pos], by linarith [hyp.delta_pos]⟩,
      ⟨by linarith [hyp.delta_pos], by linarith [hyp.delta_pos]⟩,
      ⟨by linarith [hyp.delta_pos], by linarith [hyp.delta_pos]⟩⟩
  have hder : ∀ t ∈ Icc 0 m.Te, ∀ x ∈ Icc 0 m.L, HasDerivAt (fun u => Z u x) (Zt t x) t := by
    intro t ht x hx
    exact ((hT.timeSmooth x hx).differentiable (by norm_num) t).hasDerivAt.prodMk
      (((hV.timeSmooth x hx).differentiable (by norm_num) t).hasDerivAt.prodMk (hfirst.time t ht x hx))
  obtain ⟨hdt, hdc⟩ := phaseSensitivity_contDiffOn hyp
  obtain ⟨CT, ht⟩ := timeCoefficient_comp (expandedStateInterior_open hyp) hdt hz hzt hmap hder
  obtain ⟨CC, hc⟩ := timeCoefficient_comp (expandedStateInterior_open hyp) hdc hz hzt hmap hder
  exact ⟨CT, CC, _, _, fun x hx => ⟨ht x hx, hc x hx⟩⟩

/-- H2 supplies the two phase-change trace bounds in the free-water
assembly; no time derivative of a sampled sensitivity is a hypothesis. -/
theorem scaled_waterBoundaryResidual_rate_of_wet_profiles_H1H2H3
    {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} (hyp : H1H2H3 m pm)
    {T V w wx wtx : ℝ → ℝ → ℝ} {K : ℝ} {U : Set ℝ}
    (p : ContinuousWaterPDE m.Te m.L pm T V w (paperCapillary K))
    (d : MacroExactSamples ex T V w)
    (hfirst : WaterFirstPartials m.Te m.L w (macroTimeDeriv w) wx wtx)
    (hhigh : WaterHighPartials m.Te m.L w)
    (hU : IsOpen U) (hwet : U ⊆ Ioi 0)
    (hmap : MapsTo (Function.uncurry w) (waterBox m.Te m.L) U)
    (hε : EqOn pm.eps (paperPorosity pm) U)
    (hDw : ∀ v ∈ U, pm.Dw v = pm.rho * (1 - pm.eps v) * paperCapillary K v)
    (hT : MacroTimeSlices m.Te m.L T) (hV : MacroTimeSlices m.Te m.L V)
    (hTc : ContinuousOn (Function.uncurry T) (waterBox m.Te m.L))
    (hVc : ContinuousOn (Function.uncurry V) (waterBox m.Te m.L))
    (hRange : MapsTo (fun q : ℝ × ℝ => (T q.1 q.2, V q.1 q.2, w q.1 q.2)) (waterBox m.Te m.L)
      (H1H2H3.tcwBox hyp.Tmin hyp.Tmax hyp.Camin hyp.Camax hyp.Wmin hyp.Wmax))
    (hmesh : m.dx ≤ 1) :
    ∃ C₀, ∀ (s : WaterSide) r, r + 1 ≤ m.N → PrefixRate r m.dt (C₀ * (m.dx ^ 2 + m.dt))
      (fun k => m.dx / 2 * s.residual m pm ex k) := by
  obtain ⟨CT, CC, dT, dV, hs⟩ := phaseSensitivity_bounds_of_H1H2H3 hyp hfirst hT hV hTc hVc hRange
  exact scaled_waterBoundaryResidual_rate_of_wet_profiles p d hfirst hhigh hU hwet hmap hε hDw hT hV
    (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2) hmesh

end FVMNew.E2E
