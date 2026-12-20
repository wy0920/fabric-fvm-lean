import FVMNew.E2E.«06g_WaterBoundaryContinuous»

/-! # From the continuous free-water PDE to the boundary sample identities

The physical equation is in non-divergence form: its second derivative
is multiplied by `ρ(1-ε)d_l`. The numerical face average is not used in
this section. Its mismatch with the continuous nodal coefficient is
estimated separately in `06f_WaterBoundaryRates`.
-/

noncomputable section

open Set FVM

namespace FVMNew.E2E

def waterBox (Te L : ℝ) : Set (ℝ × ℝ) := Icc 0 Te ×ˢ Icc 0 L

/-- Continuous free-water PDE data with the constitutive binding stated
only on the attained water range. The initial-time and boundary PDE are
not assumptions. Neumann data are needed only for positive times. -/
structure ContinuousWaterPDE (Te L : ℝ) (pm : PhysModel)
    (T V w : ℝ → ℝ → ℝ) (dl : ℝ → ℝ) : Prop where
  storageTimeContinuous : ContinuousOn (fun p : ℝ × ℝ =>
    pm.rho * (1 - pm.eps (w p.1 p.2)) * deriv (fun t => w t p.2) p.1) (waterBox Te L)
  diffusionContinuous : ContinuousOn (fun p : ℝ × ℝ =>
    pm.rho * (1 - pm.eps (w p.1 p.2)) * dl (w p.1 p.2) * iteratedDeriv 2 (w p.1) p.2)
    (waterBox Te L)
  sourceContinuous : ContinuousOn (fun p : ℝ × ℝ =>
    pm.GamCE (T p.1 p.2) (V p.1 p.2) (w p.1 p.2)) (waterBox Te L)
  diffusionBinding : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L,
    pm.Dw (w t x) = pm.rho * (1 - pm.eps (w t x)) * dl (w t x)
  equationInterior : ∀ t ∈ Ioo 0 Te, ∀ x ∈ Ioo 0 L,
    pm.rho * (1 - pm.eps (w t x)) * deriv (fun u => w u x) t =
      pm.rho * (1 - pm.eps (w t x)) * dl (w t x) * iteratedDeriv 2 (w t) x +
        pm.GamCE (T t x) (V t x) (w t x)
  neumann : ∀ t ∈ Ioc 0 Te, deriv (w t) 0 = 0 ∧ deriv (w t) L = 0

/-- Construct the continuity fields from the continuous profiles of the
individual factors, without presupposing continuity of the PDE residual. -/
theorem ContinuousWaterPDE.of_factors {Te L : ℝ} {pm : PhysModel}
    {T V w : ℝ → ℝ → ℝ} {dl : ℝ → ℝ}
    (hε : ContinuousOn (fun p : ℝ × ℝ => pm.eps (w p.1 p.2)) (waterBox Te L))
    (hd : ContinuousOn (fun p : ℝ × ℝ => dl (w p.1 p.2)) (waterBox Te L))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => w u p.2) p.1) (waterBox Te L))
    (hxx : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 2 (w p.1) p.2) (waterBox Te L))
    (hg : ContinuousOn (fun p : ℝ × ℝ => pm.GamCE (T p.1 p.2) (V p.1 p.2) (w p.1 p.2)) (waterBox Te L))
    (hb : ∀ t ∈ Icc 0 Te, ∀ x ∈ Icc 0 L,
      pm.Dw (w t x) = pm.rho * (1 - pm.eps (w t x)) * dl (w t x))
    (heq : ∀ t ∈ Ioo 0 Te, ∀ x ∈ Ioo 0 L,
      pm.rho * (1 - pm.eps (w t x)) * deriv (fun u => w u x) t =
        pm.rho * (1 - pm.eps (w t x)) * dl (w t x) * iteratedDeriv 2 (w t) x +
          pm.GamCE (T t x) (V t x) (w t x))
    (hn : ∀ t ∈ Ioc 0 Te, deriv (w t) 0 = 0 ∧ deriv (w t) L = 0) :
    ContinuousWaterPDE Te L pm T V w dl := by
  have hs : ContinuousOn (fun p : ℝ × ℝ => pm.rho * (1 - pm.eps (w p.1 p.2))) (waterBox Te L) :=
    (continuousOn_const.sub hε).const_mul pm.rho
  exact ⟨hs.mul ht, (hs.mul hd).mul hxx, hg, hb, heq, hn⟩

/-- The free-water equation extends to the closed rectangle by continuity,
including both corners at the initial time. -/
theorem ContinuousWaterPDE.equationClosed {Te L : ℝ} {pm : PhysModel}
    {T V w : ℝ → ℝ → ℝ} {dl : ℝ → ℝ}
    (d : ContinuousWaterPDE Te L pm T V w dl) (hTe : 0 < Te) (hL : 0 < L)
    {t x : ℝ} (ht : t ∈ Icc 0 Te) (hx : x ∈ Icc 0 L) :
    pm.rho * (1 - pm.eps (w t x)) * deriv (fun u => w u x) t =
      pm.Dw (w t x) * iteratedDeriv 2 (w t) x + pm.GamCE (T t x) (V t x) (w t x) := by
  let a := fun p : ℝ × ℝ => pm.rho * (1 - pm.eps (w p.1 p.2)) * deriv (fun u => w u p.2) p.1
  let b := fun p : ℝ × ℝ => pm.rho * (1 - pm.eps (w p.1 p.2)) * dl (w p.1 p.2) *
    iteratedDeriv 2 (w p.1) p.2 + pm.GamCE (T p.1 p.2) (V p.1 p.2) (w p.1 p.2)
  have heq : EqOn a b (Ioo 0 Te ×ˢ Ioo 0 L) := fun ⟨t, x⟩ hp => d.equationInterior t hp.1 x hp.2
  have hsub : Ioo 0 Te ×ˢ Ioo 0 L ⊆ waterBox Te L := fun _ hp =>
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hcl : waterBox Te L ⊆ closure (Ioo 0 Te ×ˢ Ioo 0 L) := by
    rw [closure_prod_eq, closure_Ioo hTe.ne, closure_Ioo hL.ne]
    exact Subset.rfl
  rw [d.diffusionBinding t ht x hx]
  exact heq.of_subset_closure d.storageTimeContinuous (d.diffusionContinuous.add d.sourceContinuous)
    hsub hcl (show (t, x) ∈ waterBox Te L from ⟨ht, hx⟩)

/-- The three macro fields in the exact data are samples of the same
continuous fields used in the PDE. Radial fields are not constrained here. -/
structure MacroExactSamples {m : MeshSpec} {pm : PhysModel} (ex : ExactSolutionData m pm)
    (T V w : ℝ → ℝ → ℝ) : Prop where
  temperature : ∀ k ≤ m.N, ∀ j ≤ m.M, ex.Tex k j = T (k * m.dt) (j * m.dx)
  vapor : ∀ k ≤ m.N, ∀ j ≤ m.M, ex.Caex k j = V (k * m.dt) (j * m.dx)
  water : ∀ k ≤ m.N, ∀ j ≤ m.M, ex.Wex k j = w (k * m.dt) (j * m.dx)

private theorem waterBoundary_node_coord (m : MeshSpec) (s : WaterSide) :
    (s.node m : ℝ) * m.dx = s.point m := by
  have hM : (m.M : ℝ) ≠ 0 := by exact_mod_cast (show m.M ≠ 0 by have := m.hM; omega)
  cases s
  · simp [WaterSide.node, WaterSide.point]
  · simp only [WaterSide.node, WaterSide.point, MeshSpec.dx]
    field_simp

private theorem waterBoundary_neighbor_coord (m : MeshSpec) (s : WaterSide) :
    (s.neighbor m : ℝ) * m.dx = s.inward m := by
  have hM : (m.M : ℝ) * m.dx = m.L := waterBoundary_node_coord m WaterSide.right
  cases s
  · simp [WaterSide.neighbor, WaterSide.inward]
  · have hm : 1 ≤ m.M := by have := m.hM; omega
    simp only [WaterSide.neighbor, WaterSide.inward, Nat.cast_sub hm, Nat.cast_one]
    rw [sub_mul, one_mul, hM]

/-- Produce the local PDE and all three endpoint sample interfaces at either
side from global macro sampling. In particular the old-layer `k = 0` PDE
is obtained by closure, not imposed on the array. -/
theorem ContinuousWaterPDE.boundarySamples {m : MeshSpec} {pm : PhysModel}
    {ex : ExactSolutionData m pm} {T V w : ℝ → ℝ → ℝ} {dl : ℝ → ℝ} {r : ℕ}
    (p : ContinuousWaterPDE m.Te m.L pm T V w dl) (d : MacroExactSamples ex T V w)
    (s : WaterSide) (hr : r + 1 ≤ m.N) :
    WaterBoundaryExact m pm ex s w r ∧
    (∀ k ≤ r + 1, ex.Tex k (s.node m) = T (k * m.dt) (s.point m)) ∧
    (∀ k ≤ r + 1, ex.Caex k (s.node m) = V (k * m.dt) (s.point m)) := by
  have hn : s.node m ≤ m.M := by cases s <;> simp [WaterSide.node]
  have hi : s.neighbor m ≤ m.M := by
    cases s
    · exact (by have := m.hM; omega : 1 ≤ m.M)
    · exact Nat.sub_le _ _
  have hTs (k : ℕ) (hk : k ≤ r + 1) : ex.Tex k (s.node m) = T (k * m.dt) (s.point m) := by
    simpa only [waterBoundary_node_coord] using d.temperature k (hk.trans hr) _ hn
  have hVs (k : ℕ) (hk : k ≤ r + 1) : ex.Caex k (s.node m) = V (k * m.dt) (s.point m) := by
    simpa only [waterBoundary_node_coord] using d.vapor k (hk.trans hr) _ hn
  have hWs (k : ℕ) (hk : k ≤ r + 1) : ex.Wex k (s.node m) = w (k * m.dt) (s.point m) := by
    simpa only [waterBoundary_node_coord] using d.water k (hk.trans hr) _ hn
  refine ⟨⟨hWs, ?_, ?_, ?_⟩, hTs, hVs⟩
  · intro k hk
    simpa only [waterBoundary_neighbor_coord] using d.water k (hk.trans hr) _ hi
  · intro k hk
    have ht : ((k + 1 : ℕ) : ℝ) * m.dt ∈ Ioc 0 m.Te :=
      ⟨mul_pos (by positivity) m.dt_pos, waterBoundary_time_le m (by omega)⟩
    cases s
    · exact (p.neumann _ ht).1
    · exact (p.neumann _ ht).2
  · intro k hk
    unfold rhoSN epsN dwN gamN
    rw [hWs k (by omega), hTs k (by omega), hVs k (by omega)]
    exact p.equationClosed m.hTe m.hL ⟨mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le,
      waterBoundary_time_le m (by omega)⟩ (waterBoundary_geometry m s).1

end FVMNew.E2E
