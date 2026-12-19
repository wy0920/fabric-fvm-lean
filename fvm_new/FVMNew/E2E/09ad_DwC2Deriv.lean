import FVMNew.E2E.«09ac_CleanJ4FullSum»

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- From `Dw_smooth` (C² on the compact expanded interval), the derivative
`Dw'` is Lipschitz there. -/
theorem exists_dw_derivWithin_lipschitz (hyp : H1H2H3 m pm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta),
      ∀ y ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta),
        |derivWithin pm.Dw (Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) x
          - derivWithin pm.Dw (Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) y|
        ≤ K * |x - y| := by
  let s : Set ℝ := Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)
  have hlt : hyp.Wmin - hyp.delta < hyp.Wmax + hyp.delta := by
    linarith [hyp.Wmin_le, hyp.delta_pos]
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hlt
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ pm.Dw s) s :=
    hyp.Dw_smooth.fderivWithin hu (by norm_num)
  obtain ⟨K, hK⟩ := hfd.exists_lipschitzOnWith (by norm_num)
    (convex_Icc _ _) isCompact_Icc
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro x hx y hy
  have hdist := hK.dist_le_mul x hx y hy
  have hdist' : dist (fderivWithin ℝ pm.Dw s x) (fderivWithin ℝ pm.Dw s y)
      ≤ (K : ℝ) * |x - y| := by
    simpa [Real.dist_eq, dist_eq_norm] using hdist
  let L : (ℝ →L[ℝ] ℝ) := fderivWithin ℝ pm.Dw s x - fderivWithin ℝ pm.Dw s y
  have hL : ‖L‖ ≤ (K : ℝ) * |x - y| := by
    simpa [L, dist_eq_norm] using hdist'
  have happ : L 1 = derivWithin pm.Dw s x - derivWithin pm.Dw s y := by
    simp [L, fderivWithin_derivWithin]
  have hnorm := L.le_opNorm 1
  have hval : |derivWithin pm.Dw s x - derivWithin pm.Dw s y| ≤ ‖L‖ := by
    simpa [happ, Real.norm_eq_abs] using hnorm
  exact hval.trans hL

/-- A chosen Lipschitz constant for `Dw'` on the expanded interval. -/
noncomputable def dwDerivLip (hyp : H1H2H3 m pm) : ℝ :=
  Classical.choose (exists_dw_derivWithin_lipschitz (m := m) (pm := pm) hyp)

theorem dwDerivLip_nonneg (hyp : H1H2H3 m pm) : 0 ≤ dwDerivLip (m := m) (pm := pm) hyp :=
  (Classical.choose_spec (exists_dw_derivWithin_lipschitz (m := m) (pm := pm) hyp)).1

theorem dwDerivLip_lipschitz (hyp : H1H2H3 m pm) :
    ∀ x ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta),
      ∀ y ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta),
        |derivWithin pm.Dw (Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) x
          - derivWithin pm.Dw (Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) y|
        ≤ dwDerivLip (m := m) (pm := pm) hyp * |x - y| :=
  (Classical.choose_spec (exists_dw_derivWithin_lipschitz (m := m) (pm := pm) hyp)).2

end E2E
end FVMNew
