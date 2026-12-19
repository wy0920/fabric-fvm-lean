import FVMNew.E2E.«09ad_DwC2Deriv»

noncomputable section

open FVM
open scoped BigOperators
open intervalIntegral

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Mean derivative of `Dw` along the straight segment from `b` to `a`,
written as an integral over the unit parameter interval. -/
noncomputable def dwMean (pm : PhysModel) (a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv pm.Dw (b + t * (a - b))

theorem dwMean_mul_sub (hyp : H1H2H3 m pm) {a b : ℝ}
    (ha : a ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))
    (hb : b ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) :
    (a - b) * dwMean pm a b = pm.Dw a - pm.Dw b := by
  let s : Set ℝ := Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)
  have hsub : Set.uIcc b a ⊆ s := by
    rcases le_total b a with hba | hab
    · rw [Set.uIcc_of_le hba]
      intro x hx
      exact ⟨le_trans hb.1 hx.1, le_trans hx.2 ha.2⟩
    · rw [Set.uIcc_of_ge hab]
      intro x hx
      exact ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
  have h1 : ContDiffOn ℝ 1 pm.Dw (Set.uIcc b a) :=
    hyp.Dw_smooth.of_le (by norm_num) |>.mono hsub
  have hFTC : (∫ x in b..a, deriv pm.Dw x) = pm.Dw a - pm.Dw b :=
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc h1
  have hchange : (a - b) * dwMean pm a b = ∫ x in b..a, deriv pm.Dw x := by
    unfold dwMean
    have hpath : (fun t : ℝ => deriv pm.Dw (b + t * (a - b)))
        = fun t => deriv pm.Dw ((a - b) * t + b) := by
      funext t
      congr 1
      ring
    simp_rw [hpath]
    have h := intervalIntegral.smul_integral_comp_mul_add
      (f := fun x => deriv pm.Dw x) (a := (0 : ℝ)) (b := 1)
      (c := a - b) (d := b)
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, zero_add, sub_add_cancel] using h
  rw [hchange, hFTC]

end E2E
end FVMNew
