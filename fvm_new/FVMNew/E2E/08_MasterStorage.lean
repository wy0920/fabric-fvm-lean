import FVMNew.E2E.«06a_TanRemainder»

/-!
# E2E 08: storage part of the master tested inequality

This file defines the positive storage coefficient `cmac` and proves the
lower bound `eq:lhs_storage` for the three macro dissipation terms.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Geometric/model lower bound on the macro storage coefficients. -/
def cmac (hyp : H1H2H3 m pm) : ℝ :=
  min (hyp.CvMin * (hyp.alphaTMin / hyp.lamMax))
    (min (hyp.epsMin * hyp.alphaCaMin) (pm.rho * (1 - pm.eps0)))

theorem cmac_pos (hyp : H1H2H3 m pm) : 0 < cmac hyp := by
  have hlamMax_pos : 0 < hyp.lamMax := lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le
  have h1 : 0 < hyp.CvMin * (hyp.alphaTMin / hyp.lamMax) :=
    mul_pos hyp.CvMin_pos (div_pos hyp.alphaTMin_pos hlamMax_pos)
  have h2 : 0 < hyp.epsMin * hyp.alphaCaMin := mul_pos hyp.epsMin_pos hyp.alphaCaMin_pos
  have h3 : 0 < pm.rho * (1 - pm.eps0) :=
    mul_pos hyp.rho_pos (sub_pos.mpr hyp.eps0_lt_one)
  unfold cmac
  exact lt_min h1 (lt_min h2 h3)

/-- The three macro storage terms in `eq:master_tested`. -/
def storageLhs (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j *
    (cvN m pm S.W S.Cfp k j * muT m pm S k j
        * (dtErrT m ex S k j) ^ 2
      + epsN pm S.W k j * muC m pm S k j
        * (dtErrCa m ex S k j) ^ 2
      + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)

/-- Pointwise expanded-box membership at one layer. -/
structure LayerInExpanded (m : MeshSpec) (pm : PhysModel)
    (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k : ℕ) : Prop where
  T_low : ∀ j ≤ m.M, hyp.Tmin - deltaA m pm hyp ≤ S.T k j
  T_high : ∀ j ≤ m.M, S.T k j ≤ hyp.Tmax + deltaA m pm hyp
  Ca_low : ∀ j ≤ m.M, hyp.Camin - deltaA m pm hyp ≤ S.Ca k j
  Ca_high : ∀ j ≤ m.M, S.Ca k j ≤ hyp.Camax + deltaA m pm hyp
  W_low : ∀ j ≤ m.M, hyp.Wmin - deltaA m pm hyp ≤ S.W k j
  W_high : ∀ j ≤ m.M, S.W k j ≤ hyp.Wmax + deltaA m pm hyp
  Cf_low : ∀ j ≤ m.M, hyp.Cfmin - deltaF hyp ≤ cfAvg m S.Cfp k j
  Cf_high : ∀ j ≤ m.M, cfAvg m S.Cfp k j ≤ hyp.Cfmax + deltaF hyp

/-- Pointwise lower bound for the three storage coefficients at layer `k`. -/
theorem storage_coeff_ge (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k j : ℕ)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1 : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2 : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hCf1 : hyp.Cfmin - deltaF hyp ≤ cfAvg m S.Cfp k j)
    (hCf2 : cfAvg m S.Cfp k j ≤ hyp.Cfmax + deltaF hyp)
    (hx : 0 ≤ (j : ℝ) * m.dx)
    (hxL : (j : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt)
    (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    cmac hyp ≤ cvN m pm S.W S.Cfp k j * muT m pm S k j
      ∧ cmac hyp ≤ epsN pm S.W k j * muC m pm S k j
      ∧ cmac hyp ≤ rhoSN pm S.W k j := by
  have hCv := hyp.Cv_ge (S.W k j) (cfAvg m S.Cfp k j) hW1 hW2 hCf1 hCf2
  have hlamMax_pos : 0 < hyp.lamMax := lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le
  have hlam := hyp.lam_ge ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  have hlamle := hyp.lam_le ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx hxL ht htTe
  have he := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1 hW2
  have heLe : 1 - epsN pm S.W k j ≤ 1 := by
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).1
    linarith [le_of_lt hyp.epsMin_pos, hb]
  have hμT : hyp.alphaTMin / hyp.lamMax ≤ muT m pm S k j := by
    have ha := (alphaT_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2).1
    have hdenpos : 0 < pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
        * (1 - epsN pm S.W k j) := mul_pos (lt_of_lt_of_le hyp.lamMin_pos hlam) he
    have hdenle : pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
        * (1 - epsN pm S.W k j) ≤ hyp.lamMax := by
      have h1 : pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
          * (1 - epsN pm S.W k j) ≤ pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) := by
        nlinarith [he.le, hlamle, hlam]
      exact h1.trans hlamle
    unfold muT
    rw [div_le_div_iff₀ hlamMax_pos hdenpos]
    nlinarith [mul_le_mul ha hdenle (le_of_lt hdenpos) (le_trans (le_of_lt hyp.alphaTMin_pos) ha)]
  have hcvmu : cmac hyp ≤ cvN m pm S.W S.Cfp k j * muT m pm S k j := by
    have hcv_nn : 0 ≤ hyp.CvMin := le_of_lt hyp.CvMin_pos
    have hmu_nn : 0 ≤ hyp.alphaTMin / hyp.lamMax := div_nonneg (le_of_lt hyp.alphaTMin_pos) (le_of_lt hlamMax_pos)
    have hc1 : hyp.CvMin * (hyp.alphaTMin / hyp.lamMax)
        ≤ cvN m pm S.W S.Cfp k j * muT m pm S k j :=
      mul_le_mul hCv hμT hmu_nn (le_trans hcv_nn hCv)
    exact le_trans (min_le_left _ _) hc1
  have hεmu : cmac hyp ≤ epsN pm S.W k j * muC m pm S k j := by
    have hεge := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).1
    have hα := (alphaCa_bounds (m := m) (pm := pm) hyp S k j hT1 hT2 hC1 hC2)
    have hmuC : hyp.alphaCaMin ≤ muC m pm S k j := by
      unfold muC
      rw [le_div_iff₀ he]
      nlinarith [mul_le_mul hα.1 heLe (le_of_lt he)
        (le_trans (le_of_lt hyp.alphaCaMin_pos) hα.1)]
    have hprod : hyp.epsMin * hyp.alphaCaMin ≤ epsN pm S.W k j * muC m pm S k j :=
      mul_le_mul hεge hmuC (le_of_lt hyp.alphaCaMin_pos) (le_trans (le_of_lt hyp.epsMin_pos) hεge)
    exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hprod
  have hρ : cmac hyp ≤ rhoSN pm S.W k j := by
    have hεle := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1 hW2).2
    have hε0 : epsN pm S.W k j ≤ pm.eps0 := hεle.trans hyp.epsMax_le_eps0
    have hprod : pm.rho * (1 - pm.eps0) ≤ rhoSN pm S.W k j := by
      unfold rhoSN
      have h1 : 1 - pm.eps0 ≤ 1 - epsN pm S.W k j := by linarith
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hyp.rho_pos)
    exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hprod
  exact ⟨hcvmu, hεmu, hρ⟩

end E2E
end FVMNew
