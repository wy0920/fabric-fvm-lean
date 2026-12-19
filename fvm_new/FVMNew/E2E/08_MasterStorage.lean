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

/-- A general sum lemma used to assemble pointwise storage lower bounds. -/
theorem weighted_storage_sum_ge (s : ℕ) (w vT vC vW aT aC aW : ℕ → ℝ) (c : ℝ)
    (hw : ∀ j ≤ s, 0 ≤ w j) (hc : 0 ≤ c)
    (hcoef : ∀ j ≤ s, c ≤ aT j ∧ c ≤ aC j ∧ c ≤ aW j) :
    c * (∑ j ∈ Finset.range (s + 1), w j * (vT j ^ 2 + vC j ^ 2 + vW j ^ 2))
      ≤ ∑ j ∈ Finset.range (s + 1),
          w j * (aT j * vT j ^ 2 + aC j * vC j ^ 2 + aW j * vW j ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjle : j ≤ s := by have := Finset.mem_range.mp hj; omega
  have hcT := (hcoef j hjle).1
  have hcC := (hcoef j hjle).2.1
  have hcW := (hcoef j hjle).2.2
  have hsqT := sq_nonneg (vT j)
  have hsqC := sq_nonneg (vC j)
  have hsqW := sq_nonneg (vW j)
  have hinner : c * (vT j ^ 2 + vC j ^ 2 + vW j ^ 2)
      ≤ aT j * vT j ^ 2 + aC j * vC j ^ 2 + aW j * vW j ^ 2 := by
    nlinarith [hcT, hcC, hcW, hsqT, hsqC, hsqW]
  calc c * (w j * (vT j ^ 2 + vC j ^ 2 + vW j ^ 2))
      = w j * (c * (vT j ^ 2 + vC j ^ 2 + vW j ^ 2)) := by ring
    _ ≤ w j * (aT j * vT j ^ 2 + aC j * vC j ^ 2 + aW j * vW j ^ 2) :=
      mul_le_mul_of_nonneg_left hinner (hw j hjle)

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

/-- **Equation `eq:lhs_storage`**: weighted summation of the pointwise
storage lower bounds. -/
theorem storageLhs_ge (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    cmac hyp * (
        normL2Sq m (dtErrT m ex S k)
        + normL2Sq m (dtErrCa m ex S k)
        + normL2Sq m (dtErrW m ex S k))
      ≤ storageLhs m pm ex S k := by
  let vT : ℕ → ℝ := fun j => dtErrT m ex S k j
  let vC : ℕ → ℝ := fun j => dtErrCa m ex S k j
  let vW : ℕ → ℝ := fun j => dtErrW m ex S k j
  let aT : ℕ → ℝ := fun j => cvN m pm S.W S.Cfp k j * muT m pm S k j
  let aC : ℕ → ℝ := fun j => epsN pm S.W k j * muC m pm S k j
  let aW : ℕ → ℝ := fun j => rhoSN pm S.W k j
  have hsum := weighted_storage_sum_ge m.M
    (fun j => FVM.trapW m.M j) vT vC vW aT aC aW (cmac hyp)
    (fun j hj => FVM.trapW_nonneg m.M j) (le_of_lt (cmac_pos hyp))
    (fun j hj => by
      have hc := storage_coeff_ge hyp S k j
        (hbox.T_low j hj) (hbox.T_high j hj)
        (hbox.Ca_low j hj) (hbox.Ca_high j hj)
        (hbox.W_low j hj) (hbox.W_high j hj)
        (hbox.Cf_low j hj) (hbox.Cf_high j hj)
        (hx0 j hj) (hxL j hj) ht0 htTe
      exact ⟨hc.1, hc.2.1, hc.2.2⟩)
  have hsumScaled := mul_le_mul_of_nonneg_left hsum (le_of_lt m.dx_pos)
  have hnormEq : cmac hyp * (
        normL2Sq m (dtErrT m ex S k)
        + normL2Sq m (dtErrCa m ex S k)
        + normL2Sq m (dtErrW m ex S k))
      = m.dx * (cmac hyp * (∑ j ∈ Finset.range (m.M + 1),
          FVM.trapW m.M j * (vT j ^ 2 + vC j ^ 2 + vW j ^ 2))) := by
    unfold normL2Sq FVM.ip
    have hsplit : (∑ j ∈ Finset.range (m.M + 1),
          FVM.trapW m.M j * (vT j ^ 2 + vC j ^ 2 + vW j ^ 2))
        = (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * vT j * vT j)
          + (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * vC j * vC j)
          + (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * vW j * vW j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsplit]
    ring
  rw [hnormEq]
  unfold storageLhs
  exact hsumScaled

/-- The storage lower bound under the standard a-priori hypotheses of
Lemma 2, without manually supplying an expanded-box predicate. -/
theorem storageLhs_ge_of_apriori (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E0 : ℝ} {k : ℕ} (hE0 : 0 ≤ E0)
    (hmain : MainH1Bound m pm ex S E0 k) (hk : k ≤ m.N)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    cmac hyp * (
        normL2Sq m (dtErrT m ex S k)
        + normL2Sq m (dtErrCa m ex S k)
        + normL2Sq m (dtErrW m ex S k))
      ≤ storageLhs m pm ex S k := by
  have hbox : LayerInExpanded m pm hyp S k :=
    { T_low := fun j hj => (apriori_domain_T (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hdx1 hk).1
      T_high := fun j hj => (apriori_domain_T (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hdx1 hk).2
      Ca_low := fun j hj => (apriori_domain_Ca (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hdx1 hk).1
      Ca_high := fun j hj => (apriori_domain_Ca (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hdx1 hk).2
      W_low := fun j hj => (apriori_domain_W (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hdx1 hk).1
      W_high := fun j hj => (apriori_domain_W (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hdx1 hk).2
      Cf_low := fun j hj => (apriori_domain_Cf (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hquad hk).1
      Cf_high := fun j hj => (apriori_domain_Cf (n := k) (j := j) hyp tb ex S hrange hE0 hmain hj hcond hquad hk).2 }
  exact storageLhs_ge hyp ex S k hbox hx0 hxL ht0 htTe

/-- Summed storage lower bound up to layer `r`. -/
theorem sum_storageLhs_ge_of_apriori (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E0 : ℝ} (hE0 : 0 ≤ E0) (r : ℕ)
    (hmain : ∀ k ≤ r, MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (hN : r ≤ m.N)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    cmac hyp * (∑ k ∈ Finset.range (r + 1),
        (normL2Sq m (dtErrT m ex S k)
          + normL2Sq m (dtErrCa m ex S k)
          + normL2Sq m (dtErrW m ex S k)))
      ≤ ∑ k ∈ Finset.range (r + 1), storageLhs m pm ex S k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hkrange
  have hk : k ≤ r := by have := Finset.mem_range.mp hkrange; omega
  have hkN : k ≤ m.N := le_trans hk hN
  exact storageLhs_ge_of_apriori hyp tb ex S reg hrange hquad hE0
    (hmain k hk) hkN hcond hdx1 hx0 hxL (ht0 k hk) (htTe k hk)

end E2E
end FVMNew
