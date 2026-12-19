import FVMNew.E2E.«06_RadialLemma3»
import FVMNew.E2E.«05e_SlopeBounds»

set_option maxHeartbeats 1000000

/-!
# E2E 06a: numerical tangent remainder estimate

First component of Lemma 3(ii): the nonlinear surface residual
`rTanNum = g(T,Ca) - Cf_Mr` is a second-order Taylor remainder.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Numerical tangent remainder at the surface. -/
def rTanNum (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  pm.g (S.T k j) (S.Ca k j) - S.Cfp k j m.Mr

/-- At the initial layer the tangent remainder vanishes under initial matching. -/
theorem rTanNum_zero_initial (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (hmatch : InitialMatch ex S) {j : ℕ} (hj : j ≤ m.M) :
    rTanNum m pm S 0 j = 0 := by
  have hinit := hmatch.2 j hj m.Mr (le_refl _)
  have hsurf := ex.surface 0 j (by have := m.hN; omega) hj
  have ht := (hmatch.1 j hj).1
  have hc := (hmatch.1 j hj).2.1
  unfold rTanNum
  rw [hinit, ht, hc]
  linarith

/-- For `k ≥ 1`, `rTanNum` is exactly the quadratic remainder of `g` at layer `k-1`. -/
theorem rTanNum_eq_second_remainder (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k j : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ m.N) (hj : j ≤ m.M) :
    rTanNum m pm S k j
      = pm.g (S.T k j) (S.Ca k j) - pm.g (S.T (k - 1) j) (S.Ca (k - 1) j)
        - pm.alphaCa (S.T (k - 1) j) (S.Ca (k - 1) j)
            * (S.Ca k j - S.Ca (k - 1) j)
        + pm.alphaT (S.T (k - 1) j) (S.Ca (k - 1) j)
            * (S.T k j - S.T (k - 1) j) := by
  have hkprev : k - 1 < m.N := by omega
  have hsurf := hs.radial_surface (k - 1) j hkprev hj
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hsurf' := hsurf
  rw [hk] at hsurf'
  unfold rTanNum
  rw [hsurf']
  ring

/-- Quadratic tangent remainder bound from `(H3)` (`g_tan2`). -/
theorem rTanNum_abs_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k j : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ m.N)
    (hj : j ≤ m.M)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hT0 : hyp.Tmin - deltaA m pm hyp ≤ S.T (k - 1) j)
    (hT0' : S.T (k - 1) j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC0 : hyp.Camin - deltaA m pm hyp ≤ S.Ca (k - 1) j)
    (hC0' : S.Ca (k - 1) j ≤ hyp.Camax + deltaA m pm hyp) :
    |rTanNum m pm S k j|
      ≤ hyp.Cg2 * ((S.T k j - S.T (k - 1) j) ^ 2
          + (S.Ca k j - S.Ca (k - 1) j) ^ 2) := by
  rw [rTanNum_eq_second_remainder S hs hk1 hkN hj]
  have h := hyp.g_tan2 (S.T k j) (S.Ca k j) (S.T (k - 1) j) (S.Ca (k - 1) j)
    hT1 hT2 hC1 hC2 hT0 hT0' hC0 hC0'
  -- `g_tan2` has the same sign convention as `rTanNum`
  exact h

/-- Exact decomposition of `Rtan` into a one-step exact tangent remainder at
the numerical base point and the numerical surface remainder. -/
theorem Rtan_decomp (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    Rtan m pm ex S k j
      = (pm.g (ex.Tex (k + 1) j) (ex.Caex (k + 1) j)
          - pm.g (ex.Tex k j) (ex.Caex k j)
          - pm.alphaCa (S.T k j) (S.Ca k j)
              * (ex.Caex (k + 1) j - ex.Caex k j)
          + pm.alphaT (S.T k j) (S.Ca k j)
              * (ex.Tex (k + 1) j - ex.Tex k j)) / m.dt
        - rTanNum m pm S k j / m.dt := by
  have hsurf := hs.radial_surface k j hk hj
  have hex1 := ex.surface (k + 1) j (by omega) hj
  have hex0 := ex.surface k j (by omega) hj
  unfold Rtan rTanNum dtErrEta dtErrCa dtErrT errEta errCa errT
  rw [hex1, hex0, hsurf]
  field_simp [ne_of_gt m.dt_pos]
  ring

/-- Explicit quantitative form of the tangent boundary remainder estimate. -/
theorem lemma3_tan_dt_bound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {k j : ℕ} (hk : k < m.N) (hk1 : 1 ≤ k) (hj : j ≤ m.M)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hT0 : hyp.Tmin - deltaA m pm hyp ≤ S.T (k - 1) j)
    (hT0' : S.T (k - 1) j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC0 : hyp.Camin - deltaA m pm hyp ≤ S.Ca (k - 1) j)
    (hC0' : S.Ca (k - 1) j ≤ hyp.Camax + deltaA m pm hyp) :
    |Rtan m pm ex S k j|
      ≤ (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
          + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
              * (m.dt * (reg.ETt + reg.ECat))) / m.dt
        + hyp.Cg2 * ((S.T k j - S.T (k - 1) j) ^ 2
            + (S.Ca k j - S.Ca (k - 1) j) ^ 2) / m.dt := by
  have hk_le : k ≤ m.N := le_of_lt hk
  have hk1_le : k + 1 ≤ m.N := by omega
  have hprev : k - 1 < m.N := by omega
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hδ := deltaA_pos m pm hyp
  have hTex0 := hrange.T_mem k hk_le j hj
  have hCex0 := hrange.Ca_mem k hk_le j hj
  have hTex1 := hrange.T_mem (k + 1) hk1_le j hj
  have hCex1 := hrange.Ca_mem (k + 1) hk1_le j hj
  have hTex0l : hyp.Tmin - deltaA m pm hyp ≤ ex.Tex k j := by linarith [hTex0.1]
  have hTex0u : ex.Tex k j ≤ hyp.Tmax + deltaA m pm hyp := by linarith [hTex0.2]
  have hCex0l : hyp.Camin - deltaA m pm hyp ≤ ex.Caex k j := by linarith [hCex0.1]
  have hCex0u : ex.Caex k j ≤ hyp.Camax + deltaA m pm hyp := by linarith [hCex0.2]
  have hTex1l : hyp.Tmin - deltaA m pm hyp ≤ ex.Tex (k + 1) j := by linarith [hTex1.1]
  have hTex1u : ex.Tex (k + 1) j ≤ hyp.Tmax + deltaA m pm hyp := by linarith [hTex1.2]
  have hCex1l : hyp.Camin - deltaA m pm hyp ≤ ex.Caex (k + 1) j := by linarith [hCex1.1]
  have hCex1u : ex.Caex (k + 1) j ≤ hyp.Camax + deltaA m pm hyp := by linarith [hCex1.2]
  have hTex := reg.T_time k hk j hj
  have hCex := reg.Ca_time k hk j hj
  -- exact first-order Taylor remainder at `U^k`
  have hRex0 := hyp.g_tan2 (ex.Tex (k + 1) j) (ex.Caex (k + 1) j)
    (ex.Tex k j) (ex.Caex k j) hTex1l hTex1u hCex1l hCex1u hTex0l hTex0u hCex0l hCex0u
  have hRex : |pm.g (ex.Tex (k + 1) j) (ex.Caex (k + 1) j)
        - pm.g (ex.Tex k j) (ex.Caex k j)
        - pm.alphaCa (ex.Tex k j) (ex.Caex k j)
            * (ex.Caex (k + 1) j - ex.Caex k j)
        + pm.alphaT (ex.Tex k j) (ex.Caex k j)
            * (ex.Tex (k + 1) j - ex.Tex k j)|
      ≤ hyp.Cg2 * ((ex.Tex (k + 1) j - ex.Tex k j) ^ 2
          + (ex.Caex (k + 1) j - ex.Caex k j) ^ 2) := hRex0
  -- Lipschitz increment of the gradient between exact and numerical base points
  have hE_t : errT ex S k j = ex.Tex k j - S.T k j := rfl
  have hE_c : errCa ex S k j = ex.Caex k j - S.Ca k j := rfl
  have hLipC := hyp.alphaCa_lip (ex.Tex k j) (ex.Caex k j) (S.T k j) (S.Ca k j)
    hTex0l hTex0u hCex0l hCex0u hT1 hT2 hC1 hC2
  have hLipT := hyp.alphaT_lip (ex.Tex k j) (ex.Caex k j) (S.T k j) (S.Ca k j)
    hTex0l hTex0u hCex0l hCex0u hT1 hT2 hC1 hC2
  have hLipC' : |pm.alphaCa (ex.Tex k j) (ex.Caex k j)
      - pm.alphaCa (S.T k j) (S.Ca k j)|
      ≤ hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|) := by
    simpa [hE_t, hE_c] using hLipC
  have hLipT' : |pm.alphaT (ex.Tex k j) (ex.Caex k j)
      - pm.alphaT (S.T k j) (S.Ca k j)|
      ≤ hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|) := by
    simpa [hE_t, hE_c] using hLipT
  have hCross : |(pm.alphaCa (ex.Tex k j) (ex.Caex k j)
          - pm.alphaCa (S.T k j) (S.Ca k j))
          * (ex.Caex (k + 1) j - ex.Caex k j)
        - (pm.alphaT (ex.Tex k j) (ex.Caex k j)
          - pm.alphaT (S.T k j) (S.Ca k j))
          * (ex.Tex (k + 1) j - ex.Tex k j)|
      ≤ hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
          * (m.dt * (reg.ETt + reg.ECat)) := by
    have hsum0 := abs_add_le
      ((pm.alphaCa (ex.Tex k j) (ex.Caex k j)
          - pm.alphaCa (S.T k j) (S.Ca k j))
          * (ex.Caex (k + 1) j - ex.Caex k j))
      (-((pm.alphaT (ex.Tex k j) (ex.Caex k j)
          - pm.alphaT (S.T k j) (S.Ca k j))
          * (ex.Tex (k + 1) j - ex.Tex k j)))
    have hsum : |(pm.alphaCa (ex.Tex k j) (ex.Caex k j)
            - pm.alphaCa (S.T k j) (S.Ca k j))
            * (ex.Caex (k + 1) j - ex.Caex k j)
          - (pm.alphaT (ex.Tex k j) (ex.Caex k j)
            - pm.alphaT (S.T k j) (S.Ca k j))
            * (ex.Tex (k + 1) j - ex.Tex k j)|
        ≤ |(pm.alphaCa (ex.Tex k j) (ex.Caex k j)
            - pm.alphaCa (S.T k j) (S.Ca k j))
            * (ex.Caex (k + 1) j - ex.Caex k j)|
          + |(pm.alphaT (ex.Tex k j) (ex.Caex k j)
            - pm.alphaT (S.T k j) (S.Ca k j))
            * (ex.Tex (k + 1) j - ex.Tex k j)| := by
      simpa [sub_eq_add_neg, abs_neg] using hsum0
    rw [abs_mul, abs_mul] at hsum
    have hcoefnn : 0 ≤ hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|) :=
      mul_nonneg hyp.Cg3_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hb1 := mul_le_mul hLipC' hCex (abs_nonneg _) hcoefnn
    have hb2 := mul_le_mul hLipT' hTex (abs_nonneg _) hcoefnn
    have hsum2 := hsum.trans (add_le_add hb1 hb2)
    have hEq : hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
          * (m.dt * reg.ECat)
        + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
          * (m.dt * reg.ETt)
        = hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
          * (m.dt * (reg.ETt + reg.ECat)) := by ring
    exact hsum2.trans (le_of_eq hEq)
  let U1 := pm.g (ex.Tex (k + 1) j) (ex.Caex (k + 1) j)
  let U0 := pm.g (ex.Tex k j) (ex.Caex k j)
  let u0 := pm.g (S.T k j) (S.Ca k j)
  let dCa := ex.Caex (k + 1) j - ex.Caex k j
  let dT := ex.Tex (k + 1) j - ex.Tex k j
  have hA_split :
      U1 - U0 - pm.alphaCa (S.T k j) (S.Ca k j) * dCa
        + pm.alphaT (S.T k j) (S.Ca k j) * dT
      = (U1 - U0 - pm.alphaCa (ex.Tex k j) (ex.Caex k j) * dCa
          + pm.alphaT (ex.Tex k j) (ex.Caex k j) * dT)
        + ((pm.alphaCa (ex.Tex k j) (ex.Caex k j)
              - pm.alphaCa (S.T k j) (S.Ca k j)) * dCa
          - (pm.alphaT (ex.Tex k j) (ex.Caex k j)
              - pm.alphaT (S.T k j) (S.Ca k j)) * dT) := by
    dsimp only [U1, U0, dCa, dT]
    ring
  have hA_bound :
      |U1 - U0 - pm.alphaCa (S.T k j) (S.Ca k j) * dCa
        + pm.alphaT (S.T k j) (S.Ca k j) * dT|
      ≤ hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
        + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
            * (m.dt * (reg.ETt + reg.ECat)) := by
    rw [hA_split]
    have htri := abs_add_le
      (U1 - U0 - pm.alphaCa (ex.Tex k j) (ex.Caex k j) * dCa
        + pm.alphaT (ex.Tex k j) (ex.Caex k j) * dT)
      ((pm.alphaCa (ex.Tex k j) (ex.Caex k j)
            - pm.alphaCa (S.T k j) (S.Ca k j)) * dCa
        - (pm.alphaT (ex.Tex k j) (ex.Caex k j)
            - pm.alphaT (S.T k j) (S.Ca k j)) * dT)
    have hRe2 : |U1 - U0 - pm.alphaCa (ex.Tex k j) (ex.Caex k j) * dCa
        + pm.alphaT (ex.Tex k j) (ex.Caex k j) * dT|
        ≤ hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2) := by
      have hsqT : (ex.Tex (k + 1) j - ex.Tex k j) ^ 2 ≤ (m.dt * reg.ETt) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hTex 2
      have hsqC : (ex.Caex (k + 1) j - ex.Caex k j) ^ 2 ≤ (m.dt * reg.ECat) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hCex 2
      have hlen : 0 ≤ hyp.Cg2 := hyp.Cg2_nonneg
      have := mul_le_mul_of_nonneg_left (add_le_add hsqT hsqC) hlen
      simpa [U1, U0, dCa, dT] using hRex.trans this
    exact htri.trans (add_le_add hRe2 hCross)
  have hdecomp := Rtan_decomp ex S hs hk hj
  rw [hdecomp]
  have hnum := rTanNum_abs_le hyp S hs hk1 hk_le hj hT1 hT2 hC1 hC2 hT0 hT0' hC0 hC0'
  have htri : |U1 - U0 - pm.alphaCa (S.T k j) (S.Ca k j) * dCa
        + pm.alphaT (S.T k j) (S.Ca k j) * dT - rTanNum m pm S k j|
      ≤ |U1 - U0 - pm.alphaCa (S.T k j) (S.Ca k j) * dCa
        + pm.alphaT (S.T k j) (S.Ca k j) * dT|
        + |rTanNum m pm S k j| := abs_sub _ _
  have hsum := htri.trans (add_le_add hA_bound hnum)
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt m.dt_pos)
  have hleft : |U1 - U0 - pm.alphaCa (S.T k j) (S.Ca k j) * dCa
        + pm.alphaT (S.T k j) (S.Ca k j) * dT - rTanNum m pm S k j| / m.dt
      = |(U1 - U0 - pm.alphaCa (S.T k j) (S.Ca k j) * dCa
        + pm.alphaT (S.T k j) (S.Ca k j) * dT) / m.dt
        - rTanNum m pm S k j / m.dt| := by
    rw [← sub_div]
    rw [abs_div, abs_of_pos m.dt_pos]
  rw [hleft] at hdiv
  have hright : (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
        + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
            * (m.dt * (reg.ETt + reg.ECat))
        + hyp.Cg2 * ((S.T k j - S.T (k - 1) j) ^ 2
          + (S.Ca k j - S.Ca (k - 1) j) ^ 2)) / m.dt
      = (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
          + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
              * (m.dt * (reg.ETt + reg.ECat))) / m.dt
        + hyp.Cg2 * ((S.T k j - S.T (k - 1) j) ^ 2
            + (S.Ca k j - S.Ca (k - 1) j) ^ 2) / m.dt := by ring
  rw [hright] at hdiv
  exact hdiv

/-- Linearized form of the tangent remainder estimate, directly suitable for
the `J_1` estimate of Module 09. -/
theorem lemma3_tan_dt_bound_linear (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} {k j : ℕ} (hk : k < m.N) (hk1 : 1 ≤ k) (hj : j ≤ m.M)
    (hE0 : 0 ≤ E0) (hmain : MainH1Bound m pm ex S E0 k)
    (hmainPrev : MainH1Bound m pm ex S E0 (k - 1))
    (hcond : AprioriStepCond m pm hyp tb E0)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2 : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2 : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hT0 : hyp.Tmin - deltaA m pm hyp ≤ S.T (k - 1) j)
    (hT0' : S.T (k - 1) j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC0 : hyp.Camin - deltaA m pm hyp ≤ S.Ca (k - 1) j)
    (hC0' : S.Ca (k - 1) j ≤ hyp.Camax + deltaA m pm hyp) :
    |Rtan m pm ex S k j|
      ≤ (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
          + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
              * (m.dt * (reg.ETt + reg.ECat))) / m.dt
        + 2 * hyp.Cg2 * m.dt * (reg.ETt ^ 2 + reg.ECat ^ 2)
        + 4 * hyp.Cg2 * (deltaA m pm hyp * Real.sqrt m.dx)
            * (|dtErrT m ex S (k - 1) j| + |dtErrCa m ex S (k - 1) j|) := by
  have hbase := lemma3_tan_dt_bound hyp ex S hs reg hrange hk hk1 hj
    hT1 hT2 hC1 hC2 hT0 hT0' hC0 hC0'
  have hdt : 0 < m.dt := m.dt_pos
  have hsqrt : 0 ≤ Real.sqrt m.dx := Real.sqrt_nonneg m.dx
  have hδ : 0 ≤ deltaA m pm hyp := le_of_lt (deltaA_pos m pm hyp)
  have hB : 0 ≤ 2 * deltaA m pm hyp * Real.sqrt m.dx := by positivity
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hE1T := abs_errT_le_delta hyp tb ex S hE0 hmain hj hcond
  -- the previous term uses the induction bound at layer `k-1`
  have hE0T := abs_errT_le_delta hyp tb ex S hE0 hmainPrev hj hcond
  have hE1C := abs_errCa_le_delta hyp tb ex S hE0 hmain hj hcond
  have hE0C := abs_errCa_le_delta hyp tb ex S hE0 hmainPrev hj hcond
  have hbTabs : |errT ex S k j - errT ex S (k - 1) j|
      ≤ 2 * deltaA m pm hyp * Real.sqrt m.dx := by
    calc |errT ex S k j - errT ex S (k - 1) j|
        ≤ |errT ex S k j| + |errT ex S (k - 1) j| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (errT ex S k j) (-errT ex S (k - 1) j)
      _ ≤ deltaA m pm hyp * Real.sqrt m.dx + deltaA m pm hyp * Real.sqrt m.dx :=
          add_le_add hE1T hE0T
      _ = 2 * deltaA m pm hyp * Real.sqrt m.dx := by ring
  have hbCabs : |errCa ex S k j - errCa ex S (k - 1) j|
      ≤ 2 * deltaA m pm hyp * Real.sqrt m.dx := by
    calc |errCa ex S k j - errCa ex S (k - 1) j|
        ≤ |errCa ex S k j| + |errCa ex S (k - 1) j| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (errCa ex S k j) (-errCa ex S (k - 1) j)
      _ ≤ deltaA m pm hyp * Real.sqrt m.dx + deltaA m pm hyp * Real.sqrt m.dx :=
          add_le_add hE1C hE0C
      _ = 2 * deltaA m pm hyp * Real.sqrt m.dx := by ring
  have hbt : errT ex S k j - errT ex S (k - 1) j
      = m.dt * dtErrT m ex S (k - 1) j := by
    unfold dtErrT
    rw [hk_eq]
    field_simp [ne_of_gt hdt]
  have hbc : errCa ex S k j - errCa ex S (k - 1) j
      = m.dt * dtErrCa m ex S (k - 1) j := by
    unfold dtErrCa
    rw [hk_eq]
    field_simp [ne_of_gt hdt]
  have hincT : (S.T k j - S.T (k - 1) j) ^ 2 / m.dt
      ≤ 2 * m.dt * reg.ETt ^ 2
        + 4 * deltaA m pm hyp * Real.sqrt m.dx * |dtErrT m ex S (k - 1) j| := by
    have hsd : S.T k j - S.T (k - 1) j
        = (ex.Tex k j - ex.Tex (k - 1) j)
          - (errT ex S k j - errT ex S (k - 1) j) := by
      simp [errT]
      ring
    have hsq : (S.T k j - S.T (k - 1) j) ^ 2
        ≤ 2 * (ex.Tex k j - ex.Tex (k - 1) j) ^ 2
          + 2 * (errT ex S k j - errT ex S (k - 1) j) ^ 2 := by
      rw [hsd]
      nlinarith [sq_nonneg ((ex.Tex k j - ex.Tex (k - 1) j)
        + (errT ex S k j - errT ex S (k - 1) j))]
    have htexAbs : |ex.Tex k j - ex.Tex (k - 1) j| ≤ m.dt * reg.ETt := by
      have hkprev : k - 1 < m.N := by omega
      have htime := reg.T_time (k - 1) hkprev j hj
      have hk' : k - 1 + 1 = k := hk_eq
      simpa [hk'] using htime
    have htexSq : (ex.Tex k j - ex.Tex (k - 1) j) ^ 2
        ≤ (m.dt * reg.ETt) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htexAbs 2
    have hbT2 : (errT ex S k j - errT ex S (k - 1) j) ^ 2
        ≤ (2 * deltaA m pm hyp * Real.sqrt m.dx)
          * (m.dt * |dtErrT m ex S (k - 1) j|) := by
      rw [hbt, ← sq_abs]
      have h1 : |m.dt * dtErrT m ex S (k - 1) j|
          ≤ 2 * deltaA m pm hyp * Real.sqrt m.dx := by
        rw [abs_mul, abs_of_pos hdt]
        simpa [hbt, abs_mul, abs_of_pos hdt] using hbTabs
      calc |m.dt * dtErrT m ex S (k - 1) j| ^ 2
          = |m.dt * dtErrT m ex S (k - 1) j|
              * |m.dt * dtErrT m ex S (k - 1) j| := by rw [sq]
        _ ≤ (2 * deltaA m pm hyp * Real.sqrt m.dx)
              * |m.dt * dtErrT m ex S (k - 1) j| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = (2 * deltaA m pm hyp * Real.sqrt m.dx)
              * (m.dt * |dtErrT m ex S (k - 1) j|) := by
            rw [abs_mul, abs_of_pos hdt]
    have hsq' := hsq.trans (add_le_add (mul_le_mul_of_nonneg_left htexSq (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hbT2 (by norm_num : (0:ℝ) ≤ 2)))
    rw [hsd]
    have hdiv := div_le_div_of_nonneg_right (hsq' :
      (S.T k j - S.T (k - 1) j) ^ 2 ≤
        2 * (m.dt * reg.ETt) ^ 2
          + 2 * ((2 * deltaA m pm hyp * Real.sqrt m.dx)
            * (m.dt * |dtErrT m ex S (k - 1) j|))) hdt.le
    field_simp [ne_of_gt hdt] at hdiv
    rw [div_le_iff₀ hdt]
    calc _ = (S.T k j - S.T (k - 1) j) ^ 2 := by rw [hsd]
      _ ≤ m.dt * (2 * (m.dt * reg.ETt ^ 2
            + 2 * deltaA m pm hyp * Real.sqrt m.dx * |dtErrT m ex S (k - 1) j|)) := by
              simpa [mul_assoc] using hdiv
      _ = (2 * m.dt * reg.ETt ^ 2
            + 4 * deltaA m pm hyp * Real.sqrt m.dx * |dtErrT m ex S (k - 1) j|) * m.dt := by ring
  have hincC : (S.Ca k j - S.Ca (k - 1) j) ^ 2 / m.dt
      ≤ 2 * m.dt * reg.ECat ^ 2
        + 4 * deltaA m pm hyp * Real.sqrt m.dx * |dtErrCa m ex S (k - 1) j| := by
    have hsd : S.Ca k j - S.Ca (k - 1) j
        = (ex.Caex k j - ex.Caex (k - 1) j)
          - (errCa ex S k j - errCa ex S (k - 1) j) := by
      simp [errCa]
      ring
    have hsq : (S.Ca k j - S.Ca (k - 1) j) ^ 2
        ≤ 2 * (ex.Caex k j - ex.Caex (k - 1) j) ^ 2
          + 2 * (errCa ex S k j - errCa ex S (k - 1) j) ^ 2 := by
      rw [hsd]
      nlinarith [sq_nonneg ((ex.Caex k j - ex.Caex (k - 1) j)
        + (errCa ex S k j - errCa ex S (k - 1) j))]
    have htexAbs : |ex.Caex k j - ex.Caex (k - 1) j| ≤ m.dt * reg.ECat := by
      have hkprev : k - 1 < m.N := by omega
      have htime := reg.Ca_time (k - 1) hkprev j hj
      simpa [hk_eq] using htime
    have htexSq : (ex.Caex k j - ex.Caex (k - 1) j) ^ 2
        ≤ (m.dt * reg.ECat) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htexAbs 2
    have hbC2 : (errCa ex S k j - errCa ex S (k - 1) j) ^ 2
        ≤ (2 * deltaA m pm hyp * Real.sqrt m.dx)
          * (m.dt * |dtErrCa m ex S (k - 1) j|) := by
      rw [hbc, ← sq_abs]
      have h1 : |m.dt * dtErrCa m ex S (k - 1) j|
          ≤ 2 * deltaA m pm hyp * Real.sqrt m.dx := by
        rw [abs_mul, abs_of_pos hdt]
        simpa [hbc, abs_mul, abs_of_pos hdt] using hbCabs
      calc |m.dt * dtErrCa m ex S (k - 1) j| ^ 2
          = |m.dt * dtErrCa m ex S (k - 1) j|
              * |m.dt * dtErrCa m ex S (k - 1) j| := by rw [sq]
        _ ≤ (2 * deltaA m pm hyp * Real.sqrt m.dx)
              * |m.dt * dtErrCa m ex S (k - 1) j| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = (2 * deltaA m pm hyp * Real.sqrt m.dx)
              * (m.dt * |dtErrCa m ex S (k - 1) j|) := by
            rw [abs_mul, abs_of_pos hdt]
    have hsq' := hsq.trans (add_le_add (mul_le_mul_of_nonneg_left htexSq (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hbC2 (by norm_num : (0:ℝ) ≤ 2)))
    rw [hsd]
    have hdiv := div_le_div_of_nonneg_right (hsq' :
      (S.Ca k j - S.Ca (k - 1) j) ^ 2 ≤
        2 * (m.dt * reg.ECat) ^ 2
          + 2 * ((2 * deltaA m pm hyp * Real.sqrt m.dx)
            * (m.dt * |dtErrCa m ex S (k - 1) j|))) hdt.le
    field_simp [ne_of_gt hdt] at hdiv
    rw [div_le_iff₀ hdt]
    calc _ = (S.Ca k j - S.Ca (k - 1) j) ^ 2 := by rw [hsd]
      _ ≤ m.dt * (2 * (m.dt * reg.ECat ^ 2
            + 2 * deltaA m pm hyp * Real.sqrt m.dx * |dtErrCa m ex S (k - 1) j|)) := by
              simpa [mul_assoc] using hdiv
      _ = (2 * m.dt * reg.ECat ^ 2
            + 4 * deltaA m pm hyp * Real.sqrt m.dx * |dtErrCa m ex S (k - 1) j|) * m.dt := by ring
  have hlast := add_le_add hincT hincC
  have hlast' := mul_le_mul_of_nonneg_left hlast hyp.Cg2_nonneg
  calc |Rtan m pm ex S k j|
      ≤ (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
          + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
              * (m.dt * (reg.ETt + reg.ECat))) / m.dt
        + hyp.Cg2 * ((S.T k j - S.T (k - 1) j) ^ 2
            + (S.Ca k j - S.Ca (k - 1) j) ^ 2) / m.dt := hbase
    _ = (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
          + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
              * (m.dt * (reg.ETt + reg.ECat))) / m.dt
        + hyp.Cg2 * ((S.T k j - S.T (k - 1) j) ^ 2 / m.dt
            + (S.Ca k j - S.Ca (k - 1) j) ^ 2 / m.dt) := by ring
    _ ≤ (hyp.Cg2 * ((m.dt * reg.ETt) ^ 2 + (m.dt * reg.ECat) ^ 2)
          + hyp.Cg3 * (|errT ex S k j| + |errCa ex S k j|)
              * (m.dt * (reg.ETt + reg.ECat))) / m.dt
        + 2 * hyp.Cg2 * m.dt * (reg.ETt ^ 2 + reg.ECat ^ 2)
        + 4 * hyp.Cg2 * (deltaA m pm hyp * Real.sqrt m.dx)
            * (|dtErrT m ex S (k - 1) j| + |dtErrCa m ex S (k - 1) j|) := by
      have hm := mul_le_mul_of_nonneg_left hlast hyp.Cg2_nonneg
      nlinarith

/-- The initial-layer (`k=0`) tangent boundary remainder is `O(Δt)`. -/
theorem lemma3_tan_dt_bound_zero (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hmatch : InitialMatch ex S) {j : ℕ} (hj : j ≤ m.M)
    (hT1 : hyp.Tmin - deltaA m pm hyp ≤ S.T 0 j)
    (hT2 : S.T 0 j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1 : hyp.Camin - deltaA m pm hyp ≤ S.Ca 0 j)
    (hC2 : S.Ca 0 j ≤ hyp.Camax + deltaA m pm hyp) :
    |Rtan m pm ex S 0 j|
      ≤ (hyp.gLip + hyp.alphaCaMax + hyp.alphaTMax)
          * (reg.ETt + reg.ECat) := by
  have hk0 : 0 < m.N := by have := m.hN; omega
  have hk1 : (0 : ℕ) < m.N := hk0
  have h0le : 0 ≤ m.N := by omega
  have h1le : 1 ≤ m.N := by omega
  have hδ := deltaA_pos m pm hyp
  have hTex0 := hrange.T_mem 0 h0le j hj
  have hCex0 := hrange.Ca_mem 0 h0le j hj
  have hTex1 := hrange.T_mem 1 h1le j hj
  have hCex1 := hrange.Ca_mem 1 h1le j hj
  have hTex0l : hyp.Tmin - deltaA m pm hyp ≤ ex.Tex 0 j := by linarith [hTex0.1]
  have hTex0u : ex.Tex 0 j ≤ hyp.Tmax + deltaA m pm hyp := by linarith [hTex0.2]
  have hCex0l : hyp.Camin - deltaA m pm hyp ≤ ex.Caex 0 j := by linarith [hCex0.1]
  have hCex0u : ex.Caex 0 j ≤ hyp.Camax + deltaA m pm hyp := by linarith [hCex0.2]
  have hTex1l : hyp.Tmin - deltaA m pm hyp ≤ ex.Tex 1 j := by linarith [hTex1.1]
  have hTex1u : ex.Tex 1 j ≤ hyp.Tmax + deltaA m pm hyp := by linarith [hTex1.2]
  have hCex1l : hyp.Camin - deltaA m pm hyp ≤ ex.Caex 1 j := by linarith [hCex1.1]
  have hCex1u : ex.Caex 1 j ≤ hyp.Camax + deltaA m pm hyp := by linarith [hCex1.2]
  have hTinc := reg.T_time 0 hk0 j hj
  have hCinc := reg.Ca_time 0 hk0 j hj
  have hg := hyp.g_lip (ex.Tex 1 j) (ex.Caex 1 j) (ex.Tex 0 j) (ex.Caex 0 j)
    hTex1l hTex1u hCex1l hCex1u hTex0l hTex0u hCex0l hCex0u
  have ha := (alphaCa_bounds (m := m) (pm := pm) hyp S 0 j hT1 hT2 hC1 hC2).2
  have ht := (alphaT_bounds (m := m) (pm := pm) hyp S 0 j hT1 hT2 hC1 hC2).2
  have hann : 0 ≤ pm.alphaCa (S.T 0 j) (S.Ca 0 j) :=
    le_trans (le_of_lt hyp.alphaCaMin_pos) (alphaCa_bounds (m := m) (pm := pm) hyp S 0 j hT1 hT2 hC1 hC2).1
  have htnn : 0 ≤ pm.alphaT (S.T 0 j) (S.Ca 0 j) :=
    le_trans (le_of_lt hyp.alphaTMin_pos) (alphaT_bounds (m := m) (pm := pm) hyp S 0 j hT1 hT2 hC1 hC2).1
  let dT := ex.Tex 1 j - ex.Tex 0 j
  let dCa := ex.Caex 1 j - ex.Caex 0 j
  have hA : (pm.g (ex.Tex 1 j) (ex.Caex 1 j)
        - pm.g (ex.Tex 0 j) (ex.Caex 0 j)
        - pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
        + pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT)
      = (pm.g (ex.Tex 1 j) (ex.Caex 1 j)
          - pm.g (ex.Tex 0 j) (ex.Caex 0 j))
        - (pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
          - pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT) := by ring
  have hAg : |pm.g (ex.Tex 1 j) (ex.Caex 1 j)
        - pm.g (ex.Tex 0 j) (ex.Caex 0 j)|
      ≤ hyp.gLip * (|dT| + |dCa|) := by
    simpa [dT, dCa] using hg
  have hAb : |pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
        - pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT|
      ≤ hyp.alphaCaMax * |dCa| + hyp.alphaTMax * |dT| := by
    calc |pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
          - pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT|
        ≤ |pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa|
            + |pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le
            (pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa)
            (-(pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT))
      _ ≤ hyp.alphaCaMax * |dCa| + hyp.alphaTMax * |dT| := by
        have haa : |pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa|
            ≤ hyp.alphaCaMax * |dCa| := by
          rw [abs_mul, abs_of_nonneg hann]
          exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        have htt : |pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT|
            ≤ hyp.alphaTMax * |dT| := by
          rw [abs_mul, abs_of_nonneg htnn]
          exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        exact add_le_add haa htt
  have hAtri : |(pm.g (ex.Tex 1 j) (ex.Caex 1 j)
          - pm.g (ex.Tex 0 j) (ex.Caex 0 j))
        - (pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
          - pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT)|
      ≤ hyp.gLip * (|dT| + |dCa|)
        + hyp.alphaCaMax * |dCa| + hyp.alphaTMax * |dT| := by
    calc _ ≤ |pm.g (ex.Tex 1 j) (ex.Caex 1 j)
              - pm.g (ex.Tex 0 j) (ex.Caex 0 j)|
            + |pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
              - pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT| := abs_sub _ _
      _ ≤ _ := by simpa [add_assoc] using add_le_add hAg hAb
  have hdtIncs : |dT| + |dCa| ≤ m.dt * (reg.ETt + reg.ECat) := by
    have h1 : |dT| ≤ m.dt * reg.ETt := by simpa [dT] using hTinc
    have h2 : |dCa| ≤ m.dt * reg.ECat := by simpa [dCa] using hCinc
    calc |dT| + |dCa| ≤ m.dt * reg.ETt + m.dt * reg.ECat := add_le_add h1 h2
      _ = m.dt * (reg.ETt + reg.ECat) := by ring
  have hnum : |pm.g (ex.Tex 1 j) (ex.Caex 1 j)
        - pm.g (ex.Tex 0 j) (ex.Caex 0 j)
        - pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
        + pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT|
      ≤ (hyp.gLip + hyp.alphaCaMax + hyp.alphaTMax)
          * (m.dt * (reg.ETt + reg.ECat)) := by
    rw [hA]
    have hmaxC : 0 ≤ hyp.alphaCaMax :=
      le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    have hmaxT : 0 ≤ hyp.alphaTMax :=
      le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    have h1 := mul_le_mul_of_nonneg_left hdtIncs hyp.gLip_nonneg
    have hdT : |dT| ≤ m.dt * (reg.ETt + reg.ECat) :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hdtIncs
    have hdC : |dCa| ≤ m.dt * (reg.ETt + reg.ECat) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hdtIncs
    have hAb' : hyp.alphaCaMax * |dCa| + hyp.alphaTMax * |dT|
        ≤ hyp.alphaCaMax * (m.dt * (reg.ETt + reg.ECat))
          + hyp.alphaTMax * (m.dt * (reg.ETt + reg.ECat)) :=
      add_le_add (mul_le_mul_of_nonneg_left hdC hmaxC)
        (mul_le_mul_of_nonneg_left hdT hmaxT)
    have h12 := add_le_add h1 hAb'
    have hEq : hyp.gLip * (m.dt * (reg.ETt + reg.ECat))
        + (hyp.alphaCaMax * (m.dt * (reg.ETt + reg.ECat))
          + hyp.alphaTMax * (m.dt * (reg.ETt + reg.ECat)))
        = (hyp.gLip + hyp.alphaCaMax + hyp.alphaTMax)
          * (m.dt * (reg.ETt + reg.ECat)) := by ring_nf
    exact hAtri.trans (by simpa [add_assoc] using h12.trans (le_of_eq hEq))
  have hdecomp := Rtan_decomp ex S hs hk0 hj
  have hzero := rTanNum_zero_initial ex S hs hmatch hj
  have hR : Rtan m pm ex S 0 j
      = (pm.g (ex.Tex 1 j) (ex.Caex 1 j)
          - pm.g (ex.Tex 0 j) (ex.Caex 0 j)
          - pm.alphaCa (S.T 0 j) (S.Ca 0 j) * dCa
          + pm.alphaT (S.T 0 j) (S.Ca 0 j) * dT) / m.dt := by
    dsimp only [dT, dCa]
    rw [hdecomp, hzero]
    simp
  rw [hR]
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt m.dt_pos)
  have hright : ((hyp.gLip + hyp.alphaCaMax + hyp.alphaTMax)
        * (m.dt * (reg.ETt + reg.ECat))) / m.dt
      = (hyp.gLip + hyp.alphaCaMax + hyp.alphaTMax)
          * (reg.ETt + reg.ECat) := by
    field_simp [ne_of_gt m.dt_pos]
  rw [hright] at hdiv
  rw [abs_div, abs_of_pos m.dt_pos]
  exact hdiv

end E2E
end FVMNew
