import FVMNew.E2E.«06_RadialLemma3»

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

end E2E
end FVMNew
