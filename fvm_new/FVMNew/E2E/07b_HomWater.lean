import FVMNew.E2E.«07a_HomogeneousMacro»
import FVMNew.E2E.«08_MasterStorage»
import FVM.Model.Solvability

/-! The homogeneous water block obeys a maximum principle: the interior
operator is an average diffusivity times a centered second difference.
Both Neumann half-cells also have nonpositive flux at a maximum. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {S : FourVarSolution m pm} {l : ℕ}

/-- With zero phase source, the homogeneous water rows force the solution to
vanish on every physical node, without a time-step smallness hypothesis. -/
theorem HomogeneousMacro.water_zero_of_hatGam (Z : HomogeneousMacro m pm S l)
    (h : H1H2H3 m pm) (box : LayerInExpanded m pm h S l)
    (hΓ : ∀ j ≤ m.M, hatGam pm S l j Z.dT Z.dCa = 0) : ∀ j ≤ m.M, Z.dW j = 0 := by
  have hM : 1 ≤ m.M := by have := m.hM; omega
  -- The existing maximum principle is stated on `Grid = ℕ → ℝ`. Extend
  -- only the coefficients outside the physical stencil; no unknowns change.
  let a (j : ℕ) := if j ≤ m.M then rhoSN pm S.W l j else 1
  let K (i : ℕ) := if i < m.M then dwFace pm S.W l i else 0
  apply FVM.W_step_zero hM m.dx_pos m.dt_pos (a := a) (K := K)
  · intro j
    by_cases hj : j ≤ m.M
    · simp only [a, ite_eq_left hj, rhoSN, epsN]
      apply mul_pos h.rho_pos (sub_pos.mpr _)
      exact ((h.eps_le _ (box.W_low j hj) (box.W_high j hj)).trans h.epsMax_le_eps0).trans_lt h.eps0_lt_one
    · simp [a,hj]
  · intro i
    by_cases hi : i < m.M
    · have hp (j : ℕ) (hj : j ≤ m.M) := h.DwMin_pos.trans_le (h.Dw_ge _ (box.W_low j hj) (box.W_high j hj))
      simp only [K, ite_eq_left hi, dwFace, avg, dwN]
      exact (div_pos (add_pos (hp i hi.le) (hp (i+1) hi)) (by norm_num)).le
    · simp [K,hi]
  · intro j hj hjM
    have hj' : j < m.M := by omega
    have hjp : j - 1 < m.M := by omega
    have row := Z.free_interior j hj hjM
    rw [hΓ j hj'.le, add_zero] at row
    simpa only [a, ite_eq_left hj'.le, diffDiv, divX, K, ite_eq_left hj', ite_eq_left hjp] using row
  · simpa [a,K,hΓ 0 (Nat.zero_le _),show 0 < m.M by omega] using Z.free_left
  · simpa [a,K,hΓ m.M le_rfl,show m.M - 1 < m.M by omega] using Z.free_right

/-- A convenience form when the two gas/temperature perturbations have already vanished. -/
theorem HomogeneousMacro.water_zero_of_gas_zero (Z : HomogeneousMacro m pm S l)
    (h : H1H2H3 m pm) (box : LayerInExpanded m pm h S l)
    (hz : ∀ j ≤ m.M, Z.dT j = 0 ∧ Z.dCa j = 0) : ∀ j ≤ m.M, Z.dW j = 0 := by
  apply Z.water_zero_of_hatGam h box
  intro j hj
  simp [hatGam, (hz j hj).1, (hz j hj).2]
end FVMNew.E2E
