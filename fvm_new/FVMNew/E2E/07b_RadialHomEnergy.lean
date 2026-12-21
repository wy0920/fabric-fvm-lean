import FVMNew.E2E.«07a_HomogeneousMacro»

/-! # Energy of the homogeneous radial perturbation (eq. `hom_rad`)

Only the center, the physical interior, and the surface of the homogeneous radial system
are used. In particular the endpoint storage term in `hatQ` is not discarded.
-/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E.HomogeneousRadial
variable {m : MeshSpec} {pm : PhysModel} {S : FourVarSolution m pm} {l : ℕ}

/-- The unaveraged energy identity at a physical macro node. -/
theorem energy_node (Z : HomogeneousRadial m pm S l) (j : ℕ) (hj : j ≤ m.M) :
    2 / (m.Rf^2 * m.dt^2) * normRadSq m (Z.dCfp j) +
    2 * pm.df / (m.Rf^2 * m.dt) * normDrRadSq m (Z.dCfp j) =
    1 / m.dt * hatQ m pm S l j Z.dCfp *
      (pm.alphaCa (S.T l j) (S.Ca l j) * Z.dCa j - pm.alphaT (S.T l j) (S.Ca l j) * Z.dT j) := by
  let u := Z.dCfp j
  have hp (i : ℕ) (hi : i < m.Mr) : u i / m.dt = radLap pm.df m.dr u i := by
    by_cases hz : i = 0
    · subst i; simpa [radLap, u] using Z.center j hj
    · exact Z.interior j hj i (by omega) (by omega)
  let flux := pm.df * (((m.Mr : ℝ)-1/2) * (u m.Mr-u (m.Mr-1)))
  have hs : (∑ i ∈ Finset.range m.Mr, e2eRadW m i*u i^2) / m.dt =
      u m.Mr * flux - pm.df * normDrRadSq m u := calc
    _ = ∑ i ∈ Finset.range m.Mr, e2eRadW m i * u i * radLap pm.df m.dr u i := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i hi
        rw [← hp i (Finset.mem_range.mp hi)]; ring
    _ = _ := by
        have h := radialSBP_bilinear_at (Rf := m.Rf) (df := pm.df) m.hMr m.dr_pos.ne' u u
        dsimp [flux, normDrRadSq]
        simpa only [e2eRadWAt, e2eRadW, e2eRadGradBilinAt, sq, mul_assoc, mul_left_comm, mul_comm] using h
  have hr : 1 ≤ m.Mr := by have := m.hMr; omega
  have hq : hatQ m pm S l j Z.dCfp = 2/m.Rf^2 * (flux + e2eRadW m m.Mr * (u m.Mr/m.dt)) := by
    unfold hatQ; change _ * (_ * radDiff m.dr u (m.Mr-1) + _) = _
    unfold radDiff flux; rw [Nat.sub_add_cancel hr]; field_simp [m.dr_pos.ne']; ring
  rw [← Z.surface j hj, hq]; change _ * normRadSq m u + _ * normDrRadSq m u = _ * _ * u m.Mr
  unfold normRadSq; rw [Finset.sum_range_succ]
  have he := (div_eq_iff m.dt_pos.ne').mp hs
  rw [he]; field_simp [m.dt_pos.ne', m.hRf.ne']; ring

/-- Spatial trapezoidal averaging gives exactly the surface work in eq. `hom_rad`. -/
theorem energy (Z : HomogeneousRadial m pm S l) :
    2 / (m.Rf^2 * m.dt^2) * normXRSq m Z.dCfp +
    2 * pm.df / (m.Rf^2 * m.dt) * normDrXRSq m Z.dCfp =
    1 / m.dt * ip m.M m.dx (fun j => hatQ m pm S l j Z.dCfp)
      (fun j => pm.alphaCa (S.T l j) (S.Ca l j) * Z.dCa j - pm.alphaT (S.T l j) (S.Ca l j) * Z.dT j) := by
  unfold normXRSq normDrXRSq ip
  simp only [mul_left_comm _ m.dx, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj
  linear_combination m.dx * trapW m.M j * Z.energy_node j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

end FVMNew.E2E.HomogeneousRadial
