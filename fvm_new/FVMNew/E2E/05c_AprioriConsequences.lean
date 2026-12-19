import FVMNew.E2E.«05b_SobolevSigma»
import FVMNew.E2E.«06_RadialLemma3»

/-!
# E2E 05c: consequences of the inductive H1 bound (Lemma 2)

Nonnegativity of every term in `MainH1Bound`, extraction of each macro
`H^1` error term, and application of the sharp discrete Sobolev bound.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem normRadSq_nonneg (m : MeshSpec) (u : Grid) : 0 ≤ normRadSq m u := by
  unfold normRadSq
  apply Finset.sum_nonneg
  intro i hi
  have hiM : i ≤ m.Mr := by
    have := Finset.mem_range.mp hi
    omega
  exact mul_nonneg (e2eRadW_nonneg m hiM) (sq_nonneg _)

theorem normXRSq_nonneg (m : MeshSpec) (U : ℕ → Grid) : 0 ≤ normXRSq m U := by
  unfold normXRSq
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (FVM.trapW_nonneg m.M j) (normRadSq_nonneg m (U j))

theorem normDrXRSq_nonneg (m : MeshSpec) (U : ℕ → Grid) : 0 ≤ normDrXRSq m U := by
  unfold normDrXRSq
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j _
  have hrd : 0 ≤ normDrRadSq m (U j) := by
    rw [normDrRadSq_eq_radGradBilin]
    exact radGradBilin_self_nonneg m (U j)
  exact mul_nonneg (FVM.trapW_nonneg m.M j)
    hrd

theorem Tdiss_nonneg (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k : ℕ) : 0 ≤ Tdiss m ex S k := by
  unfold Tdiss
  have h1 := normL2Sq_nonneg m (dtErrT m ex S k)
  have h2 := normL2Sq_nonneg m (dtErrCa m ex S k)
  have h3 := normL2Sq_nonneg m (dtErrW m ex S k)
  have h4 := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hc : 0 ≤ 2 / m.Rf ^ 2 := by positivity
  have h5 := mul_nonneg hc h4
  linarith

/-- The temperature `H¹` energy is bounded by the right side of `MainH1Bound`. -/
theorem MainH1Bound_errT (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normH1Sq m (errT ex S n) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hCa := normH1Sq_nonneg m (errCa ex S n)
  have hW := normH1Sq_nonneg m (errW ex S n)
  have hη := normXRSq_nonneg m (fun j => errEta ex S n j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hT := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

theorem MainH1Bound_errCa (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normH1Sq m (errCa ex S n) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hT := normH1Sq_nonneg m (errT ex S n)
  have hW := normH1Sq_nonneg m (errW ex S n)
  have hη := normXRSq_nonneg m (fun j => errEta ex S n j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hTk := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

theorem MainH1Bound_errW (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 n) :
    normH1Sq m (errW ex S n) ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  have hT := normH1Sq_nonneg m (errT ex S n)
  have hCa := normH1Sq_nonneg m (errCa ex S n)
  have hη := normXRSq_nonneg m (fun j => errEta ex S n j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S n j)
  have hsum : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg (le_of_lt m.dt_pos)
    apply Finset.sum_nonneg
    intro k _
    have hTk := Tdiss_nonneg ex S k
    have hq := normL2Sq_nonneg m (fun j => qEta m pm ex S k j)
    linarith
  linarith

/-- Squared `L^infty` bound from an `H¹` bound equal to `mainRHS`. -/
theorem linf_sq_of_mainH1Sq_le (m : MeshSpec) {v : Grid} {E0 : ℝ}
    (hE0 : 0 ≤ E0) (hv : normH1Sq m v ≤ mainRHS m E0) {j : ℕ} (hj : j ≤ m.M) :
    v j ^ 2 ≤ (1 + 1 / m.L) * s0 m E0 ^ 2 := by
  rw [s0_sq_eq_mainRHS m hE0]
  exact linf_sq_of_normH1Sq_le m hv hj

end E2E
end FVMNew
