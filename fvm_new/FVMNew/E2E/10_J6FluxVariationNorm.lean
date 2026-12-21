import FVMNew.AvgBound
import FVMNew.E2E.«09c_OldGradient»
import FVMNew.E2E.«10_J6TimeSBPFlux»

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j6Data0 (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :=
  (errT ex S k i)^2 + (errCa ex S k i)^2 + (errW ex S k i)^2 + normRadSq m (errEta ex S k i)
def j6DataD (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :=
  (dtErrT m ex S k i)^2 + (dtErrCa m ex S k i)^2 + (dtErrW m ex S k i)^2 + 2/m.Rf^2 * normRadSq m (dtErrEta m ex S k i)
def j6Amp (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :=
  Real.sqrt (j6Data0 ex S k i + j6Data0 ex S (k+1) i + j6DataD ex S k i)

theorem j6Amp_sq (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :
    j6Amp ex S k i ^2 = j6Data0 ex S k i + j6Data0 ex S (k+1) i + j6DataD ex S k i := by
  unfold j6Amp j6DataD j6Data0
  have := normRadSq_nonneg m (errEta ex S k i)
  have := normRadSq_nonneg m (errEta ex S (k+1) i)
  have := normRadSq_nonneg m (dtErrEta m ex S k i)
  apply Real.sq_sqrt
  positivity

/-- Eight constituents of the amplitude, including both errors at the ends of the time edge. -/
theorem j6Amp_bounds (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k i : ℕ) :
    |errW ex S k i| ≤ j6Amp ex S k i ∧ |errW ex S (k+1) i| ≤ j6Amp ex S k i ∧
    |dtErrT m ex S k i| ≤ j6Amp ex S k i ∧ |dtErrCa m ex S k i| ≤ j6Amp ex S k i ∧
    |dtErrW m ex S k i| ≤ j6Amp ex S k i ∧ Real.sqrt (normRadSq m (errEta ex S k i)) ≤ j6Amp ex S k i ∧
    Real.sqrt (normRadSq m (errEta ex S (k+1) i)) ≤ j6Amp ex S k i ∧
    Real.sqrt (2/m.Rf^2 * normRadSq m (dtErrEta m ex S k i)) ≤ j6Amp ex S k i := by
  have hd := mul_nonneg (by positivity : 0 ≤ 2/m.Rf^2) (normRadSq_nonneg m (dtErrEta m ex S k i))
  have h0 := normRadSq_nonneg m (errEta ex S k i)
  have h1 := normRadSq_nonneg m (errEta ex S (k+1) i)
  dsimp [j6Amp, j6Data0, j6DataD]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply Real.le_sqrt_of_sq_le <;>
    simp only [sq_abs, Real.sq_sqrt h0, Real.sq_sqrt h1, Real.sq_sqrt hd] <;> linarith [sq_nonneg (errT ex S k i),sq_nonneg (errCa ex S k i),sq_nonneg (errW ex S k i),sq_nonneg (errT ex S (k+1) i),sq_nonneg (errCa ex S (k+1) i),sq_nonneg (errW ex S (k+1) i),sq_nonneg (dtErrT m ex S k i),sq_nonneg (dtErrCa m ex S k i),sq_nonneg (dtErrW m ex S k i)]

theorem j6Amp_norm (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    normL2Sq m (j6Amp ex S k) = E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k := by
  unfold normL2Sq E0 Tdiss normXRSq normL2Sq FVM.ip
  simp only [mul_assoc, ← sq, j6Amp_sq, j6Data0, j6DataD, mul_add, Finset.sum_add_distrib]
  simp_rw [← mul_assoc (trapW m.M _) (2/m.Rf^2), mul_comm (trapW m.M _) (2/m.Rf^2), mul_assoc (2/m.Rf^2)]
  rw [← Finset.mul_sum]; ring

/-- Convert a pointwise old-layer face variation into the mesh-independent ℓ² rate. -/
theorem j6RateSq_of_amp (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (G : ℕ → Grid) (C : ℝ) (hb : ∀ j < m.M, |G (k+1) j - G k j| ≤ m.dt * (C * avg (j6Amp ex S k) j)) :
    m.dx * ∑ j ∈ Finset.range m.M, ((G (k+1) j-G k j)/m.dt)^2 ≤
      2 * C^2 * (E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k) := by
  have hh (j : ℕ) (hj : j < m.M) : ((G (k+1) j-G k j)/m.dt)^2 ≤ C^2 * avg (j6Amp ex S k) j ^2 := by
    rw [← mul_pow, ← sq_abs ((G (k+1) j-G k j)/m.dt)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [abs_div,abs_of_pos m.dt_pos, div_le_iff₀ m.dt_pos, mul_comm _ m.dt]
    exact hb j hj
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range m.M) (fun j hj => hh j (Finset.mem_range.mp hj))) m.dx_pos.le
  rw [← Finset.mul_sum, mul_left_comm] at hs
  have h := dx_avg_sq_le_two_l2sq (M := m.M) m.dx_pos (j6Amp ex S k)
  rw [← normL2Sq_eq_l2sq, j6Amp_norm] at h
  exact hs.trans ((mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans_eq (by ring))

/-- Product estimate: the affine weight variation uses the actual coefficient
error for its constant part, but only the uniform cap for its rate-dependent part. -/
theorem j6_product_increment {d₀ d₁ p₀ p₁ w₀ w₁ t a U V D P Q W X Y : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd0 : |d₀| ≤ U*a) (hcap : |d₀| ≤ V) (hd : |d₁-d₀| ≤ t*(D*a))
    (hp0 : |p₀| ≤ P) (hp1 : |p₁| ≤ P) (hp : |p₁-p₀| ≤ t*Q)
    (hw1 : |w₁| ≤ W) (hw : |w₁-w₀| ≤ t*(X+Y*a)) :
    |d₁*p₁*w₁-d₀*p₀*w₀| ≤ t*((D*P*W+U*Q*W+(U*X+V*Y)*P)*a) := by
  have eq : d₁*p₁*w₁-d₀*p₀*w₀ = (d₁-d₀)*p₁*w₁ + d₀*(p₁-p₀)*w₁ + d₀*(w₁-w₀)*p₀ := by ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine (add_le_add (abs_add_le ((d₁-d₀)*p₁*w₁) (d₀*(p₁-p₀)*w₁)) (le_refl |d₀*(w₁-w₀)*p₀|)).trans ?_
  simp only [abs_mul]
  have hw' : |d₀| * |w₁-w₀| ≤ t*((U*X+V*Y)*a) := by
    calc _ ≤ |d₀| * (t*(X+Y*a)) := by gcongr
         _ = t*(|d₀| * X+|d₀| * (Y*a)) := by ring
         _ ≤ t*((U*a)*X+V*(Y*a)) := by gcongr
         _ = _ := by ring
  calc _ ≤ t*(D*a)*P*W + (U*a)*(t*Q)*W + (t*((U*X+V*Y)*a))*P := by
              exact add_le_add (add_le_add (mul_le_mul (mul_le_mul hd hp1 (abs_nonneg _) ((abs_nonneg _).trans hd)) hw1 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans hp1))) (mul_le_mul (mul_le_mul hd0 hp (abs_nonneg _) ((abs_nonneg _).trans hd0)) hw1 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd0) ((abs_nonneg _).trans hp)))) (mul_le_mul hw' hp0 (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hw'))
       _ = _ := by ring

end FVMNew.E2E
