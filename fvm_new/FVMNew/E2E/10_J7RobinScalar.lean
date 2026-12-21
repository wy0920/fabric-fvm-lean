import FVMNew.E2E.«09d_CleanJ7»

noncomputable section
open scoped BigOperators
namespace FVMNew.E2E

/-- Constant multiplying the squared (unweighted) half-cell consistency rate. -/
def robinSBPC (p U A K Te ε : ℝ) := U^2/(4*(ε*p)) + Te*((A+U)^2/(4*p) + K^2/(4*(ε/4)))

private theorem robinYoung {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    x*y ≤ a*x^2 + y^2/(4*a) := by
  simpa only [abs_of_nonneg (mul_nonneg hx hy)] using young_abs_le (a := x) (b := y) ha

/-- SBP with separately varying weights and residuals. Only their product *after*
retaining the known-layer error is bounded; no uniform estimate of its derivative. -/
theorem robin_weighted_sbp {w b v D P : ℕ → ℝ} {r : ℕ} {dt Te B U p A K ε : ℝ}
    (ht : 0 < dt) (htend : (r:ℝ)*dt ≤ Te) (hB : 0 ≤ B) (hU : 0 ≤ U) (hp : 0 < p)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (he : 0 < ε) (hv : v 0 = 0)
    (hw : ∀ k ≤ r, |w k| ≤ U) (hb : ∀ k ≤ r, |b k| ≤ B)
    (hd : ∀ k < r, |(b (k+1)-b k)/dt| ≤ B)
    (hwv : ∀ k < r, |(w (k+1)-w k)/dt| * |v (k+1)| ≤ A*|v (k+1)| + K*Real.sqrt (D k))
    (hP : ∀ k ≤ r, p ≤ P k) (hD : ∀ k, 0 ≤ D k) :
    |dt * ∑ k ∈ Finset.range (r+1), w k*b k*((v (k+1)-v k)/dt)| ≤
      ε*(P r*(v (r+1))^2) + dt*(∑ k ∈ Finset.range r, (P k*(v (k+1))^2 + ε/4*D k))
        + robinSBPC p U A K Te ε * B^2 := by
  let CE := U^2/(4*(ε*p))
  let CS := (A+U)^2/(4*p)+K^2/(4*(ε/4))
  have hCS : 0 ≤ CS := by dsimp [CS]; positivity
  have hend : |w r*b r*v (r+1)| ≤ ε*(P r*(v (r+1))^2)+CE*B^2 := by
    simp only [abs_mul]
    calc _ ≤ |v (r+1)| * (U*B) := by rw [mul_comm |v _|]; gcongr <;> first | exact hw r le_rfl | exact hb r le_rfl
         _ ≤ _ := by
           have hy := robinYoung (abs_nonneg (v (r+1))) (mul_nonneg hU hB) (mul_pos he hp)
           rw [sq_abs] at hy
           have hpp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP r le_rfl) (sq_nonneg (v (r+1)))) he.le
           dsimp only [CE]; calc _ ≤ _ := hy
                                 _ = ε*(p*v (r+1)^2)+(U^2/(4*(ε*p)))*B^2 := by ring
                                 _ ≤ _ := add_le_add_left hpp _
  let z := fun k => (((w (k+1)-w k)/dt*b (k+1))+w k*((b (k+1)-b k)/dt))*v (k+1)
  have hrow (k : ℕ) (hk : k < r) : |z k| ≤ P k*(v (k+1))^2 + ε/4*D k + CS*B^2 := by
    let V := |v (k+1)|
    let g := Real.sqrt (D k)
    have hh : |z k| ≤ (A*V+K*g)*B + U*B*V := by
      unfold z; rw [add_mul]; apply (abs_add_le _ _).trans
      simp only [abs_mul]; apply add_le_add
      · rw [mul_right_comm]; exact mul_le_mul (hwv k hk) (hb _ hk) (abs_nonneg _) (by dsimp [V,g]; positivity)
      · gcongr <;> first | exact hw k hk.le | exact hd k hk
    have hy := robinYoung (abs_nonneg (v (k+1))) (mul_nonneg (add_nonneg hA hU) hB) hp
    rw [sq_abs] at hy
    have hyg := robinYoung (Real.sqrt_nonneg (D k)) (mul_nonneg hK hB) (show 0 < ε/4 by positivity)
    rw [Real.sq_sqrt (hD k)] at hyg
    have hpp := mul_le_mul_of_nonneg_right (hP k hk.le) (sq_nonneg (v (k+1)))
    calc _ ≤ _ := hh
         _ = |v (k+1)| * ((A+U)*B) + Real.sqrt (D k)*(K*B) := by dsimp [V,g]; ring
         _ ≤ _ := add_le_add hy hyg
         _ = p*v (k+1)^2 + ε/4*D k + CS*B^2 := by dsimp [CS]; ring
         _ ≤ _ := by linarith only [hpp]
  have hs := (Finset.abs_sum_le_sum_abs z (Finset.range r)).trans (Finset.sum_le_sum (fun k hk => hrow k (Finset.mem_range.mp hk)))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [time_sbp_dt ht.ne' hv]
  change |w r*b r*v (r+1) - dt*∑ k ∈ Finset.range r, z k| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul dt, abs_of_pos ht]
  have hmain := add_le_add hend (mul_le_mul_of_nonneg_left hs ht.le)
  have htime := mul_le_mul_of_nonneg_right htend (mul_nonneg hCS (sq_nonneg B))
  apply hmain.trans
  change _ ≤ ε*_+dt*_+(CE+Te*CS)*B^2
  linarith only [htime]

end FVMNew.E2E
