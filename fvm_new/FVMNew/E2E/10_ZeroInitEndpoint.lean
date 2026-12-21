import FVMNew.E2E.«06_RadialLemma3»
import FVMNew.E2E.«05c_AprioriConsequences»
import FVMNew.ZeroInitAbsorb

/-! Initial matching implies endpoint absorption for the actual four-channel error
energy, including the cylindrical half-cells at both radial endpoints. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

private def endpointRow (A B : ℝ) (E V : ℕ → ℝ) := ∀ n : ℕ,
  E n ≤ A * (∑ k ∈ Finset.range n, V k) + B * (∑ k ∈ Finset.range n, (E (k+1) + E k))

private theorem endpointRow_scalar {a : ℝ} (ha : 0 < a) (v : ℕ → ℝ) (h0 : v 0 = 0) :
    endpointRow (a*m.dt) (m.dt/(2*a)) (fun k => (v k)^2) (fun k => ((v (k+1)-v k)/m.dt)^2) :=
  fun _ => FVMNew.zero_init_L2_absorb m.dt_pos ha h0

private theorem endpointRow_sum {A B : ℝ} {s : Finset ℕ} (w : ℕ → ℝ)
    (E V : ℕ → ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, endpointRow A B (E i) (V i)) :
    endpointRow A B (fun k => ∑ i ∈ s, w i * E i k) (fun k => ∑ i ∈ s, w i * V i k) := by
  intro n
  have hs := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi n) (hw i hi)
  refine hs.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (w _)]
  rw [Finset.sum_comm (s := s), Finset.sum_comm (s := s), Finset.sum_comm (s := s)]

private theorem endpointRow_add {A B : ℝ} {e v f u : ℕ → ℝ}
    (h : endpointRow A B e v) (g : endpointRow A B f u) :
    endpointRow A B (fun k => e k + f k) (fun k => v k + u k) := by
  intro n
  have hh := add_le_add (h n) (g n)
  refine hh.trans_eq ?_
  simp only [Finset.sum_add_distrib]; ring

private theorem normL2Sq_weighted (v : Grid) : normL2Sq m v =
    ∑ j ∈ Finset.range (m.M+1), (m.dx * trapW m.M j) * v j ^ 2 := by
  simp only [normL2Sq, ip, Finset.mul_sum, pow_two, mul_assoc]

private theorem normXRSq_weighted (v : ℕ → Grid) : normXRSq m v =
    ∑ j ∈ Finset.range (m.M+1), (m.dx * trapW m.M j) *
      (∑ i ∈ Finset.range (m.Mr+1), e2eRadW m i * v j i ^ 2) := by
  simp only [normXRSq, normRadSq, Finset.mul_sum, mul_assoc]

private theorem endpointRow_macro {a : ℝ} (ha : 0 < a) (v : ℕ → Grid)
    (h0 : ∀ j ≤ m.M, v 0 j = 0) : endpointRow (a*m.dt) (m.dt/(2*a))
      (fun k => normL2Sq m (v k)) (fun k => normL2Sq m (fun j => (v (k+1) j-v k j)/m.dt)) := by
  simp only [normL2Sq_weighted]
  exact endpointRow_sum _ _ _ (fun j _ => mul_nonneg m.dx_pos.le (trapW_nonneg _ _))
    (fun j hj => endpointRow_scalar ha (fun k => v k j) (h0 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

private theorem endpointRow_radial {a : ℝ} (ha : 0 < a) (v : ℕ → ℕ → Grid)
    (h0 : ∀ j ≤ m.M, ∀ i ≤ m.Mr, v 0 j i = 0) : endpointRow (a*m.dt) (m.dt/(2*a))
      (fun k => normXRSq m (v k)) (fun k => normXRSq m (fun j i => (v (k+1) j i-v k j i)/m.dt)) := by
  simp only [normXRSq_weighted]
  apply endpointRow_sum _ _ _ (fun j _ => mul_nonneg m.dx_pos.le (trapW_nonneg _ _))
  intro j hj
  apply endpointRow_sum _ _ _ (fun i hi => e2eRadW_nonneg m (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  intro i hi
  exact endpointRow_scalar ha (fun k => v k j i)
    (h0 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- Maximum ratio of the four unweighted time norms to the corresponding
weights in `Tdiss`: the radial channel carries `2 / Rf²`. -/
def endpointMassRatio (Rf : ℝ) := max 1 (Rf^2/2)

def zeroInitEndpointCoeff (Rf a : ℝ) := endpointMassRatio Rf / (2*a)

/-- Physical-node initial compatibility suffices; no uniform-in-time error
bound, timestep smallness or induction hypothesis is assumed. -/
theorem E0_zero_init_endpoint (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hi : InitialMatch ex S) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    E0 m ex S n ≤ a * m.dt * (∑ k ∈ Finset.range n, Tdiss m ex S k) +
      zeroInitEndpointCoeff m.Rf a * m.dt * (∑ k ∈ Finset.range n, (E0 m ex S (k+1) + E0 m ex S k)) := by
  let L := endpointMassRatio m.Rf
  have h1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one h1
  let b := a/L
  have hb : 0 < b := div_pos ha hL
  have ht := endpointRow_macro (m := m) hb (errT ex S) (fun j hj => by simp only [errT,(hi.1 j hj).1,sub_self])
  have hc := endpointRow_macro (m := m) hb (errCa ex S) (fun j hj => by simp only [errCa,(hi.1 j hj).2.1,sub_self])
  have hw := endpointRow_macro (m := m) hb (errW ex S) (fun j hj => by simp only [errW,(hi.1 j hj).2.2,sub_self])
  have hr := endpointRow_radial (m := m) hb (errEta ex S) (fun j hj i hi' => by simp only [errEta,hi.2 j hj i hi',sub_self])
  let V := fun k => normL2Sq m (dtErrT m ex S k) + normL2Sq m (dtErrCa m ex S k) + normL2Sq m (dtErrW m ex S k)
  let R := fun k => normXRSq m (dtErrEta m ex S k)
  have hrow : endpointRow (b*m.dt) (m.dt/(2*b)) (E0 m ex S) (fun k => V k + R k) :=
    endpointRow_add (endpointRow_add (endpointRow_add ht hc) hw) hr
  have hfac : 1 ≤ L * (2 / m.Rf^2) := by
    have p : 0 < m.Rf^2 := sq_pos_of_pos m.hRf
    have h : m.Rf^2/2 ≤ L := le_max_right _ _
    rw [← mul_div_assoc, le_div_iff₀ p]; linarith
  have hv (k : ℕ) : V k + R k ≤ L * Tdiss m ex S k := by
    have hn : 0 ≤ V k := add_nonneg (add_nonneg (normL2Sq_nonneg _ _) (normL2Sq_nonneg _ _)) (normL2Sq_nonneg _ _)
    have hnr : 0 ≤ R k := normXRSq_nonneg _ _
    change V k + R k ≤ L * (V k + (2/m.Rf^2) * R k)
    rw [mul_add, ← mul_assoc]
    simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right h1 hn) (mul_le_mul_of_nonneg_right hfac hnr)
  have hvsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hv k)
  rw [← Finset.mul_sum] at hvsum
  have hcoef : m.dt/(2*b) = zeroInitEndpointCoeff m.Rf a * m.dt := by
    change m.dt / (2 * (a / L)) = L / (2*a) * m.dt
    field_simp [hL.ne', ha.ne']
  have hscale : b*m.dt*L = a*m.dt := by dsimp only [b]; field_simp [hL.ne']
  have hh := (hrow n).trans (add_le_add (mul_le_mul_of_nonneg_left hvsum (mul_nonneg hb.le m.dt_pos.le)) le_rfl)
  rwa [← mul_assoc (b*m.dt), hscale, hcoef] at hh

/-- Choose `a = c0/(16*(Cend+1))` so two endpoints together use at most
one eighth of the dissipation budget. This includes `Cend = 0`. -/
def endpointPairParam (c0 Cend : ℝ) := c0/(16*(Cend+1))
def endpointPairCoeff (Rf c0 Cend : ℝ) := 2*Cend * zeroInitEndpointCoeff Rf (endpointPairParam c0 Cend)

theorem E0_endpoint_pair_budget (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hi : InitialMatch ex S) (r : ℕ) {Cend c0 : ℝ} (hC : 0 ≤ Cend) (hc : 0 < c0) :
    Cend * (E0 m ex S r + E0 m ex S (r+1)) ≤
      c0/8 * m.dt * (∑ k ∈ Finset.range (r+1), Tdiss m ex S k) +
      endpointPairCoeff m.Rf c0 Cend * m.dt * (∑ k ∈ Finset.range (r+1), (E0 m ex S (k+1) + E0 m ex S k)) := by
  let a := endpointPairParam c0 Cend
  have ha : 0 < a := by unfold a endpointPairParam; positivity
  let B := zeroInitEndpointCoeff m.Rf a
  have hB : 0 ≤ B := div_nonneg ((zero_le_one' ℝ).trans (le_max_left _ _)) (by positivity)
  let D := Tdiss m ex S
  let P := fun k => E0 m ex S (k+1) + E0 m ex S k
  have hD k : 0 ≤ D k := Tdiss_nonneg ex S k
  have hE k : 0 ≤ E0 m ex S k := add_nonneg (add_nonneg (add_nonneg (normL2Sq_nonneg _ _) (normL2Sq_nonneg _ _)) (normL2Sq_nonneg _ _)) (normXRSq_nonneg _ _)
  have hP k : 0 ≤ P k := add_nonneg (hE _) (hE _)
  have mono (v : ℕ → ℝ) (hv : 0 ≤ v r) : (∑ k ∈ Finset.range r, v k) ≤ ∑ k ∈ Finset.range (r+1), v k := by
    rw [Finset.sum_range_succ]; linarith
  have h0 := (E0_zero_init_endpoint ex S hi r ha).trans (add_le_add
    (mul_le_mul_of_nonneg_left (mono D (hD r)) (mul_nonneg ha.le m.dt_pos.le))
    (mul_le_mul_of_nonneg_left (mono P (hP r)) (mul_nonneg hB m.dt_pos.le)))
  have h := mul_le_mul_of_nonneg_left (add_le_add h0 (E0_zero_init_endpoint ex S hi (r+1) ha)) hC
  have hcoeff : Cend * (2*a) ≤ c0/8 := by
    have hp : 0 < Cend+1 := by positivity
    change Cend * (2*(c0/(16*(Cend+1)))) ≤ c0/8
    field_simp [hp.ne']; linarith
  let sd := ∑ k ∈ Finset.range (r+1), D k
  let sp := ∑ k ∈ Finset.range (r+1), P k
  change Cend * _ ≤ Cend * ((a*m.dt*sd + B*m.dt*sp) + (a*m.dt*sd + B*m.dt*sp)) at h
  have hs : 0 ≤ sd := Finset.sum_nonneg (fun k _ => hD k)
  change _ ≤ c0/8 * m.dt * sd + 2*Cend*B * m.dt * sp
  refine h.trans ?_
  calc
    _ = Cend*(2*a)*(m.dt*sd) + 2*Cend*B*m.dt*sp := by ring
    _ ≤ c0/8*(m.dt*sd) + 2*Cend*B*m.dt*sp := add_le_add (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg m.dt_pos.le hs)) le_rfl
    _ = _ := by ring

end FVMNew.E2E
