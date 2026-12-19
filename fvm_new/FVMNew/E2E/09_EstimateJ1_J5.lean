import FVMNew.E2E.«08_MasterTested»

/-!
# E2E 09: estimates for J1–J5

First definitions of the flux/slope terms which enter the Master tested
inequality.  The global remainder-bound packaging is built on top of these.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Uniform truncation bounds for the six macro boundary residuals, used in
the `J_7` estimate. -/
structure BoundaryResidualBounds (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) where
  r1L : ℝ
  r1R : ℝ
  r2L : ℝ
  r2R : ℝ
  r3L : ℝ
  r3R : ℝ
  r1L_nonneg : 0 ≤ r1L
  r1R_nonneg : 0 ≤ r1R
  r2L_nonneg : 0 ≤ r2L
  r2R_nonneg : 0 ≤ r2R
  r3L_nonneg : 0 ≤ r3L
  r3R_nonneg : 0 ≤ r3R
  R1L_bound : ∀ k < m.N, |R1Lex m pm ex k| ≤ r1L
  R1R_bound : ∀ k < m.N, |R1Rex m pm ex k| ≤ r1R
  R2L_bound : ∀ k < m.N, |R2Lex m pm ex k| ≤ r2L
  R2R_bound : ∀ k < m.N, |R2Rex m pm ex k| ≤ r2R
  R3L_bound : ∀ k < m.N, |R3Lex m pm ex k| ≤ r3L
  R3R_bound : ∀ k < m.N, |R3Rex m pm ex k| ≤ r3R

/-- Standard Young inequality in the form used for the `J_r` absorption. -/
theorem young_abs_le {eps a b : ℝ} (he : 0 < eps) :
    |a * b| ≤ eps * a ^ 2 + b ^ 2 / (4 * eps) := by
  have h4 : 0 < 4 * eps := mul_pos (by norm_num) he
  have hsq : 0 ≤ (2 * eps * a - b) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ (2 * eps * a - b) ^ 2 / (4 * eps) :=
    div_nonneg hsq (le_of_lt h4)
  have hEq : (2 * eps * a - b) ^ 2 / (4 * eps)
      = eps * a ^ 2 - a * b + b ^ 2 / (4 * eps) := by
    field_simp [ne_of_gt he]
    ring
  rw [hEq] at hnonneg
  have hnonneg2 : 0 ≤ (2 * eps * a + b) ^ 2 / (4 * eps) :=
    div_nonneg (sq_nonneg _) (le_of_lt h4)
  have hEq2 : (2 * eps * a + b) ^ 2 / (4 * eps)
      = eps * a ^ 2 + a * b + b ^ 2 / (4 * eps) := by
    field_simp [ne_of_gt he]
    ring
  rw [hEq2] at hnonneg2
  rw [abs_le]
  constructor <;> nlinarith [hnonneg, hnonneg2]

/-- Product bound for three factors. -/
theorem abs_mul3_le {a b c A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA) hc (abs_nonneg _)
    (mul_nonneg hA hB)

/-- The weighted gradient energy identity behind the `J_2` split. -/
theorem gradient_energy_identity (w a b : ℝ) :
    w * a * (a - b)
      = (w / 2) * (a ^ 2 - b ^ 2) + (w / 2) * (a - b) ^ 2 := by
  ring

theorem gradient_energy_lower {w a b : ℝ} (hw : 0 ≤ w) :
    (w / 2) * (a ^ 2 - b ^ 2) ≤ w * a * (a - b) := by
  have hsq : 0 ≤ (w / 2) * (a - b) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [gradient_energy_identity]
  linarith

/-- Error-weight version with `a-b = Δt δ_t a`. -/
theorem gradient_energy_dt_lower {w a b dt : ℝ} (hw : 0 ≤ w)
    (hdt : 0 ≤ dt) :
    (w / (2 * dt)) * (a ^ 2 - b ^ 2)
      ≤ w * a * ((a - b) / dt) := by
  have h := gradient_energy_lower (w := w) (a := a) (b := b) hw
  by_cases hd : dt = 0
  · subst dt
    simp
  · have hdtpos : 0 < dt := lt_of_le_of_ne hdt (Ne.symm hd)
    have hdiv := div_le_div_of_nonneg_right h hdtpos.le
    calc (w / (2 * dt)) * (a ^ 2 - b ^ 2)
        = ((w / 2) * (a ^ 2 - b ^ 2)) / dt := by field_simp [hd]
      _ ≤ (w * a * (a - b)) / dt := by simpa [div_eq_mul_inv, mul_assoc] using hdiv
      _ = w * a * ((a - b) / dt) := by ring

theorem mesh_dx_mul_M (m : MeshSpec) : (m.M : ℝ) * m.dx = m.L := by
  have hMpos : (0 : ℝ) < (m.M : ℝ) := by
    exact_mod_cast (by have := m.hM; omega : 0 < m.M)
  unfold MeshSpec.dx
  field_simp [ne_of_gt hMpos]

/-- Exact-solution convection coefficients and their errors. -/
def AcoefEx (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  Acoef m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j

def BcoefEx (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  Bcoef m pm ex.Tex ex.Caex ex.Wex k j

def DeltaAcoef (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  Acoef m pm S.T S.Ca S.W S.Cfp k j - AcoefEx m pm ex k j

def DeltaBcoef (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  Bcoef m pm S.T S.Ca S.W k j - BcoefEx m pm ex k j

/-- Pointwise discrete Sobolev bound in the form used for boundary terms. -/
theorem abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m : MeshSpec) {v : Grid}
    {j : ℕ} (hj : j ≤ m.M) :
    |v j| ≤ Real.sqrt (2 / m.dx) * Real.sqrt (normL2Sq m v) := by
  have hN : 0 ≤ normL2Sq m v := normL2Sq_nonneg m v
  have h := FVMNew.sobolev_linf (M := m.M) m.dx_pos (v := v) (j := j) hj
  rw [← normL2Sq_eq_l2sq m v] at h
  have hle : v j ^ 2 ≤ (2 / m.dx) * (Real.sqrt (normL2Sq m v)) ^ 2 := by
    rw [Real.sq_sqrt hN]
    exact h
  exact abs_le_sqrt_mul_of_sq_le
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt m.dx_pos))
    (Real.sqrt_nonneg _) hle

/-- Weighted `ℓ¹`-`ℓ²` Young bound for the macro time-difference arrays. -/
theorem dx_sum_abs_le_young (m : MeshSpec) {v : Grid} {eps : ℝ} (he : 0 < eps) :
    m.dx * (∑ j ∈ Finset.range m.M, |v j|)
      ≤ eps * normL2Sq m v
        + (m.L * Real.sqrt (2 / m.dx)) ^ 2 / (4 * eps) := by
  let N : ℝ := normL2Sq m v
  have hN : 0 ≤ N := normL2Sq_nonneg m v
  have hpt : ∀ j < m.M, |v j|
      ≤ (Real.sqrt (2 / m.dx)) * Real.sqrt N := by
    intro j hj
    have h := FVMNew.sobolev_linf (M := m.M) m.dx_pos (v := v) (j := j) (le_of_lt hj)
    rw [← normL2Sq_eq_l2sq m v] at h
    have hle : v j ^ 2 ≤ (2 / m.dx) * (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt hN]
      exact h
    exact abs_le_sqrt_mul_of_sq_le
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt m.dx_pos))
      (Real.sqrt_nonneg N) hle
  have hsum : (∑ j ∈ Finset.range m.M, |v j|)
      ≤ (m.M : ℝ) * ((Real.sqrt (2 / m.dx)) * Real.sqrt N) := by
    calc ∑ j ∈ Finset.range m.M, |v j|
        ≤ ∑ j ∈ Finset.range m.M,
            (Real.sqrt (2 / m.dx)) * Real.sqrt N := by
          apply Finset.sum_le_sum
          intro j hj
          exact hpt j (Finset.mem_range.mp hj)
      _ = (m.M : ℝ) * ((Real.sqrt (2 / m.dx)) * Real.sqrt N) := by simp
  have hMpos : (0 : ℝ) < (m.M : ℝ) := by
    exact_mod_cast (by have := m.hM; omega : 0 < m.M)
  have hdxM : m.dx * (m.M : ℝ) = m.L := by
    unfold MeshSpec.dx
    field_simp [ne_of_gt hMpos]
  have hscaled := mul_le_mul_of_nonneg_left hsum (le_of_lt m.dx_pos)
  have hleft : m.dx * ((m.M : ℝ) * ((Real.sqrt (2 / m.dx)) * Real.sqrt N))
      = m.L * Real.sqrt (2 / m.dx) * Real.sqrt N := by
    calc _ = (m.dx * (m.M : ℝ)) * (Real.sqrt (2 / m.dx) * Real.sqrt N) := by ring
      _ = m.L * Real.sqrt (2 / m.dx) * Real.sqrt N := by rw [hdxM]; ring
  rw [hleft] at hscaled
  let C : ℝ := m.L * Real.sqrt (2 / m.dx)
  have hC : 0 ≤ C := mul_nonneg (le_of_lt m.hL) (Real.sqrt_nonneg _)
  have hy := young_abs_le he (a := Real.sqrt N) (b := C)
  have hp : |Real.sqrt N * C| = Real.sqrt N * C := by
    rw [abs_of_nonneg]; positivity
  rw [hp] at hy
  rw [Real.sq_sqrt hN] at hy
  calc m.dx * (∑ j ∈ Finset.range m.M, |v j|)
      ≤ C * Real.sqrt N := by simpa [C, mul_comm, mul_left_comm, mul_assoc] using hscaled
    _ = Real.sqrt N * C := by ring
    _ ≤ eps * N + C ^ 2 / (4 * eps) := hy
    _ = eps * normL2Sq m v
        + (m.L * Real.sqrt (2 / m.dx)) ^ 2 / (4 * eps) := rfl

/-- The same absorption for a sum over all `M+1` nodes. -/
theorem dx_sum_abs_succ_le_young (m : MeshSpec) {v : Grid} {eps : ℝ} (he : 0 < eps) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1), |v j|)
      ≤ eps * normL2Sq m v
        + ((m.L + m.dx) * Real.sqrt (2 / m.dx)) ^ 2 / (4 * eps) := by
  let N : ℝ := normL2Sq m v
  have hN : 0 ≤ N := normL2Sq_nonneg m v
  have hpt : ∀ j ≤ m.M, |v j|
      ≤ (Real.sqrt (2 / m.dx)) * Real.sqrt N := by
    intro j hj
    have h := FVMNew.sobolev_linf (M := m.M) m.dx_pos (v := v) (j := j) hj
    rw [← normL2Sq_eq_l2sq m v] at h
    have hle : v j ^ 2 ≤ (2 / m.dx) * (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt hN]
      exact h
    exact abs_le_sqrt_mul_of_sq_le
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt m.dx_pos))
      (Real.sqrt_nonneg N) hle
  have hsum : (∑ j ∈ Finset.range (m.M + 1), |v j|)
      ≤ (m.M + 1 : ℝ) * ((Real.sqrt (2 / m.dx)) * Real.sqrt N) := by
    calc ∑ j ∈ Finset.range (m.M + 1), |v j|
        ≤ ∑ j ∈ Finset.range (m.M + 1),
            (Real.sqrt (2 / m.dx)) * Real.sqrt N := by
          apply Finset.sum_le_sum
          intro j hj
          exact hpt j (by have := Finset.mem_range.mp hj; omega)
      _ = (m.M + 1 : ℝ) * ((Real.sqrt (2 / m.dx)) * Real.sqrt N) := by simp
  have hMpos : (0 : ℝ) < (m.M : ℝ) := by
    exact_mod_cast (by have := m.hM; omega : 0 < m.M)
  have hdxM : m.dx * (m.M : ℝ) = m.L := by
    unfold MeshSpec.dx
    field_simp [ne_of_gt hMpos]
  have hscaled := mul_le_mul_of_nonneg_left hsum (le_of_lt m.dx_pos)
  have hleft : m.dx * ((m.M + 1 : ℝ) *
        ((Real.sqrt (2 / m.dx)) * Real.sqrt N))
      = (m.L + m.dx) * Real.sqrt (2 / m.dx) * Real.sqrt N := by
    calc _ = (m.dx * (m.M : ℝ) + m.dx) *
            (Real.sqrt (2 / m.dx) * Real.sqrt N) := by ring
      _ = (m.L + m.dx) * Real.sqrt (2 / m.dx) * Real.sqrt N := by rw [hdxM]; ring
  rw [hleft] at hscaled
  let C : ℝ := (m.L + m.dx) * Real.sqrt (2 / m.dx)
  have hC : 0 ≤ C := mul_nonneg (by linarith [m.hL, m.dx_pos]) (Real.sqrt_nonneg _)
  have hy := young_abs_le he (a := Real.sqrt N) (b := C)
  have hp : |Real.sqrt N * C| = Real.sqrt N * C := by
    rw [abs_of_nonneg]; positivity
  rw [hp] at hy
  rw [Real.sq_sqrt hN] at hy
  calc m.dx * (∑ j ∈ Finset.range (m.M + 1), |v j|)
      ≤ C * Real.sqrt N := by simpa [C, mul_comm, mul_left_comm, mul_assoc] using hscaled
    _ = Real.sqrt N * C := by ring
    _ ≤ eps * N + C ^ 2 / (4 * eps) := hy
    _ = eps * normL2Sq m v
        + ((m.L + m.dx) * Real.sqrt (2 / m.dx)) ^ 2 / (4 * eps) := rfl

/-- A shifted adjacent-pair sum is controlled by twice the full node sum. -/
theorem sum_pairs_abs_le (M : ℕ) (v : Grid) :
    (∑ j ∈ Finset.range M, (|v j| + |v (j + 1)|))
      ≤ 2 * ∑ j ∈ Finset.range (M + 1), |v j| := by
  have hshift : (∑ j ∈ Finset.range M, |v (j + 1)|)
      = (∑ j ∈ Finset.range (M + 1), |v j|) - |v 0| := by
    have h := Finset.sum_range_succ' (fun j => |v j|) M
    linarith
  have hplain : (∑ j ∈ Finset.range M, |v j|)
      = (∑ j ∈ Finset.range (M + 1), |v j|) - |v M| := by
    have h := Finset.sum_range_succ (fun j => |v j|) M
    linarith
  rw [Finset.sum_add_distrib, hshift, hplain]
  have h0 : 0 ≤ |v 0| := abs_nonneg _
  have hM : 0 ≤ |v M| := abs_nonneg _
  linarith

/-- A face average is controlled by the two adjacent nodal values. -/
theorem abs_avg_le (v : Grid) (j : ℕ) :
    |avg v j| ≤ (|v j| + |v (j + 1)|) / 2 := by
  unfold avg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- Bound for a face average of a pointwise product from uniform coefficient
and individual nodal bounds. -/
theorem abs_avg_mul_le {a b : Grid} {B : ℝ}
    (ha : ∀ i, |a i| ≤ B) (j : ℕ) :
    |avg (fun i => a i * b i) j|
      ≤ B * (|b j| + |b (j + 1)|) / 2 := by
  have h := abs_avg_le (fun i => a i * b i) j
  have h0 : |a j * b j| ≤ B * |b j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)
  have h1 : |a (j + 1) * b (j + 1)| ≤ B * |b (j + 1)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha (j + 1)) (abs_nonneg _)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (ha 0)
  calc |avg (fun i => a i * b i) j|
      ≤ (|a j * b j| + |a (j + 1) * b (j + 1)|) / 2 := by
        simpa [mul_comm] using h
    _ ≤ (B * |b j| + B * |b (j + 1)|) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    _ = B * (|b j| + |b (j + 1)|) / 2 := by ring

/-- The same bound using only the two endpoints of the face. -/
theorem abs_avg_mul_le_adj {a b : Grid} {B : ℝ} (j : ℕ)
    (ha0 : |a j| ≤ B) (ha1 : |a (j + 1)| ≤ B) :
    |avg (fun i => a i * b i) j|
      ≤ B * (|b j| + |b (j + 1)|) / 2 := by
  have h := abs_avg_le (fun i => a i * b i) j
  have h0 : |a j * b j| ≤ B * |b j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha0 (abs_nonneg _)
  have h1 : |a (j + 1) * b (j + 1)| ≤ B * |b (j + 1)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ha0
  calc |avg (fun i => a i * b i) j|
      ≤ (|a j * b j| + |a (j + 1) * b (j + 1)|) / 2 := by
        simpa [mul_comm] using h
    _ ≤ (B * |b j| + B * |b (j + 1)|) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    _ = B * (|b j| + |b (j + 1)|) / 2 := by ring

/-- Bound for the temperature weight times time-difference face average. -/
theorem abs_avg_muT_dtErrT_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ)
    (hTlow : ∀ i ≤ m.M, hyp.Tmin - deltaA m pm hyp ≤ S.T k i)
    (hThigh : ∀ i ≤ m.M, S.T k i ≤ hyp.Tmax + deltaA m pm hyp)
    (hClow : ∀ i ≤ m.M, hyp.Camin - deltaA m pm hyp ≤ S.Ca k i)
    (hChigh : ∀ i ≤ m.M, S.Ca k i ≤ hyp.Camax + deltaA m pm hyp)
    (hWlow : ∀ i ≤ m.M, hyp.Wmin - deltaA m pm hyp ≤ S.W k i)
    (hWhigh : ∀ i ≤ m.M, S.W k i ≤ hyp.Wmax + deltaA m pm hyp)
    (hj : j < m.M)
    (hx : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L)
    (ht : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
      ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
        * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2 := by
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 := abs_muT_le (m := m) (pm := pm) hyp S k j
    (hTlow j hjM) (hThigh j hjM) (hClow j hjM) (hChigh j hjM)
    (hWlow j hjM) (hWhigh j hjM) (hx j hjM).1 (hx j hjM).2 ht htTe
  have h1 := abs_muT_le (m := m) (pm := pm) hyp S k (j + 1)
    (hTlow (j + 1) hjn) (hThigh (j + 1) hjn)
    (hClow (j + 1) hjn) (hChigh (j + 1) hjn)
    (hWlow (j + 1) hjn) (hWhigh (j + 1) hjn)
    (hx (j + 1) hjn).1 (hx (j + 1) hjn).2 ht htTe
  exact abs_avg_mul_le_adj j h0 h1

/-- Bound for the vapor weight times time-difference face average. -/
theorem abs_avg_muC_dtErrCa_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ)
    (hTlow : ∀ i ≤ m.M, hyp.Tmin - deltaA m pm hyp ≤ S.T k i)
    (hThigh : ∀ i ≤ m.M, S.T k i ≤ hyp.Tmax + deltaA m pm hyp)
    (hClow : ∀ i ≤ m.M, hyp.Camin - deltaA m pm hyp ≤ S.Ca k i)
    (hChigh : ∀ i ≤ m.M, S.Ca k i ≤ hyp.Camax + deltaA m pm hyp)
    (hWlow : ∀ i ≤ m.M, hyp.Wmin - deltaA m pm hyp ≤ S.W k i)
    (hWhigh : ∀ i ≤ m.M, S.W k i ≤ hyp.Wmax + deltaA m pm hyp)
    (hj : j < m.M) :
    |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0))
        * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2 := by
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 := abs_muC_le (m := m) (pm := pm) hyp S k j
    (hTlow j hjM) (hThigh j hjM) (hClow j hjM) (hChigh j hjM)
    (hWlow j hjM) (hWhigh j hjM)
  have h1 := abs_muC_le (m := m) (pm := pm) hyp S k (j + 1)
    (hTlow (j + 1) hjn) (hThigh (j + 1) hjn)
    (hClow (j + 1) hjn) (hChigh (j + 1) hjn)
    (hWlow (j + 1) hjn) (hWhigh (j + 1) hjn)
  exact abs_avg_mul_le_adj j h0 h1

/-- The centered derivative is the average of two adjacent edge slopes. -/
theorem DeltaX_eq_avg_dxDiff (dx : ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    DeltaX dx v j = (dxDiff dx v j + dxDiff dx v (j - 1)) / 2 := by
  unfold DeltaX dxDiff
  have hjsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [hjsub]
  field_simp
  ring

theorem abs_DeltaX_le_one {dx : ℝ} {v : Grid} {M : ℕ}
    (hs : ∀ i < M, |dxDiff dx v i| ≤ 1) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    |DeltaX dx v j| ≤ 1 := by
  rw [DeltaX_eq_avg_dxDiff dx v hj1]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcur := hs j hjM
  have hprev : |dxDiff dx v (j - 1)| ≤ 1 := by
    apply hs
    omega
  calc (|dxDiff dx v j + dxDiff dx v (j - 1)|) / 2
      ≤ (|dxDiff dx v j| + |dxDiff dx v (j - 1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (1 + 1) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hcur hprev) (by norm_num)
    _ = 1 := by norm_num

/-- Adjacent nodal difference is the edge slope multiplied by `Δx`. -/
theorem abs_sub_le_dx_mul_slope {dx : ℝ} (hdx : 0 < dx) {v : Grid} {j : ℕ} {B : ℝ}
    (h : |dxDiff dx v j| ≤ B) :
    |v j - v (j + 1)| ≤ dx * B := by
  have hEq : v j - v (j + 1) = -(dx * dxDiff dx v j) := by
    unfold dxDiff
    field_simp [ne_of_gt hdx]
    ring
  rw [hEq, abs_neg, abs_mul, abs_of_pos hdx]
  exact mul_le_mul_of_nonneg_left h (le_of_lt hdx)

/-- The convection/slope contribution `J_3^k` of the paper. -/
def J3 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.range m.M,
      (Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j))
  - m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
      (divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j))

/-- Convective face part of `J_3`. -/
def J3conv (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range m.M,
    (Acoef m pm S.T S.Ca S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
      + Bcoef m pm S.T S.Ca S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)

/-- Diffusive centered-difference part of `J_3`. -/
def J3diff (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1),
    (divX m.dx (fun i => Dface pm S.W k i) j
        * DeltaX m.dx (errCa ex S (k + 1)) j
        * muC m pm S k j * dtErrCa m ex S k j
      + divX m.dx (fun i => dwFace pm S.W k i) j
        * DeltaX m.dx (errW ex S (k + 1)) j
        * dtErrW m ex S k j)

theorem J3_eq_sub (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J3 m pm ex S k = J3conv m pm ex S k - J3diff m pm ex S k := by
  rfl

theorem abs_J3_le (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    |J3 m pm ex S k| ≤ |J3conv m pm ex S k| + |J3diff m pm ex S k| := by
  rw [J3_eq_sub]
  exact abs_sub _ _

/-- Termwise convective estimate before Young absorption. -/
theorem abs_J3conv_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J3conv m pm ex S k|
      ≤ m.dx * ∑ j ∈ Finset.range m.M,
          (slopeEc m pm hyp ex reg
              * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2
            + slopeEc m pm hyp ex reg
              * (hyp.alphaCaMax / (1 - pm.eps0))
              * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hkNextLe : k + 1 ≤ m.N := by omega
  have hAE := apriori_slope_bounds hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe
  have hTnext : ∀ j < m.M, |dxDiff m.dx (errT ex S (k + 1)) j| ≤ 1 :=
    fun j hj => abs_dxDiff_errT_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hCnext : ∀ j < m.M, |dxDiff m.dx (errCa ex S (k + 1)) j| ≤ 1 :=
    fun j hj => abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hxfun : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx ∧ (i : ℝ) * m.dx ≤ m.L :=
    fun i hi => ⟨hx0 i hi, hxL i hi⟩
  have hterm : ∀ j ∈ Finset.range m.M,
      |Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|
      ≤ slopeEc m pm hyp ex reg
            * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2
          + slopeEc m pm hyp ex reg
            * (hyp.alphaCaMax / (1 - pm.eps0))
            * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2 := by
    intro j hjrange
    have hj : j < m.M := Finset.mem_range.mp hjrange
    have hjle : j ≤ m.M := le_of_lt hj
    have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
    have hA := (hAE j hj).2.1
    have hB := (hAE j hj).2.2.1
    have hdxT := hTnext j hj
    have hdxC := hCnext j hj
    have havgT := abs_avg_muT_dtErrT_le hyp ex S k j
      hbox.T_low hbox.T_high hbox.Ca_low hbox.Ca_high hbox.W_low hbox.W_high hj hxfun ht0 htTe
    have havgC := abs_avg_muC_dtErrCa_le hyp ex S k j
      hbox.T_low hbox.T_high hbox.Ca_low hbox.Ca_high hbox.W_low hbox.W_high hj
    have hsum0 := abs_add_le
      (Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j)
      (Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
    have hAprod : |Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
        ≤ slopeEc m pm hyp ex reg
            * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |Acoef m pm S.T S.Ca S.W S.Cfp k j| ≤ slopeEc m pm hyp ex reg := hA
      have h2 : |dxDiff m.dx (errT ex S (k + 1)) j| ≤ 1 := hdxT
      have h3 : |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
          ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2 := havgT
      have hEsc : 0 ≤ slopeEc m pm hyp ex reg := by
        unfold slopeEc
        positivity
      have hprod := mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      have hprod' : |Acoef m pm S.T S.Ca S.W S.Cfp k j|
          * |dxDiff m.dx (errT ex S (k + 1)) j| ≤ slopeEc m pm hyp ex reg := by
        simpa using hprod
      have hmul := mul_le_mul hprod' h3 (abs_nonneg _) hEsc
      nlinarith [hmul]
    have hBprod : |Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|
        ≤ slopeEc m pm hyp ex reg
            * (hyp.alphaCaMax / (1 - pm.eps0))
            * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2 := by
      rw [abs_mul, abs_mul]
      have hEsc : 0 ≤ slopeEc m pm hyp ex reg := by
        unfold slopeEc
        positivity
      have hprod := mul_le_mul hB hdxC (abs_nonneg _) (le_trans (abs_nonneg _) hB)
      have hprod' : |Bcoef m pm S.T S.Ca S.W k j|
          * |dxDiff m.dx (errCa ex S (k + 1)) j| ≤ slopeEc m pm hyp ex reg := by
        simpa using hprod
      have hmul := mul_le_mul hprod' havgC (abs_nonneg _) hEsc
      nlinarith [hmul]
    exact hsum0.trans (add_le_add hAprod hBprod)
  unfold J3conv
  rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
  have hsum := Finset.abs_sum_le_sum_abs
    (s := Finset.range m.M)
    (f := fun j => Acoef m pm S.T S.Ca S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + Bcoef m pm S.T S.Ca S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
  exact mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum hterm)) (le_of_lt m.dx_pos)

/-- Collapsed absolute-sum version of `abs_J3conv_le`. -/
theorem abs_J3conv_le_sum (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J3conv m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
            + (hyp.alphaCaMax / (1 - pm.eps0))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)) := by
  let Tsum := ∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|
  let Csum := ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|
  let ET := slopeEc m pm hyp ex reg * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) / 2
  let EC := slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0)) / 2
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hmuTmax : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
    apply div_nonneg hTmax
    exact mul_nonneg (le_of_lt hyp.lamMin_pos) (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hmuCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg hCmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hET : 0 ≤ ET := by dsimp only [ET]; positivity
  have hEC : 0 ≤ EC := by dsimp only [EC]; positivity
  have hsumT : (∑ j ∈ Finset.range m.M,
      (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|)) ≤ 2 * Tsum := by
    simpa [Tsum] using sum_pairs_abs_le m.M (fun j => dtErrT m ex S k j)
  have hsumC : (∑ j ∈ Finset.range m.M,
      (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|)) ≤ 2 * Csum := by
    simpa [Csum] using sum_pairs_abs_le m.M (fun j => dtErrCa m ex S k j)
  have hred : (∑ j ∈ Finset.range m.M,
      (slopeEc m pm hyp ex reg
            * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2
        + slopeEc m pm hyp ex reg
            * (hyp.alphaCaMax / (1 - pm.eps0))
            * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2))
      = ET * (∑ j ∈ Finset.range m.M,
          (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|))
        + EC * (∑ j ∈ Finset.range m.M,
          (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      dsimp only [ET]
      ring
    · apply Finset.sum_congr rfl
      intro j hj
      dsimp only [EC]
      ring
  have hbound := abs_J3conv_le hyp tb ex S reg hrange hquad hE0 hmain hmainNext
    hcond hdx1 hk hbox hx0 hxL ht0 htTe
  refine hbound.trans ?_
  rw [hred]
  have h1 := mul_le_mul_of_nonneg_left hsumT hET
  have h2 := mul_le_mul_of_nonneg_left hsumC hEC
  have h12 : ET * (∑ j ∈ Finset.range m.M,
        (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|))
      + EC * (∑ j ∈ Finset.range m.M,
        (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|))
      ≤ ET * (2 * Tsum) + EC * (2 * Csum) := add_le_add h1 h2
  have hEq : ET * (2 * Tsum) + EC * (2 * Csum)
      = slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) * Tsum
            + (hyp.alphaCaMax / (1 - pm.eps0)) * Csum) := by
    dsimp only [ET, EC]
    ring
  calc m.dx * _ ≤ m.dx * (slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) * Tsum
            + (hyp.alphaCaMax / (1 - pm.eps0)) * Csum)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
        exact h12.trans (le_of_eq hEq)
    _ = _ := by ring

/-- Termwise diffusive estimate for `J_3`. -/
theorem abs_J3diff_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) :
    |J3diff m pm ex S k|
      ≤ m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1),
          (slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0))
              * |dtErrCa m ex S k j|
            + slopeEc m pm hyp ex reg * |dtErrW m ex S k j|) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hAE := apriori_slope_bounds hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe
  have hCaNext : ∀ i < m.M, |dxDiff m.dx (errCa ex S (k + 1)) i| ≤ 1 :=
    fun i hi => abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmainNext hcond hi
  have hWNext : ∀ i < m.M, |dxDiff m.dx (errW ex S (k + 1)) i| ≤ 1 :=
    fun i hi => abs_dxDiff_errW_le_one hyp tb ex S hE0 hmainNext hcond hi
  have hterm : ∀ j ∈ Finset.Icc 1 (m.M - 1),
      |divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j|
      ≤ slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0))
            * |dtErrCa m ex S k j|
          + slopeEc m pm hyp ex reg * |dtErrW m ex S k j| := by
    intro j hjIcc
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
    have hjU : j ≤ m.M - 1 := (Finset.mem_Icc.mp hjIcc).2
    have hjM : j < m.M := by omega
    have hjle : j ≤ m.M := le_of_lt hjM
    have hDivD := (hAE j hjM).2.2.2.2.2.2.2.1
    have hDivW := (hAE j hjM).2.2.2.2.2.2.2.2
    have hDXCa := abs_DeltaX_le_one hCaNext hj1 hjM
    have hDXW := abs_DeltaX_le_one hWNext hj1 hjM
    have hmuC := abs_muC_le (m := m) (pm := pm) hyp S k j
      (hbox.T_low j hjle) (hbox.T_high j hjle) (hbox.Ca_low j hjle)
      (hbox.Ca_high j hjle) (hbox.W_low j hjle) (hbox.W_high j hjle)
    have hEsc : 0 ≤ slopeEc m pm hyp ex reg := by unfold slopeEc; positivity
    have hsum0 := abs_add_le
      (divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j)
      (divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j)
    have hpart1 : |divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j|
        ≤ slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0))
            * |dtErrCa m ex S k j| := by
      rw [abs_mul, abs_mul, abs_mul]
      have hprod1 := mul_le_mul hDivD hDXCa (abs_nonneg _)
        (le_trans (abs_nonneg _) hDivD)
      have hprod1' : |divX m.dx (fun i => Dface pm S.W k i) j|
          * |DeltaX m.dx (errCa ex S (k + 1)) j| ≤ slopeEc m pm hyp ex reg := by
        simpa using hprod1
      have hprod2 := mul_le_mul hprod1' hmuC (abs_nonneg _) hEsc
      have hprod2' : |divX m.dx (fun i => Dface pm S.W k i) j|
            * |DeltaX m.dx (errCa ex S (k + 1)) j|
            * |muC m pm S k j|
          ≤ slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0)) := by
        simpa using hprod2
      exact mul_le_mul_of_nonneg_right hprod2' (abs_nonneg _)
    have hpart2 : |divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j|
        ≤ slopeEc m pm hyp ex reg * |dtErrW m ex S k j| := by
      rw [abs_mul, abs_mul]
      have hprod := mul_le_mul hDivW hDXW (abs_nonneg _)
        (le_trans (abs_nonneg _) hDivW)
      have hprod' : |divX m.dx (fun i => dwFace pm S.W k i) j|
          * |DeltaX m.dx (errW ex S (k + 1)) j| ≤ slopeEc m pm hyp ex reg := by
        simpa using hprod
      exact mul_le_mul_of_nonneg_right hprod' (abs_nonneg _)
    exact hsum0.trans (add_le_add hpart1 hpart2)
  unfold J3diff
  rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
  have hsum := Finset.abs_sum_le_sum_abs
    (s := Finset.Icc 1 (m.M - 1))
    (f := fun j => divX m.dx (fun i => Dface pm S.W k i) j
          * DeltaX m.dx (errCa ex S (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => dwFace pm S.W k i) j
          * DeltaX m.dx (errW ex S (k + 1)) j
          * dtErrW m ex S k j)
  exact mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum hterm))
    (le_of_lt m.dx_pos)

/-- Collapsed absolute-sum version of the diffusive `J_3` bound. -/
theorem abs_J3diff_le_sum (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) :
    |J3diff m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          ((hyp.alphaCaMax / (1 - pm.eps0))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)
            + (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)) := by
  let Csum := ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|
  let Wsum := ∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hCmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hmuC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg hCmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hbase := abs_J3diff_le hyp tb ex S reg hrange hE0 hmain hmainNext
    hcond hdx1 hk hbox
  have hsub : Finset.Icc 1 (m.M - 1) ⊆ Finset.range (m.M + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hterm_nn : ∀ j, 0 ≤ slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0))
        * |dtErrCa m ex S k j| + slopeEc m pm hyp ex reg * |dtErrW m ex S k j| := by
    intro j
    have h1 : 0 ≤ slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0)) :=
      mul_nonneg hE hmuC
    exact add_nonneg (mul_nonneg h1 (abs_nonneg _)) (mul_nonneg hE (abs_nonneg _))
  have hsubsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => hterm_nn j)
  have hEq : (∑ j ∈ Finset.range (m.M + 1),
        (slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0))
            * |dtErrCa m ex S k j|
          + slopeEc m pm hyp ex reg * |dtErrW m ex S k j|))
      = slopeEc m pm hyp ex reg *
          ((hyp.alphaCaMax / (1 - pm.eps0)) * Csum + Wsum) := by
    dsimp only [Csum, Wsum]
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      ring
  refine hbase.trans ?_
  have hle := hsubsum.trans (le_of_eq hEq)
  calc m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
        (slopeEc m pm hyp ex reg * (hyp.alphaCaMax / (1 - pm.eps0))
            * |dtErrCa m ex S k j|
          + slopeEc m pm hyp ex reg * |dtErrW m ex S k j|))
      ≤ m.dx * (slopeEc m pm hyp ex reg *
          ((hyp.alphaCaMax / (1 - pm.eps0)) * Csum + Wsum)) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt m.dx_pos)
    _ = _ := by ring

/-- Collapsed full `J_3` absolute bound. -/
theorem abs_J3_le_sum (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J3 m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
            + 2 * (hyp.alphaCaMax / (1 - pm.eps0))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)
            + (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)) := by
  have hconv := abs_J3conv_le_sum hyp tb ex S reg hrange hquad hE0 hmain hmainNext
    hcond hdx1 hk hbox hx0 hxL ht0 htTe
  have hdiff := abs_J3diff_le_sum hyp tb ex S reg hrange hE0 hmain hmainNext
    hcond hdx1 hk hbox
  have htri := abs_J3_le m pm ex S k
  calc |J3 m pm ex S k| ≤ |J3conv m pm ex S k| + |J3diff m pm ex S k| := htri
    _ ≤ m.dx * slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
            + (hyp.alphaCaMax / (1 - pm.eps0))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|))
        + m.dx * slopeEc m pm hyp ex reg *
          ((hyp.alphaCaMax / (1 - pm.eps0))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)
            + (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)) :=
      add_le_add hconv hdiff
    _ = m.dx * slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
            + 2 * (hyp.alphaCaMax / (1 - pm.eps0))
              * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)
            + (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)) := by ring

/-- Absorbed `J_3` estimate with an explicit Young parameter `δ`. -/
theorem abs_J3_le_absorb_param (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    (hquad : ExactCfQuad m pm ex tb) {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {δ : ℝ} (hδ : 0 < δ) :
    |J3 m pm ex S k|
      ≤ slopeEc m pm hyp ex reg *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
              + 2 * (hyp.alphaCaMax / (1 - pm.eps0)) + 1) *
            (δ * (normL2Sq m (dtErrT m ex S k)
                  + normL2Sq m (dtErrCa m ex S k)
                  + normL2Sq m (dtErrW m ex S k))
              + ((m.L + m.dx) * Real.sqrt (2 / m.dx)) ^ 2 / (4 * δ))) := by
  let a := hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
  let b := hyp.alphaCaMax / (1 - pm.eps0)
  let C := ((m.L + m.dx) * Real.sqrt (2 / m.dx)) ^ 2 / (4 * δ)
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  let NW := normL2Sq m (dtErrW m ex S k)
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have ha : 0 ≤ a := div_nonneg hTmax
    (mul_nonneg (le_of_lt hyp.lamMin_pos) (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one)))
  have hb : 0 ≤ b := div_nonneg hCmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hA : 0 ≤ a + 2 * b + 1 := by positivity
  have hN : ∀ x, 0 ≤ normL2Sq m x := fun x => normL2Sq_nonneg m x
  have hT := dx_sum_abs_succ_le_young m (v := dtErrT m ex S k) hδ
  have hC := dx_sum_abs_succ_le_young m (v := dtErrCa m ex S k) hδ
  have hW := dx_sum_abs_succ_le_young m (v := dtErrW m ex S k) hδ
  have hbase := abs_J3_le_sum hyp tb ex S reg hrange hquad hE0 hmain hmainNext
    hcond hdx1 hk hbox hx0 hxL ht0 htTe
  have hT' := mul_le_mul_of_nonneg_left hT ha
  have hC' := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 2 * b)
  have hW' := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 1)
  have hsum : a * (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|))
        + 2 * b * (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|))
        + m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)
      ≤ (a + 2 * b + 1) * (δ * (NT + NC + NW) + C) := by
    have hR := add_le_add (add_le_add hT' hC') hW'
    have hR' : a * (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|))
          + 2 * b * (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|))
          + m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)
        ≤ a * (δ * NT + C) + 2 * b * (δ * NC + C) + (δ * NW + C) := by
      simpa [NT, NC, NW, C] using hR
    refine hR'.trans ?_
    have hNT := hN (dtErrT m ex S k)
    have hNC := hN (dtErrCa m ex S k)
    have hNW := hN (dtErrW m ex S k)
    dsimp only [NT, NC, NW, C] at hNT hNC hNW ⊢
    nlinarith [mul_nonneg hδ.le hNT, mul_nonneg hδ.le hNC,
      mul_nonneg hδ.le hNW, ha, hb]
  have hscaled := mul_le_mul_of_nonneg_left hsum hE
  have hbase' : |J3 m pm ex S k|
      ≤ slopeEc m pm hyp ex reg *
          (a * (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|))
            + 2 * b * (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|))
            + m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrW m ex S k j|)) := by
    refine hbase.trans (le_of_eq ?_)
    dsimp only [a, b]
    ring
  refine hbase'.trans (hscaled.trans (le_of_eq ?_))
  dsimp only [a, b, NT, NC, NW, C]

/-- Explicit boundary-remainder estimate for `J_7`. -/
theorem abs_J7_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hres : BoundaryResidualBounds m pm ex)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J7 m pm ex S k|
      ≤ m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                (hres.r1L * |dtErrT m ex S k 0|
                  + hres.r1R * |dtErrT m ex S k m.M|)
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                (hres.r2L * |dtErrCa m ex S k 0|
                  + hres.r2R * |dtErrCa m ex S k m.M|)
            + (hres.r3L * |dtErrW m ex S k 0|
                + hres.r3R * |dtErrW m ex S k m.M|)) := by
  have h0M : (0 : ℕ) ≤ m.M := Nat.zero_le _
  have hx0 : 0 ≤ ((0 : ℕ) : ℝ) * m.dx := by simp
  have hxL0 : ((0 : ℕ) : ℝ) * m.dx ≤ m.L := by
    simpa using le_of_lt m.hL
  have hxM : 0 ≤ (m.M : ℝ) * m.dx := by rw [mesh_dx_mul_M]; exact le_of_lt m.hL
  have hxLM : (m.M : ℝ) * m.dx ≤ m.L := le_of_eq (mesh_dx_mul_M m)
  have hT0 := abs_muT_le (m := m) (pm := pm) hyp S k 0
    (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
    (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
    (hbox.W_low 0 h0M) (hbox.W_high 0 h0M) hx0 hxL0 ht0 htTe
  have hTM := abs_muT_le (m := m) (pm := pm) hyp S k m.M
    (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
    (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
    (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl) hxM hxLM ht0 htTe
  have hC0 := abs_muC_le (m := m) (pm := pm) hyp S k 0
    (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
    (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
    (hbox.W_low 0 h0M) (hbox.W_high 0 h0M)
  have hCM := abs_muC_le (m := m) (pm := pm) hyp S k m.M
    (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
    (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
    (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hμT : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) :=
    div_nonneg hTmax (mul_nonneg (le_of_lt hyp.lamMin_pos)
      (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one)))
  have hμC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg hCmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hr1L := hres.R1L_bound k hk
  have hr1R := hres.R1R_bound k hk
  have hr2L := hres.R2L_bound k hk
  have hr2R := hres.R2R_bound k hk
  have hr3L := hres.R3L_bound k hk
  have hr3R := hres.R3R_bound k hk
  have hr1Labs : |m.dx / 2 * R1Lex m pm ex k| ≤ m.dx / 2 * hres.r1L := by
    rw [abs_mul, abs_of_nonneg hdx2]
    exact mul_le_mul_of_nonneg_left hr1L hdx2
  have hr1Rabs : |m.dx / 2 * R1Rex m pm ex k| ≤ m.dx / 2 * hres.r1R := by
    rw [abs_mul, abs_of_nonneg hdx2]
    exact mul_le_mul_of_nonneg_left hr1R hdx2
  have hr2Labs : |m.dx / 2 * R2Lex m pm ex k| ≤ m.dx / 2 * hres.r2L := by
    rw [abs_mul, abs_of_nonneg hdx2]
    exact mul_le_mul_of_nonneg_left hr2L hdx2
  have hr2Rabs : |m.dx / 2 * R2Rex m pm ex k| ≤ m.dx / 2 * hres.r2R := by
    rw [abs_mul, abs_of_nonneg hdx2]
    exact mul_le_mul_of_nonneg_left hr2R hdx2
  have hr3Labs : |m.dx / 2 * R3Lex m pm ex k| ≤ m.dx / 2 * hres.r3L := by
    rw [abs_mul, abs_of_nonneg hdx2]
    exact mul_le_mul_of_nonneg_left hr3L hdx2
  have hr3Rabs : |m.dx / 2 * R3Rex m pm ex k| ≤ m.dx / 2 * hres.r3R := by
    rw [abs_mul, abs_of_nonneg hdx2]
    exact mul_le_mul_of_nonneg_left hr3R hdx2
  have ht1 : |muT m pm S k 0 * (m.dx / 2 * R1Lex m pm ex k)
        * dtErrT m ex S k 0|
      ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
          * (m.dx / 2 * hres.r1L) * |dtErrT m ex S k 0| :=
    abs_mul3_le (a := muT m pm S k 0)
      (b := m.dx / 2 * R1Lex m pm ex k) (c := dtErrT m ex S k 0)
      (A := hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
      (B := m.dx / 2 * hres.r1L) (C := |dtErrT m ex S k 0|)
      hμT (mul_nonneg hdx2 hres.r1L_nonneg) (abs_nonneg _)
      hT0 hr1Labs (le_refl _)
  have ht2 : |muT m pm S k m.M * (m.dx / 2 * R1Rex m pm ex k)
        * dtErrT m ex S k m.M|
      ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
          * (m.dx / 2 * hres.r1R) * |dtErrT m ex S k m.M| :=
    abs_mul3_le (a := muT m pm S k m.M)
      (b := m.dx / 2 * R1Rex m pm ex k) (c := dtErrT m ex S k m.M)
      (A := hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
      (B := m.dx / 2 * hres.r1R) (C := |dtErrT m ex S k m.M|)
      hμT (mul_nonneg hdx2 hres.r1R_nonneg) (abs_nonneg _)
      hTM hr1Rabs (le_refl _)
  have ht3 : |muC m pm S k 0 * (m.dx / 2 * R2Lex m pm ex k)
        * dtErrCa m ex S k 0|
      ≤ hyp.alphaCaMax / (1 - pm.eps0)
          * (m.dx / 2 * hres.r2L) * |dtErrCa m ex S k 0| :=
    abs_mul3_le (a := muC m pm S k 0)
      (b := m.dx / 2 * R2Lex m pm ex k) (c := dtErrCa m ex S k 0)
      (A := hyp.alphaCaMax / (1 - pm.eps0))
      (B := m.dx / 2 * hres.r2L) (C := |dtErrCa m ex S k 0|)
      hμC (mul_nonneg hdx2 hres.r2L_nonneg) (abs_nonneg _)
      hC0 hr2Labs (le_refl _)
  have ht4 : |muC m pm S k m.M * (m.dx / 2 * R2Rex m pm ex k)
        * dtErrCa m ex S k m.M|
      ≤ hyp.alphaCaMax / (1 - pm.eps0)
          * (m.dx / 2 * hres.r2R) * |dtErrCa m ex S k m.M| :=
    abs_mul3_le (a := muC m pm S k m.M)
      (b := m.dx / 2 * R2Rex m pm ex k) (c := dtErrCa m ex S k m.M)
      (A := hyp.alphaCaMax / (1 - pm.eps0))
      (B := m.dx / 2 * hres.r2R) (C := |dtErrCa m ex S k m.M|)
      hμC (mul_nonneg hdx2 hres.r2R_nonneg) (abs_nonneg _)
      hCM hr2Rabs (le_refl _)
  have ht5 : |m.dx / 2 * R3Lex m pm ex k * dtErrW m ex S k 0|
      ≤ (m.dx / 2 * hres.r3L) * |dtErrW m ex S k 0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hr3Labs (abs_nonneg _)
  have ht6 : |m.dx / 2 * R3Rex m pm ex k * dtErrW m ex S k m.M|
      ≤ (m.dx / 2 * hres.r3R) * |dtErrW m ex S k m.M| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hr3Rabs (abs_nonneg _)
  let t1 := muT m pm S k 0 * (m.dx / 2 * R1Lex m pm ex k) * dtErrT m ex S k 0
  let t2 := muT m pm S k m.M * (m.dx / 2 * R1Rex m pm ex k) * dtErrT m ex S k m.M
  let t3 := muC m pm S k 0 * (m.dx / 2 * R2Lex m pm ex k) * dtErrCa m ex S k 0
  let t4 := muC m pm S k m.M * (m.dx / 2 * R2Rex m pm ex k) * dtErrCa m ex S k m.M
  let t5 := m.dx / 2 * R3Lex m pm ex k * dtErrW m ex S k 0
  let t6 := m.dx / 2 * R3Rex m pm ex k * dtErrW m ex S k m.M
  change |(((((t1 + t2) + t3) + t4) + t5) + t6)| ≤ _
  have htri : |(((((t1 + t2) + t3) + t4) + t5) + t6)|
      ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by
    calc |(((((t1 + t2) + t3) + t4) + t5) + t6)|
        ≤ |((((t1 + t2) + t3) + t4) + t5)| + |t6| := abs_add_le _ _
      _ ≤ |(((t1 + t2) + t3) + t4)| + |t5| + |t6| := by
        have := abs_add_le (((t1 + t2) + t3) + t4) t5
        linarith
      _ ≤ |((t1 + t2) + t3)| + |t4| + |t5| + |t6| := by
        have := abs_add_le ((t1 + t2) + t3) t4
        linarith
      _ ≤ |(t1 + t2)| + |t3| + |t4| + |t5| + |t6| := by
        have := abs_add_le (t1 + t2) t3
        linarith
      _ ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by
        have := abs_add_le t1 t2
        linarith
  refine htri.trans ?_
  have ht1' : |t1| ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
      * (m.dx / 2 * hres.r1L) * |dtErrT m ex S k 0| := ht1
  have ht2' : |t2| ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
      * (m.dx / 2 * hres.r1R) * |dtErrT m ex S k m.M| := ht2
  have ht3' : |t3| ≤ hyp.alphaCaMax / (1 - pm.eps0)
      * (m.dx / 2 * hres.r2L) * |dtErrCa m ex S k 0| := ht3
  have ht4' : |t4| ≤ hyp.alphaCaMax / (1 - pm.eps0)
      * (m.dx / 2 * hres.r2R) * |dtErrCa m ex S k m.M| := ht4
  have ht5' : |t5| ≤ (m.dx / 2 * hres.r3L) * |dtErrW m ex S k 0| := ht5
  have ht6' : |t6| ≤ (m.dx / 2 * hres.r3R) * |dtErrW m ex S k m.M| := ht6
  nlinarith [ht1', ht2', ht3', ht4', ht5', ht6']

/-- Boundary `J_7` estimate expressed through the squared macro time-difference
norms (one-factor discrete Sobolev form). -/
theorem abs_J7_le_sqrt (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hres : BoundaryResidualBounds m pm ex)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J7 m pm ex S k|
      ≤ m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                ((hres.r1L + hres.r1R) *
                  (Real.sqrt (2 / m.dx) *
                    Real.sqrt (normL2Sq m (dtErrT m ex S k))))
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                ((hres.r2L + hres.r2R) *
                  (Real.sqrt (2 / m.dx) *
                    Real.sqrt (normL2Sq m (dtErrCa m ex S k))))
            + (hres.r3L + hres.r3R) *
                (Real.sqrt (2 / m.dx) *
                  Real.sqrt (normL2Sq m (dtErrW m ex S k)))) := by
  have hbase := abs_J7_le hyp ex S k hk hbox hres ht0 htTe
  let BT := Real.sqrt (2 / m.dx) * Real.sqrt (normL2Sq m (dtErrT m ex S k))
  let BC := Real.sqrt (2 / m.dx) * Real.sqrt (normL2Sq m (dtErrCa m ex S k))
  let BW := Real.sqrt (2 / m.dx) * Real.sqrt (normL2Sq m (dtErrW m ex S k))
  have hT0 := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrT m ex S k) (j := 0) (Nat.zero_le _)
  have hTM := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrT m ex S k) (j := m.M) le_rfl
  have hC0 := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrCa m ex S k) (j := 0) (Nat.zero_le _)
  have hCM := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrCa m ex S k) (j := m.M) le_rfl
  have hW0 := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrW m ex S k) (j := 0) (Nat.zero_le _)
  have hWM := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrW m ex S k) (j := m.M) le_rfl
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hmuT : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) :=
    div_nonneg hTmax (mul_nonneg (le_of_lt hyp.lamMin_pos)
      (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one)))
  have hmuC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg hCmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hr1 : hres.r1L * |dtErrT m ex S k 0|
        + hres.r1R * |dtErrT m ex S k m.M|
      ≤ (hres.r1L + hres.r1R) * BT := by
    have h1 := mul_le_mul_of_nonneg_left hT0 hres.r1L_nonneg
    have h2 := mul_le_mul_of_nonneg_left hTM hres.r1R_nonneg
    dsimp only [BT]
    nlinarith
  have hr2 : hres.r2L * |dtErrCa m ex S k 0|
        + hres.r2R * |dtErrCa m ex S k m.M|
      ≤ (hres.r2L + hres.r2R) * BC := by
    have h1 := mul_le_mul_of_nonneg_left hC0 hres.r2L_nonneg
    have h2 := mul_le_mul_of_nonneg_left hCM hres.r2R_nonneg
    dsimp only [BC]
    nlinarith
  have hr3 : hres.r3L * |dtErrW m ex S k 0|
        + hres.r3R * |dtErrW m ex S k m.M|
      ≤ (hres.r3L + hres.r3R) * BW := by
    have h1 := mul_le_mul_of_nonneg_left hW0 hres.r3L_nonneg
    have h2 := mul_le_mul_of_nonneg_left hWM hres.r3R_nonneg
    dsimp only [BW]
    nlinarith
  have hinside :
      (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
            (hres.r1L * |dtErrT m ex S k 0| + hres.r1R * |dtErrT m ex S k m.M|)
          + (hyp.alphaCaMax / (1 - pm.eps0)) *
            (hres.r2L * |dtErrCa m ex S k 0| + hres.r2R * |dtErrCa m ex S k m.M|)
          + (hres.r3L * |dtErrW m ex S k 0| + hres.r3R * |dtErrW m ex S k m.M|)
      ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
            ((hres.r1L + hres.r1R) * BT)
          + (hyp.alphaCaMax / (1 - pm.eps0)) *
            ((hres.r2L + hres.r2R) * BC)
          + (hres.r3L + hres.r3R) * BW := by
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hr1 hmuT)
      (mul_le_mul_of_nonneg_left hr2 hmuC)) hr3
  refine hbase.trans ?_
  have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hscaled := mul_le_mul_of_nonneg_left hinside hdx2
  calc m.dx / 2 * _
      ≤ m.dx / 2 * _ := hscaled
    _ = m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                ((hres.r1L + hres.r1R) * BT)
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                ((hres.r2L + hres.r2R) * BC)
            + (hres.r3L + hres.r3R) * BW) := by ring
    _ = _ := by rfl

/-- Young-absorbed boundary-remainder estimate for `J_7`. -/
theorem abs_J7_le_absorb (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hres : BoundaryResidualBounds m pm ex)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    |J7 m pm ex S k|
      ≤ ε * (normL2Sq m (dtErrT m ex S k)
          + normL2Sq m (dtErrCa m ex S k)
          + normL2Sq m (dtErrW m ex S k))
        + ((m.dx / 2 * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
                * (hres.r1L + hres.r1R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hyp.alphaCaMax / (1 - pm.eps0))
                * (hres.r2L + hres.r2R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hres.r3L + hres.r3R)
                * Real.sqrt (2 / m.dx)) ^ 2) / (4 * ε) := by
  have hbase := abs_J7_le_sqrt hyp ex S k hk hbox hres ht0 htTe
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  let NW := normL2Sq m (dtErrW m ex S k)
  let s2 := Real.sqrt (2 / m.dx)
  let CT := m.dx / 2 * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
      * (hres.r1L + hres.r1R) * s2
  let CC := m.dx / 2 * (hyp.alphaCaMax / (1 - pm.eps0))
      * (hres.r2L + hres.r2R) * s2
  let CW := m.dx / 2 * (hres.r3L + hres.r3R) * s2
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hCmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hmuT : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) :=
    div_nonneg hTmax (mul_nonneg (le_of_lt hyp.lamMin_pos)
      (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one)))
  have hmuC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) :=
    div_nonneg hCmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hr1sum : 0 ≤ hres.r1L + hres.r1R := add_nonneg hres.r1L_nonneg hres.r1R_nonneg
  have hr2sum : 0 ≤ hres.r2L + hres.r2R := add_nonneg hres.r2L_nonneg hres.r2R_nonneg
  have hr3sum : 0 ≤ hres.r3L + hres.r3R := add_nonneg hres.r3L_nonneg hres.r3R_nonneg
  have hCT : 0 ≤ CT := by
    dsimp only [CT]
    exact mul_nonneg (mul_nonneg (mul_nonneg hdx2 hmuT) hr1sum) hs2
  have hCC : 0 ≤ CC := by
    dsimp only [CC]
    exact mul_nonneg (mul_nonneg (mul_nonneg hdx2 hmuC) hr2sum) hs2
  have hCW : 0 ≤ CW := by
    dsimp only [CW]
    exact mul_nonneg (mul_nonneg hdx2 hr3sum) hs2
  have hNT : 0 ≤ NT := normL2Sq_nonneg m _
  have hNC : 0 ≤ NC := normL2Sq_nonneg m _
  have hNW : 0 ≤ NW := normL2Sq_nonneg m _
  have hyT := young_abs_le hε (a := Real.sqrt NT) (b := CT)
  have hyC := young_abs_le hε (a := Real.sqrt NC) (b := CC)
  have hyW := young_abs_le hε (a := Real.sqrt NW) (b := CW)
  have hpT : |Real.sqrt NT * CT| = Real.sqrt NT * CT := by
    rw [abs_of_nonneg]; positivity
  have hpC : |Real.sqrt NC * CC| = Real.sqrt NC * CC := by
    rw [abs_of_nonneg]; positivity
  have hpW : |Real.sqrt NW * CW| = Real.sqrt NW * CW := by
    rw [abs_of_nonneg]; positivity
  rw [hpT] at hyT
  rw [hpC] at hyC
  rw [hpW] at hyW
  rw [Real.sq_sqrt hNT] at hyT
  rw [Real.sq_sqrt hNC] at hyC
  rw [Real.sq_sqrt hNW] at hyW
  have hyT' : CT * Real.sqrt NT ≤ ε * NT + CT ^ 2 / (4 * ε) := by
    simpa [mul_comm] using hyT
  have hyC' : CC * Real.sqrt NC ≤ ε * NC + CC ^ 2 / (4 * ε) := by
    simpa [mul_comm] using hyC
  have hyW' : CW * Real.sqrt NW ≤ ε * NW + CW ^ 2 / (4 * ε) := by
    simpa [mul_comm] using hyW
  have hsum := add_le_add (add_le_add hyT' hyC') hyW'
  have hbound : m.dx / 2 *
        ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
              ((hres.r1L + hres.r1R) * (s2 * Real.sqrt NT))
          + (hyp.alphaCaMax / (1 - pm.eps0)) *
              ((hres.r2L + hres.r2R) * (s2 * Real.sqrt NC))
          + (hres.r3L + hres.r3R) * (s2 * Real.sqrt NW))
      = CT * Real.sqrt NT + CC * Real.sqrt NC + CW * Real.sqrt NW := by
    dsimp only [CT, CC, CW]
    ring
  refine hbase.trans ?_
  rw [hbound]
  refine hsum.trans (le_of_eq ?_)
  dsimp only [NT, NC, NW, CT, CC, CW]
  ring

end E2E
end FVMNew
