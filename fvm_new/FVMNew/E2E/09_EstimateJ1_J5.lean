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

end E2E
end FVMNew
