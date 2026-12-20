import FVMNew.E2E.«08_MasterTested»

/-! Shared E2E discrete identities, coercivity, and coefficient bounds.
The identities and local bounds here do not assert a summed master estimate.
-/

set_option maxHeartbeats 1000000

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

/-- A face average is controlled by the two adjacent nodal values. -/
theorem abs_avg_le (v : Grid) (j : ℕ) :
    |avg v j| ≤ (|v j| + |v (j + 1)|) / 2 := by
  unfold avg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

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

/-- Exact-solution face coefficients sampled from the exact data. -/
def DfaceEx (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  Dface pm ex.Wex k j

def dwFaceEx (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  dwFace pm ex.Wex k j

def keFaceEx (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (k j : ℕ) : ℝ :=
  keFace m pm ex.Wex ex.Cfex k j

/-- Face-coefficient errors entering `J_6`. -/
def DeltaDface (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  Dface pm S.W k j - DfaceEx m pm ex k j

def DeltaDwFace (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  dwFace pm S.W k j - dwFaceEx m pm ex k j

def DeltaKeFace (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  keFace m pm S.W S.Cfp k j - keFaceEx m pm ex k j

/-- Coefficient-error contribution `J_4^k` of the master tested inequality. -/
def J4 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.range m.M,
      (DeltaAcoef m pm ex S k j
          * dxDiff m.dx (ex.Tex (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + DeltaBcoef m pm ex S k j
          * dxDiff m.dx (ex.Caex (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j))
  - m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
      (divX m.dx (fun i => DeltaDface m pm ex S k i) j
          * DeltaX m.dx (ex.Caex (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => DeltaDwFace m pm ex S k i) j
          * DeltaX m.dx (ex.Wex (k + 1)) j
          * dtErrW m ex S k j))

def J4conv (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.range m.M,
      (DeltaAcoef m pm ex S k j
          * dxDiff m.dx (ex.Tex (k + 1)) j
          * avg (fun i => muT m pm S k i * dtErrT m ex S k i) j
        + DeltaBcoef m pm ex S k j
          * dxDiff m.dx (ex.Caex (k + 1)) j
          * avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j))

def J4diff (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
      (divX m.dx (fun i => DeltaDface m pm ex S k i) j
          * DeltaX m.dx (ex.Caex (k + 1)) j
          * muC m pm S k j * dtErrCa m ex S k j
        + divX m.dx (fun i => DeltaDwFace m pm ex S k i) j
          * DeltaX m.dx (ex.Wex (k + 1)) j
          * dtErrW m ex S k j))

theorem J4_eq_sub (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J4 m pm ex S k = J4conv m pm ex S k - J4diff m pm ex S k := by
  rfl

/-- Boundary-extended diffusion operator `L_x(a,v)` from the paper. -/
def LxDiff (m : MeshSpec) (a v : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then
    (2 / m.dx) * a 0 * dxDiff m.dx v 0
  else if j = m.M then
    -(2 / m.dx) * a (m.M - 1) * dxDiff m.dx v (m.M - 1)
  else
    diffDiv m.dx a v j

/-- Bulk diffusion term `J_2^k` of the master tested inequality. -/
def J2 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1),
      FVM.trapW m.M j
        * (LxDiff m (fun i => keFace m pm S.W S.Cfp k i) (errT ex S (k + 1)) j
            * muT m pm S k j * dtErrT m ex S k j
          + LxDiff m (fun i => Dface pm S.W k i) (errCa ex S (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + LxDiff m (fun i => dwFace pm S.W k i) (errW ex S (k + 1)) j
            * dtErrW m ex S k j)
    - muT m pm S k 0 / pm.Rt0 * errT ex S (k + 1) 0 * dtErrT m ex S k 0
    - muT m pm S k m.M / (pm.Rt1 + 1 / pm.ht) * errT ex S (k + 1) m.M * dtErrT m ex S k m.M
    - muC m pm S k 0 / pm.Rd0 * errCa ex S (k + 1) 0 * dtErrCa m ex S k 0
    - muC m pm S k m.M / (pm.Rd1 + 1 / pm.hc) * errCa ex S (k + 1) m.M * dtErrCa m ex S k m.M
    + (Dnode pm S.W k 0 - Dface pm S.W k 0)
        * dxDiff m.dx (errCa ex S (k + 1)) 0
        * muC m pm S k 0 * dtErrCa m ex S k 0
    - (Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
        * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
        * muC m pm S k m.M * dtErrCa m ex S k m.M

/-- Split `J_2` into its bulk diffusion and boundary parts. -/
def J2vol (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1),
      FVM.trapW m.M j
        * (LxDiff m (fun i => keFace m pm S.W S.Cfp k i) (errT ex S (k + 1)) j
            * muT m pm S k j * dtErrT m ex S k j
          + LxDiff m (fun i => Dface pm S.W k i) (errCa ex S (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + LxDiff m (fun i => dwFace pm S.W k i) (errW ex S (k + 1)) j
            * dtErrW m ex S k j)

def J2bnd (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  - muT m pm S k 0 / pm.Rt0 * errT ex S (k + 1) 0 * dtErrT m ex S k 0
    - muT m pm S k m.M / (pm.Rt1 + 1 / pm.ht) * errT ex S (k + 1) m.M * dtErrT m ex S k m.M
    - muC m pm S k 0 / pm.Rd0 * errCa ex S (k + 1) 0 * dtErrCa m ex S k 0
    - muC m pm S k m.M / (pm.Rd1 + 1 / pm.hc) * errCa ex S (k + 1) m.M * dtErrCa m ex S k m.M
    + (Dnode pm S.W k 0 - Dface pm S.W k 0)
        * dxDiff m.dx (errCa ex S (k + 1)) 0
        * muC m pm S k 0 * dtErrCa m ex S k 0
    - (Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
        * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
        * muC m pm S k m.M * dtErrCa m ex S k m.M

def J2robin (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  - muT m pm S k 0 / pm.Rt0 * errT ex S (k + 1) 0 * dtErrT m ex S k 0
    - muT m pm S k m.M / (pm.Rt1 + 1 / pm.ht)
        * errT ex S (k + 1) m.M * dtErrT m ex S k m.M
    - muC m pm S k 0 / pm.Rd0 * errCa ex S (k + 1) 0 * dtErrCa m ex S k 0
    - muC m pm S k m.M / (pm.Rd1 + 1 / pm.hc)
        * errCa ex S (k + 1) m.M * dtErrCa m ex S k m.M

def J2corr (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (Dnode pm S.W k 0 - Dface pm S.W k 0)
      * dxDiff m.dx (errCa ex S (k + 1)) 0
      * muC m pm S k 0 * dtErrCa m ex S k 0
  - (Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
      * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
      * muC m pm S k m.M * dtErrCa m ex S k m.M

theorem J2bnd_eq_robin_add_corr (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J2bnd m pm ex S k = J2robin m pm ex S k + J2corr m pm ex S k := by
  unfold J2bnd J2robin J2corr
  ring

/-- Edge slope of the temperature weight from the unified slope bound. -/
theorem abs_dxDiff_muT_le_slopeEc (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx (fun i => muT m pm S k i) j| ≤ slopeEc m pm hyp ex reg := by
  simpa using (apriori_slope_bounds hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk j hj).2.2.2.1

/-- Edge slope of the vapor weight from the unified slope bound. -/
theorem abs_dxDiff_muC_le_slopeEc (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ} (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx (fun i => muC m pm S k i) j| ≤ slopeEc m pm hyp ex reg := by
  simpa using (apriori_slope_bounds hyp tb ex S reg hrange hE0 hmain hcond hdx1 hk j hj).2.2.2.2.1

/-- Uniform bound for the effective conductivity face coefficient occurring in
`J2weight`. -/
theorem abs_keFace_le_KeMax (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    |keFace m pm S.W S.Cfp k j| ≤ hyp.KeMax := by
  have hke : ∀ i ≤ m.M, |keN m pm S.W S.Cfp k i| ≤ hyp.KeMax := by
    intro i hi
    have hlow := hyp.Ke_ge (S.W k i) (cfAvg m S.Cfp k i)
      (hbox.W_low i hi) (hbox.W_high i hi) (hbox.Cf_low i hi) (hbox.Cf_high i hi)
    have hhigh := hyp.Ke_le (S.W k i) (cfAvg m S.Cfp k i)
      (hbox.W_low i hi) (hbox.W_high i hi) (hbox.Cf_low i hi) (hbox.Cf_high i hi)
    unfold keN
    rw [abs_of_nonneg (le_trans (le_of_lt hyp.KeMin_pos) hlow)]
    exact hhigh
  unfold keFace
  have h := abs_avg_le (fun i => keN m pm S.W S.Cfp k i) j
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 := hke j hjM
  have h1 := hke (j + 1) hjn
  calc |avg (fun i => keN m pm S.W S.Cfp k i) j|
      ≤ (|keN m pm S.W S.Cfp k j| + |keN m pm S.W S.Cfp k (j + 1)|) / 2 := h
    _ ≤ (hyp.KeMax + hyp.KeMax) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    _ = hyp.KeMax := by ring

theorem abs_avg_muT_le_max (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M)
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |avg (fun i => muT m pm S k i) j|
      ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h := abs_avg_le (fun i => muT m pm S k i) j
  have h0 := abs_muT_le (m := m) (pm := pm) hyp S k j
    (hbox.T_low j hjM) (hbox.T_high j hjM)
    (hbox.Ca_low j hjM) (hbox.Ca_high j hjM)
    (hbox.W_low j hjM) (hbox.W_high j hjM)
    (hx0 j hjM) (hxL j hjM) ht0 htTe
  have h1 := abs_muT_le (m := m) (pm := pm) hyp S k (j + 1)
    (hbox.T_low (j+1) hjn) (hbox.T_high (j+1) hjn)
    (hbox.Ca_low (j+1) hjn) (hbox.Ca_high (j+1) hjn)
    (hbox.W_low (j+1) hjn) (hbox.W_high (j+1) hjn)
    (hx0 (j+1) hjn) (hxL (j+1) hjn) ht0 htTe
  have hB : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    · exact mul_nonneg (le_of_lt hyp.lamMin_pos) (by linarith [hyp.eps0_lt_one])
  calc |avg (fun i => muT m pm S k i) j|
      ≤ (|muT m pm S k j| + |muT m pm S k (j + 1)|) / 2 := h
    _ ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))
          + hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    _ = hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by ring

theorem abs_avg_muC_le_max (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k : ℕ) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    |avg (fun i => muC m pm S k i) j|
      ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h := abs_avg_le (fun i => muC m pm S k i) j
  have h0 := abs_muC_le (m := m) (pm := pm) hyp S k j
    (hbox.T_low j hjM) (hbox.T_high j hjM)
    (hbox.Ca_low j hjM) (hbox.Ca_high j hjM)
    (hbox.W_low j hjM) (hbox.W_high j hjM)
  have h1 := abs_muC_le (m := m) (pm := pm) hyp S k (j + 1)
    (hbox.T_low (j+1) hjn) (hbox.T_high (j+1) hjn)
    (hbox.Ca_low (j+1) hjn) (hbox.Ca_high (j+1) hjn)
    (hbox.W_low (j+1) hjn) (hbox.W_high (j+1) hjn)
  calc |avg (fun i => muC m pm S k i) j|
      ≤ (|muC m pm S k j| + |muC m pm S k (j + 1)|) / 2 := h
    _ ≤ (hyp.alphaCaMax / (1 - pm.eps0)
          + hyp.alphaCaMax / (1 - pm.eps0)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    _ = hyp.alphaCaMax / (1 - pm.eps0) := by ring

/-- Product-difference identity with absolute values. -/
theorem abs_mul_sub_mul_le (a b c d : ℝ) :
    |a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d| := by
  have hEq : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [hEq]
  calc |(a - c) * b + c * (b - d)|
      ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]

theorem dx_sum_sq_le_two_norm (m : MeshSpec) (v : FVM.Grid) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1), v j ^ 2)
      ≤ 2 * normL2Sq m v := by
  have hhalf : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m.M + 1), v j ^ 2
      ≤ ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * v j ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (FVM.trapW_ge_half m.M j) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hhalf (le_of_lt m.dx_pos)
  have hh' := hh
  unfold normL2Sq FVM.ip
  ring_nf at hh' ⊢
  nlinarith [hh']

/-- Robin boundary energy at layer `k+1` with layer-`k` weights. -/
def HmacroBndNext (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2
    + (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
        * (errT ex S (k + 1) m.M) ^ 2
    + (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2
    + (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
        * (errCa ex S (k + 1) m.M) ^ 2

/-- Previous-layer Robin boundary energy evaluated with layer-`k` weights. -/
def HmacroBndPrevCur (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S k 0) ^ 2
    + (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
        * (errT ex S k m.M) ^ 2
    + (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S k 0) ^ 2
    + (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
        * (errCa ex S k m.M) ^ 2

/-- Robin boundary part of `J2` is bounded by the negative difference of
Robin boundary energies. -/
theorem J2robin_le_energy (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (hwT0 : 0 ≤ muT m pm S k 0 / pm.Rt0)
    (hwTM : 0 ≤ muT m pm S k m.M / (pm.Rt1 + 1 / pm.ht))
    (hwC0 : 0 ≤ muC m pm S k 0 / pm.Rd0)
    (hwCM : 0 ≤ muC m pm S k m.M / (pm.Rd1 + 1 / pm.hc)) :
    J2robin m pm ex S k
      ≤ -(HmacroBndNext m pm ex S k - HmacroBndPrevCur m pm ex S k) / m.dt := by
  let aT0 := errT ex S (k + 1) 0
  let bT0 := errT ex S k 0
  let aTM := errT ex S (k + 1) m.M
  let bTM := errT ex S k m.M
  let aC0 := errCa ex S (k + 1) 0
  let bC0 := errCa ex S k 0
  let aCM := errCa ex S (k + 1) m.M
  let bCM := errCa ex S k m.M
  let wT0 := muT m pm S k 0 / pm.Rt0
  let wTM := muT m pm S k m.M / (pm.Rt1 + 1 / pm.ht)
  let wC0 := muC m pm S k 0 / pm.Rd0
  let wCM := muC m pm S k m.M / (pm.Rd1 + 1 / pm.hc)
  have hdt : 0 ≤ m.dt := le_of_lt m.dt_pos
  have h1 := gradient_energy_dt_lower (w := wT0) (a := aT0) (b := bT0)
    (dt := m.dt) (by simpa [wT0] using hwT0) hdt
  have h2 := gradient_energy_dt_lower (w := wTM) (a := aTM) (b := bTM)
    (dt := m.dt) (by simpa [wTM] using hwTM) hdt
  have h3 := gradient_energy_dt_lower (w := wC0) (a := aC0) (b := bC0)
    (dt := m.dt) (by simpa [wC0] using hwC0) hdt
  have h4 := gradient_energy_dt_lower (w := wCM) (a := aCM) (b := bCM)
    (dt := m.dt) (by simpa [wCM] using hwCM) hdt
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  have hJ : J2robin m pm ex S k
      = -(wT0 * aT0 * ((aT0 - bT0) / m.dt)
        + wTM * aTM * ((aTM - bTM) / m.dt)
        + wC0 * aC0 * ((aC0 - bC0) / m.dt)
        + wCM * aCM * ((aCM - bCM) / m.dt)) := by
    unfold J2robin dtErrT dtErrCa
    dsimp only [wT0, wTM, wC0, wCM, aT0, bT0, aTM, bTM, aC0, bC0, aCM, bCM]
    ring
  have hEq : (wT0 / (2 * m.dt)) * (aT0 ^ 2 - bT0 ^ 2)
        + (wTM / (2 * m.dt)) * (aTM ^ 2 - bTM ^ 2)
        + (wC0 / (2 * m.dt)) * (aC0 ^ 2 - bC0 ^ 2)
        + (wCM / (2 * m.dt)) * (aCM ^ 2 - bCM ^ 2)
      = (HmacroBndNext m pm ex S k - HmacroBndPrevCur m pm ex S k) / m.dt := by
    unfold HmacroBndNext HmacroBndPrevCur
    dsimp only [wT0, wTM, wC0, wCM, aT0, bT0, aTM, bTM, aC0, bC0, aCM, bCM]
    field_simp [ne_of_gt m.dt_pos]
    ring
  have hneg := neg_le_neg hsum
  rw [hEq] at hneg
  rw [hJ]
  rw [← neg_div] at hneg
  exact hneg

/-- Robin boundary energy bound with positivity discharged from the model and
expanded-box assumptions. -/
theorem J2robin_le_energy_of_expanded (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    J2robin m pm ex S k
      ≤ -(HmacroBndNext m pm ex S k - HmacroBndPrevCur m pm ex S k) / m.dt := by
  have h0M : (0 : ℕ) ≤ m.M := Nat.zero_le _
  have hmx0 : 0 ≤ ((0 : ℕ) : ℝ) * m.dx := by simp
  have hmxL0 : ((0 : ℕ) : ℝ) * m.dx ≤ m.L := by simpa using le_of_lt m.hL
  have hmxM : 0 ≤ (m.M : ℝ) * m.dx := by rw [mesh_dx_mul_M]; exact le_of_lt m.hL
  have hmxLM : (m.M : ℝ) * m.dx ≤ m.L := le_of_eq (mesh_dx_mul_M m)
  have hT0 := (muT_pos (m := m) (pm := pm) hyp S k 0
    (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
    (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
    (hbox.W_low 0 h0M) (hbox.W_high 0 h0M)
    hmx0 hmxL0 ht0 htTe).le
  have hTM := (muT_pos (m := m) (pm := pm) hyp S k m.M
    (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
    (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
    (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
    hmxM hmxLM ht0 htTe).le
  have hC0 := (muC_pos (m := m) (pm := pm) hyp S k 0
    (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
    (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
    (hbox.W_low 0 h0M) (hbox.W_high 0 h0M)).le
  have hCM := (muC_pos (m := m) (pm := pm) hyp S k m.M
    (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
    (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
    (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)).le
  have hRtR : 0 < pm.Rt1 + 1 / pm.ht :=
    add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos)
  have hRdR : 0 < pm.Rd1 + 1 / pm.hc :=
    add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos)
  exact J2robin_le_energy m pm ex S k
    (div_nonneg hT0 (le_of_lt hyp.Rt0_pos))
    (div_nonneg hTM (le_of_lt hRtR))
    (div_nonneg hC0 (le_of_lt hyp.Rd0_pos))
    (div_nonneg hCM (le_of_lt hRdR))

theorem J2_eq_vol_add_bnd (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J2 m pm ex S k = J2vol m pm ex S k + J2bnd m pm ex S k := by
  unfold J2 J2vol J2bnd
  ring

/-- Diffusivity error contribution `J_6^k` of the master tested inequality. -/
def J6 (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1),
      FVM.trapW m.M j
        * (LxDiff m (fun i => DeltaKeFace m pm ex S k i) (ex.Tex (k + 1)) j
            * muT m pm S k j * dtErrT m ex S k j
          + LxDiff m (fun i => DeltaDface m pm ex S k i) (ex.Caex (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + LxDiff m (fun i => DeltaDwFace m pm ex S k i) (ex.Wex (k + 1)) j
            * dtErrW m ex S k j)
    + ((Dnode pm S.W k 0 - Dnode pm ex.Wex k 0)
          - (Dface pm S.W k 0 - Dface pm ex.Wex k 0))
        * dxDiff m.dx (ex.Caex (k + 1)) 0
        * muC m pm S k 0 * dtErrCa m ex S k 0
    - ((Dnode pm S.W k m.M - Dnode pm ex.Wex k m.M)
          - (Dface pm S.W k (m.M - 1) - Dface pm ex.Wex k (m.M - 1)))
        * dxDiff m.dx (ex.Caex (k + 1)) (m.M - 1)
        * muC m pm S k m.M * dtErrCa m ex S k m.M

theorem LxDiff_zero (m : MeshSpec) (a v : ℕ → ℝ) :
    LxDiff m a v 0 = (2 / m.dx) * a 0 * dxDiff m.dx v 0 := by
  have hM : m.M ≠ 0 := by have := m.hM; omega
  simp [LxDiff]

theorem LxDiff_top (m : MeshSpec) (a v : ℕ → ℝ) :
    LxDiff m a v m.M
      = -(2 / m.dx) * a (m.M - 1) * dxDiff m.dx v (m.M - 1) := by
  have hM : m.M ≠ 0 := by have := m.hM; omega
  unfold LxDiff
  rw [if_neg hM, if_pos rfl]

theorem LxDiff_interior (m : MeshSpec) (a v : ℕ → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < m.M) :
    LxDiff m a v j = diffDiv m.dx a v j := by
  have hj0 : j ≠ 0 := by omega
  have hjt : j ≠ m.M := by omega
  simp [LxDiff, hj0, hjt]

/-- Summation by parts for the boundary-extended diffusion operator. -/
theorem LxDiff_sbp (m : MeshSpec) (a v w : ℕ → ℝ) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1),
        FVM.trapW m.M j * LxDiff m a v j * w j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          a j * dxDiff m.dx v j * dxDiff m.dx w j) := by
  have hM1 : 1 ≤ m.M := by have := m.hM; omega
  have hdx : m.dx ≠ 0 := ne_of_gt m.dx_pos
  let A : ℕ → ℝ := fun j => a j * dxDiff m.dx v j
  let f : ℕ → ℝ := fun j => FVM.trapW m.M j * LxDiff m a v j * w j
  have hpart := FVM.sum_by_parts A w m.M hM1
  have hright : (∑ j ∈ Finset.range m.M, A j * (w j - w (j + 1)))
      = -m.dx * (∑ j ∈ Finset.range m.M,
          a j * dxDiff m.dx v j * dxDiff m.dx w j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [A]
    unfold dxDiff
    field_simp [hdx]
    ring
  have hsplit := FVM.sum_range_split f hM1
  have hf0 : m.dx * f 0 = A 0 * w 0 := by
    dsimp only [f]
    rw [LxDiff_zero]
    have ht0 : FVM.trapW m.M 0 = (1 / 2 : ℝ) := by
      simp [FVM.trapW]
    rw [ht0]
    field_simp [hdx]
    dsimp only [A]
    ring
  have hfM : m.dx * f m.M = -A (m.M - 1) * w m.M := by
    dsimp only [f]
    rw [LxDiff_top]
    have htM : FVM.trapW m.M m.M = (1 / 2 : ℝ) := by
      simp [FVM.trapW]
    rw [htM]
    field_simp [hdx]
    dsimp only [A]
    ring
  have hint : m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), f j)
      = ∑ j ∈ Finset.Icc 1 (m.M - 1), (A j - A (j - 1)) * w j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjU : j ≤ m.M - 1 := (Finset.mem_Icc.mp hj).2
    have hjM : j < m.M := by omega
    have hjt : j ≠ m.M := by omega
    have hj0 : j ≠ 0 := by omega
    dsimp only [f, A]
    rw [LxDiff_interior m a v hj1 hjM]
    have htw : FVM.trapW m.M j = 1 := by
      simp [FVM.trapW, hj0, hjt]
    rw [htw]
    unfold diffDiv divX
    field_simp [hdx]
  have hweighted : m.dx * (∑ j ∈ Finset.range (m.M + 1), f j)
      = A 0 * w 0
        + (∑ j ∈ Finset.Icc 1 (m.M - 1), (A j - A (j - 1)) * w j)
        - A (m.M - 1) * w m.M := by
    rw [hsplit]
    have := congrArg (fun z => m.dx * z) hsplit
    calc
      m.dx * (f 0 + (∑ j ∈ Finset.Icc 1 (m.M - 1), f j) + f m.M)
          = m.dx * f 0 + m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1), f j)
              + m.dx * f m.M := by ring
      _ = _ := by rw [hf0, hint, hfM]; ring
  rw [hweighted]
  rw [← hright]
  simpa only [A] using hpart

/-- Summation by parts for a sum of three diffusion operators. -/
theorem sum_three_LxDiff_sbp (m : MeshSpec)
    (a1 a2 a3 v1 v2 v3 w1 w2 w3 : ℕ → ℝ) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1),
        FVM.trapW m.M j *
          (LxDiff m a1 v1 j * w1 j + LxDiff m a2 v2 j * w2 j
            + LxDiff m a3 v3 j * w3 j))
      = -m.dx * (∑ j ∈ Finset.range m.M, a1 j * dxDiff m.dx v1 j * dxDiff m.dx w1 j)
        - m.dx * (∑ j ∈ Finset.range m.M, a2 j * dxDiff m.dx v2 j * dxDiff m.dx w2 j)
        - m.dx * (∑ j ∈ Finset.range m.M, a3 j * dxDiff m.dx v3 j * dxDiff m.dx w3 j) := by
  have h1 := LxDiff_sbp m a1 v1 w1
  have h2 := LxDiff_sbp m a2 v2 w2
  have h3 := LxDiff_sbp m a3 v3 w3
  let t1 : ℕ → ℝ := fun j => FVM.trapW m.M j * (LxDiff m a1 v1 j * w1 j)
  let t2 : ℕ → ℝ := fun j => FVM.trapW m.M j * (LxDiff m a2 v2 j * w2 j)
  let t3 : ℕ → ℝ := fun j => FVM.trapW m.M j * (LxDiff m a3 v3 j * w3 j)
  have hsplit : (∑ j ∈ Finset.range (m.M + 1),
        FVM.trapW m.M j *
          (LxDiff m a1 v1 j * w1 j + LxDiff m a2 v2 j * w2 j
            + LxDiff m a3 v3 j * w3 j))
      = (∑ j ∈ Finset.range (m.M + 1), t1 j)
        + (∑ j ∈ Finset.range (m.M + 1), t2 j)
        + (∑ j ∈ Finset.range (m.M + 1), t3 j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [t1, t2, t3]
    ring
  have h1' : m.dx * (∑ j ∈ Finset.range (m.M + 1), t1 j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          a1 j * dxDiff m.dx v1 j * dxDiff m.dx w1 j) := by
    have e1 : (∑ j ∈ Finset.range (m.M + 1), t1 j)
        = ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j * LxDiff m a1 v1 j * w1 j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [t1]
      ring
    rw [e1]
    simpa only [neg_mul] using h1
  have h2' : m.dx * (∑ j ∈ Finset.range (m.M + 1), t2 j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          a2 j * dxDiff m.dx v2 j * dxDiff m.dx w2 j) := by
    have e2 : (∑ j ∈ Finset.range (m.M + 1), t2 j)
        = ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j * LxDiff m a2 v2 j * w2 j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [t2]
      ring
    rw [e2]
    simpa only [neg_mul] using h2
  have h3' : m.dx * (∑ j ∈ Finset.range (m.M + 1), t3 j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          a3 j * dxDiff m.dx v3 j * dxDiff m.dx w3 j) := by
    have e3 : (∑ j ∈ Finset.range (m.M + 1), t3 j)
        = ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j * LxDiff m a3 v3 j * w3 j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [t3]
      ring
    rw [e3]
    simpa only [neg_mul] using h3
  rw [hsplit]
  calc m.dx * ((∑ j ∈ Finset.range (m.M + 1), t1 j)
          + (∑ j ∈ Finset.range (m.M + 1), t2 j)
          + (∑ j ∈ Finset.range (m.M + 1), t3 j))
      = m.dx * (∑ j ∈ Finset.range (m.M + 1), t1 j)
        + m.dx * (∑ j ∈ Finset.range (m.M + 1), t2 j)
        + m.dx * (∑ j ∈ Finset.range (m.M + 1), t3 j) := by ring
    _ = _ := by rw [h1', h2', h3']; ring

/-- Summation-by-parts form of the volume part of `J_2`. -/
theorem J2vol_sbp (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J2vol m pm ex S k
      = -m.dx * (∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j
            * dxDiff m.dx (errT ex S (k + 1)) j
            * dxDiff m.dx (fun i => muT m pm S k i * dtErrT m ex S k i) j)
        - m.dx * (∑ j ∈ Finset.range m.M,
          Dface pm S.W k j
            * dxDiff m.dx (errCa ex S (k + 1)) j
            * dxDiff m.dx (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
        - m.dx * (∑ j ∈ Finset.range m.M,
          dwFace pm S.W k j
            * dxDiff m.dx (errW ex S (k + 1)) j
            * dxDiff m.dx (fun i => dtErrW m ex S k i) j) := by
  have h := sum_three_LxDiff_sbp m
    (fun i => keFace m pm S.W S.Cfp k i) (fun i => Dface pm S.W k i)
    (fun i => dwFace pm S.W k i) (errT ex S (k + 1)) (errCa ex S (k + 1))
    (errW ex S (k + 1)) (fun i => muT m pm S k i * dtErrT m ex S k i)
    (fun i => muC m pm S k i * dtErrCa m ex S k i) (fun i => dtErrW m ex S k i)
  simpa [J2vol, mul_assoc] using h

/-- Product-rule expansion of the time-difference factors in `J2vol`. -/
theorem J2vol_product_rule (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J2vol m pm ex S k
      = -m.dx * (∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j
            * dxDiff m.dx (errT ex S (k + 1)) j
            * (avg (dtErrT m ex S k) j * dxDiff m.dx (fun i => muT m pm S k i) j
              + avg (fun i => muT m pm S k i) j * dxDiff m.dx (dtErrT m ex S k) j))
        - m.dx * (∑ j ∈ Finset.range m.M,
          Dface pm S.W k j
            * dxDiff m.dx (errCa ex S (k + 1)) j
            * (avg (dtErrCa m ex S k) j * dxDiff m.dx (fun i => muC m pm S k i) j
              + avg (fun i => muC m pm S k i) j * dxDiff m.dx (dtErrCa m ex S k) j))
        - m.dx * (∑ j ∈ Finset.range m.M,
          dwFace pm S.W k j
            * dxDiff m.dx (errW ex S (k + 1)) j
            * dxDiff m.dx (dtErrW m ex S k) j) := by
  rw [J2vol_sbp]
  simp_rw [dxDiff_mul_eq]

/-- Weight-variation part of `J2vol_product_rule`. -/
def J2weight (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  -m.dx * (∑ j ∈ Finset.range m.M,
      keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j * dxDiff m.dx (fun i => muT m pm S k i) j))
    - m.dx * (∑ j ∈ Finset.range m.M,
      Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j * dxDiff m.dx (fun i => muC m pm S k i) j))

/-- Main weighted-difference part of `J2vol_product_rule`. -/
def J2main (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  -m.dx * (∑ j ∈ Finset.range m.M,
      keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (fun i => muT m pm S k i) j * dxDiff m.dx (dtErrT m ex S k) j))
    - m.dx * (∑ j ∈ Finset.range m.M,
      Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (fun i => muC m pm S k i) j * dxDiff m.dx (dtErrCa m ex S k) j))
    - m.dx * (∑ j ∈ Finset.range m.M,
      dwFace pm S.W k j
        * dxDiff m.dx (errW ex S (k + 1)) j
        * dxDiff m.dx (dtErrW m ex S k) j)

theorem J2vol_eq_weight_add_main (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J2vol m pm ex S k = J2weight m pm ex S k + J2main m pm ex S k := by
  rw [J2vol_product_rule]
  unfold J2weight J2main
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Volume part of the macro energy at layer `k+1`. -/
def HmacroVolNext (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
      (avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
          * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
        + avg (fun i => muC m pm S k i) j * Dface pm S.W k j
          * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
        + dwFace pm S.W k j
          * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)

/-- The previous-layer gradient energy evaluated with layer-`k` weights. -/
def HmacroVolPrevCur (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M,
      (avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
          * (dxDiff m.dx (errT ex S k) j) ^ 2
        + avg (fun i => muC m pm S k i) j * Dface pm S.W k j
          * (dxDiff m.dx (errCa ex S k) j) ^ 2
        + dwFace pm S.W k j
          * (dxDiff m.dx (errW ex S k) j) ^ 2)

theorem HmacroNext_eq_vol_add_robin (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    HmacroNext m pm ex S k = HmacroVolNext m pm ex S k
      + (muT m pm S k 0 / (2 * pm.Rt0)) * (errT ex S (k + 1) 0) ^ 2
      + (muT m pm S k m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
          * (errT ex S (k + 1) m.M) ^ 2
      + (muC m pm S k 0 / (2 * pm.Rd0)) * (errCa ex S (k + 1) 0) ^ 2
      + (muC m pm S k m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
          * (errCa ex S (k + 1) m.M) ^ 2 := by
  rfl

theorem dxDiff_dtErrT (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    dxDiff m.dx (dtErrT m ex S k) j
      = (dxDiff m.dx (errT ex S (k + 1)) j - dxDiff m.dx (errT ex S k) j) / m.dt := by
  unfold dxDiff dtErrT errT
  field_simp [ne_of_gt m.dt_pos]
  ring

theorem dxDiff_dtErrCa (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    dxDiff m.dx (dtErrCa m ex S k) j
      = (dxDiff m.dx (errCa ex S (k + 1)) j - dxDiff m.dx (errCa ex S k) j) / m.dt := by
  unfold dxDiff dtErrCa errCa
  field_simp [ne_of_gt m.dt_pos]
  ring

theorem dxDiff_dtErrW (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    dxDiff m.dx (dtErrW m ex S k) j
      = (dxDiff m.dx (errW ex S (k + 1)) j - dxDiff m.dx (errW ex S k) j) / m.dt := by
  unfold dxDiff dtErrW errW
  field_simp [ne_of_gt m.dt_pos]
  ring

/-- Time increment of the numerical water content between two layers. -/
theorem abs_W_time_step_le (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M) :
    |S.W (k + 1) j - S.W k j|
      ≤ m.dt * (reg.EWt + |dtErrW m ex S k j|) := by
  have hdt : dtErrW m ex S k j * m.dt
      = errW ex S (k + 1) j - errW ex S k j := by
    unfold dtErrW
    field_simp [ne_of_gt m.dt_pos]
  have hrel : S.W (k + 1) j - S.W k j
      = (ex.Wex (k + 1) j - ex.Wex k j)
        - (errW ex S (k + 1) j - errW ex S k j) := by
    unfold errW
    ring
  rw [hrel, ← hdt]
  calc |(ex.Wex (k + 1) j - ex.Wex k j) - dtErrW m ex S k j * m.dt|
      ≤ |ex.Wex (k + 1) j - ex.Wex k j|
        + |dtErrW m ex S k j * m.dt| := abs_sub _ _
    _ ≤ m.dt * reg.EWt + |dtErrW m ex S k j| * m.dt := by
      have ht := reg.W_time k hk j hj
      have h2 : |dtErrW m ex S k j * m.dt| = |dtErrW m ex S k j| * m.dt := by
        rw [abs_mul, abs_of_pos m.dt_pos]
      rw [h2]
      exact add_le_add ht (le_refl _)
    _ = m.dt * (reg.EWt + |dtErrW m ex S k j|) := by ring

/-- Time increment of the numerical temperature between two layers. -/
theorem abs_T_time_step_le (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M) :
    |S.T (k + 1) j - S.T k j|
      ≤ m.dt * (reg.ETt + |dtErrT m ex S k j|) := by
  have hdt : dtErrT m ex S k j * m.dt
      = errT ex S (k + 1) j - errT ex S k j := by
    unfold dtErrT
    field_simp [ne_of_gt m.dt_pos]
  have hrel : S.T (k + 1) j - S.T k j
      = (ex.Tex (k + 1) j - ex.Tex k j)
        - (errT ex S (k + 1) j - errT ex S k j) := by
    unfold errT
    ring
  rw [hrel, ← hdt]
  calc |(ex.Tex (k + 1) j - ex.Tex k j) - dtErrT m ex S k j * m.dt|
      ≤ |ex.Tex (k + 1) j - ex.Tex k j|
        + |dtErrT m ex S k j * m.dt| := abs_sub _ _
    _ ≤ m.dt * reg.ETt + |dtErrT m ex S k j| * m.dt := by
      have ht := reg.T_time k hk j hj
      have h2 : |dtErrT m ex S k j * m.dt| = |dtErrT m ex S k j| * m.dt := by
        rw [abs_mul, abs_of_pos m.dt_pos]
      rw [h2]
      exact add_le_add ht (le_refl _)
    _ = m.dt * (reg.ETt + |dtErrT m ex S k j|) := by ring

/-- Time increment of the numerical vapor concentration. -/
theorem abs_Ca_time_step_le (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M) :
    |S.Ca (k + 1) j - S.Ca k j|
      ≤ m.dt * (reg.ECat + |dtErrCa m ex S k j|) := by
  have hdt : dtErrCa m ex S k j * m.dt
      = errCa ex S (k + 1) j - errCa ex S k j := by
    unfold dtErrCa
    field_simp [ne_of_gt m.dt_pos]
  have hrel : S.Ca (k + 1) j - S.Ca k j
      = (ex.Caex (k + 1) j - ex.Caex k j)
        - (errCa ex S (k + 1) j - errCa ex S k j) := by
    unfold errCa
    ring
  rw [hrel, ← hdt]
  calc |(ex.Caex (k + 1) j - ex.Caex k j) - dtErrCa m ex S k j * m.dt|
      ≤ |ex.Caex (k + 1) j - ex.Caex k j|
        + |dtErrCa m ex S k j * m.dt| := abs_sub _ _
    _ ≤ m.dt * reg.ECat + |dtErrCa m ex S k j| * m.dt := by
      have ht := reg.Ca_time k hk j hj
      have h2 : |dtErrCa m ex S k j * m.dt| = |dtErrCa m ex S k j| * m.dt := by
        rw [abs_mul, abs_of_pos m.dt_pos]
      rw [h2]
      exact add_le_add ht (le_refl _)
    _ = m.dt * (reg.ECat + |dtErrCa m ex S k j|) := by ring

theorem abs_alphaT_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |pm.alphaT (S.T (k + 1) j) (S.Ca (k + 1) j)
        - pm.alphaT (S.T k j) (S.Ca k j)|
      ≤ hyp.Cg3 * m.dt
          * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|) := by
  have hl := hyp.alphaT_lip (S.T (k + 1) j) (S.Ca (k + 1) j) (S.T k j) (S.Ca k j)
    (hbox1.T_low j hj) (hbox1.T_high j hj)
    (hbox1.Ca_low j hj) (hbox1.Ca_high j hj)
    (hbox0.T_low j hj) (hbox0.T_high j hj)
    (hbox0.Ca_low j hj) (hbox0.Ca_high j hj)
  have hT := abs_T_time_step_le m ex S reg hk hj
  have hC := abs_Ca_time_step_le m ex S reg hk hj
  have hsum := add_le_add hT hC
  have hsum' : |S.T (k + 1) j - S.T k j| + |S.Ca (k + 1) j - S.Ca k j|
      ≤ m.dt * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|) := by
    nlinarith
  calc |pm.alphaT (S.T (k + 1) j) (S.Ca (k + 1) j)
          - pm.alphaT (S.T k j) (S.Ca k j)|
      ≤ hyp.Cg3 * (|S.T (k + 1) j - S.T k j|
          + |S.Ca (k + 1) j - S.Ca k j|) := hl
    _ ≤ hyp.Cg3 * (m.dt * (reg.ETt + reg.ECat
          + |dtErrT m ex S k j| + |dtErrCa m ex S k j|)) :=
      mul_le_mul_of_nonneg_left hsum' hyp.Cg3_nonneg
    _ = _ := by ring

theorem abs_alphaCa_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |pm.alphaCa (S.T (k + 1) j) (S.Ca (k + 1) j)
        - pm.alphaCa (S.T k j) (S.Ca k j)|
      ≤ hyp.Cg3 * m.dt
          * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|) := by
  have hl := hyp.alphaCa_lip (S.T (k + 1) j) (S.Ca (k + 1) j) (S.T k j) (S.Ca k j)
    (hbox1.T_low j hj) (hbox1.T_high j hj)
    (hbox1.Ca_low j hj) (hbox1.Ca_high j hj)
    (hbox0.T_low j hj) (hbox0.T_high j hj)
    (hbox0.Ca_low j hj) (hbox0.Ca_high j hj)
  have hT := abs_T_time_step_le m ex S reg hk hj
  have hC := abs_Ca_time_step_le m ex S reg hk hj
  have hsum := add_le_add hT hC
  have hsum' : |S.T (k + 1) j - S.T k j| + |S.Ca (k + 1) j - S.Ca k j|
      ≤ m.dt * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|) := by
    nlinarith
  calc |pm.alphaCa (S.T (k + 1) j) (S.Ca (k + 1) j)
          - pm.alphaCa (S.T k j) (S.Ca k j)|
      ≤ hyp.Cg3 * (|S.T (k + 1) j - S.T k j|
          + |S.Ca (k + 1) j - S.Ca k j|) := hl
    _ ≤ hyp.Cg3 * (m.dt * (reg.ETt + reg.ECat
          + |dtErrT m ex S k j| + |dtErrCa m ex S k j|)) :=
      mul_le_mul_of_nonneg_left hsum' hyp.Cg3_nonneg
    _ = _ := by ring

/-- Time increment of the thermal conductivity coefficient `λ(x_j,t)`. -/
theorem abs_lam_time_step_le (hyp : H1H2H3 m pm) {k j : ℕ}
    (hk : k < m.N)
    (hx0 : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L) :
    |pm.lam ((j : ℝ) * m.dx) (((k + 1 : ℕ) : ℝ) * m.dt)
        - pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)|
      ≤ hyp.lamLip * m.dt := by
  have hk1 : k + 1 ≤ m.N := by omega
  have hk0 : k ≤ m.N := le_of_lt hk
  have ht1le := node_t_le m hk1
  have ht0le := node_t_le m hk0
  have ht1nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt m.dt_pos)
  have ht0nonneg : 0 ≤ (k : ℝ) * m.dt :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt m.dt_pos)
  have hl := hyp.lam_lip (m := m) ((j : ℝ) * m.dx) (((k + 1 : ℕ) : ℝ) * m.dt)
    ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx0 hxL hx0 hxL
    ht1nonneg ht1le ht0nonneg ht0le
  have htime : |((k + 1 : ℕ) : ℝ) * m.dt - (k : ℝ) * m.dt| = m.dt := by
    have : (((k + 1 : ℕ) : ℝ) * m.dt - (k : ℝ) * m.dt) = m.dt := by
      push_cast
      ring
    rw [this, abs_of_pos m.dt_pos]
  have h := hl
  simp only [sub_self, abs_zero, zero_add] at h
  rw [htime] at h
  simpa using h

/-- Denominator of `μ_T` at a node. -/
def muTDen (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) * (1 - epsN pm W k j)

/-- Time increment of porosity at a fixed node. -/
theorem abs_epsN_time_step_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |epsN pm S.W (k + 1) j - epsN pm S.W k j|
      ≤ hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|)) := by
  have h1 := hbox0.W_low j hj
  have h2 := hbox0.W_high j hj
  have h3 := hbox1.W_low j hj
  have h4 := hbox1.W_high j hj
  have hl := hyp.eps_lip (S.W (k + 1) j) (S.W k j) h3 h4 h1 h2
  have hw := abs_W_time_step_le m ex S reg hk hj
  simpa [epsN] using hl.trans (mul_le_mul_of_nonneg_left hw hyp.epsLip_nonneg)

/-- Time increment of the `μ_T` denominator. -/
theorem abs_muTDen_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L) :
    |muTDen m pm S.W (k + 1) j - muTDen m pm S.W k j|
      ≤ (1 + hyp.epsMax) * (hyp.lamLip * m.dt)
        + hyp.lamMax *
          (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|))) := by
  let lam0 := pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
  let lam1 := pm.lam ((j : ℝ) * m.dx) (((k + 1 : ℕ) : ℝ) * m.dt)
  let e0 := epsN pm S.W k j
  let e1 := epsN pm S.W (k + 1) j
  have hlam := abs_lam_time_step_le (hyp := hyp) (k := k) (j := j) hk hx0 hxL
  have he := abs_epsN_time_step_le hyp ex S reg hk hj hbox0 hbox1
  have hk1 : k + 1 ≤ m.N := by omega
  have ht1le := node_t_le m hk1
  have ht1nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt m.dt_pos)
  have hlamMax := hyp.lam_le (m := m) ((j : ℝ) * m.dx)
    (((k + 1 : ℕ) : ℝ) * m.dt) hx0 hxL ht1nonneg ht1le
  have hlamMin := hyp.lam_ge (m := m) ((j : ℝ) * m.dx)
    (((k + 1 : ℕ) : ℝ) * m.dt) hx0 hxL ht1nonneg ht1le
  have hlamNonneg : 0 ≤ lam1 := by
    dsimp only [lam1]
    exact le_trans (le_of_lt hyp.lamMin_pos) hlamMin
  have he0le : e0 ≤ hyp.epsMax := by
    dsimp only [e0]
    exact (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j
      (hbox0.W_low j hj) (hbox0.W_high j hj)).2
  have h1pe : 0 ≤ 1 + e0 := by
    have hlow := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j
      (hbox0.W_low j hj) (hbox0.W_high j hj)).1
    linarith [le_of_lt hyp.epsMin_pos]
  have h1peMax : 1 + e0 ≤ 1 + hyp.epsMax := by linarith
  have he0ge : hyp.epsMin ≤ e0 := by
    dsimp only [e0]
    exact (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j
      (hbox0.W_low j hj) (hbox0.W_high j hj)).1
  have h1me : 0 ≤ 1 - e0 := by
    have hmaxle0 : hyp.epsMax < 1 := by linarith [hyp.epsMax_le_eps0, hyp.eps0_lt_one]
    linarith
  have h1meMax : 1 - e0 ≤ 1 + hyp.epsMax := by
    linarith [le_of_lt hyp.epsMin_pos, he0ge]
  have hEpsMaxNonneg : 0 ≤ hyp.epsMax :=
    le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le
  have hlamMaxNonneg : 0 ≤ hyp.lamMax :=
    le_trans (le_of_lt hyp.lamMin_pos) hyp.lamMin_le
  have hEq : muTDen m pm S.W (k + 1) j - muTDen m pm S.W k j
      = (1 - e0) * (lam1 - lam0) - lam1 * (e1 - e0) := by
    dsimp only [muTDen, lam0, lam1, e0, e1]
    ring
  rw [hEq]
  have htri := abs_sub ((1 - e0) * (lam1 - lam0)) (lam1 * (e1 - e0))
  refine htri.trans ?_
  have h1 : |(1 - e0) * (lam1 - lam0)| ≤ (1 + hyp.epsMax) * (hyp.lamLip * m.dt) := by
    rw [abs_mul, abs_of_nonneg h1me]
    have := abs_lam_time_step_le (hyp := hyp) (k := k) (j := j) hk hx0 hxL
    dsimp only [lam0, lam1]
    exact mul_le_mul h1meMax this (abs_nonneg _) (by linarith)
  have h2 : |lam1 * (e1 - e0)| ≤
      hyp.lamMax * (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|))) := by
    rw [abs_mul, abs_of_nonneg hlamNonneg]
    have := abs_epsN_time_step_le hyp ex S reg hk hj hbox0 hbox1
    dsimp only [e0, e1] at he ⊢
    exact mul_le_mul hlamMax he (abs_nonneg _) hlamMaxNonneg
  exact add_le_add h1 h2

/-- Denominator of `μ_C` at a node. -/
def muCDen (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  1 - epsN pm W k j

/-- Time increment of the `μ_C` denominator. -/
theorem abs_muCDen_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |muCDen pm S.W (k + 1) j - muCDen pm S.W k j|
      ≤ hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|)) := by
  unfold muCDen
  have hEq : (1 - epsN pm S.W (k + 1) j) - (1 - epsN pm S.W k j)
      = -(epsN pm S.W (k + 1) j - epsN pm S.W k j) := by ring
  rw [hEq, abs_neg]
  exact abs_epsN_time_step_le hyp ex S reg hk hj hbox0 hbox1

/-- Difference of two quotients with uniformly positive denominators. -/
theorem abs_div_sub_div_le_den {a1 a0 d1 d0 m A : ℝ}
    (hm : 0 < m) (hd1 : m ≤ d1) (hd0 : m ≤ d0)
    (ha : |a1| ≤ A) (ha0 : |a0| ≤ A) (hA : 0 ≤ A) :
    |a1 / d1 - a0 / d0|
      ≤ |a1 - a0| / m + A * |d0 - d1| / (m * m) := by
  have hd1pos : 0 < d1 := lt_of_lt_of_le hm hd1
  have hd0pos : 0 < d0 := lt_of_lt_of_le hm hd0
  have hEq : a1 / d1 - a0 / d0
      = (a1 - a0) / d1 + a0 * (d0 - d1) / (d1 * d0) := by
    field_simp [ne_of_gt hd1pos, ne_of_gt hd0pos]
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(a1 - a0) / d1| ≤ |a1 - a0| / m := by
    rw [abs_div, abs_of_pos hd1pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hd1
  have h2 : |a0 * (d0 - d1) / (d1 * d0)| ≤ A * |d0 - d1| / (m * m) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hd1pos hd0pos)]
    have hden : m * m ≤ d1 * d0 := mul_le_mul hd1 hd0 (le_of_lt hm) (le_of_lt hd1pos)
    have hnum : |a0| * |d0 - d1| ≤ A * |d0 - d1| :=
      mul_le_mul_of_nonneg_right ha0 (abs_nonneg _)
    calc |a0| * |d0 - d1| / (d1 * d0)
        ≤ A * |d0 - d1| / (d1 * d0) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hd1pos hd0pos))
      _ ≤ A * |d0 - d1| / (m * m) := by
        exact div_le_div_of_nonneg_left (mul_nonneg hA (abs_nonneg _))
          (mul_pos hm hm) hden
  exact add_le_add h1 h2

/-- Time increment of the temperature weight `μ_T` at a fixed node. -/
theorem abs_muT_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L) :
    |muT m pm S (k + 1) j - muT m pm S k j|
      ≤
        (hyp.Cg3 * m.dt
            * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|))
          / (hyp.lamMin * (1 - pm.eps0))
        + hyp.alphaTMax *
            ((1 + hyp.epsMax) * (hyp.lamLip * m.dt)
              + hyp.lamMax *
                (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|))))
          / ((hyp.lamMin * (1 - pm.eps0)) *
              (hyp.lamMin * (1 - pm.eps0))) := by
  let mT := hyp.lamMin * (1 - pm.eps0)
  have hlamMaxPos : 0 < hyp.lamMax := lt_of_lt_of_le hyp.lamMin_pos hyp.lamMin_le
  have h1e0 : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hmT : 0 < mT := mul_pos hyp.lamMin_pos h1e0
  have hk0 : k ≤ m.N := le_of_lt hk
  have hk1 : k + 1 ≤ m.N := by omega
  have ht0le := node_t_le m hk0
  have ht1le := node_t_le m hk1
  have ht0nn : 0 ≤ (k : ℝ) * m.dt :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt m.dt_pos)
  have ht1nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * m.dt :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt m.dt_pos)
  have hden0 : mT ≤ muTDen m pm S.W k j := by
    have hl := hyp.lam_ge (m := m) ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
      hx0 hxL ht0nn ht0le
    have hemax := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j
      (hbox0.W_low j hj) (hbox0.W_high j hj)).2
    have he0 : epsN pm S.W k j ≤ pm.eps0 := le_trans hemax hyp.epsMax_le_eps0
    dsimp only [muTDen, mT]
    exact mul_le_mul hl (by linarith)
      (by linarith [hyp.eps0_lt_one, he0])
      (le_trans (le_of_lt hyp.lamMin_pos) hl)
  have hden1 : mT ≤ muTDen m pm S.W (k + 1) j := by
    have hl := hyp.lam_ge (m := m) ((j : ℝ) * m.dx)
      (((k + 1 : ℕ) : ℝ) * m.dt) hx0 hxL ht1nn ht1le
    have hemax := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S (k + 1) j
      (hbox1.W_low j hj) (hbox1.W_high j hj)).2
    have he0 : epsN pm S.W (k + 1) j ≤ pm.eps0 := le_trans hemax hyp.epsMax_le_eps0
    dsimp only [muTDen, mT]
    exact mul_le_mul hl (by linarith)
      (by linarith [hyp.eps0_lt_one, he0])
      (le_trans (le_of_lt hyp.lamMin_pos) hl)
  have ha0 : |pm.alphaT (S.T k j) (S.Ca k j)| ≤ hyp.alphaTMax := by
    have hb := alphaT_bounds (m := m) (pm := pm) hyp S k j
      (hbox0.T_low j hj) (hbox0.T_high j hj)
      (hbox0.Ca_low j hj) (hbox0.Ca_high j hj)
    rw [abs_of_nonneg (le_trans (le_of_lt hyp.alphaTMin_pos) hb.1)]
    exact hb.2
  have ha1 : |pm.alphaT (S.T (k + 1) j) (S.Ca (k + 1) j)| ≤ hyp.alphaTMax := by
    have hb := alphaT_bounds (m := m) (pm := pm) hyp S (k + 1) j
      (hbox1.T_low j hj) (hbox1.T_high j hj)
      (hbox1.Ca_low j hj) (hbox1.Ca_high j hj)
    rw [abs_of_nonneg (le_trans (le_of_lt hyp.alphaTMin_pos) hb.1)]
    exact hb.2
  have hMaxNonneg : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hquot := abs_div_sub_div_le_den (m := mT) (A := hyp.alphaTMax)
    hmT hden1 hden0 ha1 ha0 hMaxNonneg
  have hmu1 : muT m pm S (k + 1) j
      = pm.alphaT (S.T (k + 1) j) (S.Ca (k + 1) j) / muTDen m pm S.W (k + 1) j := rfl
  have hmu0 : muT m pm S k j
      = pm.alphaT (S.T k j) (S.Ca k j) / muTDen m pm S.W k j := rfl
  rw [hmu1, hmu0]
  refine hquot.trans ?_
  have ha := abs_alphaT_time_step_le hyp ex S reg hk hj hbox0 hbox1
  have hd := abs_muTDen_time_step_le hyp ex S reg hk hj hbox0 hbox1 hx0 hxL
  have hd' : |muTDen m pm S.W k j - muTDen m pm S.W (k + 1) j|
      ≤ (1 + hyp.epsMax) * (hyp.lamLip * m.dt)
        + hyp.lamMax *
          (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|))) := by
    simpa [abs_sub_comm] using hd
  have h1 := div_le_div_of_nonneg_right ha (le_of_lt hmT)
  have h2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' hMaxNonneg)
    (le_of_lt (mul_pos hmT hmT))
  exact add_le_add h1 h2

/-- Time increment of the face-averaged temperature weight. -/
theorem abs_avg_muT_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L) :
    |avg (fun i => muT m pm S (k + 1) i) j - avg (fun i => muT m pm S k i) j|
      ≤
        ((hyp.Cg3 * m.dt
              * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|))
            / (hyp.lamMin * (1 - pm.eps0))
          + hyp.alphaTMax *
              ((1 + hyp.epsMax) * (hyp.lamLip * m.dt)
                + hyp.lamMax *
                  (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|))))
            / ((hyp.lamMin * (1 - pm.eps0)) *
                (hyp.lamMin * (1 - pm.eps0)))
        + (hyp.Cg3 * m.dt
              * (reg.ETt + reg.ECat + |dtErrT m ex S k (j + 1)|
                + |dtErrCa m ex S k (j + 1)|))
            / (hyp.lamMin * (1 - pm.eps0))
          + hyp.alphaTMax *
              ((1 + hyp.epsMax) * (hyp.lamLip * m.dt)
                + hyp.lamMax *
                  (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k (j + 1)|))))
            / ((hyp.lamMin * (1 - pm.eps0)) *
                (hyp.lamMin * (1 - pm.eps0)))) / 2 := by
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hEq : avg (fun i => muT m pm S (k + 1) i) j
        - avg (fun i => muT m pm S k i) j
      = avg (fun i => muT m pm S (k + 1) i - muT m pm S k i) j := by
    unfold avg
    ring
  rw [hEq]
  have h := abs_avg_le (fun i => muT m pm S (k + 1) i - muT m pm S k i) j
  have h0 := abs_muT_time_step_le hyp ex S reg hk hj0 hbox0 hbox1
    (hx0 j hj0) (hxL j hj0)
  have h1 := abs_muT_time_step_le hyp ex S reg hk hjn hbox0 hbox1
    (hx0 (j + 1) hjn) (hxL (j + 1) hjn)
  refine h.trans ?_
  convert div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num : (0 : ℝ) ≤ 2) using 1
  ring

/-- Time increment of the vapor weight `μ_C` at a fixed node. -/
theorem abs_muC_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |muC m pm S (k + 1) j - muC m pm S k j|
      ≤
        (hyp.Cg3 * m.dt
            * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|))
          / (1 - pm.eps0)
        + hyp.alphaCaMax *
            (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|)))
          / ((1 - pm.eps0) * (1 - pm.eps0)) := by
  let mC := 1 - pm.eps0
  have hmC : 0 < mC := sub_pos.mpr hyp.eps0_lt_one
  have hden0 : mC ≤ muCDen pm S.W k j := by
    have hemax := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j
      (hbox0.W_low j hj) (hbox0.W_high j hj)).2
    have he0 : epsN pm S.W k j ≤ pm.eps0 := le_trans hemax hyp.epsMax_le_eps0
    dsimp only [muCDen, mC]
    linarith
  have hden1 : mC ≤ muCDen pm S.W (k + 1) j := by
    have hemax := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S (k + 1) j
      (hbox1.W_low j hj) (hbox1.W_high j hj)).2
    have he0 : epsN pm S.W (k + 1) j ≤ pm.eps0 := le_trans hemax hyp.epsMax_le_eps0
    dsimp only [muCDen, mC]
    linarith
  have ha0 : |pm.alphaCa (S.T k j) (S.Ca k j)| ≤ hyp.alphaCaMax := by
    have hb := alphaCa_bounds (m := m) (pm := pm) hyp S k j
      (hbox0.T_low j hj) (hbox0.T_high j hj)
      (hbox0.Ca_low j hj) (hbox0.Ca_high j hj)
    rw [abs_of_nonneg (le_trans (le_of_lt hyp.alphaCaMin_pos) hb.1)]
    exact hb.2
  have ha1 : |pm.alphaCa (S.T (k + 1) j) (S.Ca (k + 1) j)| ≤ hyp.alphaCaMax := by
    have hb := alphaCa_bounds (m := m) (pm := pm) hyp S (k + 1) j
      (hbox1.T_low j hj) (hbox1.T_high j hj)
      (hbox1.Ca_low j hj) (hbox1.Ca_high j hj)
    rw [abs_of_nonneg (le_trans (le_of_lt hyp.alphaCaMin_pos) hb.1)]
    exact hb.2
  have hMaxNonneg : 0 ≤ hyp.alphaCaMax :=
    le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hquot := abs_div_sub_div_le_den (m := mC) (A := hyp.alphaCaMax)
    hmC hden1 hden0 ha1 ha0 hMaxNonneg
  have hmu1 : muC m pm S (k + 1) j
      = pm.alphaCa (S.T (k + 1) j) (S.Ca (k + 1) j) / muCDen pm S.W (k + 1) j := rfl
  have hmu0 : muC m pm S k j
      = pm.alphaCa (S.T k j) (S.Ca k j) / muCDen pm S.W k j := rfl
  rw [hmu1, hmu0]
  refine hquot.trans ?_
  have ha := abs_alphaCa_time_step_le hyp ex S reg hk hj hbox0 hbox1
  have hd := abs_muCDen_time_step_le hyp ex S reg hk hj hbox0 hbox1
  have hd' : |muCDen pm S.W k j - muCDen pm S.W (k + 1) j|
      ≤ hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|)) := by
    simpa [abs_sub_comm] using hd
  have h1 := div_le_div_of_nonneg_right ha (le_of_lt hmC)
  have h2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' hMaxNonneg)
    (le_of_lt (mul_pos hmC hmC))
  exact add_le_add h1 h2

/-- Time increment of the face-averaged vapor weight. -/
theorem abs_avg_muC_time_step_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |avg (fun i => muC m pm S (k + 1) i) j - avg (fun i => muC m pm S k i) j|
      ≤
        ((hyp.Cg3 * m.dt
              * (reg.ETt + reg.ECat + |dtErrT m ex S k j| + |dtErrCa m ex S k j|))
            / (1 - pm.eps0)
          + hyp.alphaCaMax *
              (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k j|)))
            / ((1 - pm.eps0) * (1 - pm.eps0))
        + (hyp.Cg3 * m.dt
              * (reg.ETt + reg.ECat + |dtErrT m ex S k (j + 1)|
                + |dtErrCa m ex S k (j + 1)|))
            / (1 - pm.eps0)
          + hyp.alphaCaMax *
              (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k (j + 1)|)))
            / ((1 - pm.eps0) * (1 - pm.eps0))) / 2 := by
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hEq : avg (fun i => muC m pm S (k + 1) i) j
        - avg (fun i => muC m pm S k i) j
      = avg (fun i => muC m pm S (k + 1) i - muC m pm S k i) j := by
    unfold avg
    ring
  rw [hEq]
  have h := abs_avg_le (fun i => muC m pm S (k + 1) i - muC m pm S k i) j
  have h0 := abs_muC_time_step_le hyp ex S reg hk hj0 hbox0 hbox1
  have h1 := abs_muC_time_step_le hyp ex S reg hk hjn hbox0 hbox1
  refine h.trans ?_
  convert div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num : (0 : ℝ) ≤ 2) using 1
  ring

/-- Time increment of one radial fiber concentration sample. -/
theorem abs_Cfp_time_step_le (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M) {i : ℕ} (hi : i ≤ m.Mr) :
    |S.Cfp (k + 1) j i - S.Cfp k j i|
      ≤ m.dt * (reg.ECradt + |dtErrEta m ex S k j i|) := by
  have hdt : dtErrEta m ex S k j i * m.dt
      = errEta ex S (k + 1) j i - errEta ex S k j i := by
    unfold dtErrEta
    field_simp [ne_of_gt m.dt_pos]
  have hrel : S.Cfp (k + 1) j i - S.Cfp k j i
      = (ex.Cfex (k + 1) j i - ex.Cfex k j i)
        - (errEta ex S (k + 1) j i - errEta ex S k j i) := by
    unfold errEta
    ring
  rw [hrel, ← hdt]
  calc |(ex.Cfex (k + 1) j i - ex.Cfex k j i)
        - dtErrEta m ex S k j i * m.dt|
      ≤ |ex.Cfex (k + 1) j i - ex.Cfex k j i|
        + |dtErrEta m ex S k j i * m.dt| := abs_sub _ _
    _ ≤ m.dt * reg.ECradt + |dtErrEta m ex S k j i| * m.dt := by
      have ht := reg.Cf_rad_time k hk j hj i hi
      have h2 : |dtErrEta m ex S k j i * m.dt|
          = |dtErrEta m ex S k j i| * m.dt := by
        rw [abs_mul, abs_of_pos m.dt_pos]
      rw [h2]
      exact add_le_add ht (le_refl _)
    _ = m.dt * (reg.ECradt + |dtErrEta m ex S k j i|) := by ring

/-- Time increment of the numerical radial surface average `cfAvg`. -/
theorem abs_cfAvg_time_step_le (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M) :
    |cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j|
      ≤ (2 / m.Rf ^ 2) * m.dt *
          ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i
            * (reg.ECradt + |dtErrEta m ex S k j i|) := by
  have hfac : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hEq : cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j
      = (2 / m.Rf ^ 2) *
          ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i
            * (S.Cfp (k + 1) j i - S.Cfp k j i) := by
    unfold cfAvg
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hEq, abs_mul, abs_of_nonneg hfac]
  have hsumabs := Finset.abs_sum_le_sum_abs (s := Finset.range (m.Mr + 1))
    (f := fun i => e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i))
  have hbound : |∑ i ∈ Finset.range (m.Mr + 1),
      e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)|
      ≤ m.dt * ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i
          * (reg.ECradt + |dtErrEta m ex S k j i|) := by
    refine hsumabs.trans ?_
    have hterm : ∀ i ∈ Finset.range (m.Mr + 1),
        |e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)|
          ≤ e2eRadW m i * (m.dt * (reg.ECradt + |dtErrEta m ex S k j i|)) := by
      intro i hi
      have hiM : i ≤ m.Mr := by have := Finset.mem_range.mp hi; omega
      have hw := e2eRadW_nonneg m hiM
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_Cfp_time_step_le m ex S reg hk hj hiM) hw
    have hs := Finset.sum_le_sum hterm
    refine hs.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc (2 / m.Rf ^ 2) * |∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)|
      ≤ (2 / m.Rf ^ 2) * (m.dt * ∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * (reg.ECradt + |dtErrEta m ex S k j i|)) :=
        mul_le_mul_of_nonneg_left hbound hfac
    _ = _ := by ring

/-- Time increment of the node effective conductivity. -/
theorem abs_keN_time_step_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {i : ℕ} (hi : i ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |keN m pm S.W S.Cfp (k + 1) i - keN m pm S.W S.Cfp k i|
      ≤ hyp.KeLip * m.dt *
          (reg.EWt + |dtErrW m ex S k i|
            + (2 / m.Rf ^ 2) * ∑ r ∈ Finset.range (m.Mr + 1),
                e2eRadW m r * (reg.ECradt + |dtErrEta m ex S k i r|)) := by
  have hl := hyp.Ke_lip (S.W (k + 1) i) (cfAvg m S.Cfp (k + 1) i)
    (S.W k i) (cfAvg m S.Cfp k i)
    (hbox1.W_low i hi) (hbox1.W_high i hi)
    (hbox1.Cf_low i hi) (hbox1.Cf_high i hi)
    (hbox0.W_low i hi) (hbox0.W_high i hi)
    (hbox0.Cf_low i hi) (hbox0.Cf_high i hi)
  have hW := abs_W_time_step_le m ex S reg hk hi
  have hCf := abs_cfAvg_time_step_le m ex S reg hk hi
  have hsum : |S.W (k + 1) i - S.W k i|
        + |cfAvg m S.Cfp (k + 1) i - cfAvg m S.Cfp k i|
      ≤ m.dt * (reg.EWt + |dtErrW m ex S k i|)
        + (2 / m.Rf ^ 2) * m.dt *
          ∑ r ∈ Finset.range (m.Mr + 1),
            e2eRadW m r * (reg.ECradt + |dtErrEta m ex S k i r|) :=
    add_le_add hW hCf
  calc |keN m pm S.W S.Cfp (k + 1) i - keN m pm S.W S.Cfp k i|
      ≤ hyp.KeLip * (|S.W (k + 1) i - S.W k i|
          + |cfAvg m S.Cfp (k + 1) i - cfAvg m S.Cfp k i|) := by
        unfold keN
        exact hl
    _ ≤ hyp.KeLip * (m.dt * (reg.EWt + |dtErrW m ex S k i|)
        + (2 / m.Rf ^ 2) * m.dt *
          ∑ r ∈ Finset.range (m.Mr + 1),
            e2eRadW m r * (reg.ECradt + |dtErrEta m ex S k i r|)) :=
      mul_le_mul_of_nonneg_left hsum hyp.KeLip_nonneg
    _ = _ := by ring

/-- Nodewise bound expression for the conductivity time increment. -/
noncomputable def keTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) : ℝ :=
  hyp.KeLip * m.dt *
    (reg.EWt + |dtErrW m ex S k i|
      + (2 / m.Rf ^ 2) * ∑ r ∈ Finset.range (m.Mr + 1),
          e2eRadW m r * (reg.ECradt + |dtErrEta m ex S k i r|))

/-- Time increment of the averaged face effective conductivity. -/
theorem abs_keFace_time_step_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |keFace m pm S.W S.Cfp (k + 1) j - keFace m pm S.W S.Cfp k j|
      ≤ (keTimeBound hyp ex S reg k j + keTimeBound hyp ex S reg k (j + 1)) / 2 := by
  have hEq : keFace m pm S.W S.Cfp (k + 1) j - keFace m pm S.W S.Cfp k j
      = avg (fun i => keN m pm S.W S.Cfp (k + 1) i
          - keN m pm S.W S.Cfp k i) j := by
    unfold keFace avg
    ring
  rw [hEq]
  have h := abs_avg_le (fun i => keN m pm S.W S.Cfp (k + 1) i
      - keN m pm S.W S.Cfp k i) j
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 : |keN m pm S.W S.Cfp (k + 1) j - keN m pm S.W S.Cfp k j|
      ≤ keTimeBound hyp ex S reg k j := by
    simpa [keTimeBound] using abs_keN_time_step_le hyp ex S reg hk hj0 hbox0 hbox1
  have h1 : |keN m pm S.W S.Cfp (k + 1) (j + 1)
        - keN m pm S.W S.Cfp k (j + 1)|
      ≤ keTimeBound hyp ex S reg k (j + 1) := by
    simpa [keTimeBound] using abs_keN_time_step_le hyp ex S reg hk hjn hbox0 hbox1
  exact h.trans (div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num))

/-- Time increment of the node diffusivity. -/
theorem abs_Dnode_time_step_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |Dnode pm S.W (k + 1) j - Dnode pm S.W k j|
      ≤ (pm.Da / pm.tau) * hyp.epsLip
          * (m.dt * (reg.EWt + |dtErrW m ex S k j|)) := by
  have he := abs_epsN_time_step_le hyp ex S reg hk hj hbox0 hbox1
  have hEq : Dnode pm S.W (k + 1) j - Dnode pm S.W k j
      = (pm.Da / pm.tau) * (epsN pm S.W (k + 1) j - epsN pm S.W k j) := by
    unfold Dnode
    ring
  rw [hEq, abs_mul, abs_of_nonneg
    (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left he
    (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))

/-- Time increment of the averaged face diffusivity. -/
theorem abs_Dface_time_step_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |Dface pm S.W (k + 1) j - Dface pm S.W k j|
      ≤ (pm.Da / pm.tau) * hyp.epsLip * m.dt
          * (reg.EWt
            + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2) := by
  have hEq : Dface pm S.W (k + 1) j - Dface pm S.W k j
      = avg (fun i => Dnode pm S.W (k + 1) i - Dnode pm S.W k i) j := by
    unfold Dface avg
    ring
  rw [hEq]
  have h := abs_avg_le (fun i => Dnode pm S.W (k + 1) i - Dnode pm S.W k i) j
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 := abs_Dnode_time_step_le hyp ex S reg hk hj0 hbox0 hbox1
  have h1 := abs_Dnode_time_step_le hyp ex S reg hk hjn hbox0 hbox1
  let A := pm.Da / pm.tau * hyp.epsLip * m.dt
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg
      (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      hyp.epsLip_nonneg) (le_of_lt m.dt_pos)
  have hsum : |Dnode pm S.W (k + 1) j - Dnode pm S.W k j|
        + |Dnode pm S.W (k + 1) (j + 1) - Dnode pm S.W k (j + 1)|
      ≤ A * (reg.EWt + |dtErrW m ex S k j|)
        + A * (reg.EWt + |dtErrW m ex S k (j + 1)|) := by
    refine add_le_add ?_ ?_
    · have := h0
      dsimp only [A] at this ⊢
      linarith
    · have := h1
      dsimp only [A] at this ⊢
      linarith
  refine h.trans ?_
  have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  refine hdiv.trans (le_of_eq ?_)
  dsimp only [A]
  ring

/-- Time increment of the averaged liquid-diffusivity face coefficient. -/
theorem abs_dwFace_time_step_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |dwFace pm S.W (k + 1) j - dwFace pm S.W k j|
      ≤ hyp.DwLip * m.dt
          * (reg.EWt
            + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2) := by
  have hEq : dwFace pm S.W (k + 1) j - dwFace pm S.W k j
      = avg (fun i => dwN pm S.W (k + 1) i - dwN pm S.W k i) j := by
    unfold dwFace avg
    ring
  rw [hEq]
  have h := abs_avg_le (fun i => dwN pm S.W (k + 1) i - dwN pm S.W k i) j
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hnode : ∀ i ≤ m.M,
      |dwN pm S.W (k + 1) i - dwN pm S.W k i|
        ≤ hyp.DwLip * m.dt * (reg.EWt + |dtErrW m ex S k i|) := by
    intro i hi
    have hw := abs_W_time_step_le m ex S reg hk hi
    have hl := hyp.Dw_lip (S.W (k + 1) i) (S.W k i)
      (hbox1.W_low i hi) (hbox1.W_high i hi)
      (hbox0.W_low i hi) (hbox0.W_high i hi)
    have hrel : dwN pm S.W (k + 1) i - dwN pm S.W k i
        = pm.Dw (S.W (k + 1) i) - pm.Dw (S.W k i) := rfl
    rw [hrel]
    calc |pm.Dw (S.W (k + 1) i) - pm.Dw (S.W k i)|
        ≤ hyp.DwLip * |S.W (k + 1) i - S.W k i| := hl
      _ ≤ hyp.DwLip * (m.dt * (reg.EWt + |dtErrW m ex S k i|)) :=
        mul_le_mul_of_nonneg_left hw hyp.DwLip_nonneg
      _ = hyp.DwLip * m.dt * (reg.EWt + |dtErrW m ex S k i|) := by ring
  have h0 := hnode j hj0
  have h1 := hnode (j + 1) hjn
  have hsum := add_le_add h0 h1
  refine h.trans ?_
  have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  refine hdiv.trans (le_of_eq ?_)
  ring

/-- Main gradient part of `J2` is bounded by the negative time difference of
the weighted macro gradient energy. -/
theorem J2main_le_energy (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (hT : ∀ j < m.M, 0 ≤ avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
    (hC : ∀ j < m.M, 0 ≤ avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
    (hW : ∀ j < m.M, 0 ≤ dwFace pm S.W k j) :
    J2main m pm ex S k
      ≤ -(HmacroVolNext m pm ex S k - HmacroVolPrevCur m pm ex S k) / m.dt := by
  let aT : ℕ → ℝ := fun j => dxDiff m.dx (errT ex S (k + 1)) j
  let bT : ℕ → ℝ := fun j => dxDiff m.dx (errT ex S k) j
  let aC : ℕ → ℝ := fun j => dxDiff m.dx (errCa ex S (k + 1)) j
  let bC : ℕ → ℝ := fun j => dxDiff m.dx (errCa ex S k) j
  let aW : ℕ → ℝ := fun j => dxDiff m.dx (errW ex S (k + 1)) j
  let bW : ℕ → ℝ := fun j => dxDiff m.dx (errW ex S k) j
  let wT : ℕ → ℝ := fun j => avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
  let wC : ℕ → ℝ := fun j => avg (fun i => muC m pm S k i) j * Dface pm S.W k j
  let wW : ℕ → ℝ := fun j => dwFace pm S.W k j
  have hdt : 0 ≤ m.dt := le_of_lt m.dt_pos
  have hsumT : (∑ j ∈ Finset.range m.M, (wT j / (2 * m.dt)) * (aT j ^ 2 - bT j ^ 2))
      ≤ ∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j * aT j
            * (avg (fun i => muT m pm S k i) j
              * dxDiff m.dx (dtErrT m ex S k) j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have hpt := gradient_energy_dt_lower (w := wT j) (a := aT j) (b := bT j)
      (dt := m.dt) (hT j hjM) hdt
    rw [dxDiff_dtErrT]
    have hp := hpt
    dsimp only [wT, aT, bT] at hp ⊢
    ring_nf at hp ⊢
    exact hp
  have hsumC : (∑ j ∈ Finset.range m.M, (wC j / (2 * m.dt)) * (aC j ^ 2 - bC j ^ 2))
      ≤ ∑ j ∈ Finset.range m.M,
          Dface pm S.W k j * aC j
            * (avg (fun i => muC m pm S k i) j
              * dxDiff m.dx (dtErrCa m ex S k) j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have hpt := gradient_energy_dt_lower (w := wC j) (a := aC j) (b := bC j)
      (dt := m.dt) (hC j hjM) hdt
    rw [dxDiff_dtErrCa]
    have hp := hpt
    dsimp only [wC, aC, bC] at hp ⊢
    ring_nf at hp ⊢
    exact hp
  have hsumW : (∑ j ∈ Finset.range m.M, (wW j / (2 * m.dt)) * (aW j ^ 2 - bW j ^ 2))
      ≤ ∑ j ∈ Finset.range m.M,
          dwFace pm S.W k j * aW j * dxDiff m.dx (dtErrW m ex S k) j := by
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have hpt := gradient_energy_dt_lower (w := wW j) (a := aW j) (b := bW j)
      (dt := m.dt) (hW j hjM) hdt
    rw [dxDiff_dtErrW]
    have hp := hpt
    dsimp only [wW, aW, bW] at hp ⊢
    ring_nf at hp ⊢
    exact hp
  have hmulT := mul_le_mul_of_nonneg_left hsumT (le_of_lt m.dx_pos)
  have hmulC := mul_le_mul_of_nonneg_left hsumC (le_of_lt m.dx_pos)
  have hmulW := mul_le_mul_of_nonneg_left hsumW (le_of_lt m.dx_pos)
  have hcomb : m.dx * (∑ j ∈ Finset.range m.M,
        (wT j / (2 * m.dt)) * (aT j ^ 2 - bT j ^ 2))
      + m.dx * (∑ j ∈ Finset.range m.M,
        (wC j / (2 * m.dt)) * (aC j ^ 2 - bC j ^ 2))
      + m.dx * (∑ j ∈ Finset.range m.M,
        (wW j / (2 * m.dt)) * (aW j ^ 2 - bW j ^ 2))
      ≤ m.dx * (∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j * aT j
            * (avg (fun i => muT m pm S k i) j * dxDiff m.dx (dtErrT m ex S k) j))
        + m.dx * (∑ j ∈ Finset.range m.M,
          Dface pm S.W k j * aC j
            * (avg (fun i => muC m pm S k i) j * dxDiff m.dx (dtErrCa m ex S k) j))
        + m.dx * (∑ j ∈ Finset.range m.M,
          dwFace pm S.W k j * aW j * dxDiff m.dx (dtErrW m ex S k) j) :=
    add_le_add (add_le_add hmulT hmulC) hmulW
  let eDiff : ℕ → ℝ := fun j =>
    wT j * (aT j ^ 2 - bT j ^ 2)
      + wC j * (aC j ^ 2 - bC j ^ 2)
      + wW j * (aW j ^ 2 - bW j ^ 2)
  have hdiff : HmacroVolNext m pm ex S k - HmacroVolPrevCur m pm ex S k
      = (m.dx / 2) * (∑ j ∈ Finset.range m.M, eDiff j) := by
    unfold HmacroVolNext HmacroVolPrevCur
    dsimp only [eDiff, wT, wC, wW, aT, bT, aC, bC, aW, bW]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hleft : m.dx * (∑ j ∈ Finset.range m.M,
        (wT j / (2 * m.dt)) * (aT j ^ 2 - bT j ^ 2))
      + m.dx * (∑ j ∈ Finset.range m.M,
        (wC j / (2 * m.dt)) * (aC j ^ 2 - bC j ^ 2))
      + m.dx * (∑ j ∈ Finset.range m.M,
        (wW j / (2 * m.dt)) * (aW j ^ 2 - bW j ^ 2))
      = (HmacroVolNext m pm ex S k - HmacroVolPrevCur m pm ex S k) / m.dt := by
    rw [hdiff, Finset.mul_sum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    field_simp [ne_of_gt m.dt_pos]
    rw [mul_add, mul_add]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [eDiff]
    field_simp [ne_of_gt m.dt_pos]
  have hJeq : J2main m pm ex S k
      = -(m.dx * (∑ j ∈ Finset.range m.M,
            keFace m pm S.W S.Cfp k j * aT j
              * (avg (fun i => muT m pm S k i) j * dxDiff m.dx (dtErrT m ex S k) j))
          + m.dx * (∑ j ∈ Finset.range m.M,
            Dface pm S.W k j * aC j
              * (avg (fun i => muC m pm S k i) j * dxDiff m.dx (dtErrCa m ex S k) j))
          + m.dx * (∑ j ∈ Finset.range m.M,
            dwFace pm S.W k j * aW j * dxDiff m.dx (dtErrW m ex S k) j)) := by
    unfold J2main
    dsimp only [aT, aC, aW]
    ring
  have hneg := neg_le_neg hcomb
  rw [hJeq]
  rw [hleft] at hneg
  rw [← neg_div] at hneg
  exact hneg

/-- Discharge the nonnegative face-weight hypotheses used by
`J2main_le_energy` from the expanded-box assumptions. -/
theorem J2main_weight_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    (∀ j < m.M, 0 ≤ avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
    ∧ (∀ j < m.M, 0 ≤ avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
    ∧ (∀ j < m.M, 0 ≤ dwFace pm S.W k j) := by
  have havg_nn : ∀ f : ℕ → ℝ, ∀ j, 0 ≤ f j → 0 ≤ f (j + 1) → 0 ≤ avg f j := by
    intro f j h0 h1
    unfold avg
    positivity
  have hke : ∀ i ≤ m.M, 0 ≤ keN m pm S.W S.Cfp k i := by
    intro i hi
    have h := hyp.Ke_ge (S.W k i) (cfAvg m S.Cfp k i)
      (hbox.W_low i hi) (hbox.W_high i hi) (hbox.Cf_low i hi) (hbox.Cf_high i hi)
    exact le_trans (le_of_lt hyp.KeMin_pos) h
  have hD : ∀ i ≤ m.M, 0 ≤ Dnode pm S.W k i := by
    intro i hi
    have he := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k i
      (hbox.W_low i hi) (hbox.W_high i hi)).1
    rw [Dnode]
    exact div_nonneg
      (mul_nonneg (le_of_lt hyp.Da_pos) (le_trans (le_of_lt hyp.epsMin_pos) he))
      (le_of_lt hyp.tau_pos)
  have hw : ∀ i ≤ m.M, 0 ≤ dwN pm S.W k i := by
    intro i hi
    have h := hyp.Dw_ge (S.W k i) (hbox.W_low i hi) (hbox.W_high i hi)
    exact le_trans (le_of_lt hyp.DwMin_pos) h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hjM : j ≤ m.M := le_of_lt hj
    have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
    have hμ0 := (muT_pos (m := m) (pm := pm) hyp S k j
      (hbox.T_low j hjM) (hbox.T_high j hjM)
      (hbox.Ca_low j hjM) (hbox.Ca_high j hjM)
      (hbox.W_low j hjM) (hbox.W_high j hjM)
      (hx0 j hjM) (hxL j hjM) ht0 htTe).le
    have hμ1 := (muT_pos (m := m) (pm := pm) hyp S k (j + 1)
      (hbox.T_low (j+1) hjn) (hbox.T_high (j+1) hjn)
      (hbox.Ca_low (j+1) hjn) (hbox.Ca_high (j+1) hjn)
      (hbox.W_low (j+1) hjn) (hbox.W_high (j+1) hjn)
      (hx0 (j+1) hjn) (hxL (j+1) hjn) ht0 htTe).le
    exact mul_nonneg (havg_nn _ j hμ0 hμ1)
      (havg_nn (fun i => keN m pm S.W S.Cfp k i) j (hke j hjM) (hke (j+1) hjn))
  · intro j hj
    have hjM : j ≤ m.M := le_of_lt hj
    have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
    have hμ0 := (muC_pos (m := m) (pm := pm) hyp S k j
      (hbox.T_low j hjM) (hbox.T_high j hjM)
      (hbox.Ca_low j hjM) (hbox.Ca_high j hjM)
      (hbox.W_low j hjM) (hbox.W_high j hjM)).le
    have hμ1 := (muC_pos (m := m) (pm := pm) hyp S k (j + 1)
      (hbox.T_low (j+1) hjn) (hbox.T_high (j+1) hjn)
      (hbox.Ca_low (j+1) hjn) (hbox.Ca_high (j+1) hjn)
      (hbox.W_low (j+1) hjn) (hbox.W_high (j+1) hjn)).le
    exact mul_nonneg (havg_nn _ j hμ0 hμ1)
      (havg_nn (fun i => Dnode pm S.W k i) j (hD j hjM) (hD (j+1) hjn))
  · intro j hj
    have hjM : j ≤ m.M := le_of_lt hj
    have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
    exact havg_nn (fun i => dwN pm S.W k i) j (hw j hjM) (hw (j+1) hjn)

/-- The `J_2` main energy estimate with the face-weight hypotheses discharged. -/
theorem J2main_le_energy_of_expanded (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    J2main m pm ex S k
      ≤ -(HmacroVolNext m pm ex S k - HmacroVolPrevCur m pm ex S k) / m.dt := by
  have hw := J2main_weight_nonneg hyp ex S k hbox hx0 hxL ht0 htTe
  exact J2main_le_energy m pm ex S k hw.1 hw.2.1 hw.2.2

/-- Previous-layer macro energy evaluated with the current layer's weights. -/
def HmacroPrevCur (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  HmacroVolPrevCur m pm ex S k + HmacroBndPrevCur m pm ex S k

theorem HmacroNext_eq_vol_add_bnd (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    HmacroNext m pm ex S k
      = HmacroVolNext m pm ex S k + HmacroBndNext m pm ex S k := by
  unfold HmacroBndNext
  simpa [add_assoc] using HmacroNext_eq_vol_add_robin m pm ex S k

/-- Combined volume and Robin part of `J2` is bounded by the negative
macroscopic energy difference. -/
theorem J2main_robin_le_energy_of_expanded (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    J2main m pm ex S k + J2robin m pm ex S k
      ≤ -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt := by
  have hV := J2main_le_energy_of_expanded hyp ex S k hbox hx0 hxL ht0 htTe
  have hB := J2robin_le_energy_of_expanded hyp ex S k hbox hx0 hxL ht0 htTe
  have hsum := add_le_add hV hB
  rw [HmacroNext_eq_vol_add_bnd]
  unfold HmacroPrevCur
  have hEq : -(HmacroVolNext m pm ex S k - HmacroVolPrevCur m pm ex S k) / m.dt
        + -(HmacroBndNext m pm ex S k - HmacroBndPrevCur m pm ex S k) / m.dt
      = -((HmacroVolNext m pm ex S k + HmacroBndNext m pm ex S k)
          - (HmacroVolPrevCur m pm ex S k + HmacroBndPrevCur m pm ex S k)) / m.dt := by
    ring
  rwa [hEq] at hsum

/-- Volume part of `J_6`. -/
def J6vol (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range (m.M + 1),
      FVM.trapW m.M j
        * (LxDiff m (fun i => DeltaKeFace m pm ex S k i) (ex.Tex (k + 1)) j
            * muT m pm S k j * dtErrT m ex S k j
          + LxDiff m (fun i => DeltaDface m pm ex S k i) (ex.Caex (k + 1)) j
            * muC m pm S k j * dtErrCa m ex S k j
          + LxDiff m (fun i => DeltaDwFace m pm ex S k i) (ex.Wex (k + 1)) j
            * dtErrW m ex S k j)

/-- Boundary correction part of `J_6`. -/
def J6bnd (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  ((Dnode pm S.W k 0 - Dnode pm ex.Wex k 0)
        - (Dface pm S.W k 0 - Dface pm ex.Wex k 0))
      * dxDiff m.dx (ex.Caex (k + 1)) 0
      * muC m pm S k 0 * dtErrCa m ex S k 0
  - ((Dnode pm S.W k m.M - Dnode pm ex.Wex k m.M)
        - (Dface pm S.W k (m.M - 1) - Dface pm ex.Wex k (m.M - 1)))
      * dxDiff m.dx (ex.Caex (k + 1)) (m.M - 1)
      * muC m pm S k m.M * dtErrCa m ex S k m.M

theorem J6_eq_vol_add_bnd (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J6 m pm ex S k = J6vol m pm ex S k + J6bnd m pm ex S k := by
  unfold J6 J6vol J6bnd
  ring

/-- Summation by parts for the three volume terms of `J_6`. -/
theorem J6vol_sbp (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    J6vol m pm ex S k
      = -m.dx * (∑ j ∈ Finset.range m.M,
          DeltaKeFace m pm ex S k j
            * dxDiff m.dx (ex.Tex (k + 1)) j
            * dxDiff m.dx (fun i => muT m pm S k i * dtErrT m ex S k i) j)
        - m.dx * (∑ j ∈ Finset.range m.M,
          DeltaDface m pm ex S k j
            * dxDiff m.dx (ex.Caex (k + 1)) j
            * dxDiff m.dx (fun i => muC m pm S k i * dtErrCa m ex S k i) j)
        - m.dx * (∑ j ∈ Finset.range m.M,
          DeltaDwFace m pm ex S k j
            * dxDiff m.dx (ex.Wex (k + 1)) j
            * dxDiff m.dx (fun i => dtErrW m ex S k i) j) := by
  have h1 := LxDiff_sbp m (fun i => DeltaKeFace m pm ex S k i)
    (ex.Tex (k + 1)) (fun i => muT m pm S k i * dtErrT m ex S k i)
  have h2 := LxDiff_sbp m (fun i => DeltaDface m pm ex S k i)
    (ex.Caex (k + 1)) (fun i => muC m pm S k i * dtErrCa m ex S k i)
  have h3 := LxDiff_sbp m (fun i => DeltaDwFace m pm ex S k i)
    (ex.Wex (k + 1)) (fun i => dtErrW m ex S k i)
  let t1 : ℕ → ℝ := fun j => FVM.trapW m.M j
    * (LxDiff m (fun i => DeltaKeFace m pm ex S k i) (ex.Tex (k + 1)) j
        * muT m pm S k j * dtErrT m ex S k j)
  let t2 : ℕ → ℝ := fun j => FVM.trapW m.M j
    * (LxDiff m (fun i => DeltaDface m pm ex S k i) (ex.Caex (k + 1)) j
        * muC m pm S k j * dtErrCa m ex S k j)
  let t3 : ℕ → ℝ := fun j => FVM.trapW m.M j
    * (LxDiff m (fun i => DeltaDwFace m pm ex S k i) (ex.Wex (k + 1)) j
        * dtErrW m ex S k j)
  have hsplit : (∑ j ∈ Finset.range (m.M + 1),
        FVM.trapW m.M j
          * (LxDiff m (fun i => DeltaKeFace m pm ex S k i) (ex.Tex (k + 1)) j
              * muT m pm S k j * dtErrT m ex S k j
            + LxDiff m (fun i => DeltaDface m pm ex S k i) (ex.Caex (k + 1)) j
              * muC m pm S k j * dtErrCa m ex S k j
            + LxDiff m (fun i => DeltaDwFace m pm ex S k i) (ex.Wex (k + 1)) j
              * dtErrW m ex S k j))
      = (∑ j ∈ Finset.range (m.M + 1), t1 j)
        + (∑ j ∈ Finset.range (m.M + 1), t2 j)
        + (∑ j ∈ Finset.range (m.M + 1), t3 j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [t1, t2, t3]
    ring
  unfold J6vol
  rw [hsplit]
  have h1' : m.dx * (∑ j ∈ Finset.range (m.M + 1), t1 j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          DeltaKeFace m pm ex S k j
            * dxDiff m.dx (ex.Tex (k + 1)) j
            * dxDiff m.dx (fun i => muT m pm S k i * dtErrT m ex S k i) j) := by
    have e1 : (∑ j ∈ Finset.range (m.M + 1), t1 j)
        = ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j
              * LxDiff m (fun i => DeltaKeFace m pm ex S k i) (ex.Tex (k + 1)) j
              * (muT m pm S k j * dtErrT m ex S k j) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [t1]
      ring
    rw [e1]
    simpa only [neg_mul] using h1
  have h2' : m.dx * (∑ j ∈ Finset.range (m.M + 1), t2 j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          DeltaDface m pm ex S k j
            * dxDiff m.dx (ex.Caex (k + 1)) j
            * dxDiff m.dx (fun i => muC m pm S k i * dtErrCa m ex S k i) j) := by
    have e2 : (∑ j ∈ Finset.range (m.M + 1), t2 j)
        = ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j
              * LxDiff m (fun i => DeltaDface m pm ex S k i) (ex.Caex (k + 1)) j
              * (muC m pm S k j * dtErrCa m ex S k j) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [t2]
      ring
    rw [e2]
    simpa only [neg_mul] using h2
  have h3' : m.dx * (∑ j ∈ Finset.range (m.M + 1), t3 j)
      = -m.dx * (∑ j ∈ Finset.range m.M,
          DeltaDwFace m pm ex S k j
            * dxDiff m.dx (ex.Wex (k + 1)) j
            * dxDiff m.dx (fun i => dtErrW m ex S k i) j) := by
    have e3 : (∑ j ∈ Finset.range (m.M + 1), t3 j)
        = ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j
              * LxDiff m (fun i => DeltaDwFace m pm ex S k i) (ex.Wex (k + 1)) j
              * (dtErrW m ex S k j) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [t3]
      ring
    rw [e3]
    simpa only [neg_mul] using h3
  calc m.dx * ((∑ j ∈ Finset.range (m.M + 1), t1 j)
          + (∑ j ∈ Finset.range (m.M + 1), t2 j)
          + (∑ j ∈ Finset.range (m.M + 1), t3 j))
      = m.dx * (∑ j ∈ Finset.range (m.M + 1), t1 j)
        + m.dx * (∑ j ∈ Finset.range (m.M + 1), t2 j)
        + m.dx * (∑ j ∈ Finset.range (m.M + 1), t3 j) := by ring
    _ = _ := by rw [h1', h2', h3']; ring

/-- Full four-piece decomposition of the diffusion term `J_2`. -/
theorem J2_full_decomposition (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J2 m pm ex S k
      = J2weight m pm ex S k + J2main m pm ex S k
        + J2robin m pm ex S k + J2corr m pm ex S k := by
  rw [J2_eq_vol_add_bnd, J2vol_eq_weight_add_main, J2bnd_eq_robin_add_corr]
  ring

/-- Volume part of the weight-difference energy, expanded coefficient by
coefficient. -/
theorem HmacroVolPrevCur_sub_HmacroVolNext (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k
      = (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          ((avg (fun i => muT m pm S (k + 1) i) j * keFace m pm S.W S.Cfp (k + 1) j
                - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
              * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + (avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
                - avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
              * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + (dwFace pm S.W (k + 1) j - dwFace pm S.W k j)
              * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)) := by
  unfold HmacroVolPrevCur HmacroVolNext
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Explicit time-increment bound used for the temperature weight `μ_T`. -/
noncomputable def muTTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) : ℝ :=
  hyp.Cg3 * m.dt
      * (reg.ETt + reg.ECat + |dtErrT m ex S k i| + |dtErrCa m ex S k i|)
      / (hyp.lamMin * (1 - pm.eps0))
    + hyp.alphaTMax *
        ((1 + hyp.epsMax) * (hyp.lamLip * m.dt)
          + hyp.lamMax *
            (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k i|))))
      / ((hyp.lamMin * (1 - pm.eps0)) *
          (hyp.lamMin * (1 - pm.eps0)))

/-- Explicit time-increment bound used for the vapor weight `μ_C`. -/
noncomputable def muCTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) : ℝ :=
  hyp.Cg3 * m.dt
      * (reg.ETt + reg.ECat + |dtErrT m ex S k i| + |dtErrCa m ex S k i|)
      / (1 - pm.eps0)
    + hyp.alphaCaMax *
        (hyp.epsLip * (m.dt * (reg.EWt + |dtErrW m ex S k i|)))
      / ((1 - pm.eps0) * (1 - pm.eps0))

/-- Explicit affine form of `muTTimeBound` in the three absolute time errors. -/
theorem muTTimeBound_eq_dt_affine (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k i : ℕ) :
    muTTimeBound hyp ex S reg k i
      = m.dt *
          (hyp.Cg3 * (reg.ETt + reg.ECat) / (hyp.lamMin * (1 - pm.eps0))
            + hyp.alphaTMax *
                ((1 + hyp.epsMax) * hyp.lamLip
                  + hyp.lamMax * hyp.epsLip * reg.EWt)
                / (hyp.lamMin * (1 - pm.eps0)) ^ 2
            + (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
                * |dtErrT m ex S k i|
            + (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
                * |dtErrCa m ex S k i|
            + (hyp.alphaTMax * hyp.lamMax * hyp.epsLip
                / (hyp.lamMin * (1 - pm.eps0)) ^ 2)
                * |dtErrW m ex S k i|) := by
  have hDpos : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
  unfold muTTimeBound
  field_simp [ne_of_gt hDpos]
  ring

theorem muTTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    0 ≤ muTTimeBound hyp ex S reg k i := by
  rw [muTTimeBound_eq_dt_affine hyp ex S reg k i]
  apply mul_nonneg (le_of_lt m.dt_pos)
  have hTmax : 0 ≤ hyp.alphaTMax := le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
  have hlam : 0 ≤ hyp.lamMax := le_trans (le_of_lt hyp.lamMin_pos) hyp.lamMin_le
  have hepsMax : 0 ≤ hyp.epsMax :=
    le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le
  have hlamLip := hyp.lamLip_nonneg
  have hepsLip := hyp.epsLip_nonneg
  have hEWt := reg.EWt_nonneg
  have hETt := reg.ETt_nonneg
  have hECat := reg.ECat_nonneg
  have hD : 0 < hyp.lamMin * (1 - pm.eps0) :=
    mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
  have hA1 : 0 ≤ hyp.Cg3 * (reg.ETt + reg.ECat)
      / (hyp.lamMin * (1 - pm.eps0)) :=
    div_nonneg (mul_nonneg hyp.Cg3_nonneg (add_nonneg hETt hECat)) (le_of_lt hD)
  have hA2 : 0 ≤ hyp.alphaTMax *
        ((1 + hyp.epsMax) * hyp.lamLip
          + hyp.lamMax * hyp.epsLip * reg.EWt)
        / (hyp.lamMin * (1 - pm.eps0)) ^ 2 := by
    apply div_nonneg
    · apply mul_nonneg hTmax
      apply add_nonneg
      · exact mul_nonneg (by linarith) hlamLip
      · exact mul_nonneg (mul_nonneg hlam hepsLip) hEWt
    · positivity
  have hA3 : 0 ≤ (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
        * |dtErrT m ex S k i| :=
    mul_nonneg (div_nonneg hyp.Cg3_nonneg (le_of_lt hD)) (abs_nonneg _)
  have hA4 : 0 ≤ (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
        * |dtErrCa m ex S k i| :=
    mul_nonneg (div_nonneg hyp.Cg3_nonneg (le_of_lt hD)) (abs_nonneg _)
  have hA5 : 0 ≤ (hyp.alphaTMax * hyp.lamMax * hyp.epsLip
          / (hyp.lamMin * (1 - pm.eps0)) ^ 2)
        * |dtErrW m ex S k i| := by
    apply mul_nonneg _ (abs_nonneg _)
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg hTmax hlam) hepsLip
    · positivity
  linarith

/-- Explicit affine form of `muCTimeBound` in the three absolute time errors. -/
theorem muCTimeBound_eq_dt_affine (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k i : ℕ) :
    muCTimeBound hyp ex S reg k i
      = m.dt *
          (hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
            + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2
            + (hyp.Cg3 / (1 - pm.eps0)) * |dtErrT m ex S k i|
            + (hyp.Cg3 / (1 - pm.eps0)) * |dtErrCa m ex S k i|
            + (hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2)
                * |dtErrW m ex S k i|) := by
  have hDpos : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  unfold muCTimeBound
  field_simp [ne_of_gt hDpos]
  ring

theorem muCTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k i : ℕ) :
    0 ≤ muCTimeBound hyp ex S reg k i := by
  rw [muCTimeBound_eq_dt_affine hyp ex S reg k i]
  apply mul_nonneg (le_of_lt m.dt_pos)
  have hCmax : 0 ≤ hyp.alphaCaMax :=
    le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
  have hepsLip := hyp.epsLip_nonneg
  have hEWt := reg.EWt_nonneg
  have hETt := reg.ETt_nonneg
  have hECat := reg.ECat_nonneg
  have hD : 0 < 1 - pm.eps0 := sub_pos.mpr hyp.eps0_lt_one
  have hA1 : 0 ≤ hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0) :=
    div_nonneg (mul_nonneg hyp.Cg3_nonneg (add_nonneg hETt hECat)) (le_of_lt hD)
  have hA2 : 0 ≤ hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hCmax hepsLip) hEWt) (by positivity)
  have hA3 : 0 ≤ (hyp.Cg3 / (1 - pm.eps0)) * |dtErrT m ex S k i| :=
    mul_nonneg (div_nonneg hyp.Cg3_nonneg (le_of_lt hD)) (abs_nonneg _)
  have hA4 : 0 ≤ (hyp.Cg3 / (1 - pm.eps0)) * |dtErrCa m ex S k i| :=
    mul_nonneg (div_nonneg hyp.Cg3_nonneg (le_of_lt hD)) (abs_nonneg _)
  have hA5 : 0 ≤ (hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2)
        * |dtErrW m ex S k i| := by
    apply mul_nonneg _ (abs_nonneg _)
    exact div_nonneg (mul_nonneg hCmax hepsLip) (by positivity)
  linarith

/-- Time increment of the averaged temperature coefficient
`avg(μ_T) * keFace`. -/
theorem abs_avgMuT_keFace_diff_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |avg (fun i => muT m pm S (k + 1) i) j
          * keFace m pm S.W S.Cfp (k + 1) j
        - avg (fun i => muT m pm S k i) j
          * keFace m pm S.W S.Cfp k j|
      ≤
        ((muTTimeBound hyp ex S reg k j
              + muTTimeBound hyp ex S reg k (j + 1)) / 2) * hyp.KeMax
        + (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
          * ((keTimeBound hyp ex S reg k j
              + keTimeBound hyp ex S reg k (j + 1)) / 2) := by
  have hprod := abs_mul_sub_mul_le
    (avg (fun i => muT m pm S (k + 1) i) j)
    (keFace m pm S.W S.Cfp (k + 1) j)
    (avg (fun i => muT m pm S k i) j)
    (keFace m pm S.W S.Cfp k j)
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hμ := abs_avg_muT_time_step_le hyp ex S reg hk hj hbox0 hbox1 hx0 hxL
  have hμb : |avg (fun i => muT m pm S (k + 1) i) j
        - avg (fun i => muT m pm S k i) j|
      ≤ (muTTimeBound hyp ex S reg k j
          + muTTimeBound hyp ex S reg k (j + 1)) / 2 := by
    dsimp only [muTTimeBound]
    convert hμ using 2 <;> ring
  have hK1 := abs_keFace_le_KeMax hyp S (k + 1) hbox1 hj
  have hK0 := abs_avg_muT_le_max hyp S k hbox0 hj hx0 hxL ht0 htTe
  have hKdiff := abs_keFace_time_step_le hyp ex S reg hk hj hbox0 hbox1
  refine hprod.trans ?_
  have hKnn : 0 ≤ hyp.KeMax := by
    have hK0nn : 0 ≤ hyp.KeMax := le_trans (le_of_lt hyp.KeMin_pos) hyp.KeMin_le
    exact hK0nn
  have hnormDiff : 0 ≤ |avg (fun i => muT m pm S (k + 1) i) j
      - avg (fun i => muT m pm S k i) j| := abs_nonneg _
  have h1a := mul_le_mul_of_nonneg_left hK1 hnormDiff
  have h1 := h1a.trans (mul_le_mul_of_nonneg_right hμb hKnn)
  have hTboundNonneg : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    · exact mul_nonneg (le_of_lt hyp.lamMin_pos) (by linarith [hyp.eps0_lt_one])
  have h2 := mul_le_mul hK0 hKdiff
    (abs_nonneg (keFace m pm S.W S.Cfp (k + 1) j
      - keFace m pm S.W S.Cfp k j)) hTboundNonneg
  exact add_le_add h1 h2

/-- Time increment of the averaged vapor coefficient `avg(μ_C) * Dface`. -/
theorem abs_avgMuC_Dface_diff_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
        - avg (fun i => muC m pm S k i) j * Dface pm S.W k j|
      ≤
        ((muCTimeBound hyp ex S reg k j
              + muCTimeBound hyp ex S reg k (j + 1)) / 2)
          * (pm.Da / pm.tau * hyp.epsMax)
        + (hyp.alphaCaMax / (1 - pm.eps0))
          * ((pm.Da / pm.tau) * hyp.epsLip * m.dt
              * (reg.EWt
                + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2)) := by
  have hprod := abs_mul_sub_mul_le
    (avg (fun i => muC m pm S (k + 1) i) j) (Dface pm S.W (k + 1) j)
    (avg (fun i => muC m pm S k i) j) (Dface pm S.W k j)
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hμ := abs_avg_muC_time_step_le hyp ex S reg hk hj hbox0 hbox1
  have hμb : |avg (fun i => muC m pm S (k + 1) i) j
        - avg (fun i => muC m pm S k i) j|
      ≤ (muCTimeBound hyp ex S reg k j
          + muCTimeBound hyp ex S reg k (j + 1)) / 2 := by
    dsimp only [muCTimeBound]
    convert hμ using 2 <;> ring
  have hD1 := abs_Dface_le (m := m) (pm := pm) hyp S (k + 1) j
    (hbox1.W_low j hj0) (hbox1.W_high j hj0)
    (hbox1.W_low (j+1) hjn) (hbox1.W_high (j+1) hjn)
  have hC0 := abs_avg_muC_le_max hyp S k hbox0 hj
  have hDdiff := abs_Dface_time_step_le hyp ex S reg hk hj hbox0 hbox1
  refine hprod.trans ?_
  have hDmax : 0 ≤ pm.Da / pm.tau * hyp.epsMax :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le)
  have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    have hmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    exact div_nonneg hmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hnormDiff : 0 ≤ |avg (fun i => muC m pm S (k + 1) i) j
      - avg (fun i => muC m pm S k i) j| := abs_nonneg _
  have h1a := mul_le_mul_of_nonneg_left hD1 hnormDiff
  have h1 := h1a.trans (mul_le_mul_of_nonneg_right hμb hDmax)
  have h2 := mul_le_mul hC0 hDdiff
    (abs_nonneg (Dface pm S.W (k + 1) j - Dface pm S.W k j)) hCmax
  exact add_le_add h1 h2

/-- Explicit face-diffusivity time-increment expression. -/
noncomputable def dFaceTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  (pm.Da / pm.tau) * hyp.epsLip * m.dt
    * (reg.EWt + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2)

/-- Explicit liquid-diffusivity face time-increment expression. -/
noncomputable def dwFaceTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  hyp.DwLip * m.dt
    * (reg.EWt + (|dtErrW m ex S k j| + |dtErrW m ex S k (j + 1)|) / 2)

theorem abs_dwFace_time_step_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |dwFace pm S.W (k + 1) j - dwFace pm S.W k j|
      ≤ dwFaceTimeBound hyp ex S reg k j := by
  simpa [dwFaceTimeBound] using abs_dwFace_time_step_le hyp ex S reg hk hj hbox0 hbox1

/-- Time-increment bound for the temperature coefficient `avg(muT)*keFace`. -/
noncomputable def avgMuTKeCoeffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  ((muTTimeBound hyp ex S reg k j + muTTimeBound hyp ex S reg k (j + 1)) / 2)
      * hyp.KeMax
    + (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
      * ((keTimeBound hyp ex S reg k j + keTimeBound hyp ex S reg k (j + 1)) / 2)

/-- Time-increment bound for the vapor coefficient `avg(muC)*Dface`. -/
noncomputable def avgMuCDcoeffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  ((muCTimeBound hyp ex S reg k j + muCTimeBound hyp ex S reg k (j + 1)) / 2)
      * (pm.Da / pm.tau * hyp.epsMax)
    + (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeBound hyp ex S reg k j

/-- Total coefficient time-increment bound multiplying the squared gradient at
face `j`. -/
noncomputable def weightCoeffTimeBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  avgMuTKeCoeffBound hyp ex S reg k j
    + avgMuCDcoeffBound hyp ex S reg k j
    + dwFaceTimeBound hyp ex S reg k j

theorem abs_avgMuT_keFace_diff_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |avg (fun i => muT m pm S (k + 1) i) j
          * keFace m pm S.W S.Cfp (k + 1) j
        - avg (fun i => muT m pm S k i) j
          * keFace m pm S.W S.Cfp k j|
      ≤ avgMuTKeCoeffBound hyp ex S reg k j := by
  simpa [avgMuTKeCoeffBound] using
    abs_avgMuT_keFace_diff_le hyp ex S reg hk hj hbox0 hbox1 hx0 hxL ht0 htTe

theorem abs_avgMuC_Dface_diff_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
        - avg (fun i => muC m pm S k i) j * Dface pm S.W k j|
      ≤ avgMuCDcoeffBound hyp ex S reg k j := by
  simpa [avgMuCDcoeffBound, dFaceTimeBound] using
    abs_avgMuC_Dface_diff_le hyp ex S reg hk hj hbox0 hbox1

/-- Named volume weight-difference bound. -/
noncomputable def volWeightDiffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M, weightCoeffTimeBound hyp ex S reg k j

/-- The macro energy is nonnegative under the expanded-box assumptions. -/
theorem HmacroNext_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ HmacroNext m pm ex S k := by
  have hvolnn : 0 ≤ HmacroVolNext m pm ex S k := by
    unfold HmacroVolNext
    have hw := J2main_weight_nonneg hyp ex S k hbox hx0 hxL ht0 htTe
    have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
    refine mul_nonneg hdx2 ?_
    apply Finset.sum_nonneg
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have h1 := mul_nonneg (hw.1 j hjM) (sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j))
    have h2 := mul_nonneg (hw.2.1 j hjM) (sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j))
    have h3 := mul_nonneg (hw.2.2 j hjM) (sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j))
    linarith
  have hbndnn : 0 ≤ HmacroBndNext m pm ex S k := by
    unfold HmacroBndNext
    have h0M : (0 : ℕ) ≤ m.M := Nat.zero_le _
    have hmx0 : 0 ≤ ((0 : ℕ) : ℝ) * m.dx := by simp
    have hmxL0 : ((0 : ℕ) : ℝ) * m.dx ≤ m.L := by simpa using le_of_lt m.hL
    have hmxM : 0 ≤ (m.M : ℝ) * m.dx := by rw [mesh_dx_mul_M]; exact le_of_lt m.hL
    have hmxLM : (m.M : ℝ) * m.dx ≤ m.L := le_of_eq (mesh_dx_mul_M m)
    have hT0 := (muT_pos (m := m) (pm := pm) hyp S k 0
      (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
      (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
      (hbox.W_low 0 h0M) (hbox.W_high 0 h0M)
      hmx0 hmxL0 ht0 htTe).le
    have hTM := (muT_pos (m := m) (pm := pm) hyp S k m.M
      (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
      (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
      (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
      hmxM hmxLM ht0 htTe).le
    have hC0 := (muC_pos (m := m) (pm := pm) hyp S k 0
      (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
      (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
      (hbox.W_low 0 h0M) (hbox.W_high 0 h0M)).le
    have hCM := (muC_pos (m := m) (pm := pm) hyp S k m.M
      (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
      (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
      (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)).le
    have hRtR : 0 < pm.Rt1 + 1 / pm.ht :=
      add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos)
    have hRdR : 0 < pm.Rd1 + 1 / pm.hc :=
      add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos)
    have hRt0nn : 0 ≤ 2 * pm.Rt0 :=
      mul_nonneg (by norm_num) (le_of_lt hyp.Rt0_pos)
    have hRtRnn : 0 ≤ 2 * (pm.Rt1 + 1 / pm.ht) :=
      mul_nonneg (by norm_num) (le_of_lt hRtR)
    have hRd0nn : 0 ≤ 2 * pm.Rd0 :=
      mul_nonneg (by norm_num) (le_of_lt hyp.Rd0_pos)
    have hRdRnn : 0 ≤ 2 * (pm.Rd1 + 1 / pm.hc) :=
      mul_nonneg (by norm_num) (le_of_lt hRdR)
    have h1 := mul_nonneg (div_nonneg hT0 hRt0nn)
      (sq_nonneg (errT ex S (k + 1) 0))
    have h2 := mul_nonneg (div_nonneg hTM hRtRnn)
      (sq_nonneg (errT ex S (k + 1) m.M))
    have h3 := mul_nonneg (div_nonneg hC0 hRd0nn)
      (sq_nonneg (errCa ex S (k + 1) 0))
    have h4 := mul_nonneg (div_nonneg hCM hRdRnn)
      (sq_nonneg (errCa ex S (k + 1) m.M))
    linarith
  rw [HmacroNext_eq_vol_add_bnd]
  linarith

theorem Hnext_eq_macro_add_radial (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    Hnext m pm ex S k
      = HmacroNext m pm ex S k
        + (pm.df / m.Rf ^ 2) * normDrXRSq m (fun j => errEta ex S (k + 1) j) := rfl

/-- Full weighted energy including the radial gradient is nonnegative. -/
theorem Hnext_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ Hnext m pm ex S k := by
  rw [Hnext_eq_macro_add_radial]
  have h1 := HmacroNext_nonneg hyp ex S k hbox hx0 hxL ht0 htTe
  have h2 : 0 ≤ (pm.df / m.Rf ^ 2) * normDrXRSq m (fun j => errEta ex S (k + 1) j) :=
    mul_nonneg (div_nonneg (le_of_lt hyp.df_pos) (sq_nonneg _))
      (normDrXRSq_nonneg m _)
  linarith

theorem abs_DeltaX_le (m : MeshSpec) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    |DeltaX m.dx v j|
      ≤ (|dxDiff m.dx v j| + |dxDiff m.dx v (j - 1)|) / 2 := by
  have hEq : DeltaX m.dx v j
      = (dxDiff m.dx v j + dxDiff m.dx v (j - 1)) / 2 := by
    unfold DeltaX dxDiff
    field_simp [ne_of_gt m.dx_pos]
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub]
    ring
  rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

theorem sum_pair_sq_le_two_sum (u : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range M, (u j ^ 2 + u (j + 1) ^ 2))
      ≤ 2 * ∑ i ∈ Finset.range (M + 1), u i ^ 2 := by
  have hle : (∑ j ∈ Finset.range M, u j ^ 2)
      ≤ ∑ i ∈ Finset.range (M + 1), u i ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i hi _; exact sq_nonneg _
  have hle2 : (∑ j ∈ Finset.range M, u (j + 1) ^ 2)
      ≤ ∑ i ∈ Finset.range (M + 1), u i ^ 2 := by
    rw [Finset.sum_range_succ' (fun i => u i ^ 2) M, add_comm]
    nlinarith [sq_nonneg (u 0)]
  rw [Finset.sum_add_distrib]
  linarith

end E2E
end FVMNew
