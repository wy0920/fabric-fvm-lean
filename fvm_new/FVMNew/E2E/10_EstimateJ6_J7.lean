import FVMNew.E2E.«09_EstimateJ1_J5»
import FVMNew.C2Diff
import FVMNew.J5V2

set_option maxHeartbeats 1000000

/-!
# E2E 10: time-summed estimates for J6 and J7

The boundary contribution `J_7` is summed in time here.  The diffusivity
contribution `J_6` will be added on top of this interface.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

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

theorem abs_J4_le (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    |J4 m pm ex S k| ≤ |J4conv m pm ex S k| + |J4diff m pm ex S k| := by
  rw [J4_eq_sub]
  exact abs_sub _ _

/-- Expanded absolute-value bound for `J4`, exposing every factor so that
coefficient, exact-gradient and time-error estimates can be substituted. -/
theorem abs_J4_le_expanded (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    |J4 m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.range m.M,
          (|DeltaAcoef m pm ex S k j| * |dxDiff m.dx (ex.Tex (k + 1)) j|
              * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
            + |DeltaBcoef m pm ex S k j|
              * |dxDiff m.dx (ex.Caex (k + 1)) j|
              * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|))
        + m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (|divX m.dx (fun i => DeltaDface m pm ex S k i) j|
              * |DeltaX m.dx (ex.Caex (k + 1)) j|
              * |muC m pm S k j * dtErrCa m ex S k j|
            + |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
              * |DeltaX m.dx (ex.Wex (k + 1)) j|
              * |dtErrW m ex S k j|)) := by
  rw [J4_eq_sub]
  refine (abs_sub _ _).trans ?_
  have hconv : |J4conv m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.range m.M,
          (|DeltaAcoef m pm ex S k j| * |dxDiff m.dx (ex.Tex (k + 1)) j|
              * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
            + |DeltaBcoef m pm ex S k j|
              * |dxDiff m.dx (ex.Caex (k + 1)) j|
              * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|)) := by
    unfold J4conv
    rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hdiff : |J4diff m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (|divX m.dx (fun i => DeltaDface m pm ex S k i) j|
              * |DeltaX m.dx (ex.Caex (k + 1)) j|
              * |muC m pm S k j * dtErrCa m ex S k j|
            + |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
              * |DeltaX m.dx (ex.Wex (k + 1)) j|
              * |dtErrW m ex S k j|)) := by
    unfold J4diff
    rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, mul_assoc]
    rfl
  linarith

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

/-- Node-to-face diffusivity gap controlled by the adjacent water-content
difference. -/
theorem abs_Dnode_sub_Dface_le (hyp : H1H2H3 m pm)
    (S : FourVarSolution m pm) (k j : ℕ) (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |Dnode pm S.W k j - Dface pm S.W k j|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * |S.W k j - S.W k (j + 1)| := by
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hEq : Dnode pm S.W k j - Dface pm S.W k j
      = (pm.Da / pm.tau) * ((epsN pm S.W k j - epsN pm S.W k (j + 1)) / 2) := by
    simp only [Dnode, Dface, avg]
    ring
  rw [hEq, abs_mul]
  have hfac : 0 ≤ pm.Da / pm.tau :=
    div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos)
  have hl := hyp.eps_lip (S.W k j) (S.W k (j + 1))
    (hbox.W_low j hjM) (hbox.W_high j hjM)
    (hbox.W_low (j+1) hjn) (hbox.W_high (j+1) hjn)
  have hhalf : |(epsN pm S.W k j - epsN pm S.W k (j + 1)) / 2|
      = |epsN pm S.W k j - epsN pm S.W k (j + 1)| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hhalf]
  have hlip : |epsN pm S.W k j - epsN pm S.W k (j + 1)|
      ≤ hyp.epsLip * |S.W k j - S.W k (j + 1)| := by
    simpa [epsN] using hl
  calc |pm.Da / pm.tau| * (|epsN pm S.W k j - epsN pm S.W k (j + 1)| / 2)
      ≤ (pm.Da / pm.tau) * (hyp.epsLip * |S.W k j - S.W k (j + 1)| / 2) := by
        rw [abs_of_nonneg hfac]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlip (by norm_num)) hfac
    _ = (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * |S.W k j - S.W k (j + 1)| := by ring

/-- Right-end node-to-face gap: `D_{j+1}-D_{j+1/2}`. -/
theorem abs_Dnode_succ_sub_Dface_le (hyp : H1H2H3 m pm)
    (S : FourVarSolution m pm) (k j : ℕ) (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |Dnode pm S.W k (j + 1) - Dface pm S.W k j|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * |S.W k j - S.W k (j + 1)| := by
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hEq : Dnode pm S.W k (j + 1) - Dface pm S.W k j
      = (pm.Da / pm.tau) * ((epsN pm S.W k (j + 1) - epsN pm S.W k j) / 2) := by
    simp only [Dnode, Dface, avg]
    ring
  rw [hEq, abs_mul]
  have hfac : 0 ≤ pm.Da / pm.tau :=
    div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos)
  have hl := hyp.eps_lip (S.W k (j + 1)) (S.W k j)
    (hbox.W_low (j+1) hjn) (hbox.W_high (j+1) hjn)
    (hbox.W_low j hjM) (hbox.W_high j hjM)
  have hhalf : |(epsN pm S.W k (j + 1) - epsN pm S.W k j) / 2|
      = |epsN pm S.W k (j + 1) - epsN pm S.W k j| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hhalf]
  have hlip : |epsN pm S.W k (j + 1) - epsN pm S.W k j|
      ≤ hyp.epsLip * |S.W k (j + 1) - S.W k j| := by
    simpa [epsN] using hl
  have hsym : |S.W k (j + 1) - S.W k j| = |S.W k j - S.W k (j + 1)| := by
    rw [abs_sub_comm]
  rw [hsym] at hlip
  calc |pm.Da / pm.tau| * (|epsN pm S.W k (j + 1) - epsN pm S.W k j| / 2)
      ≤ (pm.Da / pm.tau) * (hyp.epsLip * |S.W k j - S.W k (j + 1)| / 2) := by
        rw [abs_of_nonneg hfac]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlip (by norm_num)) hfac
    _ = (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * |S.W k j - S.W k (j + 1)| := by ring

/-- Explicit estimate of the two boundary correction terms in `J2corr`. -/
theorem abs_J2corr_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k) :
    |J2corr m pm ex S k|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * ((hyp.alphaCaMax / (1 - pm.eps0))
              * (|S.W k 0 - S.W k 1| * |dtErrCa m ex S k 0|
                + |S.W k (m.M - 1) - S.W k m.M|
                  * |dtErrCa m ex S k m.M|)) := by
  have hM1 : 0 < m.M := by have := m.hM; omega
  have hG : 0 ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2) :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (div_nonneg hyp.epsLip_nonneg (by norm_num))
  have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    have hmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    exact div_nonneg hmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hgap0 := abs_Dnode_sub_Dface_le hyp S k 0 (by omega) hbox
  have hgapM : |Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1)|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * |S.W k (m.M - 1) - S.W k m.M| := by
    have h := abs_Dnode_succ_sub_Dface_le hyp S k (m.M - 1) (by omega) hbox
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m.M)] at h
    exact h
  have hslope0 : |dxDiff m.dx (errCa ex S (k + 1)) 0| ≤ 1 :=
    abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmainNext hcond (by omega)
  have hslopeM : |dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)| ≤ 1 :=
    abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmainNext hcond (by omega)
  have h0M : (0 : ℕ) ≤ m.M := le_of_lt hM1
  have hμ0 := abs_muC_le (m := m) (pm := pm) hyp S k 0
    (hbox.T_low 0 h0M) (hbox.T_high 0 h0M)
    (hbox.Ca_low 0 h0M) (hbox.Ca_high 0 h0M)
    (hbox.W_low 0 h0M) (hbox.W_high 0 h0M)
  have hμM := abs_muC_le (m := m) (pm := pm) hyp S k m.M
    (hbox.T_low m.M le_rfl) (hbox.T_high m.M le_rfl)
    (hbox.Ca_low m.M le_rfl) (hbox.Ca_high m.M le_rfl)
    (hbox.W_low m.M le_rfl) (hbox.W_high m.M le_rfl)
  have hmudt0 : |muC m pm S k 0 * dtErrCa m ex S k 0|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * |dtErrCa m ex S k 0| := by
    rw [abs_mul]
    exact mul_le_mul hμ0 (le_refl _) (abs_nonneg _) hCmax
  have hmudtM : |muC m pm S k m.M * dtErrCa m ex S k m.M|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * |dtErrCa m ex S k m.M| := by
    rw [abs_mul]
    exact mul_le_mul hμM (le_refl _) (abs_nonneg _) hCmax
  have ht0 := abs_mul3_le (mul_nonneg hG (abs_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 1)
    (mul_nonneg hCmax (abs_nonneg _)) hgap0 hslope0 hmudt0
  have htM := abs_mul3_le (mul_nonneg hG (abs_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 1)
    (mul_nonneg hCmax (abs_nonneg _)) hgapM hslopeM hmudtM
  have htri := abs_sub
    ((Dnode pm S.W k 0 - Dface pm S.W k 0)
        * dxDiff m.dx (errCa ex S (k + 1)) 0
        * muC m pm S k 0 * dtErrCa m ex S k 0)
    ((Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
        * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
        * muC m pm S k m.M * dtErrCa m ex S k m.M)
  refine htri.trans ?_
  have ht0' : |(Dnode pm S.W k 0 - Dface pm S.W k 0)
        * dxDiff m.dx (errCa ex S (k + 1)) 0
        * muC m pm S k 0 * dtErrCa m ex S k 0|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * ((hyp.alphaCaMax / (1 - pm.eps0))
              * (|S.W k 0 - S.W k 1| * |dtErrCa m ex S k 0|)) := by
    have hgroup : |(Dnode pm S.W k 0 - Dface pm S.W k 0)
          * dxDiff m.dx (errCa ex S (k + 1)) 0
          * muC m pm S k 0 * dtErrCa m ex S k 0|
        = |(Dnode pm S.W k 0 - Dface pm S.W k 0)
          * dxDiff m.dx (errCa ex S (k + 1)) 0
          * (muC m pm S k 0 * dtErrCa m ex S k 0)| := by ring_nf
    rw [hgroup]
    refine ht0.trans (le_of_eq ?_)
    ring
  have htM' : |(Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
        * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
        * muC m pm S k m.M * dtErrCa m ex S k m.M|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * ((hyp.alphaCaMax / (1 - pm.eps0))
              * (|S.W k (m.M - 1) - S.W k m.M|
                * |dtErrCa m ex S k m.M|)) := by
    have hgroup : |(Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
          * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
          * muC m pm S k m.M * dtErrCa m ex S k m.M|
        = |(Dnode pm S.W k m.M - Dface pm S.W k (m.M - 1))
          * dxDiff m.dx (errCa ex S (k + 1)) (m.M - 1)
          * (muC m pm S k m.M * dtErrCa m ex S k m.M)| := by ring_nf
    rw [hgroup]
    refine htM.trans (le_of_eq ?_)
    ring
  have hsum := add_le_add ht0' htM'
  refine hsum.trans (le_of_eq ?_)
  ring

/-- Numerical water-content edge slope is bounded by exact regularity plus
the a-priori error-slope bound. -/
theorem abs_dxDiff_numW_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0)
    {k : ℕ} (hk : k ≤ m.N) (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) {j : ℕ} (hj : j < m.M) :
    |dxDiff m.dx (S.W k) j| ≤ reg.EW + 1 := by
  have hex := reg.W_slope k hk j hj
  have he := abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hj
  have hrel : dxDiff m.dx (S.W k) j
      = dxDiff m.dx (ex.Wex k) j - dxDiff m.dx (errW ex S k) j := by
    unfold dxDiff errW
    ring
  rw [hrel]
  calc |dxDiff m.dx (ex.Wex k) j - dxDiff m.dx (errW ex S k) j|
      ≤ |dxDiff m.dx (ex.Wex k) j| + |dxDiff m.dx (errW ex S k) j| := abs_sub _ _
    _ ≤ reg.EW + 1 := add_le_add hex he

/-- Boundary-correction estimate with both water differences replaced by the
uniform numerical slope bound. -/
theorem abs_J2corr_le_slope (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k) :
    |J2corr m pm ex S k|
      ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2)
          * ((hyp.alphaCaMax / (1 - pm.eps0))
              * (m.dx * (reg.EW + 1))
              * (|dtErrCa m ex S k 0| + |dtErrCa m ex S k m.M|)) := by
  have hbase := abs_J2corr_le hyp tb ex S hE0 hmainNext hcond hk hbox
  have hkLe : k ≤ m.N := le_of_lt hk
  have hM2 : 2 ≤ m.M := m.hM
  have h0 : |S.W k 0 - S.W k 1| ≤ m.dx * (reg.EW + 1) := by
    have hs := abs_sub_le_dx_mul_slope m.dx_pos
      (abs_dxDiff_numW_le hyp tb ex S reg hE0 hkLe hmain hcond (by omega : 0 < m.M))
    simpa using hs
  have hM : |S.W k (m.M - 1) - S.W k m.M| ≤ m.dx * (reg.EW + 1) := by
    have hs := abs_sub_le_dx_mul_slope m.dx_pos
      (abs_dxDiff_numW_le hyp tb ex S reg hE0 hkLe hmain hcond (j := m.M - 1) (by omega))
    have hm1 : m.M - 1 + 1 = m.M := Nat.sub_add_cancel (by omega : 1 ≤ m.M)
    simpa [hm1] using hs
  have hinner : (hyp.alphaCaMax / (1 - pm.eps0))
        * (|S.W k 0 - S.W k 1| * |dtErrCa m ex S k 0|
          + |S.W k (m.M - 1) - S.W k m.M| * |dtErrCa m ex S k m.M|)
      ≤ (hyp.alphaCaMax / (1 - pm.eps0))
        * ((m.dx * (reg.EW + 1))
          * (|dtErrCa m ex S k 0| + |dtErrCa m ex S k m.M|)) := by
    have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
      have hmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
      exact div_nonneg hmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
    have hdt0 : 0 ≤ |dtErrCa m ex S k 0| := abs_nonneg _
    have hdtM : 0 ≤ |dtErrCa m ex S k m.M| := abs_nonneg _
    have hW0 := mul_le_mul_of_nonneg_right h0 hdt0
    have hWM := mul_le_mul_of_nonneg_right hM hdtM
    have hsum := add_le_add hW0 hWM
    have hcomb : (m.dx * (reg.EW + 1)) * |dtErrCa m ex S k 0|
          + (m.dx * (reg.EW + 1)) * |dtErrCa m ex S k m.M|
        = (m.dx * (reg.EW + 1))
          * (|dtErrCa m ex S k 0| + |dtErrCa m ex S k m.M|) := by ring
    rw [← hcomb]
    exact mul_le_mul_of_nonneg_left hsum hCmax
  have hcoef : 0 ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2) :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (div_nonneg hyp.epsLip_nonneg (by norm_num))
  have h := mul_le_mul_of_nonneg_left hinner hcoef
  refine hbase.trans ?_
  simpa [mul_assoc] using h

/-- Young-absorbed boundary correction estimate for `J2corr`. -/
theorem abs_J2corr_le_absorb (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε) :
    |J2corr m pm ex S k|
      ≤ ε * normL2Sq m (dtErrCa m ex S k)
        + ((pm.Da / pm.tau) * (hyp.epsLip / 2)
              * (hyp.alphaCaMax / (1 - pm.eps0))
              * (m.dx * (reg.EW + 1))
              * Real.sqrt (2 / m.dx)) ^ 2 / ε := by
  let C : ℝ := (pm.Da / pm.tau) * (hyp.epsLip / 2)
      * (hyp.alphaCaMax / (1 - pm.eps0))
      * (m.dx * (reg.EW + 1))
  let N : ℝ := normL2Sq m (dtErrCa m ex S k)
  have hbase := abs_J2corr_le_slope hyp tb ex S reg hE0 hmain hmainNext hcond hk hbox
  have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    have hmax : 0 ≤ hyp.alphaCaMax := le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    exact div_nonneg hmax (sub_nonneg.mpr (le_of_lt hyp.eps0_lt_one))
  have hG : 0 ≤ (pm.Da / pm.tau) * (hyp.epsLip / 2) :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (div_nonneg hyp.epsLip_nonneg (by norm_num))
  have hEW1 : 0 ≤ reg.EW + 1 := by linarith [reg.EW_nonneg]
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg hG hCmax)
      (mul_nonneg (le_of_lt m.dx_pos) hEW1)
  have hN : 0 ≤ N := normL2Sq_nonneg m _
  let s2 := Real.sqrt (2 / m.dx)
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hb0 := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrCa m ex S k) (j := 0) (Nat.zero_le _)
  have hbM := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq (m := m)
    (v := dtErrCa m ex S k) (j := m.M) le_rfl
  have hsumBound : |dtErrCa m ex S k 0| + |dtErrCa m ex S k m.M|
      ≤ 2 * s2 * Real.sqrt N := by
    dsimp only [s2, N]
    nlinarith [hb0, hbM]
  have hmulti : |J2corr m pm ex S k|
      ≤ C * (|dtErrCa m ex S k 0| + |dtErrCa m ex S k m.M|) := by
    refine hbase.trans (le_of_eq ?_)
    dsimp only [C]
    ring
  have hmul := mul_le_mul_of_nonneg_left hsumBound hC
  have hcombined : |J2corr m pm ex S k|
      ≤ C * (2 * s2 * Real.sqrt N) := hmulti.trans hmul
  have hy := young_abs_le hε (a := Real.sqrt N) (b := 2 * C * s2)
  have hp : |Real.sqrt N * (2 * C * s2)| = Real.sqrt N * (2 * C * s2) := by
    rw [abs_of_nonneg]; positivity
  rw [hp] at hy
  rw [Real.sq_sqrt hN] at hy
  have hrewrite : Real.sqrt N * (2 * C * s2) = C * (2 * s2 * Real.sqrt N) := by ring
  rw [hrewrite] at hy
  have hsq : (2 * C * s2) ^ 2 / (4 * ε) = (C * s2) ^ 2 / ε := by
    field_simp [ne_of_gt hε]
    ring
  rw [hsq] at hy
  refine hcombined.trans ?_
  simpa [C, s2] using hy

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

/-- Elementary absorption of an absolute value by a constant plus its square. -/
theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  have h := sq_nonneg (|x| - 1)
  have hx := abs_nonneg x
  nlinarith [sq_abs x]

/-- Two-point average of absolute values is bounded by one plus both squares. -/
theorem abs_avg_two_le (a b : ℝ) :
    (|a| + |b|) / 2 ≤ 1 + a ^ 2 + b ^ 2 := by
  have ha := abs_le_one_add_sq a
  have hb := abs_le_one_add_sq b
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- Sum of two-point absolute averages is bounded by the number of faces plus
twice the full nodal square sum. -/
theorem sum_abs_avg_le (x : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range M, (|x j| + |x (j + 1)|) / 2)
      ≤ M + 2 * ∑ i ∈ Finset.range (M + 1), x i ^ 2 := by
  have hterm : ∀ j ∈ Finset.range M,
      (|x j| + |x (j + 1)|) / 2 ≤ 1 + x j ^ 2 + x (j + 1) ^ 2 :=
    fun j hj => abs_avg_two_le (x j) (x (j + 1))
  have hs := Finset.sum_le_sum hterm
  have h1 : (∑ j ∈ Finset.range M, x j ^ 2)
      ≤ ∑ i ∈ Finset.range (M + 1), x i ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i hi _
      exact sq_nonneg _
  have h2 : (∑ j ∈ Finset.range M, x (j + 1) ^ 2)
      ≤ ∑ i ∈ Finset.range (M + 1), x i ^ 2 := by
    rw [Finset.sum_range_succ' (fun i => x i ^ 2) M]
    have hnonneg : 0 ≤ x 0 ^ 2 := sq_nonneg _
    rw [add_comm]
    nlinarith [hnonneg]
  have hrew : (∑ j ∈ Finset.range M, (1 + x j ^ 2 + x (j + 1) ^ 2))
      = M + (∑ j ∈ Finset.range M, x j ^ 2)
        + (∑ j ∈ Finset.range M, x (j + 1) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Summed two-point averages of a linear combination of three absolute
sequences. -/
theorem sum_avg_affine_abs_le (c0 c1 c2 c3 : ℝ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (x y z : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range M,
      ((c0 + c1 * |x j| + c2 * |y j| + c3 * |z j|)
        + (c0 + c1 * |x (j + 1)| + c2 * |y (j + 1)| + c3 * |z (j + 1)|)) / 2)
      ≤ (M : ℝ) * c0
        + c1 * ((M : ℝ) + 2 * ∑ i ∈ Finset.range (M + 1), x i ^ 2)
        + c2 * ((M : ℝ) + 2 * ∑ i ∈ Finset.range (M + 1), y i ^ 2)
        + c3 * ((M : ℝ) + 2 * ∑ i ∈ Finset.range (M + 1), z i ^ 2) := by
  have hid : (∑ j ∈ Finset.range M,
      ((c0 + c1 * |x j| + c2 * |y j| + c3 * |z j|)
        + (c0 + c1 * |x (j + 1)| + c2 * |y (j + 1)| + c3 * |z (j + 1)|)) / 2)
      = (M : ℝ) * c0
        + c1 * (∑ j ∈ Finset.range M, (|x j| + |x (j + 1)|) / 2)
        + c2 * (∑ j ∈ Finset.range M, (|y j| + |y (j + 1)|) / 2)
        + c3 * (∑ j ∈ Finset.range M, (|z j| + |z (j + 1)|) / 2) := by
    have hpt : ∀ j ∈ Finset.range M,
        ((c0 + c1 * |x j| + c2 * |y j| + c3 * |z j|)
          + (c0 + c1 * |x (j + 1)| + c2 * |y (j + 1)|
            + c3 * |z (j + 1)|)) / 2
        = c0 + c1 * ((|x j| + |x (j + 1)|) / 2)
          + c2 * ((|y j| + |y (j + 1)|) / 2)
          + c3 * ((|z j| + |z (j + 1)|) / 2) := by
      intro j hj
      ring
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hid]
  have hx := sum_abs_avg_le x M
  have hy := sum_abs_avg_le y M
  have hz := sum_abs_avg_le z M
  have h1 := mul_le_mul_of_nonneg_left hx hc1
  have h2 := mul_le_mul_of_nonneg_left hy hc2
  have h3 := mul_le_mul_of_nonneg_left hz hc3
  linarith

/-- Sum of two-point averages of a nonnegative sequence is bounded by twice the
full nodal sum (a deliberately coarse bound). -/
theorem sum_avg_nonneg_le_two_sum (R : ℕ → ℝ) (hR : ∀ i, 0 ≤ R i) (M : ℕ) :
    (∑ j ∈ Finset.range M, (R j + R (j + 1)) / 2)
      ≤ 2 * ∑ i ∈ Finset.range (M + 1), R i := by
  have h1 : (∑ j ∈ Finset.range M, (R j + R (j + 1)) / 2)
      ≤ ∑ j ∈ Finset.range M, (R j + R (j + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have := hR j
    have h2 := hR (j + 1)
    nlinarith
  have h2 : (∑ j ∈ Finset.range M, (R j + R (j + 1)))
      = (∑ j ∈ Finset.range M, R j)
        + ∑ j ∈ Finset.range M, R (j + 1) := Finset.sum_add_distrib
  have h3 : (∑ j ∈ Finset.range M, R j)
      ≤ ∑ i ∈ Finset.range (M + 1), R i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i hi _
      exact hR i
  have h4 : (∑ j ∈ Finset.range M, R (j + 1))
      ≤ ∑ i ∈ Finset.range (M + 1), R i := by
    rw [Finset.sum_range_succ' (fun i => R i) M, add_comm]
    nlinarith [hR 0]
  linarith

/-- An endpoint value is bounded by the weighted sum of two-point averages. -/
theorem endpoint_le_of_sum_avg_bound (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (M : ℕ) (hM : 1 ≤ M) {dx C : ℝ} (hdx : 0 < dx)
    (h : (dx / 2) * (∑ j ∈ Finset.range M, (B j + B (j + 1)) / 2) ≤ C) :
    ∀ i, (i = 0 ∨ i = M) → B i ≤ (4 / dx) * C := by
  intro i hi
  have hterm_nonneg : ∀ j ∈ Finset.range M,
      0 ≤ (dx / 2) * ((B j + B (j + 1)) / 2) := by
    intro j hj
    apply mul_nonneg (div_nonneg (le_of_lt hdx) (by norm_num))
    exact div_nonneg (add_nonneg (hB j) (hB (j + 1))) (by norm_num)
  have hsum : (dx / 2) * (∑ j ∈ Finset.range M, (B j + B (j + 1)) / 2)
      = ∑ j ∈ Finset.range M, (dx / 2) * ((B j + B (j + 1)) / 2) := by
    rw [Finset.mul_sum]
  rw [hsum] at h
  have hpos : 0 < 4 / dx := by positivity
  have hcancel : (4 / dx) * (dx / 4 * B i) = B i := by
    field_simp [ne_of_gt hdx]
  rcases hi with h0 | hM
  · subst i
    have hmem : 0 ∈ Finset.range M := by
      rw [Finset.mem_range]
      omega
    have hsingle := Finset.single_le_sum hterm_nonneg hmem
    have hx : dx / 4 * B 0 ≤ (dx / 2) * ((B 0 + B (0 + 1)) / 2) := by
      nlinarith [hB 1, hdx]
    have hle : dx / 4 * B 0 ≤ C := hx.trans (hsingle.trans h)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    rwa [hcancel] at hmul
  · subst i
    have hmem : M - 1 ∈ Finset.range M := by
      rw [Finset.mem_range]
      omega
    have hsingle := Finset.single_le_sum hterm_nonneg hmem
    have hx : dx / 4 * B M ≤ (dx / 2) * ((B (M - 1) + B (M - 1 + 1)) / 2) := by
      have hsub : M - 1 + 1 = M := by omega
      rw [hsub]
      nlinarith [hB (M - 1), hdx]
    have hle : dx / 4 * B M ≤ C := hx.trans (hsingle.trans h)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    rwa [hcancel] at hmul

/-- Unweighted absolute nodal sum is bounded by a constant plus the discrete
`L²` norm squared. -/
theorem dx_sum_abs_le_norm (m : MeshSpec) (v : FVM.Grid) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1), |v j|)
      ≤ m.dx * (m.M + 1 : ℝ) + 2 * normL2Sq m v := by
  have hterm : ∀ j ∈ Finset.range (m.M + 1), |v j| ≤ 1 + v j ^ 2 := fun j _ =>
    abs_le_one_add_sq (v j)
  have hs := Finset.sum_le_sum hterm
  have hs' : (∑ j ∈ Finset.range (m.M + 1), |v j|)
      ≤ (m.M + 1 : ℝ) + ∑ j ∈ Finset.range (m.M + 1), v j ^ 2 := by
    simpa [Finset.sum_add_distrib, Finset.sum_const, Nat.cast_add, Nat.cast_one] using hs
  have hhalf : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m.M + 1), v j ^ 2
      ≤ ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * v j ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (FVM.trapW_ge_half m.M j) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hs' (le_of_lt m.dx_pos)
  have h2 : m.dx * (∑ j ∈ Finset.range (m.M + 1), v j ^ 2)
      ≤ 2 * normL2Sq m v := by
    unfold normL2Sq FVM.ip
    have hcalc : m.dx * (∑ j ∈ Finset.range (m.M + 1), v j ^ 2)
        = 2 * (m.dx * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (m.M + 1), v j ^ 2)) := by ring
    have hcalc2 : 2 * (m.dx * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (m.M + 1), v j ^ 2))
        ≤ 2 * (m.dx * ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j * v j ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhalf (le_of_lt m.dx_pos)) (by norm_num)
    have hcalc3 := hcalc.trans_le hcalc2
    simpa only [pow_two, mul_assoc] using hcalc3
  linarith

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

/-- Radial weighted absolute sums are bounded by a constant plus the `x,r`
norm squared. -/
theorem dx_weighted_radial_abs_le (m : MeshSpec) (U : ℕ → FVM.Grid) :
    m.dx * (∑ j ∈ Finset.range (m.M + 1),
        ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * |U j i|)
      ≤ m.dx * (m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
        + 2 * normXRSq m U := by
  have hinner : ∀ j ∈ Finset.range (m.M + 1),
      (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * |U j i|)
        ≤ m.Rf ^ 2 / 2 + normRadSq m (U j) := by
    intro j hj
    calc (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * |U j i|)
        ≤ ∑ i ∈ Finset.range (m.Mr + 1),
            e2eRadW m i * (1 + U j i ^ 2) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (abs_le_one_add_sq (U j i))
            (e2eRadW_nonneg m (by have := Finset.mem_range.mp hi; omega))
      _ = (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i)
            + ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * U j i ^ 2 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = m.Rf ^ 2 / 2 + normRadSq m (U j) := by
          rw [e2eRadW_sum]
          rfl
  have hsum := Finset.sum_le_sum hinner
  have hsum' : (∑ j ∈ Finset.range (m.M + 1),
        ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * |U j i|)
      ≤ (m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
        + ∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j) := by
    refine hsum.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hmul := mul_le_mul_of_nonneg_left hsum' (le_of_lt m.dx_pos)
  have hhalf : (1 / 2 : ℝ) *
        ∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j)
      ≤ ∑ j ∈ Finset.range (m.M + 1),
          FVM.trapW m.M j * normRadSq m (U j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (FVM.trapW_ge_half m.M j)
      (normRadSq_nonneg m (U j))
  have h2 : m.dx * (∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j))
      ≤ 2 * normXRSq m U := by
    unfold normXRSq
    have hh := mul_le_mul_of_nonneg_left hhalf (le_of_lt m.dx_pos)
    calc m.dx * (∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j))
        = 2 * (m.dx * ((1 / 2 : ℝ) *
            ∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j))) := by ring
      _ ≤ 2 * (m.dx * ∑ j ∈ Finset.range (m.M + 1),
            FVM.trapW m.M j * normRadSq m (U j)) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
  calc m.dx * (∑ j ∈ Finset.range (m.M + 1),
        ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * |U j i|)
      ≤ m.dx * ((m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
          + ∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j)) := hmul
    _ = m.dx * (m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
          + m.dx * ∑ j ∈ Finset.range (m.M + 1), normRadSq m (U j) := by ring
    _ ≤ m.dx * (m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
          + 2 * normXRSq m U := add_le_add le_rfl h2

/-- Radial absolute-error part of the conductivity time-increment bound. -/
noncomputable def keRadialBound (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (n i : ℕ) : ℝ :=
  reg.ECradt
    + (2 / m.Rf ^ 2) * ∑ r ∈ Finset.range (m.Mr + 1),
        e2eRadW m r * |dtErrEta m ex S n i r|

theorem keRadialBound_nonneg (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (n i : ℕ) :
    0 ≤ keRadialBound m ex S reg n i := by
  unfold keRadialBound
  refine add_nonneg reg.ECradt_nonneg ?_
  apply mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (e2eRadW_nonneg m (by have := Finset.mem_range.mp hr; omega))
    (abs_nonneg _)

theorem sum_keRadialBound_le (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (n : ℕ) :
    (∑ i ∈ Finset.range (m.M + 1), keRadialBound m ex S reg n i)
      ≤ (m.M + 1 : ℝ) * (reg.ECradt + 1)
        + (4 / (m.dx * m.Rf ^ 2))
            * normXRSq m (fun j => dtErrEta m ex S n j) := by
  let Wsum := ∑ i ∈ Finset.range (m.M + 1),
    ∑ r ∈ Finset.range (m.Mr + 1),
      e2eRadW m r * |dtErrEta m ex S n i r|
  have hW := dx_weighted_radial_abs_le m (fun j => dtErrEta m ex S n j)
  have hdxpos := m.dx_pos
  let N := normXRSq m (fun j => dtErrEta m ex S n j)
  have hWle : Wsum ≤ (m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
      + (2 / m.dx) * N := by
    have h2 : m.dx * Wsum ≤ m.dx * ((m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
        + (2 / m.dx) * N) := by
      have h22 : m.dx * ((m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
          + (2 / m.dx) * N)
          = m.dx * (m.M + 1 : ℝ) * (m.Rf ^ 2 / 2) + 2 * N := by
        field_simp [ne_of_gt hdxpos]
      rw [h22]
      exact hW
    exact le_of_mul_le_mul_left h2 hdxpos
  have hsumEq : (∑ i ∈ Finset.range (m.M + 1), keRadialBound m ex S reg n i)
      = (m.M + 1 : ℝ) * reg.ECradt + (2 / m.Rf ^ 2) * Wsum := by
    unfold keRadialBound
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsumEq]
  have hcoef : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hstep := mul_le_mul_of_nonneg_left hWle hcoef
  have hRfne : m.Rf ≠ 0 := ne_of_gt m.hRf
  have hdxne : m.dx ≠ 0 := ne_of_gt hdxpos
  have hright : (m.M + 1 : ℝ) * reg.ECradt
        + (2 / m.Rf ^ 2) * ((m.M + 1 : ℝ) * (m.Rf ^ 2 / 2)
          + (2 / m.dx) * N)
      = (m.M + 1 : ℝ) * (reg.ECradt + 1)
        + (4 / (m.dx * m.Rf ^ 2)) * N := by
    field_simp [hRfne, hdxne]
    ring
  linarith

theorem keRadial_eq_sum (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (n i : ℕ) :
    (2 / m.Rf ^ 2) * ∑ r ∈ Finset.range (m.Mr + 1),
        e2eRadW m r * (reg.ECradt + |dtErrEta m ex S n i r|)
      = keRadialBound m ex S reg n i := by
  unfold keRadialBound
  have h1 : (∑ r ∈ Finset.range (m.Mr + 1),
        e2eRadW m r * (reg.ECradt + |dtErrEta m ex S n i r|))
      = reg.ECradt * (∑ r ∈ Finset.range (m.Mr + 1), e2eRadW m r)
        + ∑ r ∈ Finset.range (m.Mr + 1),
            e2eRadW m r * |dtErrEta m ex S n i r| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [h1, e2eRadW_sum]
  have hRfne : m.Rf ≠ 0 := ne_of_gt m.hRf
  field_simp [hRfne]

/-- A single nodal square is bounded by the discrete `L²` norm squared. -/
theorem sq_le_two_div_dx_mul_normL2Sq (m : MeshSpec) (v : FVM.Grid)
    {j : ℕ} (hj : j ≤ m.M) :
    (v j) ^ 2 ≤ (2 / m.dx) * normL2Sq m v := by
  have hmem : j ∈ Finset.range (m.M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hterm : (1 / 2 : ℝ) * (v j) ^ 2
      ≤ FVM.trapW m.M j * (v j) ^ 2 :=
    mul_le_mul_of_nonneg_right (FVM.trapW_ge_half m.M j) (sq_nonneg _)
  have hsum : FVM.trapW m.M j * (v j) ^ 2
      ≤ ∑ i ∈ Finset.range (m.M + 1), FVM.trapW m.M i * (v i) ^ 2 := by
    exact Finset.single_le_sum (fun i hi =>
      mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (FVM.trapW_ge_half m.M i)) (sq_nonneg _)) hmem
  unfold normL2Sq FVM.ip
  rw [pow_two]
  have hmul := mul_le_mul_of_nonneg_left (hterm.trans hsum) (le_of_lt m.dx_pos)
  have hmul' := hmul
  simp only [pow_two, mul_assoc] at hmul'
  have hpos := m.dx_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  ring_nf at hmul' ⊢
  nlinarith [hmul']

theorem normL2Sq_le_normH1Sq (m : MeshSpec) (v : FVM.Grid) :
    normL2Sq m v ≤ normH1Sq m v := by
  unfold normH1Sq
  have h := normDxSq_nonneg m v
  linarith

theorem MainH1Bound_errT_sq_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 n) {j : ℕ} (hj : j ≤ m.M) :
    (errT ex S n j) ^ 2
      ≤ (2 / m.dx) * mainRHS m E0 := by
  have h1 := sq_le_two_div_dx_mul_normL2Sq m (errT ex S n) hj
  have h2 := normL2Sq_le_normH1Sq m (errT ex S n)
  have h3 := MainH1Bound_errT ex S h
  have hdx : 0 ≤ 2 / m.dx := div_nonneg (by norm_num) (le_of_lt m.dx_pos)
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hdx)

theorem MainH1Bound_errCa_sq_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 n) {j : ℕ} (hj : j ≤ m.M) :
    (errCa ex S n j) ^ 2
      ≤ (2 / m.dx) * mainRHS m E0 := by
  have h1 := sq_le_two_div_dx_mul_normL2Sq m (errCa ex S n) hj
  have h2 := normL2Sq_le_normH1Sq m (errCa ex S n)
  have h3 := MainH1Bound_errCa ex S h
  have hdx : 0 ≤ 2 / m.dx := div_nonneg (by norm_num) (le_of_lt m.dx_pos)
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hdx)

/-- The last layer's dissipation is bounded by the `MainH1Bound` right side at
the next layer. -/
theorem MainH1Bound_dt_tdiss_le_mainRHS (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    m.dt * Tdiss m ex S n ≤ mainRHS m E0 := by
  unfold MainH1Bound at h
  rw [Finset.sum_range_succ] at h
  have hT := normH1Sq_nonneg m (errT ex S (n + 1))
  have hC := normH1Sq_nonneg m (errCa ex S (n + 1))
  have hW := normH1Sq_nonneg m (errW ex S (n + 1))
  have hη := normXRSq_nonneg m (fun j => errEta ex S (n + 1) j)
  have hdr := normDrXRSq_nonneg m (fun j => errEta ex S (n + 1) j)
  have hqn := normL2Sq_nonneg m (fun j => qEta m pm ex S n j)
  have hR := Tdiss_nonneg ex S n
  have hdt := le_of_lt m.dt_pos
  have hprev : 0 ≤ m.dt * ∑ k ∈ Finset.range n,
      (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j)) := by
    apply mul_nonneg hdt
    apply Finset.sum_nonneg
    intro k hk
    exact add_nonneg (Tdiss_nonneg ex S k)
      (normL2Sq_nonneg m (fun j => qEta m pm ex S k j))
  have hdtT : m.dt * Tdiss m ex S n ≤ mainRHS m E0 := by
    have h1 : m.dt * Tdiss m ex S n
        ≤ m.dt * (Tdiss m ex S n + normL2Sq m (fun j => qEta m pm ex S n j)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hdt
    linarith
  exact hdtT

theorem normL2Sq_dtErrT_le_Tdiss (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    normL2Sq m (dtErrT m ex S k) ≤ Tdiss m ex S k := by
  unfold Tdiss
  have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
  have hW := normL2Sq_nonneg m (dtErrW m ex S k)
  have hη := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hfac : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  nlinarith [mul_nonneg hfac hη]

theorem normL2Sq_dtErrCa_le_Tdiss (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    normL2Sq m (dtErrCa m ex S k) ≤ Tdiss m ex S k := by
  unfold Tdiss
  have hT := normL2Sq_nonneg m (dtErrT m ex S k)
  have hW := normL2Sq_nonneg m (dtErrW m ex S k)
  have hη := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hfac : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  nlinarith [mul_nonneg hfac hη]

theorem normL2Sq_dtErrW_le_Tdiss (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    normL2Sq m (dtErrW m ex S k) ≤ Tdiss m ex S k := by
  unfold Tdiss
  have hT := normL2Sq_nonneg m (dtErrT m ex S k)
  have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
  have hη := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hfac : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  nlinarith [mul_nonneg hfac hη]

theorem radial_dtErr_le_Tdiss (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
      ≤ Tdiss m ex S k := by
  unfold Tdiss
  have hT := normL2Sq_nonneg m (dtErrT m ex S k)
  have hC := normL2Sq_nonneg m (dtErrCa m ex S k)
  have hW := normL2Sq_nonneg m (dtErrW m ex S k)
  nlinarith

theorem MainH1Bound_dt_normL2Sq_dtErrT_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    m.dt * normL2Sq m (dtErrT m ex S n) ≤ mainRHS m E0 := by
  have h1 := normL2Sq_dtErrT_le_Tdiss m ex S n
  have h2 := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt m.dt_pos)
  linarith

theorem MainH1Bound_dt_normL2Sq_dtErrCa_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    m.dt * normL2Sq m (dtErrCa m ex S n) ≤ mainRHS m E0 := by
  have h1 := normL2Sq_dtErrCa_le_Tdiss m ex S n
  have h2 := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt m.dt_pos)
  linarith

theorem MainH1Bound_dt_normL2Sq_dtErrW_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    m.dt * normL2Sq m (dtErrW m ex S n) ≤ mainRHS m E0 := by
  have h1 := normL2Sq_dtErrW_le_Tdiss m ex S n
  have h2 := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt m.dt_pos)
  linarith

theorem MainH1Bound_dt_normXRSq_dtErrEta_le (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    m.dt * normXRSq m (fun j => dtErrEta m ex S n j)
      ≤ (m.Rf ^ 2 / 2) * mainRHS m E0 := by
  have h1 := radial_dtErr_le_Tdiss m ex S n
  have h2 := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hdt := le_of_lt m.dt_pos
  have hRf : 0 < m.Rf ^ 2 := sq_pos_of_ne_zero (ne_of_gt m.hRf)
  have hm := mul_le_mul_of_nonneg_left h1 hdt
  have hnorm : m.dt * normXRSq m (fun j => dtErrEta m ex S n j)
      = (m.Rf ^ 2 / 2) * ((2 / m.Rf ^ 2) * m.dt
          * normXRSq m (fun j => dtErrEta m ex S n j)) := by
    have hRfne : m.Rf ≠ 0 := ne_of_gt m.hRf
    field_simp [hRfne]
  rw [hnorm]
  have hleft : (2 / m.Rf ^ 2) * m.dt
        * normXRSq m (fun j => dtErrEta m ex S n j)
      ≤ m.dt * Tdiss m ex S n := by
    calc (2 / m.Rf ^ 2) * m.dt
          * normXRSq m (fun j => dtErrEta m ex S n j)
        = m.dt * ((2 / m.Rf ^ 2)
            * normXRSq m (fun j => dtErrEta m ex S n j)) := by ring
      _ ≤ m.dt * Tdiss m ex S n := hm
  have hmul := mul_le_mul_of_nonneg_left (hleft.trans h2)
    (by positivity : 0 ≤ m.Rf ^ 2 / 2)
  exact hmul

/-- Pointwise temperature-channel bound for `J2weight`. -/
theorem abs_J2weight_T_term_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    |keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j
          * dxDiff m.dx (fun i => muT m pm S k i) j)|
      ≤ slopeEc m pm hyp ex reg *
          (hyp.KeMax * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hTmax : 0 ≤ hyp.KeMax := le_trans (le_of_lt hyp.KeMin_pos) hyp.KeMin_le
  have hK := abs_keFace_le_KeMax hyp S k hbox hj
  have hdx := abs_dxDiff_errT_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hμ := abs_dxDiff_muT_le_slopeEc hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe hj
  have havg := abs_avg_le (dtErrT m ex S k) j
  have hKeAvg := mul_le_mul hK havg (abs_nonneg _) hTmax
  have hdxμ := mul_le_mul hdx hμ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hdxμ' : |dxDiff m.dx (errT ex S (k + 1)) j|
        * |dxDiff m.dx (fun i => muT m pm S k i) j| ≤ slopeEc m pm hyp ex reg := by
    simpa using hdxμ
  rw [show keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j
          * dxDiff m.dx (fun i => muT m pm S k i) j)
      = (keFace m pm S.W S.Cfp k j * avg (dtErrT m ex S k) j)
        * (dxDiff m.dx (errT ex S (k + 1)) j
          * dxDiff m.dx (fun i => muT m pm S k i) j) by ring]
  rw [abs_mul, abs_mul, abs_mul]
  refine (mul_le_mul hKeAvg hdxμ'
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg hTmax (by positivity))).trans ?_
  rw [show hyp.KeMax * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)
        * slopeEc m pm hyp ex reg
      = slopeEc m pm hyp ex reg *
        (hyp.KeMax * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)) by ring]

/-- Pointwise vapor-channel bound for `J2weight`. -/
theorem abs_J2weight_C_term_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) {j : ℕ} (hj : j < m.M) :
    |Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j
          * dxDiff m.dx (fun i => muC m pm S k i) j)|
      ≤ slopeEc m pm hyp ex reg *
          ((pm.Da / pm.tau * hyp.epsMax)
            * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)) := by
  have hkLe : k ≤ m.N := le_of_lt hk
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hDmax : 0 ≤ pm.Da / pm.tau * hyp.epsMax :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le)
  have hjM : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hD := abs_Dface_le (m := m) (pm := pm) hyp S k j
    (hbox.W_low j hjM) (hbox.W_high j hjM)
    (hbox.W_low (j + 1) hjn) (hbox.W_high (j + 1) hjn)
  have hdx := abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hμ := abs_dxDiff_muC_le_slopeEc hyp tb ex S reg hrange hE0 hmain hcond hdx1 hkLe hj
  have havg := abs_avg_le (dtErrCa m ex S k) j
  have hDavg := mul_le_mul hD havg (abs_nonneg _) hDmax
  have hdxμ := mul_le_mul hdx hμ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hdxμ' : |dxDiff m.dx (errCa ex S (k + 1)) j|
        * |dxDiff m.dx (fun i => muC m pm S k i) j| ≤ slopeEc m pm hyp ex reg := by
    simpa using hdxμ
  rw [show Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j
          * dxDiff m.dx (fun i => muC m pm S k i) j)
      = (Dface pm S.W k j * avg (dtErrCa m ex S k) j)
        * (dxDiff m.dx (errCa ex S (k + 1)) j
          * dxDiff m.dx (fun i => muC m pm S k i) j) by ring]
  rw [abs_mul, abs_mul, abs_mul]
  refine (mul_le_mul hDavg hdxμ'
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg hDmax (by positivity))).trans ?_
  rw [show (pm.Da / pm.tau * hyp.epsMax)
          * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)
          * slopeEc m pm hyp ex reg
      = slopeEc m pm hyp ex reg *
        ((pm.Da / pm.tau * hyp.epsMax)
          * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)) by ring]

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

/-- Collapsed absolute-sum bound for `J2weight`. -/
theorem abs_J2weight_le_sum (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k) :
    |J2weight m pm ex S k|
      ≤ m.dx * slopeEc m pm hyp ex reg *
          (hyp.KeMax * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
            + (pm.Da / pm.tau * hyp.epsMax)
              * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)) := by
  let Tsum := ∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|
  let Csum := ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|
  have hE := slopeEc_nonneg m pm hyp ex reg
  have hKmax : 0 ≤ hyp.KeMax := le_trans (le_of_lt hyp.KeMin_pos) hyp.KeMin_le
  have hDmax : 0 ≤ pm.Da / pm.tau * hyp.epsMax :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le)
  have hpairT : (∑ j ∈ Finset.range m.M,
        (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|)) ≤ 2 * Tsum := by
    simpa [Tsum] using sum_pairs_abs_le m.M (fun j => dtErrT m ex S k j)
  have hpairC : (∑ j ∈ Finset.range m.M,
        (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|)) ≤ 2 * Csum := by
    simpa [Csum] using sum_pairs_abs_le m.M (fun j => dtErrCa m ex S k j)
  have hTsum : (∑ j ∈ Finset.range m.M,
      |keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j
          * dxDiff m.dx (fun i => muT m pm S k i) j)|)
      ≤ slopeEc m pm hyp ex reg * (hyp.KeMax * (2 * Tsum)) := by
    have hterm : ∀ j ∈ Finset.range m.M,
        |keFace m pm S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * (avg (dtErrT m ex S k) j
            * dxDiff m.dx (fun i => muT m pm S k i) j)|
        ≤ slopeEc m pm hyp ex reg * (hyp.KeMax
          * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|)) := by
      intro j hj
      have h := abs_J2weight_T_term_le hyp tb ex S reg hrange hE0 hmain hmainNext
        hcond hdx1 hk hbox (Finset.mem_range.mp hj)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hE)
      have hnn : 0 ≤ |dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)| := by positivity
      nlinarith [mul_nonneg hKmax hnn]
    have hs := Finset.sum_le_sum hterm
    have hs' : (∑ j ∈ Finset.range m.M,
          slopeEc m pm hyp ex reg * (hyp.KeMax
            * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|)))
        = slopeEc m pm hyp ex reg * (hyp.KeMax * (∑ j ∈ Finset.range m.M,
            (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hs'] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hE)
    exact mul_le_mul_of_nonneg_left hpairT hKmax
  have hCsum : (∑ j ∈ Finset.range m.M,
      |Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j
          * dxDiff m.dx (fun i => muC m pm S k i) j)|)
      ≤ slopeEc m pm hyp ex reg * ((pm.Da / pm.tau * hyp.epsMax) * (2 * Csum)) := by
    have hterm : ∀ j ∈ Finset.range m.M,
        |Dface pm S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * (avg (dtErrCa m ex S k) j
            * dxDiff m.dx (fun i => muC m pm S k i) j)|
        ≤ slopeEc m pm hyp ex reg * ((pm.Da / pm.tau * hyp.epsMax)
          * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|)) := by
      intro j hj
      have h := abs_J2weight_C_term_le hyp tb ex S reg hrange hE0 hmain hmainNext
        hcond hdx1 hk hbox (Finset.mem_range.mp hj)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hE)
      have hnn : 0 ≤ |dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)| := by positivity
      nlinarith [mul_nonneg hDmax hnn]
    have hs := Finset.sum_le_sum hterm
    have hs' : (∑ j ∈ Finset.range m.M,
          slopeEc m pm hyp ex reg * ((pm.Da / pm.tau * hyp.epsMax)
            * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|)))
        = slopeEc m pm hyp ex reg * ((pm.Da / pm.tau * hyp.epsMax)
            * (∑ j ∈ Finset.range m.M,
              (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hs'] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hE)
    exact mul_le_mul_of_nonneg_left hpairC hDmax
  have hEq : J2weight m pm ex S k
      = -(m.dx * (∑ j ∈ Finset.range m.M,
          keFace m pm S.W S.Cfp k j
            * dxDiff m.dx (errT ex S (k + 1)) j
            * (avg (dtErrT m ex S k) j
              * dxDiff m.dx (fun i => muT m pm S k i) j))
        + m.dx * (∑ j ∈ Finset.range m.M,
          Dface pm S.W k j
            * dxDiff m.dx (errCa ex S (k + 1)) j
            * (avg (dtErrCa m ex S k) j
              * dxDiff m.dx (fun i => muC m pm S k i) j))) := by
    unfold J2weight
    ring
  rw [hEq, abs_neg]
  have htri := abs_add_le
    (m.dx * (∑ j ∈ Finset.range m.M,
      keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j
          * dxDiff m.dx (fun i => muT m pm S k i) j)))
    (m.dx * (∑ j ∈ Finset.range m.M,
      Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j
          * dxDiff m.dx (fun i => muC m pm S k i) j)))
  refine htri.trans ?_
  simp_rw [abs_mul, abs_of_pos m.dx_pos]
  have h1 := mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs (s := Finset.range m.M)
      (f := fun j => keFace m pm S.W S.Cfp k j
        * dxDiff m.dx (errT ex S (k + 1)) j
        * (avg (dtErrT m ex S k) j
          * dxDiff m.dx (fun i => muT m pm S k i) j)))
    (le_of_lt m.dx_pos)
  have h2 := mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs (s := Finset.range m.M)
      (f := fun j => Dface pm S.W k j
        * dxDiff m.dx (errCa ex S (k + 1)) j
        * (avg (dtErrCa m ex S k) j
          * dxDiff m.dx (fun i => muC m pm S k i) j)))
    (le_of_lt m.dx_pos)
  have hsum := add_le_add h1 h2
  have hTscaled := mul_le_mul_of_nonneg_left hTsum (le_of_lt m.dx_pos)
  have hCscaled := mul_le_mul_of_nonneg_left hCsum (le_of_lt m.dx_pos)
  have hsum' : m.dx * |∑ j ∈ Finset.range m.M,
        keFace m pm S.W S.Cfp k j
          * dxDiff m.dx (errT ex S (k + 1)) j
          * (avg (dtErrT m ex S k) j
            * dxDiff m.dx (fun i => muT m pm S k i) j)|
      + m.dx * |∑ j ∈ Finset.range m.M,
        Dface pm S.W k j
          * dxDiff m.dx (errCa ex S (k + 1)) j
          * (avg (dtErrCa m ex S k) j
            * dxDiff m.dx (fun i => muC m pm S k i) j)|
      ≤ m.dx * (slopeEc m pm hyp ex reg * (hyp.KeMax * (2 * Tsum)))
        + m.dx * (slopeEc m pm hyp ex reg *
          ((pm.Da / pm.tau * hyp.epsMax) * (2 * Csum))) :=
    add_le_add (h1.trans hTscaled) (h2.trans hCscaled)
  refine hsum'.trans (le_of_eq ?_)
  dsimp only [Tsum, Csum]
  ring

/-- Young-absorbed estimate for the weight-variation part `J2weight`. -/
theorem abs_J2weight_le_absorb (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    {ε : ℝ} (hε : 0 < ε) :
    |J2weight m pm ex S k|
      ≤ ε * (normL2Sq m (dtErrT m ex S k)
          + normL2Sq m (dtErrCa m ex S k))
        + (slopeEc m pm hyp ex reg *
              (hyp.KeMax + pm.Da / pm.tau * hyp.epsMax)
              * ((m.L + m.dx) * Real.sqrt (2 / m.dx))) ^ 2 / ε := by
  let D := pm.Da / pm.tau * hyp.epsMax
  let c := (m.L + m.dx) * Real.sqrt (2 / m.dx)
  let E := slopeEc m pm hyp ex reg
  let δ := ε / (2 * E * (hyp.KeMax + D))
  have hDmax : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      (le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le)
  have hKpos : 0 < hyp.KeMax := lt_of_lt_of_le hyp.KeMin_pos hyp.KeMin_le
  have hEpos : 0 < E := by dsimp only [E]; unfold slopeEc; positivity
  have hKD : 0 < hyp.KeMax + D := by linarith
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos hε (mul_pos (mul_pos (by norm_num) hEpos) hKD)
  let NT := normL2Sq m (dtErrT m ex S k)
  let NC := normL2Sq m (dtErrCa m ex S k)
  have hT := dx_sum_abs_succ_le_young m (v := dtErrT m ex S k) hδ
  have hC := dx_sum_abs_succ_le_young m (v := dtErrCa m ex S k) hδ
  have hKc : ((m.L + m.dx) * Real.sqrt (2 / m.dx)) ^ 2 / (4 * δ)
      = E * (hyp.KeMax + D) * c ^ 2 / (2 * ε) := by
    dsimp only [δ, c, E]
    field_simp [ne_of_gt hε, ne_of_gt hEpos, ne_of_gt hKD]
    ring
  have hT' : m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
      ≤ δ * NT + E * (hyp.KeMax + D) * c ^ 2 / (2 * ε) := by
    have htmp := hT
    rw [hKc] at htmp
    simpa [NT, c] using htmp
  have hC' : m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)
      ≤ δ * NC + E * (hyp.KeMax + D) * c ^ 2 / (2 * ε) := by
    have htmp := hC
    rw [hKc] at htmp
    simpa [NC, c] using htmp
  have hAT : 0 ≤ 2 * E * hyp.KeMax := by positivity
  have hAC : 0 ≤ 2 * E * D := by positivity
  have hTmul := mul_le_mul_of_nonneg_left hT' hAT
  have hCmul := mul_le_mul_of_nonneg_left hC' hAC
  have hlarge : m.dx * E *
        (hyp.KeMax * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
          + D * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|))
      ≤ (2 * E * hyp.KeMax) * (δ * NT + E * (hyp.KeMax + D) * c ^ 2 / (2 * ε))
        + (2 * E * D) * (δ * NC + E * (hyp.KeMax + D) * c ^ 2 / (2 * ε)) := by
    have hsum := add_le_add hTmul hCmul
    have hEq : (2 * E * hyp.KeMax) *
          (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|))
        + (2 * E * D) *
          (m.dx * (∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|))
        = m.dx * E *
          (hyp.KeMax * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
            + D * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)) := by ring
    rwa [hEq] at hsum
  have hcalc : (2 * E * hyp.KeMax) * (δ * NT + E * (hyp.KeMax + D) * c ^ 2 / (2 * ε))
        + (2 * E * D) * (δ * NC + E * (hyp.KeMax + D) * c ^ 2 / (2 * ε))
      ≤ ε * (NT + NC) + (E * (hyp.KeMax + D) * c) ^ 2 / ε := by
    dsimp only [δ]
    field_simp [ne_of_gt hε, ne_of_gt hEpos, ne_of_gt hKD]
    ring_nf
    have hNT : 0 ≤ NT := normL2Sq_nonneg m _
    have hNC : 0 ≤ NC := normL2Sq_nonneg m _
    nlinarith [mul_nonneg hε.le hNT, mul_nonneg hε.le hNC,
      mul_nonneg hEpos.le hNT, mul_nonneg hEpos.le hNC,
      mul_nonneg hDmax hNT, mul_nonneg hKpos.le hNC,
      mul_nonneg hDmax hε.le, mul_nonneg hKpos.le hε.le]
  have hbase := abs_J2weight_le_sum hyp tb ex S reg hrange hE0 hmain hmainNext
    hcond hdx1 hk hbox
  have hbase' : |J2weight m pm ex S k|
      ≤ m.dx * E *
        (hyp.KeMax * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrT m ex S k j|)
          + D * (2 * ∑ j ∈ Finset.range (m.M + 1), |dtErrCa m ex S k j|)) := by
    simpa [D, E, mul_assoc]
      using abs_J2weight_le_sum hyp tb ex S reg hrange hE0 hmain hmainNext hcond hdx1 hk hbox
  refine hbase'.trans (hlarge.trans (hcalc.trans ?_))
  rfl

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

/-- Time-summed absolute boundary-remainder estimate. -/
theorem sum_J7_abs_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ ∑ k ∈ Finset.range (r + 1), m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                (hres.r1L * |dtErrT m ex S k 0|
                  + hres.r1R * |dtErrT m ex S k m.M|)
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                (hres.r2L * |dtErrCa m ex S k 0|
                  + hres.r2R * |dtErrCa m ex S k m.M|)
            + (hres.r3L * |dtErrW m ex S k 0|
                + hres.r3R * |dtErrW m ex S k m.M|)) := by
  apply Finset.sum_le_sum
  intro k hkrange
  have hk : k < r + 1 := Finset.mem_range.mp hkrange
  have hkr : k ≤ r := by omega
  have hkN : k < m.N := by omega
  exact abs_J7_le hyp ex S k hkN (hbox k hk) hres (ht0 k hkr) (htTe k hkr)

/-- The same estimate multiplied by `Δt`, in the form used after time summation. -/
theorem dt_sum_J7_abs_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    m.dt * (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ m.dt * ∑ k ∈ Finset.range (r + 1), m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))) *
                (hres.r1L * |dtErrT m ex S k 0|
                  + hres.r1R * |dtErrT m ex S k m.M|)
            + (hyp.alphaCaMax / (1 - pm.eps0)) *
                (hres.r2L * |dtErrCa m ex S k 0|
                  + hres.r2R * |dtErrCa m ex S k m.M|)
            + (hres.r3L * |dtErrW m ex S k 0|
                + hres.r3R * |dtErrW m ex S k m.M|)) :=
  mul_le_mul_of_nonneg_left
    (sum_J7_abs_le hyp ex S r hr hres hbox ht0 htTe) (le_of_lt m.dt_pos)

/-- Time sum of the boundary bound written through the macro difference norms. -/
theorem sum_J7_abs_le_sqrt (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te) :
    (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ ∑ k ∈ Finset.range (r + 1), m.dx / 2 *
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
  apply Finset.sum_le_sum
  intro k hkrange
  have hk : k < r + 1 := Finset.mem_range.mp hkrange
  have hkr : k ≤ r := by omega
  have hkN : k < m.N := by omega
  exact abs_J7_le_sqrt hyp ex S k hkN (hbox k hk) hres (ht0 k hkr) (htTe k hkr)

/-- Summed, Young-absorbed boundary estimate `est_J7_sum`. -/
theorem sum_J7_abs_le_absorb (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) (hr : r + 1 ≤ m.N)
    (hres : BoundaryResidualBounds m pm ex)
    (hbox : ∀ k < r + 1, LayerInExpanded m pm hyp S k)
    (ht0 : ∀ k ≤ r, 0 ≤ (k : ℝ) * m.dt)
    (htTe : ∀ k ≤ r, (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ k ∈ Finset.range (r + 1), |J7 m pm ex S k|)
      ≤ ε * ∑ k ∈ Finset.range (r + 1),
          (normL2Sq m (dtErrT m ex S k)
            + normL2Sq m (dtErrCa m ex S k)
            + normL2Sq m (dtErrW m ex S k))
        + ((r + 1 : ℕ) : ℝ) *
          (((m.dx / 2 * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
                * (hres.r1L + hres.r1R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hyp.alphaCaMax / (1 - pm.eps0))
                * (hres.r2L + hres.r2R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hres.r3L + hres.r3R)
                * Real.sqrt (2 / m.dx)) ^ 2) / (4 * ε)) := by
  have hsum := Finset.sum_le_sum (fun k hkrange => by
    have hk : k < r + 1 := Finset.mem_range.mp hkrange
    have hkr : k ≤ r := by omega
    have hkN : k < m.N := by omega
    exact abs_J7_le_absorb hyp ex S k hkN (hbox k hk) hres
      (ht0 k hkr) (htTe k hkr) hε)
  have hleft : (∑ k ∈ Finset.range (r + 1),
      (ε * (normL2Sq m (dtErrT m ex S k)
          + normL2Sq m (dtErrCa m ex S k)
          + normL2Sq m (dtErrW m ex S k))
        + ((m.dx / 2 * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
                * (hres.r1L + hres.r1R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hyp.alphaCaMax / (1 - pm.eps0))
                * (hres.r2L + hres.r2R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hres.r3L + hres.r3R)
                * Real.sqrt (2 / m.dx)) ^ 2) / (4 * ε)))
      = ε * ∑ k ∈ Finset.range (r + 1),
          (normL2Sq m (dtErrT m ex S k)
            + normL2Sq m (dtErrCa m ex S k)
            + normL2Sq m (dtErrW m ex S k))
        + ((r + 1 : ℕ) : ℝ) *
          (((m.dx / 2 * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
                * (hres.r1L + hres.r1R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hyp.alphaCaMax / (1 - pm.eps0))
                * (hres.r2L + hres.r2R) * Real.sqrt (2 / m.dx)) ^ 2
            + (m.dx / 2 * (hres.r3L + hres.r3R)
                * Real.sqrt (2 / m.dx)) ^ 2) / (4 * ε)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [hleft] at hsum

/-- Full four-piece decomposition of the diffusion term `J_2`. -/
theorem J2_full_decomposition (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J2 m pm ex S k
      = J2weight m pm ex S k + J2main m pm ex S k
        + J2robin m pm ex S k + J2corr m pm ex S k := by
  rw [J2_eq_vol_add_bnd, J2vol_eq_weight_add_main, J2bnd_eq_robin_add_corr]
  ring

/-- Combined absorbed bound for the whole diffusivity term `J2`, up to the
energy evaluated with current weights. -/
theorem J2_le_energy_plus_absorb (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S k
        ≤ -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt
          + ε * (normL2Sq m (dtErrT m ex S k)
              + normL2Sq m (dtErrCa m ex S k))
          + C / ε := by
  let Cw := slopeEc m pm hyp ex reg *
      (hyp.KeMax + pm.Da / pm.tau * hyp.epsMax) *
      ((m.L + m.dx) * Real.sqrt (2 / m.dx))
  let Cc := (pm.Da / pm.tau) * (hyp.epsLip / 2)
      * (hyp.alphaCaMax / (1 - pm.eps0))
      * (m.dx * (reg.EW + 1))
      * Real.sqrt (2 / m.dx)
  have hhalf : 0 < ε / 2 := half_pos hε
  have hmainR := J2main_robin_le_energy_of_expanded hyp ex S k hbox hx0 hxL ht0 htTe
  have hw := abs_J2weight_le_absorb hyp tb ex S reg hrange hE0 hmain hmainNext
    hcond hdx1 hk hbox hhalf
  have hc := abs_J2corr_le_absorb hyp tb ex S reg hE0 hmain hmainNext
    hcond hk hbox hhalf
  have hw' : J2weight m pm ex S k
      ≤ (ε / 2) * (normL2Sq m (dtErrT m ex S k)
            + normL2Sq m (dtErrCa m ex S k))
          + Cw ^ 2 / (ε / 2) := le_trans (le_abs_self _) hw
  have hc' : J2corr m pm ex S k
      ≤ (ε / 2) * normL2Sq m (dtErrCa m ex S k) + Cc ^ 2 / (ε / 2) :=
    le_trans (le_abs_self _) hc
  refine ⟨2 * (Cw ^ 2 + Cc ^ 2), by positivity, ?_⟩
  have hdecomp := J2_full_decomposition m pm ex S k
  have hsum := add_le_add (add_le_add hmainR hw') hc'
  have hbound : J2 m pm ex S k
      ≤ -(HmacroNext m pm ex S k - HmacroPrevCur m pm ex S k) / m.dt
        + ((ε / 2) * (normL2Sq m (dtErrT m ex S k)
              + normL2Sq m (dtErrCa m ex S k))
          + Cw ^ 2 / (ε / 2))
        + ((ε / 2) * normL2Sq m (dtErrCa m ex S k) + Cc ^ 2 / (ε / 2)) := by
    rw [hdecomp]
    have h4 := add_le_add (add_le_add hmainR hw') hc'
    simpa only [add_assoc, add_comm, add_left_comm] using h4
  refine hbound.trans ?_
  have hNT : 0 ≤ normL2Sq m (dtErrT m ex S k) := normL2Sq_nonneg m _
  field_simp [ne_of_gt hε]
  ring_nf
  nlinarith [mul_nonneg (sq_nonneg ε) hNT]

/-- Algebraic identity for the weight-difference energy: the previous-layer
energy evaluated with layer-`k+1` weights minus the layer-`k` weighted energy. -/
theorem HmacroPrevCur_sub_HmacroNext (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k
      = (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          ((avg (fun i => muT m pm S (k + 1) i) j * keFace m pm S.W S.Cfp (k + 1) j
                - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
              * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + (avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
                - avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
              * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + (dwFace pm S.W (k + 1) j - dwFace pm S.W k j)
              * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
        + ((muT m pm S (k + 1) 0 - muT m pm S k 0) / (2 * pm.Rt0))
            * (errT ex S (k + 1) 0) ^ 2
        + ((muT m pm S (k + 1) m.M - muT m pm S k m.M)
              / (2 * (pm.Rt1 + 1 / pm.ht)))
            * (errT ex S (k + 1) m.M) ^ 2
        + ((muC m pm S (k + 1) 0 - muC m pm S k 0) / (2 * pm.Rd0))
            * (errCa ex S (k + 1) 0) ^ 2
        + ((muC m pm S (k + 1) m.M - muC m pm S k m.M)
              / (2 * (pm.Rd1 + 1 / pm.hc)))
            * (errCa ex S (k + 1) m.M) ^ 2 := by
  unfold HmacroPrevCur HmacroVolPrevCur HmacroBndPrevCur
  rw [HmacroNext_eq_vol_add_bnd]
  unfold HmacroVolNext HmacroBndNext
  have hv : (m.dx / 2) *
        (∑ j ∈ Finset.range m.M,
          (avg (fun i => muT m pm S (k + 1) i) j * keFace m pm S.W S.Cfp (k + 1) j
              * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
              * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + dwFace pm S.W (k + 1) j
              * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
      - (m.dx / 2) *
        (∑ j ∈ Finset.range m.M,
          (avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
              * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + avg (fun i => muC m pm S k i) j * Dface pm S.W k j
              * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + dwFace pm S.W k j
              * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2))
      = (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          ((avg (fun i => muT m pm S (k + 1) i) j * keFace m pm S.W S.Cfp (k + 1) j
                - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
              * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
            + (avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
                - avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
              * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
            + (dwFace pm S.W (k + 1) j - dwFace pm S.W k j)
              * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  linear_combination hv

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

/-- Boundary part of the weight-difference energy. -/
theorem HmacroBndPrevCur_sub_HmacroBndNext (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k
      = ((muT m pm S (k + 1) 0 - muT m pm S k 0) / (2 * pm.Rt0))
            * (errT ex S (k + 1) 0) ^ 2
        + ((muT m pm S (k + 1) m.M - muT m pm S k m.M)
              / (2 * (pm.Rt1 + 1 / pm.ht)))
            * (errT ex S (k + 1) m.M) ^ 2
        + ((muC m pm S (k + 1) 0 - muC m pm S k 0) / (2 * pm.Rd0))
            * (errCa ex S (k + 1) 0) ^ 2
        + ((muC m pm S (k + 1) m.M - muC m pm S k m.M)
              / (2 * (pm.Rd1 + 1 / pm.hc)))
            * (errCa ex S (k + 1) m.M) ^ 2 := by
  unfold HmacroBndPrevCur HmacroBndNext
  ring

/-- Absolute difference of two weighted boundary squares. -/
theorem abs_weighted_square_difference (w1 w0 a den : ℝ) (hden : 0 < den) :
    |w1 / den * a ^ 2 - w0 / den * a ^ 2|
      = |w1 - w0| / den * a ^ 2 := by
  have hEq : w1 / den * a ^ 2 - w0 / den * a ^ 2
      = (w1 - w0) / den * a ^ 2 := by ring
  rw [hEq, abs_mul, abs_div, abs_of_pos hden, abs_of_nonneg (sq_nonneg a)]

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

theorem abs_muT_time_step_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : 0 ≤ (j : ℝ) * m.dx) (hxL : (j : ℝ) * m.dx ≤ m.L) :
    |muT m pm S (k + 1) j - muT m pm S k j|
      ≤ muTTimeBound hyp ex S reg k j := by
  simpa [muTTimeBound] using abs_muT_time_step_le hyp ex S reg hk hj hbox0 hbox1 hx0 hxL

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

/-- Summed `muTTimeBound` is bounded by data constants and `mainRHS`. -/
theorem sum_muTTimeBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1)) :
    (m.dx / 2) *
        (∑ j ∈ Finset.range m.M,
          (muTTimeBound hyp ex S reg n j
            + muTTimeBound hyp ex S reg n (j + 1)) / 2)
      ≤
        m.dt * ((m.dx / 2) * (m.M : ℝ)
            * (hyp.Cg3 * (reg.ETt + reg.ECat)
                  / (hyp.lamMin * (1 - pm.eps0))
                + hyp.alphaTMax *
                    ((1 + hyp.epsMax) * hyp.lamLip
                      + hyp.lamMax * hyp.epsLip * reg.EWt)
                    / (hyp.lamMin * (1 - pm.eps0)) ^ 2
                + 2 * (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
                + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
                    / (hyp.lamMin * (1 - pm.eps0)) ^ 2))
          + 2 * mainRHS m E0 *
              (2 * (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
                + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
                    / (hyp.lamMin * (1 - pm.eps0)) ^ 2) := by
  let DT := hyp.lamMin * (1 - pm.eps0)
  let c0 := hyp.Cg3 * (reg.ETt + reg.ECat) / DT
    + hyp.alphaTMax *
        ((1 + hyp.epsMax) * hyp.lamLip
          + hyp.lamMax * hyp.epsLip * reg.EWt) / DT ^ 2
  let c1 := hyp.Cg3 / DT
  let c2 := hyp.Cg3 / DT
  let c3 := hyp.alphaTMax * hyp.lamMax * hyp.epsLip / DT ^ 2
  have hDT : 0 < DT := mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
  have hc1 : 0 ≤ c1 := div_nonneg hyp.Cg3_nonneg (le_of_lt hDT)
  have hc2 : 0 ≤ c2 := div_nonneg hyp.Cg3_nonneg (le_of_lt hDT)
  have hc3 : 0 ≤ c3 := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg
        (le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le)
        (le_trans (le_of_lt hyp.lamMin_pos) hyp.lamMin_le))
        hyp.epsLip_nonneg
    · positivity
  have hdecomp : ∀ i, muTTimeBound hyp ex S reg n i
      = m.dt * (c0 + c1 * |dtErrT m ex S n i|
          + c2 * |dtErrCa m ex S n i| + c3 * |dtErrW m ex S n i|) := by
    intro i
    rw [muTTimeBound_eq_dt_affine hyp ex S reg n i]
  have hsumEq : (∑ j ∈ Finset.range m.M,
        (muTTimeBound hyp ex S reg n j
          + muTTimeBound hyp ex S reg n (j + 1)) / 2)
      = m.dt * (∑ j ∈ Finset.range m.M,
        ((c0 + c1 * |dtErrT m ex S n j| + c2 * |dtErrCa m ex S n j|
            + c3 * |dtErrW m ex S n j|)
          + (c0 + c1 * |dtErrT m ex S n (j + 1)|
            + c2 * |dtErrCa m ex S n (j + 1)|
            + c3 * |dtErrW m ex S n (j + 1)|)) / 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hdecomp j, hdecomp (j + 1)]
    ring
  rw [hsumEq]
  have havg := sum_avg_affine_abs_le c0 c1 c2 c3 hc1 hc2 hc3
    (dtErrT m ex S n) (dtErrCa m ex S n) (dtErrW m ex S n) m.M
  have hscalar : 0 ≤ m.dt * (m.dx / 2) :=
    mul_nonneg (le_of_lt m.dt_pos) (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left havg hscalar
  have hnormT := dx_sum_sq_le_two_norm m (dtErrT m ex S n)
  have hnormC := dx_sum_sq_le_two_norm m (dtErrCa m ex S n)
  have hnormW := dx_sum_sq_le_two_norm m (dtErrW m ex S n)
  have hdtT := MainH1Bound_dt_normL2Sq_dtErrT_le ex S h
  have hdtC := MainH1Bound_dt_normL2Sq_dtErrCa_le ex S h
  have hdtW := MainH1Bound_dt_normL2Sq_dtErrW_le ex S h
  have hR1 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrT m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormT (le_of_lt m.dt_pos)
    linarith
  have hR2 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrCa m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormC (le_of_lt m.dt_pos)
    linarith
  have hR3 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrW m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormW (le_of_lt m.dt_pos)
    linarith
  have hfin : m.dx / 2 *
        (m.dt * (∑ j ∈ Finset.range m.M,
          ((c0 + c1 * |dtErrT m ex S n j| + c2 * |dtErrCa m ex S n j|
              + c3 * |dtErrW m ex S n j|)
            + (c0 + c1 * |dtErrT m ex S n (j + 1)|
              + c2 * |dtErrCa m ex S n (j + 1)|
              + c3 * |dtErrW m ex S n (j + 1)|)) / 2))
      ≤ m.dt * ((m.dx / 2) * (m.M : ℝ) * (c0 + c1 + c2 + c3))
        + 2 * mainRHS m E0 * (c1 + c2 + c3) := by
    have h := hmul
    have h1 := mul_le_mul_of_nonneg_left hR1 hc1
    have h2 := mul_le_mul_of_nonneg_left hR2 hc2
    have h3 := mul_le_mul_of_nonneg_left hR3 hc3
    nlinarith
  have hconst : 2 * mainRHS m E0 * (c1 + c2 + c3)
      = 2 * mainRHS m E0 *
          (2 * (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
            + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
                / (hyp.lamMin * (1 - pm.eps0)) ^ 2) := by
    dsimp only [c1, c2, c3, DT]
    ring
  have hc0 : c0 = hyp.Cg3 * (reg.ETt + reg.ECat)
        / (hyp.lamMin * (1 - pm.eps0))
      + hyp.alphaTMax *
          ((1 + hyp.epsMax) * hyp.lamLip
            + hyp.lamMax * hyp.epsLip * reg.EWt)
          / (hyp.lamMin * (1 - pm.eps0)) ^ 2 := rfl
  have hcoef : c0 + c1 + c2 + c3
      = hyp.Cg3 * (reg.ETt + reg.ECat)
            / (hyp.lamMin * (1 - pm.eps0))
          + hyp.alphaTMax *
              ((1 + hyp.epsMax) * hyp.lamLip
                + hyp.lamMax * hyp.epsLip * reg.EWt)
              / (hyp.lamMin * (1 - pm.eps0)) ^ 2
          + 2 * (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
          + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
              / (hyp.lamMin * (1 - pm.eps0)) ^ 2 := by
    dsimp only [c0, c1, c2, c3, DT]
    ring
  simpa [hconst, hcoef] using hfin

theorem abs_muC_time_step_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |muC m pm S (k + 1) j - muC m pm S k j|
      ≤ muCTimeBound hyp ex S reg k j := by
  simpa [muCTimeBound] using abs_muC_time_step_le hyp ex S reg hk hj hbox0 hbox1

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

/-- Summed `muCTimeBound` is bounded by data constants and `mainRHS`. -/
theorem sum_muCTimeBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1)) :
    (m.dx / 2) *
        (∑ j ∈ Finset.range m.M,
          (muCTimeBound hyp ex S reg n j
            + muCTimeBound hyp ex S reg n (j + 1)) / 2)
      ≤
        m.dt * ((m.dx / 2) * (m.M : ℝ)
            * (hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
              + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2
              + 2 * (hyp.Cg3 / (1 - pm.eps0))
              + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2))
          + 2 * mainRHS m E0 *
              (2 * (hyp.Cg3 / (1 - pm.eps0))
                + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2) := by
  let DC := 1 - pm.eps0
  let c0 := hyp.Cg3 * (reg.ETt + reg.ECat) / DC
    + hyp.alphaCaMax * hyp.epsLip * reg.EWt / DC ^ 2
  let c1 := hyp.Cg3 / DC
  let c2 := hyp.Cg3 / DC
  let c3 := hyp.alphaCaMax * hyp.epsLip / DC ^ 2
  have hDC : 0 < DC := sub_pos.mpr hyp.eps0_lt_one
  have hc1 : 0 ≤ c1 := div_nonneg hyp.Cg3_nonneg (le_of_lt hDC)
  have hc2 : 0 ≤ c2 := div_nonneg hyp.Cg3_nonneg (le_of_lt hDC)
  have hc3 : 0 ≤ c3 := by
    apply div_nonneg
    · exact mul_nonneg
        (le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le)
        hyp.epsLip_nonneg
    · positivity
  have hdecomp : ∀ i, muCTimeBound hyp ex S reg n i
      = m.dt * (c0 + c1 * |dtErrT m ex S n i|
          + c2 * |dtErrCa m ex S n i| + c3 * |dtErrW m ex S n i|) := by
    intro i
    rw [muCTimeBound_eq_dt_affine hyp ex S reg n i]
  have hsumEq : (∑ j ∈ Finset.range m.M,
        (muCTimeBound hyp ex S reg n j
          + muCTimeBound hyp ex S reg n (j + 1)) / 2)
      = m.dt * (∑ j ∈ Finset.range m.M,
        ((c0 + c1 * |dtErrT m ex S n j| + c2 * |dtErrCa m ex S n j|
            + c3 * |dtErrW m ex S n j|)
          + (c0 + c1 * |dtErrT m ex S n (j + 1)|
            + c2 * |dtErrCa m ex S n (j + 1)|
            + c3 * |dtErrW m ex S n (j + 1)|)) / 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hdecomp j, hdecomp (j + 1)]
    ring
  rw [hsumEq]
  have havg := sum_avg_affine_abs_le c0 c1 c2 c3 hc1 hc2 hc3
    (dtErrT m ex S n) (dtErrCa m ex S n) (dtErrW m ex S n) m.M
  have hscalar : 0 ≤ m.dt * (m.dx / 2) :=
    mul_nonneg (le_of_lt m.dt_pos) (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left havg hscalar
  have hnormT := dx_sum_sq_le_two_norm m (dtErrT m ex S n)
  have hnormC := dx_sum_sq_le_two_norm m (dtErrCa m ex S n)
  have hnormW := dx_sum_sq_le_two_norm m (dtErrW m ex S n)
  have hdtT := MainH1Bound_dt_normL2Sq_dtErrT_le ex S h
  have hdtC := MainH1Bound_dt_normL2Sq_dtErrCa_le ex S h
  have hdtW := MainH1Bound_dt_normL2Sq_dtErrW_le ex S h
  have hR1 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrT m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormT (le_of_lt m.dt_pos)
    linarith
  have hR2 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrCa m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormC (le_of_lt m.dt_pos)
    linarith
  have hR3 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrW m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormW (le_of_lt m.dt_pos)
    linarith
  have hfin : m.dx / 2 *
        (m.dt * (∑ j ∈ Finset.range m.M,
          ((c0 + c1 * |dtErrT m ex S n j| + c2 * |dtErrCa m ex S n j|
              + c3 * |dtErrW m ex S n j|)
            + (c0 + c1 * |dtErrT m ex S n (j + 1)|
              + c2 * |dtErrCa m ex S n (j + 1)|
              + c3 * |dtErrW m ex S n (j + 1)|)) / 2))
      ≤ m.dt * ((m.dx / 2) * (m.M : ℝ) * (c0 + c1 + c2 + c3))
        + 2 * mainRHS m E0 * (c1 + c2 + c3) := by
    have h1 := mul_le_mul_of_nonneg_left hR1 hc1
    have h2 := mul_le_mul_of_nonneg_left hR2 hc2
    have h3 := mul_le_mul_of_nonneg_left hR3 hc3
    nlinarith
  have hconst : 2 * mainRHS m E0 * (c1 + c2 + c3)
      = 2 * mainRHS m E0 *
          (2 * (hyp.Cg3 / (1 - pm.eps0))
            + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2) := by
    dsimp only [c1, c2, c3, DC]
    ring
  have hcoef : c0 + c1 + c2 + c3
      = hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2
        + 2 * (hyp.Cg3 / (1 - pm.eps0))
        + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2 := by
    dsimp only [c0, c1, c2, c3, DC]
    ring
  simpa [hconst, hcoef] using hfin

/-- Boundary weight-difference energy bounded by the explicit temporal weight
increments. -/
theorem abs_HmacroBnd_diff_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L) :
    |HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k|
      ≤ muTTimeBound hyp ex S reg k 0 / (2 * pm.Rt0)
            * (errT ex S (k + 1) 0) ^ 2
        + muTTimeBound hyp ex S reg k m.M
            / (2 * (pm.Rt1 + 1 / pm.ht))
            * (errT ex S (k + 1) m.M) ^ 2
        + muCTimeBound hyp ex S reg k 0 / (2 * pm.Rd0)
            * (errCa ex S (k + 1) 0) ^ 2
        + muCTimeBound hyp ex S reg k m.M
            / (2 * (pm.Rd1 + 1 / pm.hc))
            * (errCa ex S (k + 1) m.M) ^ 2 := by
  rw [HmacroBndPrevCur_sub_HmacroBndNext]
  let t0 := (muT m pm S (k + 1) 0 - muT m pm S k 0) / (2 * pm.Rt0)
      * (errT ex S (k + 1) 0) ^ 2
  let t1 := (muT m pm S (k + 1) m.M - muT m pm S k m.M)
      / (2 * (pm.Rt1 + 1 / pm.ht))
      * (errT ex S (k + 1) m.M) ^ 2
  let t2 := (muC m pm S (k + 1) 0 - muC m pm S k 0) / (2 * pm.Rd0)
      * (errCa ex S (k + 1) 0) ^ 2
  let t3 := (muC m pm S (k + 1) m.M - muC m pm S k m.M)
      / (2 * (pm.Rd1 + 1 / pm.hc))
      * (errCa ex S (k + 1) m.M) ^ 2
  change |((t0 + t1) + t2) + t3| ≤ _
  have htri : |((t0 + t1) + t2) + t3| ≤ |t0| + |t1| + |t2| + |t3| := by
    calc |((t0 + t1) + t2) + t3|
        ≤ |(t0 + t1) + t2| + |t3| := abs_add_le _ _
      _ ≤ |t0 + t1| + |t2| + |t3| := by
        have := abs_add_le (t0 + t1) t2
        linarith
      _ ≤ |t0| + |t1| + |t2| + |t3| := by
        have := abs_add_le t0 t1
        linarith
  refine htri.trans ?_
  have hden0 : 0 < 2 * pm.Rt0 := mul_pos (by norm_num) hyp.Rt0_pos
  have hRtR : 0 < pm.Rt1 + 1 / pm.ht :=
    add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos)
  have hRdR : 0 < pm.Rd1 + 1 / pm.hc :=
    add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos)
  have hdenM : 0 < 2 * (pm.Rt1 + 1 / pm.ht) := mul_pos (by norm_num) hRtR
  have hdenC0 : 0 < 2 * pm.Rd0 := mul_pos (by norm_num) hyp.Rd0_pos
  have hdenCM : 0 < 2 * (pm.Rd1 + 1 / pm.hc) := mul_pos (by norm_num) hRdR
  have hMem : m.M ≤ m.M := le_rfl
  have hBM0 := abs_muT_time_step_le_bound hyp ex S reg hk (j := 0) (Nat.zero_le _) hbox0 hbox1
    (hx0 0 (Nat.zero_le _)) (hxL 0 (Nat.zero_le _))
  have hBMM := abs_muT_time_step_le_bound hyp ex S reg hk (j := m.M) (le_rfl) hbox0 hbox1
    (hx0 m.M le_rfl) (hxL m.M le_rfl)
  have hBC0 := abs_muC_time_step_le_bound hyp ex S reg hk (j := 0) (Nat.zero_le _) hbox0 hbox1
  have hBCM := abs_muC_time_step_le_bound hyp ex S reg hk (j := m.M) le_rfl hbox0 hbox1
  have hAbs0 : |t0| = |muT m pm S (k + 1) 0 - muT m pm S k 0|
      / (2 * pm.Rt0) * (errT ex S (k + 1) 0) ^ 2 := by
    dsimp only [t0]
    rw [abs_mul, abs_div, abs_of_pos hden0,
      abs_of_nonneg (sq_nonneg (errT ex S (k + 1) 0))]
  have hAbs1 : |t1| = |muT m pm S (k + 1) m.M - muT m pm S k m.M|
      / (2 * (pm.Rt1 + 1 / pm.ht)) * (errT ex S (k + 1) m.M) ^ 2 := by
    dsimp only [t1]
    rw [abs_mul, abs_div, abs_of_pos hdenM,
      abs_of_nonneg (sq_nonneg (errT ex S (k + 1) m.M))]
  have hAbs2 : |t2| = |muC m pm S (k + 1) 0 - muC m pm S k 0|
      / (2 * pm.Rd0) * (errCa ex S (k + 1) 0) ^ 2 := by
    dsimp only [t2]
    rw [abs_mul, abs_div, abs_of_pos hdenC0,
      abs_of_nonneg (sq_nonneg (errCa ex S (k + 1) 0))]
  have hAbs3 : |t3| = |muC m pm S (k + 1) m.M - muC m pm S k m.M|
      / (2 * (pm.Rd1 + 1 / pm.hc)) * (errCa ex S (k + 1) m.M) ^ 2 := by
    dsimp only [t3]
    rw [abs_mul, abs_div, abs_of_pos hdenCM,
      abs_of_nonneg (sq_nonneg (errCa ex S (k + 1) m.M))]
  rw [hAbs0, hAbs1, hAbs2, hAbs3]
  have hs0 := div_le_div_of_nonneg_right hBM0 hden0.le
  have hs1 := div_le_div_of_nonneg_right hBMM hdenM.le
  have hs2 := div_le_div_of_nonneg_right hBC0 hdenC0.le
  have hs3 := div_le_div_of_nonneg_right hBCM hdenCM.le
  have hsq0 : 0 ≤ (errT ex S (k + 1) 0) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (errT ex S (k + 1) m.M) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (errCa ex S (k + 1) 0) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (errCa ex S (k + 1) m.M) ^ 2 := sq_nonneg _
  have hm0 := mul_le_mul_of_nonneg_right hs0 hsq0
  have hm1 := mul_le_mul_of_nonneg_right hs1 hsq1
  have hm2 := mul_le_mul_of_nonneg_right hs2 hsq2
  have hm3 := mul_le_mul_of_nonneg_right hs3 hsq3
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

theorem abs_Dface_time_step_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |Dface pm S.W (k + 1) j - Dface pm S.W k j|
      ≤ dFaceTimeBound hyp ex S reg k j := by
  simpa [dFaceTimeBound] using abs_Dface_time_step_le hyp ex S reg hk hj hbox0 hbox1

theorem abs_dwFace_time_step_le_bound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N) {j : ℕ} (hj : j < m.M)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1)) :
    |dwFace pm S.W (k + 1) j - dwFace pm S.W k j|
      ≤ dwFaceTimeBound hyp ex S reg k j := by
  simpa [dwFaceTimeBound] using abs_dwFace_time_step_le hyp ex S reg hk hj hbox0 hbox1

/-- Summed liquid-diffusivity coefficient time bound is linear in a constant
depending only on the data and `mainRHS`. -/
theorem sum_dwFaceTimeBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1)) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M, dwFaceTimeBound hyp ex S reg n j
      ≤ hyp.DwLip *
          (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
            + 2 * mainRHS m E0) := by
  have havg := sum_abs_avg_le (fun i => |dtErrW m ex S n i|) m.M
  have havg' : (∑ j ∈ Finset.range m.M,
        (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
      ≤ (m.M : ℝ) + 2 * ∑ i ∈ Finset.range (m.M + 1),
          (dtErrW m ex S n i) ^ 2 := by
    simpa [abs_abs] using havg
  have hsum : (∑ j ∈ Finset.range m.M, dwFaceTimeBound hyp ex S reg n j)
      = hyp.DwLip * m.dt *
          ((m.M : ℝ) * reg.EWt
            + ∑ j ∈ Finset.range m.M,
                (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2) := by
    unfold dwFaceTimeBound
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hinner : (m.M : ℝ) * reg.EWt
        + ∑ j ∈ Finset.range m.M,
            (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2
      ≤ (m.M : ℝ) * (reg.EWt + 1)
        + 2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ hyp.DwLip * m.dt :=
    mul_nonneg hyp.DwLip_nonneg (le_of_lt m.dt_pos)
  have hstep := mul_le_mul_of_nonneg_left hinner hnonneg
  have hdx : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hds := mul_le_mul_of_nonneg_left hstep hdx
  have hnorm := dx_sum_sq_le_two_norm m (dtErrW m ex S n)
  have hnormT := normL2Sq_dtErrW_le_Tdiss m ex S n
  have hdtT := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hR : m.dt * normL2Sq m (dtErrW m ex S n) ≤ mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnormT (le_of_lt m.dt_pos)
    linarith
  have hdxnorm : m.dt * ((m.dx / 2)
        * (2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2))
      ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hnorm (le_of_lt m.dt_pos)
    nlinarith
  have hfinal : m.dx / 2 *
        (hyp.DwLip * m.dt *
          ((m.M : ℝ) * (reg.EWt + 1)
            + 2 * ∑ i ∈ Finset.range (m.M + 1),
                (dtErrW m ex S n i) ^ 2)) ≤
      hyp.DwLip *
          (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
            + 2 * mainRHS m E0) := by
    have h := mul_le_mul_of_nonneg_left hdxnorm hyp.DwLip_nonneg
    nlinarith
  exact hds.trans (by simpa [mul_assoc] using hfinal)

/-- Generic summed two-point time-increment bound for a nonnegative scalar
coefficient. -/
theorem sum_avg_coeff_bound (m : MeshSpec) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1))
    (c : ℝ) (hc : 0 ≤ c) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        c * m.dt * (reg.EWt
          + (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
      ≤ c * (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
          + 2 * mainRHS m E0) := by
  have havg := sum_abs_avg_le (fun i => |dtErrW m ex S n i|) m.M
  have havg' : (∑ j ∈ Finset.range m.M,
        (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
      ≤ (m.M : ℝ) + 2 * ∑ i ∈ Finset.range (m.M + 1),
          (dtErrW m ex S n i) ^ 2 := by
    simpa [abs_abs] using havg
  have hsum : (∑ j ∈ Finset.range m.M,
        c * m.dt * (reg.EWt
          + (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2))
      = c * m.dt *
          ((m.M : ℝ) * reg.EWt
            + ∑ j ∈ Finset.range m.M,
                (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hinner : (m.M : ℝ) * reg.EWt
        + ∑ j ∈ Finset.range m.M,
            (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2
      ≤ (m.M : ℝ) * (reg.EWt + 1)
        + 2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ c * m.dt := mul_nonneg hc (le_of_lt m.dt_pos)
  have hstep := mul_le_mul_of_nonneg_left hinner hnonneg
  have hdx : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hds := mul_le_mul_of_nonneg_left hstep hdx
  have hnorm := dx_sum_sq_le_two_norm m (dtErrW m ex S n)
  have hnormT := normL2Sq_dtErrW_le_Tdiss m ex S n
  have hdtT := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hdxnorm : m.dt * ((m.dx / 2)
        * (2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2))
      ≤ 2 * mainRHS m E0 := by
    have h1 := mul_le_mul_of_nonneg_left hnorm (le_of_lt m.dt_pos)
    have h2 := mul_le_mul_of_nonneg_left hnormT (le_of_lt m.dt_pos)
    nlinarith
  have hfinal : m.dx / 2 *
        (c * m.dt *
          ((m.M : ℝ) * (reg.EWt + 1)
            + 2 * ∑ i ∈ Finset.range (m.M + 1),
                (dtErrW m ex S n i) ^ 2)) ≤
      c * (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
            + 2 * mainRHS m E0) := by
    have h := mul_le_mul_of_nonneg_left hdxnorm hc
    nlinarith
  exact hds.trans (by simpa [mul_assoc] using hfinal)

theorem sum_dFaceTimeBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1)) :
    (m.dx / 2) * ∑ j ∈ Finset.range m.M, dFaceTimeBound hyp ex S reg n j
      ≤ (pm.Da / pm.tau) * hyp.epsLip *
          (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
            + 2 * mainRHS m E0) := by
  have hc : 0 ≤ (pm.Da / pm.tau) * hyp.epsLip :=
    mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
      hyp.epsLip_nonneg
  have := sum_avg_coeff_bound m ex S reg h ((pm.Da / pm.tau) * hyp.epsLip) hc
  simpa [dFaceTimeBound, mul_assoc] using this

/-- Summed effective-conductivity time bound. -/
theorem sum_keTimeBound_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1)) :
    (m.dx / 2) *
        (∑ j ∈ Finset.range m.M,
          (keTimeBound hyp ex S reg n j
            + keTimeBound hyp ex S reg n (j + 1)) / 2)
      ≤ hyp.KeLip *
          (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1)
              + m.dx * (m.M + 1 : ℝ) * (reg.ECradt + 1))
            + 4 * mainRHS m E0) := by
  let R : ℕ → ℝ := fun i => keRadialBound m ex S reg n i
  have hR : ∀ i, 0 ≤ R i := fun i => keRadialBound_nonneg m ex S reg n i
  have hpoint : ∀ i, keTimeBound hyp ex S reg n i
      = hyp.KeLip * m.dt *
          (reg.EWt + |dtErrW m ex S n i| + R i) := by
    intro i
    unfold keTimeBound
    dsimp only [R]
    rw [keRadial_eq_sum m ex S reg n i]
  have hsumEq : (∑ j ∈ Finset.range m.M,
        (keTimeBound hyp ex S reg n j
          + keTimeBound hyp ex S reg n (j + 1)) / 2)
      = hyp.KeLip * m.dt *
          ((m.M : ℝ) * reg.EWt
            + (∑ j ∈ Finset.range m.M,
                (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
            + ∑ j ∈ Finset.range m.M, (R j + R (j + 1)) / 2) := by
    have hpt : ∀ j ∈ Finset.range m.M,
        (keTimeBound hyp ex S reg n j
            + keTimeBound hyp ex S reg n (j + 1)) / 2
          = hyp.KeLip * m.dt *
            (reg.EWt
              + (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2
              + (R j + R (j + 1)) / 2) := by
      intro j hj
      rw [hpoint j, hpoint (j + 1)]
      ring
    rw [Finset.sum_congr rfl hpt]
    rw [← Finset.mul_sum]
    congr 1
    have hpt2 : ∀ j ∈ Finset.range m.M,
        reg.EWt
          + (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2
          + (R j + R (j + 1)) / 2
        = reg.EWt
          + ((|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2
            + (R j + R (j + 1)) / 2) := by
      intro j hj
      ring
    rw [Finset.sum_congr rfl hpt2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsumEq]
  have hWavg := sum_abs_avg_le (fun i => |dtErrW m ex S n i|) m.M
  have hWavg' : (∑ j ∈ Finset.range m.M,
        (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
      ≤ (m.M : ℝ) + 2 * ∑ i ∈ Finset.range (m.M + 1),
          (dtErrW m ex S n i) ^ 2 := by
    simpa [abs_abs] using hWavg
  have hRavg := sum_avg_nonneg_le_two_sum R hR m.M
  have hRsum := sum_keRadialBound_le m ex S reg n
  change (∑ i ∈ Finset.range (m.M + 1), R i) ≤ _ at hRsum
  have h2R := mul_le_mul_of_nonneg_left hRsum (by norm_num : (0 : ℝ) ≤ 2)
  have hmain := MainH1Bound_dt_tdiss_le_mainRHS ex S h
  have hdtW := MainH1Bound_dt_normL2Sq_dtErrW_le ex S h
  have hRad := MainH1Bound_dt_normXRSq_dtErrEta_le ex S h
  have hWnorm := dx_sum_sq_le_two_norm m (dtErrW m ex S n)
  have hdtW2 : m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
      (dtErrW m ex S n i) ^ 2) ≤ 2 * mainRHS m E0 := by
    have := mul_le_mul_of_nonneg_left hWnorm (le_of_lt m.dt_pos)
    linarith
  have hRad2 : m.dt * ((4 / m.Rf ^ 2)
        * normXRSq m (fun j => dtErrEta m ex S n j))
      ≤ 2 * mainRHS m E0 := by
    have h := mul_le_mul_of_nonneg_left hRad (by positivity : 0 ≤ 4 / m.Rf ^ 2)
    have hright : (4 / m.Rf ^ 2) * ((m.Rf ^ 2 / 2) * mainRHS m E0)
        = 2 * mainRHS m E0 := by
      field_simp [ne_of_gt m.hRf]
      ring
    calc m.dt * ((4 / m.Rf ^ 2)
          * normXRSq m (fun j => dtErrEta m ex S n j))
        = (4 / m.Rf ^ 2) * (m.dt
            * normXRSq m (fun j => dtErrEta m ex S n j)) := by ring
      _ ≤ (4 / m.Rf ^ 2) * ((m.Rf ^ 2 / 2) * mainRHS m E0) := h
      _ = 2 * mainRHS m E0 := hright
  have hbracket : (m.M : ℝ) * reg.EWt
        + (∑ j ∈ Finset.range m.M,
            (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
        + ∑ j ∈ Finset.range m.M, (R j + R (j + 1)) / 2
      ≤ (m.M : ℝ) * (reg.EWt + 1)
        + 2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2
        + 2 * ∑ i ∈ Finset.range (m.M + 1), R i := by
    linarith
  have hsubst : (∑ i ∈ Finset.range (m.M + 1), R i)
      ≤ (m.M + 1 : ℝ) * (reg.ECradt + 1)
        + (4 / (m.dx * m.Rf ^ 2))
            * normXRSq m (fun j => dtErrEta m ex S n j) := by
    simpa [R] using hRsum
  have hbracket2 : (m.M : ℝ) * reg.EWt
        + (∑ j ∈ Finset.range m.M,
            (|dtErrW m ex S n j| + |dtErrW m ex S n (j + 1)|) / 2)
        + ∑ j ∈ Finset.range m.M, (R j + R (j + 1)) / 2
      ≤ (m.M : ℝ) * (reg.EWt + 1)
        + 2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2
        + 2 * ((m.M + 1 : ℝ) * (reg.ECradt + 1)
          + (4 / (m.dx * m.Rf ^ 2))
            * normXRSq m (fun j => dtErrEta m ex S n j)) := by
    nlinarith [hbracket, h2R]
  have hscalar : 0 ≤ hyp.KeLip * m.dt :=
    mul_nonneg hyp.KeLip_nonneg (le_of_lt m.dt_pos)
  have hdx : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  have hmainstep := mul_le_mul_of_nonneg_left hbracket2 hscalar
  have hdxstep := mul_le_mul_of_nonneg_left hmainstep hdx
  have hdxrad : m.dx / 2 * (hyp.KeLip * m.dt *
        (2 * ((m.M + 1 : ℝ) * (reg.ECradt + 1)
          + (4 / (m.dx * m.Rf ^ 2))
            * normXRSq m (fun j => dtErrEta m ex S n j))))
      ≤ hyp.KeLip * (m.dt * (m.dx * (m.M + 1 : ℝ) * (reg.ECradt + 1))
        + 2 * mainRHS m E0) := by
    have hscale : hyp.KeLip * (m.dt *
        ((m.dx / 2) * (2 * ((m.M + 1 : ℝ) * (reg.ECradt + 1)
          + (4 / (m.dx * m.Rf ^ 2))
            * normXRSq m (fun j => dtErrEta m ex S n j)))))
        = hyp.KeLip * (m.dt * (m.dx * (m.M + 1 : ℝ) * (reg.ECradt + 1)))
          + hyp.KeLip * (m.dt * ((4 / m.Rf ^ 2)
            * normXRSq m (fun j => dtErrEta m ex S n j))) := by
      field_simp [ne_of_gt m.dx_pos]
    have hhalf := mul_le_mul_of_nonneg_left hRad2 hyp.KeLip_nonneg
    nlinarith
  have hWpart : m.dx / 2 * (hyp.KeLip * m.dt *
        (2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2))
      ≤ hyp.KeLip * (2 * mainRHS m E0) := by
    have h := mul_le_mul_of_nonneg_left hdtW2 hyp.KeLip_nonneg
    have hWpart' : m.dx / 2 * (hyp.KeLip * m.dt *
          (2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2))
        = hyp.KeLip * (m.dt * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            (dtErrW m ex S n i) ^ 2)) := by ring
    rw [hWpart']; nlinarith
  have hfinal : m.dx / 2 * (hyp.KeLip * m.dt *
        ((m.M : ℝ) * (reg.EWt + 1)
          + 2 * ∑ i ∈ Finset.range (m.M + 1), (dtErrW m ex S n i) ^ 2
          + 2 * ((m.M + 1 : ℝ) * (reg.ECradt + 1)
            + (4 / (m.dx * m.Rf ^ 2))
              * normXRSq m (fun j => dtErrEta m ex S n j))))
      ≤ hyp.KeLip *
          (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1)
              + m.dx * (m.M + 1 : ℝ) * (reg.ECradt + 1))
            + 4 * mainRHS m E0) := by
    have hconstant : m.dx / 2 * (hyp.KeLip * m.dt *
          ((m.M : ℝ) * (reg.EWt + 1)
            + 2 * ((m.M + 1 : ℝ) * (reg.ECradt + 1))))
        = hyp.KeLip * (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1)
            + m.dx * (m.M + 1 : ℝ) * (reg.ECradt + 1))) := by ring
    nlinarith [hWpart, hdxrad]
  exact hdxstep.trans (by simpa [mul_add, mul_assoc, add_assoc] using hfinal)

/-- Named coarse right side of the summed `muTTimeBound` estimate. -/
noncomputable def muTTimeSumCoarse (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex)
    (E0 : ℝ) : ℝ :=
  m.dt * ((m.dx / 2) * (m.M : ℝ)
      * (hyp.Cg3 * (reg.ETt + reg.ECat) / (hyp.lamMin * (1 - pm.eps0))
        + hyp.alphaTMax *
            ((1 + hyp.epsMax) * hyp.lamLip
              + hyp.lamMax * hyp.epsLip * reg.EWt)
            / (hyp.lamMin * (1 - pm.eps0)) ^ 2
        + 2 * (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
        + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
            / (hyp.lamMin * (1 - pm.eps0)) ^ 2))
    + 2 * mainRHS m E0 *
        (2 * (hyp.Cg3 / (hyp.lamMin * (1 - pm.eps0)))
          + hyp.alphaTMax * hyp.lamMax * hyp.epsLip
              / (hyp.lamMin * (1 - pm.eps0)) ^ 2)

noncomputable def muCTimeSumCoarse (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex)
    (E0 : ℝ) : ℝ :=
  m.dt * ((m.dx / 2) * (m.M : ℝ)
      * (hyp.Cg3 * (reg.ETt + reg.ECat) / (1 - pm.eps0)
        + hyp.alphaCaMax * hyp.epsLip * reg.EWt / (1 - pm.eps0) ^ 2
        + 2 * (hyp.Cg3 / (1 - pm.eps0))
        + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2))
    + 2 * mainRHS m E0 *
        (2 * (hyp.Cg3 / (1 - pm.eps0))
          + hyp.alphaCaMax * hyp.epsLip / (1 - pm.eps0) ^ 2)

noncomputable def keTimeSumCoarse (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex)
    (E0 : ℝ) : ℝ :=
  hyp.KeLip *
    (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1)
        + m.dx * (m.M + 1 : ℝ) * (reg.ECradt + 1))
      + 4 * mainRHS m E0)

noncomputable def dFaceTimeSumCoarse (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex)
    (E0 : ℝ) : ℝ :=
  (pm.Da / pm.tau) * hyp.epsLip *
    (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
      + 2 * mainRHS m E0)

noncomputable def dwFaceTimeSumCoarse (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex)
    (E0 : ℝ) : ℝ :=
  hyp.DwLip *
    (m.dt * ((m.dx / 2) * (m.M : ℝ) * (reg.EWt + 1))
      + 2 * mainRHS m E0)

/-- Coarse bound for the full volume weight-difference coefficient sum. -/
noncomputable def volWeightCoarse (hyp : H1H2H3 m pm) (reg : ExactRegularity m pm ex)
    (E0 : ℝ) : ℝ :=
  hyp.KeMax * muTTimeSumCoarse hyp reg E0
    + (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
        * keTimeSumCoarse hyp reg E0
    + (pm.Da / pm.tau * hyp.epsMax) * muCTimeSumCoarse hyp reg E0
    + (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeSumCoarse hyp reg E0
    + dwFaceTimeSumCoarse hyp reg E0

noncomputable def bndWeightCoarse (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (E0 : ℝ) : ℝ :=
  4 * mainRHS m E0 / m.dx ^ 2 *
    (muTTimeSumCoarse hyp reg E0 / pm.Rt0
      + muTTimeSumCoarse hyp reg E0 / (pm.Rt1 + 1 / pm.ht)
      + muCTimeSumCoarse hyp reg E0 / pm.Rd0
      + muCTimeSumCoarse hyp reg E0 / (pm.Rd1 + 1 / pm.hc))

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

/-- Absolute volume weight-difference energy bounded by the named coefficient
time-increment functions. -/
theorem abs_HmacroVol_diff_le_weightCoeff (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k|
      ≤ (m.dx / 2) *
          ∑ j ∈ Finset.range m.M, weightCoeffTimeBound hyp ex S reg k j := by
  rw [HmacroVolPrevCur_sub_HmacroVolNext]
  have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
  rw [abs_mul, abs_of_nonneg hdx2]
  refine mul_le_mul_of_nonneg_left ?_ hdx2
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.range m.M)
    (f := fun j => (avg (fun i => muT m pm S (k + 1) i) j
                * keFace m pm S.W S.Cfp (k + 1) j
              - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j)
            * (dxDiff m.dx (errT ex S (k + 1)) j) ^ 2
          + (avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
              - avg (fun i => muC m pm S k i) j * Dface pm S.W k j)
            * (dxDiff m.dx (errCa ex S (k + 1)) j) ^ 2
          + (dwFace pm S.W (k + 1) j - dwFace pm S.W k j)
            * (dxDiff m.dx (errW ex S (k + 1)) j) ^ 2)
  refine hsum.trans ?_
  apply Finset.sum_le_sum
  intro j hjrange
  have hj : j < m.M := Finset.mem_range.mp hjrange
  let cT := avg (fun i => muT m pm S (k + 1) i) j
      * keFace m pm S.W S.Cfp (k + 1) j
      - avg (fun i => muT m pm S k i) j * keFace m pm S.W S.Cfp k j
  let cC := avg (fun i => muC m pm S (k + 1) i) j * Dface pm S.W (k + 1) j
      - avg (fun i => muC m pm S k i) j * Dface pm S.W k j
  let cW := dwFace pm S.W (k + 1) j - dwFace pm S.W k j
  let aT := dxDiff m.dx (errT ex S (k + 1)) j
  let aC := dxDiff m.dx (errCa ex S (k + 1)) j
  let aW := dxDiff m.dx (errW ex S (k + 1)) j
  change |cT * aT ^ 2 + cC * aC ^ 2 + cW * aW ^ 2| ≤ _
  have hslT := abs_dxDiff_errT_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hslC := abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hslW := abs_dxDiff_errW_le_one hyp tb ex S hE0 hmainNext hcond hj
  have hsqT : aT ^ 2 ≤ 1 := by
    have hle := abs_le.mp hslT
    dsimp only [aT]
    nlinarith [hle.1, hle.2, sq_nonneg (dxDiff m.dx (errT ex S (k + 1)) j)]
  have hsqC : aC ^ 2 ≤ 1 := by
    have hle := abs_le.mp hslC
    dsimp only [aC]
    nlinarith [hle.1, hle.2, sq_nonneg (dxDiff m.dx (errCa ex S (k + 1)) j)]
  have hsqW : aW ^ 2 ≤ 1 := by
    have hle := abs_le.mp hslW
    dsimp only [aW]
    nlinarith [hle.1, hle.2, sq_nonneg (dxDiff m.dx (errW ex S (k + 1)) j)]
  have hbt := abs_avgMuT_keFace_diff_le_bound hyp ex S reg hk hj hbox0 hbox1
    hx0 hxL ht0 htTe
  have hbc := abs_avgMuC_Dface_diff_le_bound hyp ex S reg hk hj hbox0 hbox1
  have hbw := abs_dwFace_time_step_le_bound hyp ex S reg hk hj hbox0 hbox1
  have hT : |cT * aT ^ 2| ≤ avgMuTKeCoeffBound hyp ex S reg k j := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg aT)]
    refine (mul_le_of_le_one_right (abs_nonneg cT) hsqT).trans ?_
    simpa using hbt
  have hC : |cC * aC ^ 2| ≤ avgMuCDcoeffBound hyp ex S reg k j := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg aC)]
    refine (mul_le_of_le_one_right (abs_nonneg cC) hsqC).trans ?_
    simpa using hbc
  have hW : |cW * aW ^ 2| ≤ dwFaceTimeBound hyp ex S reg k j := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg aW)]
    refine (mul_le_of_le_one_right (abs_nonneg cW) hsqW).trans ?_
    simpa using hbw
  have htri : |cT * aT ^ 2 + cC * aC ^ 2 + cW * aW ^ 2|
      ≤ |cT * aT ^ 2| + |cC * aC ^ 2| + |cW * aW ^ 2| := by
    calc |(cT * aT ^ 2 + cC * aC ^ 2) + cW * aW ^ 2|
        ≤ |cT * aT ^ 2 + cC * aC ^ 2| + |cW * aW ^ 2| := abs_add_le _ _
      _ ≤ |cT * aT ^ 2| + |cC * aC ^ 2| + |cW * aW ^ 2| := by
        have := abs_add_le (cT * aT ^ 2) (cC * aC ^ 2)
        linarith
  exact htri.trans (by
    dsimp only [weightCoeffTimeBound]
    linarith)

/-- Named volume weight-difference bound. -/
noncomputable def volWeightDiffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 2) * ∑ j ∈ Finset.range m.M, weightCoeffTimeBound hyp ex S reg k j

/-- Named boundary weight-difference bound. -/
noncomputable def bndWeightDiffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  muTTimeBound hyp ex S reg k 0 / (2 * pm.Rt0)
      * (errT ex S (k + 1) 0) ^ 2
    + muTTimeBound hyp ex S reg k m.M
      / (2 * (pm.Rt1 + 1 / pm.ht)) * (errT ex S (k + 1) m.M) ^ 2
    + muCTimeBound hyp ex S reg k 0 / (2 * pm.Rd0)
      * (errCa ex S (k + 1) 0) ^ 2
    + muCTimeBound hyp ex S reg k m.M
      / (2 * (pm.Rd1 + 1 / pm.hc)) * (errCa ex S (k + 1) m.M) ^ 2

noncomputable def macroWeightDiffBound (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  volWeightDiffBound hyp ex S reg k + bndWeightDiffBound hyp ex S reg k

/-- Full macro weight-difference energy is bounded by the sum of its volume
and boundary named bounds. -/
theorem HmacroPrevCur_sub_HmacroNext_le_bound (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k
      ≤ macroWeightDiffBound hyp ex S reg k := by
  have hsplit : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k
      = (HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k)
        + (HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k) := by
    unfold HmacroPrevCur
    rw [HmacroNext_eq_vol_add_bnd]
    ring
  rw [hsplit]
  refine (add_le_add (le_abs_self _) (le_abs_self _)).trans ?_
  have hv := abs_HmacroVol_diff_le_weightCoeff hyp tb ex S reg hE0 hmainNext hcond
    hk hbox0 hbox1 hx0 hxL ht0 htTe
  have hb := abs_HmacroBnd_diff_le_bound hyp ex S reg hk hbox0 hbox1 hx0 hxL
  have hv' : |HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k|
      ≤ volWeightDiffBound hyp ex S reg k := by
    simpa [volWeightDiffBound] using hv
  have hb' : |HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k|
      ≤ bndWeightDiffBound hyp ex S reg k := by
    simpa [bndWeightDiffBound] using hb
  exact (add_le_add hv' hb').trans (le_of_eq (by
    dsimp only [macroWeightDiffBound]))

/-- Absolute version of the full macro weight-difference energy bound. -/
theorem abs_HmacroPrevCur_sub_HmacroNext_le_bound (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmainNext : MainH1Bound m pm ex S E0 (k + 1))
    (hcond : AprioriStepCond m pm hyp tb E0) (hk : k < m.N)
    (hbox0 : LayerInExpanded m pm hyp S k)
    (hbox1 : LayerInExpanded m pm hyp S (k + 1))
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k|
      ≤ macroWeightDiffBound hyp ex S reg k := by
  have hsplit : HmacroPrevCur m pm ex S (k + 1) - HmacroNext m pm ex S k
      = (HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k)
        + (HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k) := by
    unfold HmacroPrevCur
    rw [HmacroNext_eq_vol_add_bnd]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hv := abs_HmacroVol_diff_le_weightCoeff hyp tb ex S reg hE0 hmainNext hcond
    hk hbox0 hbox1 hx0 hxL ht0 htTe
  have hb := abs_HmacroBnd_diff_le_bound hyp ex S reg hk hbox0 hbox1 hx0 hxL
  have hv' : |HmacroVolPrevCur m pm ex S (k + 1) - HmacroVolNext m pm ex S k|
      ≤ volWeightDiffBound hyp ex S reg k := by
    simpa [volWeightDiffBound] using hv
  have hb' : |HmacroBndPrevCur m pm ex S (k + 1) - HmacroBndNext m pm ex S k|
      ≤ bndWeightDiffBound hyp ex S reg k := by
    simpa [bndWeightDiffBound] using hb
  exact (add_le_add hv' hb').trans (le_of_eq (by
    dsimp only [macroWeightDiffBound]))

/-- `J2` at layer `n+1` with the macroscopic energy written in true
time-difference form plus an explicit weight-difference remainder. -/
theorem J2_succ_le_telescoped (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {n : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (n + 1))
    (hmainNext : MainH1Bound m pm ex S E0 (n + 2))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : n + 1 < m.N) (hbox : LayerInExpanded m pm hyp S (n + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * m.dt)
    (htTe : ((n + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (n + 1)
        ≤ -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
          + (HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
          + ε * (normL2Sq m (dtErrT m ex S (n + 1))
              + normL2Sq m (dtErrCa m ex S (n + 1)))
          + C / ε := by
  obtain ⟨C, hC, hle⟩ := J2_le_energy_plus_absorb hyp tb ex S reg hrange hE0
    hmain hmainNext hcond hdx1 hk hbox hx0 hxL ht0 htTe hε
  refine ⟨C, hC, hle.trans (le_of_eq ?_)⟩
  ring

/-- If the weight-difference energy is bounded by `Δt` times the
time-difference energy plus a remainder, the telescoped `J2` estimate no
longer contains any weight-difference term. -/
theorem J2_succ_le_telescoped_of_weight_bound (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {n : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (n + 1))
    (hmainNext : MainH1Bound m pm ex S E0 (n + 2))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : n + 1 < m.N) (hbox : LayerInExpanded m pm hyp S (n + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * m.dt)
    (htTe : ((n + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {ε D0 : ℝ} (hε : 0 < ε)
    (hD : HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n
      ≤ m.dt * (ε * (normL2Sq m (dtErrT m ex S (n + 1))
          + normL2Sq m (dtErrCa m ex S (n + 1))) + D0)) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (n + 1)
        ≤ -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
          + 2 * ε * (normL2Sq m (dtErrT m ex S (n + 1))
              + normL2Sq m (dtErrCa m ex S (n + 1)))
          + D0 + C / ε := by
  obtain ⟨C, hC, hle⟩ := J2_succ_le_telescoped hyp tb ex S reg hrange hE0
    hmain hmainNext hcond hdx1 hk hbox hx0 hxL ht0 htTe hε
  have hDd : (HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
      ≤ ε * (normL2Sq m (dtErrT m ex S (n + 1))
          + normL2Sq m (dtErrCa m ex S (n + 1))) + D0 :=
    (div_le_iff₀ m.dt_pos).mpr (by simpa [mul_comm] using hD)
  refine ⟨C, hC, hle.trans ?_⟩
  have : -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
        + (HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
        + ε * (normL2Sq m (dtErrT m ex S (n + 1))
            + normL2Sq m (dtErrCa m ex S (n + 1)))
        + C / ε
      ≤ -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
        + 2 * ε * (normL2Sq m (dtErrT m ex S (n + 1))
            + normL2Sq m (dtErrCa m ex S (n + 1)))
        + D0 + C / ε := by
    linarith
  exact this

/-- Feedback form of the telescoped `J2` bound: the weight-difference
remainder may also produce `η H^{n+2} + η H^{n+1}` terms, exactly the form in
which the blueprint's `eq:est_J2` feeds the energy ledger. -/
theorem J2_succ_le_telescoped_of_weight_feedback (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {n : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (n + 1))
    (hmainNext : MainH1Bound m pm ex S E0 (n + 2))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : n + 1 < m.N) (hbox : LayerInExpanded m pm hyp S (n + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * m.dt)
    (htTe : ((n + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {ε η D0 : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (hD : HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n
      ≤ m.dt * (ε * (normL2Sq m (dtErrT m ex S (n + 1))
          + normL2Sq m (dtErrCa m ex S (n + 1)))
        + η * (Hnext m pm ex S (n + 1) + Hnext m pm ex S n) + D0)) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (n + 1)
        ≤ -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
          + 2 * ε * (normL2Sq m (dtErrT m ex S (n + 1))
              + normL2Sq m (dtErrCa m ex S (n + 1)))
          + η * (Hnext m pm ex S (n + 1) + Hnext m pm ex S n)
          + D0 + C / ε := by
  obtain ⟨C, hC, hle⟩ := J2_succ_le_telescoped hyp tb ex S reg hrange hE0
    hmain hmainNext hcond hdx1 hk hbox hx0 hxL ht0 htTe hε
  refine ⟨C, hC, hle.trans ?_⟩
  have hDd : (HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
      ≤ ε * (normL2Sq m (dtErrT m ex S (n + 1))
          + normL2Sq m (dtErrCa m ex S (n + 1)))
        + η * (Hnext m pm ex S (n + 1) + Hnext m pm ex S n) + D0 :=
    (div_le_iff₀ m.dt_pos).mpr (by simpa [mul_comm] using hD)
  linarith [hDd]

/-- `J2` with the weight-difference remainder replaced by the explicit named
bound. -/
theorem J2_succ_le_with_macroWeightBound (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {n : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (n + 1))
    (hmainNext : MainH1Bound m pm ex S E0 (n + 2))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : n + 1 < m.N)
    (hbox0 : LayerInExpanded m pm hyp S n)
    (hbox1 : LayerInExpanded m pm hyp S (n + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (n : ℝ) * m.dt) (htTe : (n : ℝ) * m.dt ≤ m.Te)
    (ht0' : 0 ≤ ((n + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ((n + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (n + 1)
        ≤ -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
          + macroWeightDiffBound hyp ex S reg n / m.dt
          + ε * (normL2Sq m (dtErrT m ex S (n + 1))
              + normL2Sq m (dtErrCa m ex S (n + 1)))
          + C / ε := by
  obtain ⟨C, hC, hle⟩ := J2_succ_le_telescoped hyp tb ex S reg hrange hE0
    hmain hmainNext hcond hdx1 hk hbox1 hx0 hxL ht0' htTe' hε
  have hD := abs_HmacroPrevCur_sub_HmacroNext_le_bound hyp tb ex S reg hE0
    hmain hcond (by omega : n < m.N) hbox0 hbox1 hx0 hxL ht0 htTe
  have hDle : HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n
      ≤ macroWeightDiffBound hyp ex S reg n :=
    (le_abs_self _).trans hD
  have hDdiv := div_le_div_of_nonneg_right hDle (le_of_lt m.dt_pos)
  refine ⟨C, hC, hle.trans ?_⟩
  nlinarith [hDdiv]

/-- The current-weight previous energy vanishes at the initial layer. -/
theorem HmacroPrevCur_zero (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hmatch : InitialMatch ex S) :
    HmacroPrevCur m pm ex S 0 = 0 := by
  have hT : ∀ j ≤ m.M, errT ex S 0 j = 0 := by
    intro j hj
    have h := (hmatch.1 j hj).1
    unfold errT
    rw [h]
    ring
  have hC : ∀ j ≤ m.M, errCa ex S 0 j = 0 := by
    intro j hj
    have h := (hmatch.1 j hj).2.1
    unfold errCa
    rw [h]
    ring
  have hW : ∀ j ≤ m.M, errW ex S 0 j = 0 := by
    intro j hj
    have h := (hmatch.1 j hj).2.2
    unfold errW
    rw [h]
    ring
  have h0 : (0 : ℕ) ≤ m.M := Nat.zero_le _
  unfold HmacroPrevCur HmacroVolPrevCur HmacroBndPrevCur
  have hvol : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
        (avg (fun i => muT m pm S 0 i) j * keFace m pm S.W S.Cfp 0 j
            * (dxDiff m.dx (errT ex S 0) j) ^ 2
          + avg (fun i => muC m pm S 0 i) j * Dface pm S.W 0 j
            * (dxDiff m.dx (errCa ex S 0) j) ^ 2
          + dwFace pm S.W 0 j
            * (dxDiff m.dx (errW ex S 0) j) ^ 2) = 0 := by
    have hzero : ∀ j ∈ Finset.range m.M,
        (avg (fun i => muT m pm S 0 i) j * keFace m pm S.W S.Cfp 0 j
            * (dxDiff m.dx (errT ex S 0) j) ^ 2
          + avg (fun i => muC m pm S 0 i) j * Dface pm S.W 0 j
            * (dxDiff m.dx (errCa ex S 0) j) ^ 2
          + dwFace pm S.W 0 j
            * (dxDiff m.dx (errW ex S 0) j) ^ 2) = 0 := by
      intro j hj
      have hjle : j ≤ m.M := by have := Finset.mem_range.mp hj; omega
      have hjn : j + 1 ≤ m.M := by have := Finset.mem_range.mp hj; omega
      have heT : dxDiff m.dx (errT ex S 0) j = 0 := by
        unfold dxDiff
        rw [hT j hjle, hT (j + 1) hjn]
        ring
      have heC : dxDiff m.dx (errCa ex S 0) j = 0 := by
        unfold dxDiff
        rw [hC j hjle, hC (j + 1) hjn]
        ring
      have heW : dxDiff m.dx (errW ex S 0) j = 0 := by
        unfold dxDiff
        rw [hW j hjle, hW (j + 1) hjn]
        ring
      rw [heT, heC, heW]
      ring
    have hs := Finset.sum_eq_zero hzero
    rw [hs]
    ring
  have hbnd : (muT m pm S 0 0 / (2 * pm.Rt0)) * (errT ex S 0 0) ^ 2
        + (muT m pm S 0 m.M / (2 * (pm.Rt1 + 1 / pm.ht)))
            * (errT ex S 0 m.M) ^ 2
        + (muC m pm S 0 0 / (2 * pm.Rd0)) * (errCa ex S 0 0) ^ 2
        + (muC m pm S 0 m.M / (2 * (pm.Rd1 + 1 / pm.hc)))
            * (errCa ex S 0 m.M) ^ 2 = 0 := by
    rw [hT 0 h0, hT m.M le_rfl, hC 0 h0, hC m.M le_rfl]
    ring
  rw [hvol, hbnd]
  ring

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

/-- Telescoping of the macro-energy differences. -/
theorem sum_HmacroNext_difference (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (r : ℕ) :
    (∑ k ∈ Finset.range r, (HmacroNext m pm ex S (k + 1) - HmacroNext m pm ex S k))
      = HmacroNext m pm ex S r - HmacroNext m pm ex S 0 := by
  exact Finset.sum_range_sub (fun k => HmacroNext m pm ex S k) r

/-- The previous-layer energy evaluated with the current weights is
nonnegative. -/
theorem HmacroPrevCur_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ HmacroPrevCur m pm ex S k := by
  have hvolnn : 0 ≤ HmacroVolPrevCur m pm ex S k := by
    unfold HmacroVolPrevCur
    have hw := J2main_weight_nonneg hyp ex S k hbox hx0 hxL ht0 htTe
    have hdx2 : 0 ≤ m.dx / 2 := div_nonneg (le_of_lt m.dx_pos) (by norm_num)
    refine mul_nonneg hdx2 ?_
    apply Finset.sum_nonneg
    intro j hj
    have hjM : j < m.M := Finset.mem_range.mp hj
    have h1 := mul_nonneg (hw.1 j hjM) (sq_nonneg (dxDiff m.dx (errT ex S k) j))
    have h2 := mul_nonneg (hw.2.1 j hjM) (sq_nonneg (dxDiff m.dx (errCa ex S k) j))
    have h3 := mul_nonneg (hw.2.2 j hjM) (sq_nonneg (dxDiff m.dx (errW ex S k) j))
    linarith
  have hbndnn : 0 ≤ HmacroBndPrevCur m pm ex S k := by
    unfold HmacroBndPrevCur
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
    have h1 := mul_nonneg (div_nonneg hT0 hRt0nn) (sq_nonneg (errT ex S k 0))
    have h2 := mul_nonneg (div_nonneg hTM hRtRnn) (sq_nonneg (errT ex S k m.M))
    have h3 := mul_nonneg (div_nonneg hC0 hRd0nn) (sq_nonneg (errCa ex S k 0))
    have h4 := mul_nonneg (div_nonneg hCM hRdRnn) (sq_nonneg (errCa ex S k m.M))
    linarith
  unfold HmacroPrevCur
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

/-- The macro energy is dominated by the full weighted energy. -/
theorem HmacroNext_le_Hnext (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) :
    HmacroNext m pm ex S k ≤ Hnext m pm ex S k := by
  rw [Hnext_eq_macro_add_radial]
  have h : 0 ≤ (pm.df / m.Rf ^ 2) * normDrXRSq m (fun j => errEta ex S (k + 1) j) :=
    mul_nonneg (div_nonneg (le_of_lt hyp.df_pos) (sq_nonneg _))
      (normDrXRSq_nonneg m _)
  linarith

theorem volWeightDiffBound_le_coarse (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    {E0 : ℝ} {n : ℕ} (h : MainH1Bound m pm ex S E0 (n + 1)) :
    volWeightDiffBound hyp ex S reg n ≤ volWeightCoarse hyp reg E0 := by
  have hμT := sum_muTTimeBound_le hyp ex S reg h
  have hμC := sum_muCTimeBound_le hyp ex S reg h
  have hKe := sum_keTimeBound_le hyp ex S reg h
  have hDF := sum_dFaceTimeBound_le hyp ex S reg h
  have hDW := sum_dwFaceTimeBound_le hyp ex S reg h
  have hKeMax : 0 ≤ hyp.KeMax :=
    le_trans (le_of_lt hyp.KeMin_pos) hyp.KeMin_le
  have hTmax : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    · exact mul_nonneg (le_of_lt hyp.lamMin_pos) (by linarith [hyp.eps0_lt_one])
  have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    · linarith [hyp.eps0_lt_one]
  have hDmax : 0 ≤ pm.Da / pm.tau * hyp.epsMax := by
    apply mul_nonneg
    · exact div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos)
    · exact le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le
  have hcomb : volWeightDiffBound hyp ex S reg n
      ≤ hyp.KeMax * muTTimeSumCoarse hyp reg E0
        + (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * keTimeSumCoarse hyp reg E0
        + (pm.Da / pm.tau * hyp.epsMax) * muCTimeSumCoarse hyp reg E0
        + (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeSumCoarse hyp reg E0
        + dwFaceTimeSumCoarse hyp reg E0 := by
    unfold volWeightDiffBound weightCoeffTimeBound avgMuTKeCoeffBound
      avgMuCDcoeffBound
    rw [Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    have h1 := mul_le_mul_of_nonneg_left hμT hKeMax
    have h2 := mul_le_mul_of_nonneg_left hKe hTmax
    have h3 := mul_le_mul_of_nonneg_left hμC hDmax
    have h4 := mul_le_mul_of_nonneg_left hDF hCmax
    have h5 := mul_le_mul_of_nonneg_left hDW hyp.DwLip_nonneg
    have hμT' : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (muTTimeBound hyp ex S reg n j + muTTimeBound hyp ex S reg n (j + 1))
            / 2 * hyp.KeMax
        ≤ hyp.KeMax * muTTimeSumCoarse hyp reg E0 := by
      calc (m.dx / 2) * ∑ j ∈ Finset.range m.M,
            (muTTimeBound hyp ex S reg n j + muTTimeBound hyp ex S reg n (j + 1))
              / 2 * hyp.KeMax
          = hyp.KeMax * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
              (muTTimeBound hyp ex S reg n j + muTTimeBound hyp ex S reg n (j + 1))
                / 2) := by
              rw [← Finset.sum_mul]
              ring
        _ ≤ hyp.KeMax * muTTimeSumCoarse hyp reg E0 :=
              mul_le_mul_of_nonneg_left hμT hKeMax
    have hKe' : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * ((keTimeBound hyp ex S reg n j + keTimeBound hyp ex S reg n (j + 1)) / 2)
        ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * keTimeSumCoarse hyp reg E0 := by
      calc (m.dx / 2) * ∑ j ∈ Finset.range m.M,
            (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * ((keTimeBound hyp ex S reg n j + keTimeBound hyp ex S reg n (j + 1)) / 2)
          = (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
              * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
                (keTimeBound hyp ex S reg n j + keTimeBound hyp ex S reg n (j + 1)) / 2) := by
              rw [← Finset.mul_sum]
              ring
        _ ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * keTimeSumCoarse hyp reg E0 :=
              mul_le_mul_of_nonneg_left hKe hTmax
    have hμC' : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (muCTimeBound hyp ex S reg n j + muCTimeBound hyp ex S reg n (j + 1))
            / 2 * (pm.Da / pm.tau * hyp.epsMax)
        ≤ (pm.Da / pm.tau * hyp.epsMax) * muCTimeSumCoarse hyp reg E0 := by
      calc (m.dx / 2) * ∑ j ∈ Finset.range m.M,
            (muCTimeBound hyp ex S reg n j + muCTimeBound hyp ex S reg n (j + 1))
              / 2 * (pm.Da / pm.tau * hyp.epsMax)
          = (pm.Da / pm.tau * hyp.epsMax) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M,
              (muCTimeBound hyp ex S reg n j + muCTimeBound hyp ex S reg n (j + 1)) / 2) := by
              rw [← Finset.sum_mul]
              ring
        _ ≤ (pm.Da / pm.tau * hyp.epsMax) * muCTimeSumCoarse hyp reg E0 :=
              mul_le_mul_of_nonneg_left hμC hDmax
    have hDF' : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeBound hyp ex S reg n j
        ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeSumCoarse hyp reg E0 := by
      calc (m.dx / 2) * ∑ j ∈ Finset.range m.M,
            (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeBound hyp ex S reg n j
          = (hyp.alphaCaMax / (1 - pm.eps0)) * ((m.dx / 2)
              * ∑ j ∈ Finset.range m.M, dFaceTimeBound hyp ex S reg n j) := by
              rw [← Finset.mul_sum]
              ring
        _ ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeSumCoarse hyp reg E0 :=
              mul_le_mul_of_nonneg_left hDF hCmax
    have hDW' : (m.dx / 2) * ∑ j ∈ Finset.range m.M,
          dwFaceTimeBound hyp ex S reg n j
        ≤ dwFaceTimeSumCoarse hyp reg E0 := by
      simpa [dwFaceTimeSumCoarse] using hDW
    have hμT'' : (∑ x ∈ Finset.range m.M, m.dx / 2 *
          ((muTTimeBound hyp ex S reg n x + muTTimeBound hyp ex S reg n (x + 1))
            / 2 * hyp.KeMax))
        ≤ hyp.KeMax * muTTimeSumCoarse hyp reg E0 := by
      rw [← Finset.mul_sum]
      exact hμT'
    have hKe'' : (∑ x ∈ Finset.range m.M, m.dx / 2 *
          ((hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * ((keTimeBound hyp ex S reg n x + keTimeBound hyp ex S reg n (x + 1)) / 2)))
        ≤ (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
            * keTimeSumCoarse hyp reg E0 := by
      rw [← Finset.mul_sum]
      exact hKe'
    have hμC'' : (∑ x ∈ Finset.range m.M, m.dx / 2 *
          ((muCTimeBound hyp ex S reg n x + muCTimeBound hyp ex S reg n (x + 1))
            / 2 * (pm.Da / pm.tau * hyp.epsMax)))
        ≤ (pm.Da / pm.tau * hyp.epsMax) * muCTimeSumCoarse hyp reg E0 := by
      rw [← Finset.mul_sum]
      exact hμC'
    have hDF'' : (∑ x ∈ Finset.range m.M, m.dx / 2 *
          ((hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeBound hyp ex S reg n x))
        ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * dFaceTimeSumCoarse hyp reg E0 := by
      rw [← Finset.mul_sum]
      exact hDF'
    have hDW'' : (∑ x ∈ Finset.range m.M,
          m.dx / 2 * dwFaceTimeBound hyp ex S reg n x)
        ≤ dwFaceTimeSumCoarse hyp reg E0 := by
      rw [← Finset.mul_sum]
      exact hDW'
    linarith [hμT'', hKe'', hμC'', hDF'', hDW'']
  simpa [volWeightCoarse] using hcomb

/-- Coarse bound for the four Robin boundary weight-difference terms. -/
theorem bndWeightDiffBound_le_coarse (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    bndWeightDiffBound hyp ex S reg n ≤ bndWeightCoarse hyp reg E0 := by
  have hM1 : 1 ≤ m.M := by have hM2 := m.hM; omega
  have hCT := sum_muTTimeBound_le hyp ex S reg h
  have hCT' : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        (muTTimeBound hyp ex S reg n j + muTTimeBound hyp ex S reg n (j + 1)) / 2)
      ≤ muTTimeSumCoarse hyp reg E0 := by
    simpa [muTTimeSumCoarse] using hCT
  have hCC := sum_muCTimeBound_le hyp ex S reg h
  have hCC' : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        (muCTimeBound hyp ex S reg n j + muCTimeBound hyp ex S reg n (j + 1)) / 2)
      ≤ muCTimeSumCoarse hyp reg E0 := by
    simpa [muCTimeSumCoarse] using hCC
  have hB0 := endpoint_le_of_sum_avg_bound
    (fun i => muTTimeBound hyp ex S reg n i) (fun i => muTTimeBound_nonneg hyp ex S reg n i)
    m.M hM1 m.dx_pos hCT' 0 (Or.inl rfl)
  have hBM := endpoint_le_of_sum_avg_bound
    (fun i => muTTimeBound hyp ex S reg n i) (fun i => muTTimeBound_nonneg hyp ex S reg n i)
    m.M hM1 m.dx_pos hCT' m.M (Or.inr rfl)
  have hC0 := endpoint_le_of_sum_avg_bound
    (fun i => muCTimeBound hyp ex S reg n i) (fun i => muCTimeBound_nonneg hyp ex S reg n i)
    m.M hM1 m.dx_pos hCC' 0 (Or.inl rfl)
  have hCM := endpoint_le_of_sum_avg_bound
    (fun i => muCTimeBound hyp ex S reg n i) (fun i => muCTimeBound_nonneg hyp ex S reg n i)
    m.M hM1 m.dx_pos hCC' m.M (Or.inr rfl)
  have hCTnonneg : 0 ≤ muTTimeSumCoarse hyp reg E0 := by
    apply le_trans _ hCT'
    apply mul_nonneg (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · exact add_nonneg (muTTimeBound_nonneg hyp ex S reg n j)
        (muTTimeBound_nonneg hyp ex S reg n (j + 1))
    · norm_num
  have hCCnonneg : 0 ≤ muCTimeSumCoarse hyp reg E0 := by
    apply le_trans _ hCC'
    apply mul_nonneg (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · exact add_nonneg (muCTimeBound_nonneg hyp ex S reg n j)
        (muCTimeBound_nonneg hyp ex S reg n (j + 1))
    · norm_num
  have hRT0 : 0 < 2 * pm.Rt0 := mul_pos (by norm_num) hyp.Rt0_pos
  have hRT1 : 0 < pm.Rt1 + 1 / pm.ht := add_pos hyp.Rt1_pos (div_pos one_pos hyp.ht_pos)
  have hRD0 : 0 < 2 * pm.Rd0 := mul_pos (by norm_num) hyp.Rd0_pos
  have hRD1 : 0 < pm.Rd1 + 1 / pm.hc := add_pos hyp.Rd1_pos (div_pos one_pos hyp.hc_pos)
  have hRT1' : 0 < 2 * (pm.Rt1 + 1 / pm.ht) := mul_pos (by norm_num) hRT1
  have hRD1' : 0 < 2 * (pm.Rd1 + 1 / pm.hc) := mul_pos (by norm_num) hRD1
  have he0 := MainH1Bound_errT_sq_le ex S h (j := 0) (Nat.zero_le _)
  have heM := MainH1Bound_errT_sq_le ex S h (j := m.M) le_rfl
  have hc0 := MainH1Bound_errCa_sq_le ex S h (j := 0) (Nat.zero_le _)
  have hcM := MainH1Bound_errCa_sq_le ex S h (j := m.M) le_rfl
  have h4dx : 0 ≤ 4 / m.dx := div_nonneg (by norm_num) (le_of_lt m.dx_pos)
  have hdxne : m.dx ≠ 0 := ne_of_gt m.dx_pos
  have hterm0 : muTTimeBound hyp ex S reg n 0 / (2 * pm.Rt0)
        * (errT ex S (n + 1) 0) ^ 2
      ≤ 4 * muTTimeSumCoarse hyp reg E0 * mainRHS m E0
          / (m.dx ^ 2 * pm.Rt0) := by
    have hbd := div_le_div_of_nonneg_right hB0 (le_of_lt hRT0)
    have hprod := mul_le_mul hbd he0 (sq_nonneg _)
      (div_nonneg (mul_nonneg h4dx hCTnonneg) (le_of_lt hRT0))
    have hsimp : ((4 / m.dx) * muTTimeSumCoarse hyp reg E0 / (2 * pm.Rt0))
          * ((2 / m.dx) * mainRHS m E0)
        = 4 * muTTimeSumCoarse hyp reg E0 * mainRHS m E0
            / (m.dx ^ 2 * pm.Rt0) := by
      field_simp [hdxne]
    exact hprod.trans (le_of_eq hsimp)
  have hterm1 : muTTimeBound hyp ex S reg n m.M
          / (2 * (pm.Rt1 + 1 / pm.ht)) * (errT ex S (n + 1) m.M) ^ 2
      ≤ 4 * muTTimeSumCoarse hyp reg E0 * mainRHS m E0
          / (m.dx ^ 2 * (pm.Rt1 + 1 / pm.ht)) := by
    have hbd := div_le_div_of_nonneg_right hBM (le_of_lt hRT1')
    have hprod := mul_le_mul hbd heM (sq_nonneg _)
      (div_nonneg (mul_nonneg h4dx hCTnonneg) (le_of_lt hRT1'))
    have hsimp : ((4 / m.dx) * muTTimeSumCoarse hyp reg E0
            / (2 * (pm.Rt1 + 1 / pm.ht))) * ((2 / m.dx) * mainRHS m E0)
        = 4 * muTTimeSumCoarse hyp reg E0 * mainRHS m E0
            / (m.dx ^ 2 * (pm.Rt1 + 1 / pm.ht)) := by
      field_simp [hdxne]
    exact hprod.trans (le_of_eq hsimp)
  have hterm2 : muCTimeBound hyp ex S reg n 0 / (2 * pm.Rd0)
        * (errCa ex S (n + 1) 0) ^ 2
      ≤ 4 * muCTimeSumCoarse hyp reg E0 * mainRHS m E0
          / (m.dx ^ 2 * pm.Rd0) := by
    have hbd := div_le_div_of_nonneg_right hC0 (le_of_lt hRD0)
    have hprod := mul_le_mul hbd hc0 (sq_nonneg _)
      (div_nonneg (mul_nonneg h4dx hCCnonneg) (le_of_lt hRD0))
    have hsimp : ((4 / m.dx) * muCTimeSumCoarse hyp reg E0 / (2 * pm.Rd0))
          * ((2 / m.dx) * mainRHS m E0)
        = 4 * muCTimeSumCoarse hyp reg E0 * mainRHS m E0
            / (m.dx ^ 2 * pm.Rd0) := by
      field_simp [hdxne]
    exact hprod.trans (le_of_eq hsimp)
  have hterm3 : muCTimeBound hyp ex S reg n m.M
          / (2 * (pm.Rd1 + 1 / pm.hc)) * (errCa ex S (n + 1) m.M) ^ 2
      ≤ 4 * muCTimeSumCoarse hyp reg E0 * mainRHS m E0
          / (m.dx ^ 2 * (pm.Rd1 + 1 / pm.hc)) := by
    have hbd := div_le_div_of_nonneg_right hCM (le_of_lt hRD1')
    have hprod := mul_le_mul hbd hcM (sq_nonneg _)
      (div_nonneg (mul_nonneg h4dx hCCnonneg) (le_of_lt hRD1'))
    have hsimp : ((4 / m.dx) * muCTimeSumCoarse hyp reg E0
            / (2 * (pm.Rd1 + 1 / pm.hc))) * ((2 / m.dx) * mainRHS m E0)
        = 4 * muCTimeSumCoarse hyp reg E0 * mainRHS m E0
            / (m.dx ^ 2 * (pm.Rd1 + 1 / pm.hc)) := by
      field_simp [hdxne]
    exact hprod.trans (le_of_eq hsimp)
  unfold bndWeightDiffBound
  have hsum := add_le_add (add_le_add (add_le_add hterm0 hterm1) hterm2) hterm3
  refine hsum.trans (le_of_eq ?_)
  unfold bndWeightCoarse
  field_simp [hdxne]

noncomputable def macroWeightCoarse (hyp : H1H2H3 m pm)
    (reg : ExactRegularity m pm ex) (E0 : ℝ) : ℝ :=
  volWeightCoarse hyp reg E0 + bndWeightCoarse hyp reg E0

theorem macroWeightDiffBound_le_coarse (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 (n + 1)) :
    macroWeightDiffBound hyp ex S reg n ≤ macroWeightCoarse hyp reg E0 := by
  have hv := volWeightDiffBound_le_coarse hyp ex S reg h
  have hb := bndWeightDiffBound_le_coarse hyp ex S reg h
  unfold macroWeightDiffBound macroWeightCoarse
  exact add_le_add hv hb

theorem J2_succ_le_with_macroWeightCoarse (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} (hE0 : 0 ≤ E0) {n : ℕ}
    (hmain : MainH1Bound m pm ex S E0 (n + 1))
    (hmainNext : MainH1Bound m pm ex S E0 (n + 2))
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : n + 1 < m.N)
    (hbox0 : LayerInExpanded m pm hyp S n)
    (hbox1 : LayerInExpanded m pm hyp S (n + 1))
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (n : ℝ) * m.dt) (htTe : (n : ℝ) * m.dt ≤ m.Te)
    (ht0' : 0 ≤ ((n + 1 : ℕ) : ℝ) * m.dt)
    (htTe' : ((n + 1 : ℕ) : ℝ) * m.dt ≤ m.Te)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      J2 m pm ex S (n + 1)
        ≤ -(HmacroNext m pm ex S (n + 1) - HmacroNext m pm ex S n) / m.dt
          + macroWeightCoarse hyp reg E0 / m.dt
          + ε * (normL2Sq m (dtErrT m ex S (n + 1))
              + normL2Sq m (dtErrCa m ex S (n + 1)))
          + C / ε := by
  obtain ⟨C, hC, hle⟩ := J2_succ_le_telescoped hyp tb ex S reg hrange hE0
    hmain hmainNext hcond hdx1 hk hbox1 hx0 hxL ht0' htTe' hε
  have hDprod := HmacroPrevCur_sub_HmacroNext_le_bound hyp tb ex S reg hE0
    hmain hcond (by omega : n < m.N) hbox0 hbox1 hx0 hxL ht0 htTe
  have hDcoarse := macroWeightDiffBound_le_coarse hyp ex S reg hmain
  have hDle : HmacroPrevCur m pm ex S (n + 1) - HmacroNext m pm ex S n
      ≤ macroWeightCoarse hyp reg E0 := hDprod.trans hDcoarse
  have hDdiv := div_le_div_of_nonneg_right hDle (le_of_lt m.dt_pos)
  refine ⟨C, hC, hle.trans ?_⟩
  linarith [hDdiv]

/-- Numerical–exact porosity difference at a node, controlled by the water
content error. -/
theorem abs_epsN_sub_ex_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j ≤ m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |epsN pm S.W k j - epsN pm ex.Wex k j|
      ≤ hyp.epsLip * |errW ex S k j| := by
  have hl := hyp.eps_lip (S.W k j) (ex.Wex k j)
    (hbox.W_low j hj) (hbox.W_high j hj)
    (by
      have h := (hrange.W_mem k hk j hj).1
      linarith [le_of_lt hyp.delta_pos])
    (by
      have h := (hrange.W_mem k hk j hj).2
      linarith [le_of_lt hyp.delta_pos])
  have hrel : S.W k j - ex.Wex k j = -errW ex S k j := by
    unfold errW
    ring
  rw [hrel, abs_neg] at hl
  simpa [epsN] using hl

/-- Numerical–exact face porosity difference, controlled by the averaged water
content error. -/
theorem abs_epsFace_sub_ex_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |epsFace pm S.W k j - epsFace pm ex.Wex k j|
      ≤ hyp.epsLip *
          avg (fun i => |errW ex S k i|) j := by
  have hEq : epsFace pm S.W k j - epsFace pm ex.Wex k j
      = avg (fun i => epsN pm S.W k i - epsN pm ex.Wex k i) j := by
    unfold epsFace
    have havg_sub : avg (fun i => epsN pm S.W k i) j
          - avg (fun i => epsN pm ex.Wex k i) j
        = avg (fun i => epsN pm S.W k i - epsN pm ex.Wex k i) j := by
      unfold avg
      ring
    exact havg_sub
  rw [hEq]
  have h := abs_avg_le (fun i => epsN pm S.W k i - epsN pm ex.Wex k i) j
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 := abs_epsN_sub_ex_le hyp ex S hrange hk hj0 hbox
  have h1 := abs_epsN_sub_ex_le hyp ex S hrange hk hjn hbox
  have hsum : |epsN pm S.W k j - epsN pm ex.Wex k j|
        + |epsN pm S.W k (j + 1) - epsN pm ex.Wex k (j + 1)|
      ≤ hyp.epsLip * (|errW ex S k j| + |errW ex S k (j + 1)|) := by
    linarith
  refine h.trans ?_
  unfold avg
  have hstep := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hfac : (1 / 2) * (hyp.epsLip
        * (|errW ex S k j| + |errW ex S k (j + 1)|))
      = hyp.epsLip * ((|errW ex S k j| + |errW ex S k (j + 1)|) / 2) := by ring
  rw [hfac] at hstep
  convert hstep using 1 <;> ring


theorem abs_S_T_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hbox : LayerInExpanded m pm hyp S k) (hj : j ≤ m.M) :
    |S.T k j| ≤ hyp.Tmin + hyp.Tmax + 2 * hyp.delta := by
  apply abs_le.mpr
  constructor
  · have h := hbox.T_low j hj
    unfold deltaA at h
    have hT := hyp.Tmin_le
    have hd := le_of_lt hyp.delta_pos
    have ht := le_of_lt hyp.Tmin_pos
    nlinarith [h, hT, hd, ht]
  · have h := hbox.T_high j hj
    unfold deltaA at h
    have hT := hyp.Tmin_le
    have hd := le_of_lt hyp.delta_pos
    have ht := le_of_lt hyp.Tmin_pos
    nlinarith [h, hT, hd, ht]

theorem abs_S_Ca_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm) (k j : ℕ)
    (hbox : LayerInExpanded m pm hyp S k) (hj : j ≤ m.M) :
    |S.Ca k j| ≤ hyp.Camin + hyp.Camax + 2 * hyp.delta := by
  apply abs_le.mpr
  constructor
  · have h := hbox.Ca_low j hj
    unfold deltaA at h
    have hC := hyp.Camin_le
    have hd := le_of_lt hyp.delta_pos
    have hc := le_of_lt hyp.Camin_pos
    nlinarith [h, hC, hd, hc]
  · have h := hbox.Ca_high j hj
    unfold deltaA at h
    have hC := hyp.Camin_le
    have hd := le_of_lt hyp.delta_pos
    have hc := le_of_lt hyp.Camin_pos
    nlinarith [h, hC, hd, hc]

theorem abs_ex_T_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k ≤ m.N)
    {j : ℕ} (hj : j ≤ m.M) :
    |ex.Tex k j| ≤ hyp.Tmax := by
  apply abs_le.mpr
  constructor
  · have h := (hrange.T_mem k hk j hj).1
    have hT := hyp.Tmin_le
    have ht := le_of_lt hyp.Tmin_pos
    linarith
  · exact (hrange.T_mem k hk j hj).2

theorem abs_ex_Ca_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k ≤ m.N)
    {j : ℕ} (hj : j ≤ m.M) :
    |ex.Caex k j| ≤ hyp.Camax := by
  apply abs_le.mpr
  constructor
  · have h := (hrange.Ca_mem k hk j hj).1
    have hC := hyp.Camin_le
    have hc := le_of_lt hyp.Camin_pos
    linarith
  · exact (hrange.Ca_mem k hk j hj).2


theorem abs_dxDiff_le (m : MeshSpec) (v : Grid) (j : ℕ) :
    |dxDiff m.dx v j| ≤ (|v (j + 1)| + |v j|) / m.dx := by
  unfold dxDiff
  rw [abs_div, abs_of_pos m.dx_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt m.dx_pos)
  exact (abs_sub _ _).trans (by rw [add_comm])

theorem abs_uDisc_sub_ex_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |uDisc m pm S.T S.Ca k j - uDisc m pm ex.Tex ex.Caex k j|
      ≤ |pm.Kx_mu * pm.Rv| *
        (((hyp.Tmin + hyp.Tmax + 2 * hyp.delta)
              * (|errCa ex S k j| + |errCa ex S k (j + 1)|)
            + (hyp.Camin + hyp.Camax + 2 * hyp.delta)
              * (|errT ex S k j| + |errT ex S k (j + 1)|)) / m.dx) := by
  let RT : ℝ := hyp.Tmin + hyp.Tmax + 2 * hyp.delta
  let RC : ℝ := hyp.Camin + hyp.Camax + 2 * hyp.delta
  let P : ℕ → ℝ := fun i => S.Ca k i * S.T k i - ex.Caex k i * ex.Tex k i
  have hrel : uDisc m pm S.T S.Ca k j - uDisc m pm ex.Tex ex.Caex k j
      = -(pm.Kx_mu * pm.Rv) * dxDiff m.dx P j := by
    unfold uDisc P dxDiff
    ring
  rw [hrel, abs_mul, abs_neg]
  have hRt : ∀ i, i ≤ m.M → |S.T k i| ≤ RT := by
    intro i hi
    dsimp only [RT]
    exact abs_S_T_le hyp S k i hbox hi
  have hRc : ∀ i, i ≤ m.M → |ex.Caex k i| ≤ RC := by
    intro i hi
    dsimp only [RC]
    have h := abs_ex_Ca_le hyp ex hrange hk hi
    have hc := le_of_lt hyp.Camin_pos
    have hd := le_of_lt hyp.delta_pos
    linarith
  have hp : ∀ i, i ≤ m.M → |P i| ≤ RT * |errCa ex S k i| + RC * |errT ex S k i| := by
    intro i hi
    have hEq : P i = (S.Ca k i - ex.Caex k i) * S.T k i
        + ex.Caex k i * (S.T k i - ex.Tex k i) := by
      dsimp only [P]
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hca : |S.Ca k i - ex.Caex k i| = |errCa ex S k i| := by
      dsimp only [errCa]
      rw [abs_sub_comm]
    have ht : |S.T k i - ex.Tex k i| = |errT ex S k i| := by
      dsimp only [errT]
      rw [abs_sub_comm]
    rw [hca, ht]
    have h1 := mul_le_mul_of_nonneg_right (hRt i hi)
      (abs_nonneg (errCa ex S k i))
    have h1' : |errCa ex S k i| * |S.T k i|
        ≤ RT * |errCa ex S k i| := by
      calc |errCa ex S k i| * |S.T k i|
          = |S.T k i| * |errCa ex S k i| := by ring
        _ ≤ RT * |errCa ex S k i| := h1
    exact add_le_add h1'
      (mul_le_mul_of_nonneg_right (hRc i hi) (abs_nonneg _))
  have hpj := hp j (le_of_lt hj)
  have hpj1 := hp (j + 1) (Nat.succ_le_of_lt hj)
  have hdist := abs_dxDiff_le m P j
  have hbound := hdist.trans (div_le_div_of_nonneg_right (add_le_add hpj1 hpj) (le_of_lt m.dx_pos))
  have htarget : |dxDiff m.dx P j|
      ≤ (RT * (|errCa ex S k j| + |errCa ex S k (j + 1)|)
          + RC * (|errT ex S k j| + |errT ex S k (j + 1)|)) / m.dx := by
    refine hbound.trans (le_of_eq ?_)
    ring
  dsimp only [RT, RC] at htarget ⊢
  exact mul_le_mul_of_nonneg_left htarget (abs_nonneg (pm.Kx_mu * pm.Rv))


noncomputable def TBoundAbs (hyp : H1H2H3 m pm) : ℝ :=
  hyp.Tmin + hyp.Tmax + 2 * hyp.delta

noncomputable def CaBoundAbs (hyp : H1H2H3 m pm) : ℝ :=
  hyp.Camin + hyp.Camax + 2 * hyp.delta

noncomputable def uDiscBoundAbs (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm) : ℝ :=
  |pm.Kx_mu * pm.Rv| * (2 * CaBoundAbs hyp * TBoundAbs hyp / m.dx)

theorem TBoundAbs_nonneg (hyp : H1H2H3 m pm) : 0 ≤ TBoundAbs hyp := by
  unfold TBoundAbs
  have ht := le_of_lt hyp.Tmin_pos
  have hT := hyp.Tmin_le
  have hd := le_of_lt hyp.delta_pos
  linarith

theorem CaBoundAbs_nonneg (hyp : H1H2H3 m pm) : 0 ≤ CaBoundAbs hyp := by
  unfold CaBoundAbs
  have hc := le_of_lt hyp.Camin_pos
  have hC := hyp.Camin_le
  have hd := le_of_lt hyp.delta_pos
  linarith

theorem abs_uDisc_num_le (hyp : H1H2H3 m pm) (S : FourVarSolution m pm)
    (k j : ℕ) (hbox : LayerInExpanded m pm hyp S k) (hj : j < m.M) :
    |uDisc m pm S.T S.Ca k j| ≤ uDiscBoundAbs m pm hyp := by
  have hrel : uDisc m pm S.T S.Ca k j
      = -(pm.Kx_mu * pm.Rv)
        * dxDiff m.dx (fun i => S.Ca k i * S.T k i) j := rfl
  rw [hrel, abs_mul, abs_neg]
  have hj0 : j ≤ m.M := le_of_lt hj
  have hj1 : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hT0 := abs_S_T_le hyp S k j hbox hj0
  have hT1 := abs_S_T_le hyp S k (j + 1) hbox hj1
  have hC0 := abs_S_Ca_le hyp S k j hbox hj0
  have hC1 := abs_S_Ca_le hyp S k (j + 1) hbox hj1
  have hp0 : |S.Ca k j * S.T k j| ≤ CaBoundAbs hyp * TBoundAbs hyp := by
    rw [abs_mul]
    have h := mul_le_mul hC0 hT0 (abs_nonneg _)
      (le_trans (abs_nonneg _) hC0)
    dsimp only [CaBoundAbs, TBoundAbs]
    exact h
  have hp1 : |S.Ca k (j + 1) * S.T k (j + 1)| ≤ CaBoundAbs hyp * TBoundAbs hyp := by
    rw [abs_mul]
    have h := mul_le_mul hC1 hT1 (abs_nonneg _)
      (le_trans (abs_nonneg _) hC1)
    dsimp only [CaBoundAbs, TBoundAbs]
    exact h
  have hdx := abs_dxDiff_le m (fun i => S.Ca k i * S.T k i) j
  have hs := add_le_add hp1 hp0
  have hdiv := div_le_div_of_nonneg_right hs (le_of_lt m.dx_pos)
  have hbound : |dxDiff m.dx (fun i => S.Ca k i * S.T k i) j|
      ≤ 2 * CaBoundAbs hyp * TBoundAbs hyp / m.dx := by
    refine hdx.trans (hdiv.trans (le_of_eq ?_))
    ring
  refine mul_le_mul_of_nonneg_left hbound (abs_nonneg _)


noncomputable def epsFaceDiffBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  hyp.epsLip * avg (fun i => |errW ex S k i|) j

noncomputable def uDiscDiffBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  |pm.Kx_mu * pm.Rv| *
    ((TBoundAbs hyp * (|errCa ex S k j| + |errCa ex S k (j + 1)|)
      + CaBoundAbs hyp * (|errT ex S k j| + |errT ex S k (j + 1)|)) / m.dx)

theorem abs_epsFace_ex_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M) :
    |epsFace pm ex.Wex k j| ≤ hyp.epsMax := by
  have hdom : ∀ i, i ≤ m.M → hyp.Wmin - hyp.delta ≤ ex.Wex k i
      ∧ ex.Wex k i ≤ hyp.Wmax + hyp.delta := by
    intro i hi
    have hiN := hrange.W_mem k hk i hi
    constructor <;> linarith [hiN.1, hiN.2, le_of_lt hyp.delta_pos]
  have hge := hyp.eps_ge (ex.Wex k j) (hdom j (le_of_lt hj)).1 (hdom j (le_of_lt hj)).2
  have hle := hyp.eps_ge (ex.Wex k (j + 1)) (hdom (j+1) (Nat.succ_le_of_lt hj)).1
    (hdom (j+1) (Nat.succ_le_of_lt hj)).2
  unfold epsFace avg
  have hnon0 : 0 ≤ epsN pm ex.Wex k j :=
    le_trans (le_of_lt hyp.epsMin_pos) hge
  have hnon1 : 0 ≤ epsN pm ex.Wex k (j + 1) :=
    le_trans (le_of_lt hyp.epsMin_pos) hle
  rw [abs_of_nonneg (div_nonneg (add_nonneg hnon0 hnon1) (by norm_num))]
  have hle0 := hyp.eps_le (ex.Wex k j) (hdom j (le_of_lt hj)).1 (hdom j (le_of_lt hj)).2
  have hle1 := hyp.eps_le (ex.Wex k (j + 1)) (hdom (j+1) (Nat.succ_le_of_lt hj)).1
    (hdom (j+1) (Nat.succ_le_of_lt hj)).2
  unfold epsN
  nlinarith

theorem abs_DeltaBcoef_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |DeltaBcoef m pm ex S k j|
      ≤ epsFaceDiffBound hyp ex S k j * uDiscBoundAbs m pm hyp
        + hyp.epsMax * uDiscDiffBound hyp ex S k j := by
  have hnum := abs_uDisc_num_le hyp S k j hbox hj
  have hdiff := abs_uDisc_sub_ex_le hyp ex S hrange hk hj hbox
  have hep := abs_epsFace_sub_ex_le hyp ex S hrange hk hj hbox
  have hE := abs_epsFace_ex_le hyp ex hrange hk hj
  have hprod := abs_mul_sub_mul_le
    (epsFace pm S.W k j) (uDisc m pm S.T S.Ca k j)
    (epsFace pm ex.Wex k j) (uDisc m pm ex.Tex ex.Caex k j)
  have heq : |DeltaBcoef m pm ex S k j|
      = |epsFace pm S.W k j * uDisc m pm S.T S.Ca k j
          - epsFace pm ex.Wex k j * uDisc m pm ex.Tex ex.Caex k j| := by
    simp only [DeltaBcoef, BcoefEx, Bcoef]
    ring_nf
    rw [← abs_neg]
    congr 1
    ring
  rw [heq]
  refine hprod.trans ?_
  have hMnn : 0 ≤ epsFaceDiffBound hyp ex S k j :=
    le_trans (abs_nonneg _) hep
  have h1 := (mul_le_mul_of_nonneg_right hep (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hnum hMnn)
  have hEmax : 0 ≤ hyp.epsMax :=
    le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le
  have h2 := mul_le_mul hE hdiff (abs_nonneg _) hEmax
  simpa only [epsFaceDiffBound, uDiscDiffBound, TBoundAbs, CaBoundAbs] using
    add_le_add h1 h2


theorem abs_DeltaAcoef_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |DeltaAcoef m pm ex S k j|
      ≤ |pm.Cva| *
          (epsFaceDiffBound hyp ex S k j * uDiscBoundAbs m pm hyp
            + hyp.epsMax * uDiscDiffBound hyp ex S k j) := by
  have hB := abs_DeltaBcoef_le hyp ex S hrange hk hj hbox
  have hEq : DeltaAcoef m pm ex S k j = pm.Cva * DeltaBcoef m pm ex S k j := by
    simp only [DeltaAcoef, Acoef, AcoefEx, DeltaBcoef, Bcoef, BcoefEx]
    ring
  rw [hEq, abs_mul]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg pm.Cva)


theorem abs_DeltaDface_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |DeltaDface m pm ex S k j|
      ≤ (pm.Da / pm.tau) * hyp.epsLip
          * avg (fun i => |errW ex S k i|) j := by
  let d : ℕ → ℝ := fun i => Dnode pm S.W k i - Dnode pm ex.Wex k i
  have hEq : DeltaDface m pm ex S k j = avg d j := by
    unfold DeltaDface DfaceEx Dface d
    unfold avg
    ring
  rw [hEq]
  have h := abs_avg_le d j
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hnode : ∀ i, i ≤ m.M → |d i|
      ≤ (pm.Da / pm.tau) * hyp.epsLip * |errW ex S k i| := by
    intro i hi
    have he := abs_epsN_sub_ex_le hyp ex S hrange hk hi hbox
    have hrel : d i = (pm.Da / pm.tau) * (epsN pm S.W k i - epsN pm ex.Wex k i) := by
      dsimp only [d, Dnode]
      ring
    rw [hrel, abs_mul, abs_of_nonneg
      (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left he
      (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
  have h0 := hnode j hj0
  have h1 := hnode (j + 1) hjn
  refine h.trans ?_
  have hs := add_le_add h0 h1
  have hhalf := div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)
  unfold avg
  convert hhalf using 1 <;> ring

theorem abs_DwN_sub_ex_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {i : ℕ} (hi : i ≤ m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |dwN pm S.W k i - dwN pm ex.Wex k i|
      ≤ hyp.DwLip * |errW ex S k i| := by
  have hl := hyp.Dw_lip (S.W k i) (ex.Wex k i)
    (hbox.W_low i hi) (hbox.W_high i hi)
    (by have h := (hrange.W_mem k hk i hi).1; linarith [le_of_lt hyp.delta_pos])
    (by have h := (hrange.W_mem k hk i hi).2; linarith [le_of_lt hyp.delta_pos])
  have hrel : S.W k i - ex.Wex k i = -errW ex S k i := by
    unfold errW
    ring
  rw [hrel, abs_neg] at hl
  exact hl

theorem abs_DeltaDwFace_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) {j : ℕ} (hj : j < m.M)
    (hbox : LayerInExpanded m pm hyp S k) :
    |DeltaDwFace m pm ex S k j|
      ≤ hyp.DwLip * avg (fun i => |errW ex S k i|) j := by
  have hEq : DeltaDwFace m pm ex S k j
      = avg (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) j := by
    unfold DeltaDwFace dwFaceEx dwFace
    unfold avg
    ring
  rw [hEq]
  have h := abs_avg_le (fun i => dwN pm S.W k i - dwN pm ex.Wex k i) j
  have hj0 : j ≤ m.M := le_of_lt hj
  have hjn : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have h0 := abs_DwN_sub_ex_le hyp ex S hrange hk hj0 hbox
  have h1 := abs_DwN_sub_ex_le hyp ex S hrange hk hjn hbox
  refine h.trans ?_
  have hs := add_le_add h0 h1
  have hhalf := div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)
  unfold avg
  convert hhalf using 1 <;> ring


theorem abs_divX_le (m : MeshSpec) (a : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    |divX m.dx a j| ≤ (|a j| + |a (j - 1)|) / m.dx := by
  unfold divX
  rw [abs_div, abs_of_pos m.dx_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt m.dx_pos)
  exact abs_sub _ _

theorem abs_divX_DeltaDface_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (m.M - 1)) :
    |divX m.dx (fun i => DeltaDface m pm ex S k i) j|
      ≤ (pm.Da / pm.tau) * hyp.epsLip
          * (avg (fun i => |errW ex S k i|) j
            + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by
  have hjlo : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjhi : j ≤ m.M - 1 := (Finset.mem_Icc.mp hj).2
  have hjM : j < m.M := by omega
  have hjm : j - 1 < m.M := by omega
  have hdx := abs_divX_le m (fun i => DeltaDface m pm ex S k i) hjlo
  have h0 := abs_DeltaDface_le hyp ex S hrange hk hjM hbox
  have h1 := abs_DeltaDface_le hyp ex S hrange hk hjm hbox
  have hs := add_le_add h0 h1
  have hdiv := div_le_div_of_nonneg_right hs (le_of_lt m.dx_pos)
  have heq : ((pm.Da / pm.tau) * hyp.epsLip
          * avg (fun i => |errW ex S k i|) j
        + (pm.Da / pm.tau) * hyp.epsLip
          * avg (fun i => |errW ex S k i|) (j - 1)) / m.dx
      = (pm.Da / pm.tau) * hyp.epsLip
          * (avg (fun i => |errW ex S k i|) j
            + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by ring
  exact hdx.trans (hdiv.trans (le_of_eq heq))

theorem abs_divX_DeltaDwFace_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k ≤ m.N) (hbox : LayerInExpanded m pm hyp S k)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (m.M - 1)) :
    |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
      ≤ hyp.DwLip
          * (avg (fun i => |errW ex S k i|) j
            + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by
  have hjlo : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjhi : j ≤ m.M - 1 := (Finset.mem_Icc.mp hj).2
  have hjM : j < m.M := by omega
  have hjm : j - 1 < m.M := by omega
  have hdx := abs_divX_le m (fun i => DeltaDwFace m pm ex S k i) hjlo
  have h0 := abs_DeltaDwFace_le hyp ex S hrange hk hjM hbox
  have h1 := abs_DeltaDwFace_le hyp ex S hrange hk hjm hbox
  have hs := add_le_add h0 h1
  have hdiv := div_le_div_of_nonneg_right hs (le_of_lt m.dx_pos)
  have heq : (hyp.DwLip * avg (fun i => |errW ex S k i|) j
        + hyp.DwLip * avg (fun i => |errW ex S k i|) (j - 1)) / m.dx
      = hyp.DwLip
          * (avg (fun i => |errW ex S k i|) j
            + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by ring
  exact hdx.trans (hdiv.trans (le_of_eq heq))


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


noncomputable def J4CoeffBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  |pm.Cva| *
    (epsFaceDiffBound hyp ex S k j * uDiscBoundAbs m pm hyp
      + hyp.epsMax * uDiscDiffBound hyp ex S k j)

theorem epsFaceDiffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : 0 ≤ epsFaceDiffBound hyp ex S k j := by
  unfold epsFaceDiffBound
  apply mul_nonneg hyp.epsLip_nonneg
  unfold avg
  positivity

theorem uDiscBoundAbs_nonneg (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm) :
    0 ≤ uDiscBoundAbs m pm hyp := by
  unfold uDiscBoundAbs
  apply mul_nonneg (abs_nonneg _)
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (by norm_num) (CaBoundAbs_nonneg hyp))
      (TBoundAbs_nonneg hyp)
  · exact le_of_lt m.dx_pos

theorem uDiscDiffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : 0 ≤ uDiscDiffBound hyp ex S k j := by
  unfold uDiscDiffBound
  apply mul_nonneg (abs_nonneg _)
  apply div_nonneg
  · apply add_nonneg
    · apply mul_nonneg (TBoundAbs_nonneg hyp)
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    · apply mul_nonneg (CaBoundAbs_nonneg hyp)
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · exact le_of_lt m.dx_pos

theorem J4CoeffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : 0 ≤ J4CoeffBound hyp ex S k j := by
  unfold J4CoeffBound
  apply mul_nonneg (abs_nonneg _)
  apply add_nonneg
  · exact mul_nonneg (epsFaceDiffBound_nonneg hyp ex S k j)
      (uDiscBoundAbs_nonneg m pm hyp)
  · exact mul_nonneg (le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le)
      (uDiscDiffBound_nonneg hyp ex S k j)

noncomputable def J4BCoeffBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  epsFaceDiffBound hyp ex S k j * uDiscBoundAbs m pm hyp
    + hyp.epsMax * uDiscDiffBound hyp ex S k j

theorem J4BCoeffBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : 0 ≤ J4BCoeffBound hyp ex S k j := by
  unfold J4BCoeffBound
  apply add_nonneg
  · exact mul_nonneg (epsFaceDiffBound_nonneg hyp ex S k j)
      (uDiscBoundAbs_nonneg m pm hyp)
  · exact mul_nonneg (le_trans (le_of_lt hyp.epsMin_pos) hyp.epsMin_le)
      (uDiscDiffBound_nonneg hyp ex S k j)

theorem J4CoeffBound_eq (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    J4CoeffBound hyp ex S k j = |pm.Cva| * J4BCoeffBound hyp ex S k j := rfl


noncomputable def J4convTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.range m.M,
    (J4CoeffBound hyp ex S k j * reg.ET
        * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
        * ((|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)
      + J4BCoeffBound hyp ex S k j * reg.ECa
        * (hyp.alphaCaMax / (1 - pm.eps0))
        * ((|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)))

theorem abs_J4conv_le_timeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k + 1 < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J4conv m pm ex S k| ≤ J4convTimeBound hyp ex S reg k := by
  have hconv : |J4conv m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.range m.M,
          (|DeltaAcoef m pm ex S k j| * |dxDiff m.dx (ex.Tex (k + 1)) j|
              * |avg (fun i => muT m pm S k i * dtErrT m ex S k i) j|
            + |DeltaBcoef m pm ex S k j|
              * |dxDiff m.dx (ex.Caex (k + 1)) j|
              * |avg (fun i => muC m pm S k i * dtErrCa m ex S k i) j|)) := by
    unfold J4conv
    rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
  refine hconv.trans ?_
  apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
  apply Finset.sum_le_sum
  intro j hj
  have hjM : j < m.M := Finset.mem_range.mp hj
  have hjle : j ≤ m.M := le_of_lt hjM
  have hj1le : j + 1 ≤ m.M := Nat.succ_le_of_lt hjM
  have hk0 : k ≤ m.N := by omega
  have hk1 : k + 1 ≤ m.N := by omega
  have hA := abs_DeltaAcoef_le hyp ex S hrange hk0 hjM hbox
  have hA' : |DeltaAcoef m pm ex S k j| ≤ J4CoeffBound hyp ex S k j := by
    simpa [J4CoeffBound, J4BCoeffBound] using hA
  have hB := abs_DeltaBcoef_le hyp ex S hrange hk0 hjM hbox
  have hB' : |DeltaBcoef m pm ex S k j| ≤ J4BCoeffBound hyp ex S k j := by
    simpa [J4BCoeffBound] using hB
  have hST := reg.T_slope (k + 1) hk1 j hjM
  have hSC := reg.Ca_slope (k + 1) hk1 j hjM
  have hAvgT := abs_avg_muT_dtErrT_le hyp ex S k j
    (fun i hi => hbox.T_low i hi) (fun i hi => hbox.T_high i hi)
    (fun i hi => hbox.Ca_low i hi) (fun i hi => hbox.Ca_high i hi)
    (fun i hi => hbox.W_low i hi) (fun i hi => hbox.W_high i hi)
    hjM (fun i hi => ⟨hx0 i hi, hxL i hi⟩) ht0 htTe
  have hAvgC := abs_avg_muC_dtErrCa_le hyp ex S k j
    (fun i hi => hbox.T_low i hi) (fun i hi => hbox.T_high i hi)
    (fun i hi => hbox.Ca_low i hi) (fun i hi => hbox.Ca_high i hi)
    (fun i hi => hbox.W_low i hi) (fun i hi => hbox.W_high i hi) hjM
  have hAT := mul_le_mul hA' hST (abs_nonneg _) (J4CoeffBound_nonneg hyp ex S k j)
  have hAT2 := mul_le_mul hAT hAvgT (abs_nonneg _)
    (mul_nonneg (J4CoeffBound_nonneg hyp ex S k j) reg.ET_nonneg)
  have hBC := mul_le_mul hB' hSC (abs_nonneg _) (J4BCoeffBound_nonneg hyp ex S k j)
  have hBC2 := mul_le_mul hBC hAvgC (abs_nonneg _)
    (mul_nonneg (J4BCoeffBound_nonneg hyp ex S k j) reg.ECa_nonneg)
  have hsum := add_le_add hAT2 hBC2
  convert hsum using 1 <;> ring


noncomputable def J4diffTimeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
    (((pm.Da / pm.tau) * hyp.epsLip
        * (avg (fun i => |errW ex S k i|) j
          + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx)
      * reg.ECa * (hyp.alphaCaMax / (1 - pm.eps0)) * |dtErrCa m ex S k j|
    + (hyp.DwLip
        * (avg (fun i => |errW ex S k i|) j
          + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx)
      * reg.EW * |dtErrW m ex S k j|))

theorem abs_J4diff_le_timeBound (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k + 1 < m.N)
    (hbox : LayerInExpanded m pm hyp S k) :
    |J4diff m pm ex S k| ≤ J4diffTimeBound hyp ex S reg k := by
  have hdiff : |J4diff m pm ex S k|
      ≤ m.dx * (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (|divX m.dx (fun i => DeltaDface m pm ex S k i) j|
              * |DeltaX m.dx (ex.Caex (k + 1)) j|
              * |muC m pm S k j * dtErrCa m ex S k j|
            + |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j|
              * |DeltaX m.dx (ex.Wex (k + 1)) j|
              * |dtErrW m ex S k j|)) := by
    unfold J4diff
    rw [abs_mul, abs_of_nonneg (le_of_lt m.dx_pos)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, mul_assoc]
    rfl
  refine hdiff.trans ?_
  apply mul_le_mul_of_nonneg_left _ (le_of_lt m.dx_pos)
  apply Finset.sum_le_sum
  intro j hj
  have hjlo : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjhi : j ≤ m.M - 1 := (Finset.mem_Icc.mp hj).2
  have hjM : j < m.M := by omega
  have hjm : j - 1 < m.M := by omega
  have hk0 : k ≤ m.N := by omega
  have hk1 : k + 1 ≤ m.N := by omega
  have hdivD := abs_divX_DeltaDface_le hyp ex S hrange hk0 hbox hj
  have hdivW := abs_divX_DeltaDwFace_le hyp ex S hrange hk0 hbox hj
  have hXCa := abs_DeltaX_le m (ex.Caex (k + 1)) hjlo
  have hXW := abs_DeltaX_le m (ex.Wex (k + 1)) hjlo
  have hSC0 := reg.Ca_slope (k + 1) hk1 j hjM
  have hSC1 := reg.Ca_slope (k + 1) hk1 (j - 1) hjm
  have hSW0 := reg.W_slope (k + 1) hk1 j hjM
  have hSW1 := reg.W_slope (k + 1) hk1 (j - 1) hjm
  have hXCa' : |DeltaX m.dx (ex.Caex (k + 1)) j| ≤ reg.ECa := by
    refine hXCa.trans ?_
    nlinarith [hSC0, hSC1]
  have hXW' : |DeltaX m.dx (ex.Wex (k + 1)) j| ≤ reg.EW := by
    refine hXW.trans ?_
    nlinarith [hSW0, hSW1]
  have hmuCa := abs_muC_le (m := m) (pm := pm) hyp S k j
    (hbox.T_low j (le_of_lt hjM)) (hbox.T_high j (le_of_lt hjM))
    (hbox.Ca_low j (le_of_lt hjM)) (hbox.Ca_high j (le_of_lt hjM))
    (hbox.W_low j (le_of_lt hjM)) (hbox.W_high j (le_of_lt hjM))
  have hmuCa' : |muC m pm S k j * dtErrCa m ex S k j|
      ≤ (hyp.alphaCaMax / (1 - pm.eps0)) * |dtErrCa m ex S k j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hmuCa (abs_nonneg _)
  have hnonD : 0 ≤ |divX m.dx (fun i => DeltaDface m pm ex S k i) j| := abs_nonneg _
  have hnonW : 0 ≤ |divX m.dx (fun i => DeltaDwFace m pm ex S k i) j| := abs_nonneg _
  have hnonMC : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    · linarith [hyp.eps0_lt_one]
  have h1 := mul_le_mul hdivD hXCa' (abs_nonneg _) (by
    exact le_trans (abs_nonneg _) hdivD)
  have h1' := mul_le_mul h1 hmuCa' (abs_nonneg _) (mul_nonneg (by
    exact le_trans (abs_nonneg _) hdivD) reg.ECa_nonneg)
  have h2 := mul_le_mul hdivW hXW' (abs_nonneg _) (by
    exact le_trans (abs_nonneg _) hdivW)
  have h2' := mul_le_mul_of_nonneg_right h2 (abs_nonneg (dtErrW m ex S k j))
  have hs := add_le_add h1' h2'
  convert hs using 1 <;> ring


theorem abs_J4_le_timeBounds (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k + 1 < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J4 m pm ex S k|
      ≤ J4convTimeBound hyp ex S reg k + J4diffTimeBound hyp ex S reg k := by
  have h1 := abs_J4conv_le_timeBound hyp ex S reg hrange hk hbox hx0 hxL ht0 htTe
  have h2 := abs_J4diff_le_timeBound hyp ex S reg hrange hk hbox
  exact (abs_J4_le m pm ex S k).trans (add_le_add h1 h2)


theorem J4convTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) :
    0 ≤ J4convTimeBound hyp ex S reg k := by
  unfold J4convTimeBound
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j hj
  apply add_nonneg
  · have hTmax : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
      apply div_nonneg
      · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
      · exact mul_nonneg (le_of_lt hyp.lamMin_pos) (by linarith [hyp.eps0_lt_one])
    have havg : 0 ≤ (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2 := by
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (J4CoeffBound_nonneg hyp ex S k j) reg.ET_nonneg) hTmax) havg
  · have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
      apply div_nonneg
      · exact le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
      · linarith [hyp.eps0_lt_one]
    have havg : 0 ≤ (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2 := by
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (J4BCoeffBound_nonneg hyp ex S k j) reg.ECa_nonneg) hCmax) havg

theorem J4diffTimeBound_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) :
    0 ≤ J4diffTimeBound hyp ex S reg k := by
  unfold J4diffTimeBound
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j hj
  apply add_nonneg
  · have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
      apply div_nonneg
      · exact le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
      · linarith [hyp.eps0_lt_one]
    have hcoef : 0 ≤ (hyp.alphaCaMax / (1 - pm.eps0)) := hCmax
    have havg : 0 ≤ avg (fun i => |errW ex S k i|) j
        + avg (fun i => |errW ex S k i|) (j - 1) := by
      unfold avg
      positivity
    have hdiv : 0 ≤ (pm.Da / pm.tau) * hyp.epsLip
        * (avg (fun i => |errW ex S k i|) j
          + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by
      apply div_nonneg
      · apply mul_nonneg
        · exact mul_nonneg (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
            hyp.epsLip_nonneg
        · exact havg
      · exact le_of_lt m.dx_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg hdiv reg.ECa_nonneg) hCmax) (abs_nonneg _)
  · have havg : 0 ≤ avg (fun i => |errW ex S k i|) j
        + avg (fun i => |errW ex S k i|) (j - 1) := by
      unfold avg
      positivity
    have hdiv : 0 ≤ hyp.DwLip
        * (avg (fun i => |errW ex S k i|) j
          + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by
      apply div_nonneg
      · exact mul_nonneg hyp.DwLip_nonneg havg
      · exact le_of_lt m.dx_pos
    exact mul_nonneg (mul_nonneg hdiv reg.EW_nonneg) (abs_nonneg _)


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

theorem sum_avg_young_le (A u : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) {eps : ℝ} (heps : 0 < eps) (M : ℕ) :
    (∑ j ∈ Finset.range M, A j * (|u j| + |u (j + 1)|) / 2)
      ≤ eps * ∑ i ∈ Finset.range (M + 1), u i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range M, A j ^ 2 := by
  have hpt : ∀ j ∈ Finset.range M,
      A j * (|u j| + |u (j + 1)|) / 2
        ≤ eps * (u j ^ 2 + u (j + 1) ^ 2) / 2 + A j ^ 2 / (4 * eps) := by
    intro j hj
    have y1 := young_abs_le (eps := eps) heps (a := u j) (b := A j)
    have y2 := young_abs_le (eps := eps) heps (a := u (j + 1)) (b := A j)
    have y1' : |u j| * A j ≤ eps * u j ^ 2 + A j ^ 2 / (4 * eps) := by
      simpa [abs_mul, abs_of_nonneg (hA j), abs_abs] using y1
    have y2' : |u (j + 1)| * A j ≤ eps * u (j + 1) ^ 2 + A j ^ 2 / (4 * eps) := by
      simpa [abs_mul, abs_of_nonneg (hA j), abs_abs] using y2
    have hEq : A j * (|u j| + |u (j + 1)|) / 2
        = (|u j| * A j + |u (j + 1)| * A j) / 2 := by ring
    rw [hEq]
    linarith
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hs
  have hpart1 : (∑ j ∈ Finset.range M, eps * (u j ^ 2 + u (j + 1) ^ 2) / 2)
      ≤ eps * ∑ i ∈ Finset.range (M + 1), u i ^ 2 := by
    calc (∑ j ∈ Finset.range M, eps * (u j ^ 2 + u (j + 1) ^ 2) / 2)
        = (eps / 2) * (∑ j ∈ Finset.range M, (u j ^ 2 + u (j + 1) ^ 2)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
      _ ≤ (eps / 2) * (2 * ∑ i ∈ Finset.range (M + 1), u i ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_pair_sq_le_two_sum u M) (by positivity)
      _ = eps * ∑ i ∈ Finset.range (M + 1), u i ^ 2 := by ring
  have hpart2 : (∑ j ∈ Finset.range M, A j ^ 2 / (4 * eps))
      = (1 / (4 * eps)) * ∑ j ∈ Finset.range M, A j ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
  rw [hpart2] at hs
  linarith [hpart1, hs]


noncomputable def J4convAY (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  J4CoeffBound hyp ex S k j * reg.ET
    * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))

noncomputable def J4convBC (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  J4BCoeffBound hyp ex S k j * reg.ECa
    * (hyp.alphaCaMax / (1 - pm.eps0))

noncomputable def J4convYoungConst (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 4) * ∑ j ∈ Finset.range m.M,
    (J4convAY hyp ex S reg k j ^ 2 + J4convBC hyp ex S reg k j ^ 2)

theorem J4convAY_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ J4convAY hyp ex S reg k j := by
  unfold J4convAY
  have hTmax : 0 ≤ hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
    · exact mul_nonneg (le_of_lt hyp.lamMin_pos) (by linarith [hyp.eps0_lt_one])
  exact mul_nonneg (mul_nonneg (J4CoeffBound_nonneg hyp ex S k j) reg.ET_nonneg) hTmax

theorem J4convBC_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ J4convBC hyp ex S reg k j := by
  unfold J4convBC
  have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    · linarith [hyp.eps0_lt_one]
  exact mul_nonneg (mul_nonneg (J4BCoeffBound_nonneg hyp ex S k j) reg.ECa_nonneg) hCmax

theorem J4convTimeBound_eq_sums (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) :
    J4convTimeBound hyp ex S reg k
      = m.dx * ((∑ j ∈ Finset.range m.M,
            J4convAY hyp ex S reg k j
              * (|dtErrT m ex S k j| + |dtErrT m ex S k (j + 1)|) / 2)
          + (∑ j ∈ Finset.range m.M,
            J4convBC hyp ex S reg k j
              * (|dtErrCa m ex S k j| + |dtErrCa m ex S k (j + 1)|) / 2)) := by
  unfold J4convTimeBound
  dsimp only [J4convAY, J4convBC]
  rw [Finset.sum_add_distrib]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

theorem J4convTimeBound_le_young (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ)
    {eps : ℝ} (heps : 0 < eps) :
    J4convTimeBound hyp ex S reg k
      ≤ 2 * eps * (normL2Sq m (dtErrT m ex S k)
          + normL2Sq m (dtErrCa m ex S k))
        + J4convYoungConst hyp ex S reg k / eps := by
  let A := J4convAY hyp ex S reg k
  let B := J4convBC hyp ex S reg k
  let t : ℕ → ℝ := fun j => |dtErrT m ex S k j|
  let c : ℕ → ℝ := fun j => |dtErrCa m ex S k j|
  have hA := sum_avg_young_le A t (fun j => J4convAY_nonneg hyp ex S reg k j) heps m.M
  have hB := sum_avg_young_le B c (fun j => J4convBC_nonneg hyp ex S reg k j) heps m.M
  have hA' : (∑ j ∈ Finset.range m.M, A j * (t j + t (j + 1)) / 2)
      ≤ eps * ∑ i ∈ Finset.range (m.M + 1), t i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, A j ^ 2 := by
    simpa [A, t, abs_abs] using hA
  have hB' : (∑ j ∈ Finset.range m.M, B j * (c j + c (j + 1)) / 2)
      ≤ eps * ∑ i ∈ Finset.range (m.M + 1), c i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, B j ^ 2 := by
    simpa [B, c, abs_abs] using hB
  have hEq := J4convTimeBound_eq_sums hyp ex S reg k
  change J4convTimeBound hyp ex S reg k ≤ _ at *
  rw [hEq]
  have hs := add_le_add hA' hB'
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt m.dx_pos)
  have hnormT := dx_sum_sq_le_two_norm m (dtErrT m ex S k)
  have hnormC := dx_sum_sq_le_two_norm m (dtErrCa m ex S k)
  have h1 : m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), (t i) ^ 2)
      ≤ 2 * eps * normL2Sq m (dtErrT m ex S k) := by
    calc m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), (t i) ^ 2)
        = eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1), (t i) ^ 2) := by ring
      _ ≤ eps * (2 * normL2Sq m (dtErrT m ex S k)) :=
          mul_le_mul_of_nonneg_left (by simpa [t] using hnormT) (le_of_lt heps)
      _ = 2 * eps * normL2Sq m (dtErrT m ex S k) := by ring
  have h2 : m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), (c i) ^ 2)
      ≤ 2 * eps * normL2Sq m (dtErrCa m ex S k) := by
    calc m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), (c i) ^ 2)
        = eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1), (c i) ^ 2) := by ring
      _ ≤ eps * (2 * normL2Sq m (dtErrCa m ex S k)) :=
          mul_le_mul_of_nonneg_left (by simpa [c] using hnormC) (le_of_lt heps)
      _ = 2 * eps * normL2Sq m (dtErrCa m ex S k) := by ring
  have hconst : m.dx * ((1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, A j ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, B j ^ 2)
      = J4convYoungConst hyp ex S reg k / eps := by
    unfold J4convYoungConst
    have hscalar : (1 / (4 * eps)) = (1 / 4 : ℝ) / eps := by
      field_simp [ne_of_gt heps]
    dsimp only [A, B]
    rw [hscalar]
    rw [Finset.sum_add_distrib]
    ring
  have hm' : m.dx * ((∑ j ∈ Finset.range m.M, A j * (t j + t (j + 1)) / 2)
        + (∑ j ∈ Finset.range m.M, B j * (c j + c (j + 1)) / 2))
      ≤ m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), t i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, A j ^ 2
        + (eps * ∑ i ∈ Finset.range (m.M + 1), c i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, B j ^ 2)) := hm
  have hrw : m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), t i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, A j ^ 2
        + (eps * ∑ i ∈ Finset.range (m.M + 1), c i ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, B j ^ 2))
      = m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), t i ^ 2)
        + m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1), c i ^ 2)
        + m.dx * ((1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, A j ^ 2
          + (1 / (4 * eps)) * ∑ j ∈ Finset.range m.M, B j ^ 2) := by ring
  rw [hrw] at hm'
  have hc := hconst
  linarith [hm', h1, h2, hc]


theorem sum_pointwise_abs_young_le (C u : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    {eps : ℝ} (heps : 0 < eps) (s : Finset ℕ) :
    (∑ j ∈ s, C j * |u j|)
      ≤ eps * ∑ j ∈ s, u j ^ 2 + (1 / (4 * eps)) * ∑ j ∈ s, C j ^ 2 := by
  have hpt : ∀ j ∈ s, C j * |u j| ≤ eps * u j ^ 2 + C j ^ 2 / (4 * eps) := by
    intro j hj
    have y := young_abs_le (eps := eps) heps (a := u j) (b := C j)
    have y' : |u j| * C j ≤ eps * u j ^ 2 + C j ^ 2 / (4 * eps) := by
      simpa [abs_mul, abs_of_nonneg (hC j), abs_abs] using y
    calc C j * |u j| = |u j| * C j := by ring
      _ ≤ eps * u j ^ 2 + C j ^ 2 / (4 * eps) := y'
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hs
  rw [← Finset.mul_sum] at hs
  have h2 : (∑ j ∈ s, C j ^ 2 / (4 * eps))
      = (1 / (4 * eps)) * ∑ j ∈ s, C j ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h2] at hs
  exact hs

noncomputable def J4diffYD (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  ((pm.Da / pm.tau) * hyp.epsLip
      * (avg (fun i => |errW ex S k i|) j
        + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx)
    * reg.ECa * (hyp.alphaCaMax / (1 - pm.eps0))

noncomputable def J4diffYW (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) : ℝ :=
  (hyp.DwLip
      * (avg (fun i => |errW ex S k i|) j
        + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx)
    * reg.EW

noncomputable def J4diffYoungConst (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  (m.dx / 4) * ∑ j ∈ Finset.Icc 1 (m.M - 1),
    (J4diffYD hyp ex S reg k j ^ 2 + J4diffYW hyp ex S reg k j ^ 2)

theorem J4diffYD_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ J4diffYD hyp ex S reg k j := by
  unfold J4diffYD
  have hCmax : 0 ≤ hyp.alphaCaMax / (1 - pm.eps0) := by
    apply div_nonneg
    · exact le_trans (le_of_lt hyp.alphaCaMin_pos) hyp.alphaCaMin_le
    · linarith [hyp.eps0_lt_one]
  have hEv : 0 ≤ avg (fun i => |errW ex S k i|) j
      + avg (fun i => |errW ex S k i|) (j - 1) := by
    unfold avg
    positivity
  have hdiv : 0 ≤ (pm.Da / pm.tau) * hyp.epsLip
      * (avg (fun i => |errW ex S k i|) j
        + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg
        (div_nonneg (le_of_lt hyp.Da_pos) (le_of_lt hyp.tau_pos))
        hyp.epsLip_nonneg) hEv
    · exact le_of_lt m.dx_pos
  exact mul_nonneg (mul_nonneg hdiv reg.ECa_nonneg) hCmax

theorem J4diffYW_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k j : ℕ) :
    0 ≤ J4diffYW hyp ex S reg k j := by
  unfold J4diffYW
  have hEv : 0 ≤ avg (fun i => |errW ex S k i|) j
      + avg (fun i => |errW ex S k i|) (j - 1) := by
    unfold avg
    positivity
  have hdiv : 0 ≤ hyp.DwLip
      * (avg (fun i => |errW ex S k i|) j
        + avg (fun i => |errW ex S k i|) (j - 1)) / m.dx := by
    apply div_nonneg
    · exact mul_nonneg hyp.DwLip_nonneg hEv
    · exact le_of_lt m.dx_pos
  exact mul_nonneg hdiv reg.EW_nonneg

theorem J4diffTimeBound_eq_sums (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) :
    J4diffTimeBound hyp ex S reg k
      = m.dx * ((∑ j ∈ Finset.Icc 1 (m.M - 1),
            J4diffYD hyp ex S reg k j * |dtErrCa m ex S k j|)
          + (∑ j ∈ Finset.Icc 1 (m.M - 1),
            J4diffYW hyp ex S reg k j * |dtErrW m ex S k j|)) := by
  unfold J4diffTimeBound
  dsimp only [J4diffYD, J4diffYW]
  rw [Finset.sum_add_distrib]

theorem J4diffTimeBound_le_young (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ)
    {eps : ℝ} (heps : 0 < eps) :
    J4diffTimeBound hyp ex S reg k
      ≤ 2 * eps * (normL2Sq m (dtErrCa m ex S k)
          + normL2Sq m (dtErrW m ex S k))
        + J4diffYoungConst hyp ex S reg k / eps := by
  let YD := J4diffYD hyp ex S reg k
  let YW := J4diffYW hyp ex S reg k
  let s : Finset ℕ := Finset.Icc 1 (m.M - 1)
  let c : ℕ → ℝ := fun j => |dtErrCa m ex S k j|
  let w : ℕ → ℝ := fun j => |dtErrW m ex S k j|
  have hD := sum_pointwise_abs_young_le YD c
    (fun j => J4diffYD_nonneg hyp ex S reg k j) heps s
  have hW := sum_pointwise_abs_young_le YW w
    (fun j => J4diffYW_nonneg hyp ex S reg k j) heps s
  have hD' : (∑ j ∈ s, YD j * c j)
      ≤ eps * ∑ j ∈ s, c j ^ 2 + (1 / (4 * eps)) * ∑ j ∈ s, YD j ^ 2 := by
    simpa [YD, c] using hD
  have hW' : (∑ j ∈ s, YW j * w j)
      ≤ eps * ∑ j ∈ s, w j ^ 2 + (1 / (4 * eps)) * ∑ j ∈ s, YW j ^ 2 := by
    simpa [YW, w] using hW
  have hEq := J4diffTimeBound_eq_sums hyp ex S reg k
  have hs := add_le_add hD' hW'
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt m.dx_pos)
  have hsub : ∀ u : ℕ → ℝ,
      (∑ j ∈ s, u j ^ 2) ≤ ∑ i ∈ Finset.range (m.M + 1), u i ^ 2 := by
    intro u
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [s, Finset.mem_Icc, Finset.mem_range] at hi ⊢
      omega
    · intro i hi _; exact sq_nonneg _
  have hnormC := dx_sum_sq_le_two_norm m (dtErrCa m ex S k)
  have hnormW := dx_sum_sq_le_two_norm m (dtErrW m ex S k)
  have h1 : m.dx * (eps * ∑ j ∈ s, c j ^ 2)
      ≤ 2 * eps * normL2Sq m (dtErrCa m ex S k) := by
    have hle := mul_le_mul_of_nonneg_left (hsub c)
      (by positivity : 0 ≤ eps)
    have hdx := mul_le_mul_of_nonneg_left hle (le_of_lt m.dx_pos)
    have hdx' : eps * (m.dx * ∑ j ∈ s, c j ^ 2)
        ≤ eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            c i ^ 2) := by
      have e1 : m.dx * (eps * ∑ j ∈ s, c j ^ 2)
          = eps * (m.dx * ∑ j ∈ s, c j ^ 2) := by ring
      have e2 : m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1),
            c i ^ 2)
          = eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            c i ^ 2) := by ring
      rwa [e1, e2] at hdx
    calc m.dx * (eps * ∑ j ∈ s, c j ^ 2)
        = eps * (m.dx * ∑ j ∈ s, c j ^ 2) := by ring
      _ ≤ eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            (dtErrCa m ex S k i) ^ 2) := by simpa [c] using hdx'
      _ ≤ eps * (2 * normL2Sq m (dtErrCa m ex S k)) :=
          mul_le_mul_of_nonneg_left hnormC (le_of_lt heps)
      _ = 2 * eps * normL2Sq m (dtErrCa m ex S k) := by ring
  have h2 : m.dx * (eps * ∑ j ∈ s, w j ^ 2)
      ≤ 2 * eps * normL2Sq m (dtErrW m ex S k) := by
    have hle := mul_le_mul_of_nonneg_left (hsub w)
      (by positivity : 0 ≤ eps)
    have hdx := mul_le_mul_of_nonneg_left hle (le_of_lt m.dx_pos)
    have hdx' : eps * (m.dx * ∑ j ∈ s, w j ^ 2)
        ≤ eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            w i ^ 2) := by
      have e1 : m.dx * (eps * ∑ j ∈ s, w j ^ 2)
          = eps * (m.dx * ∑ j ∈ s, w j ^ 2) := by ring
      have e2 : m.dx * (eps * ∑ i ∈ Finset.range (m.M + 1),
            w i ^ 2)
          = eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            w i ^ 2) := by ring
      rwa [e1, e2] at hdx
    calc m.dx * (eps * ∑ j ∈ s, w j ^ 2)
        = eps * (m.dx * ∑ j ∈ s, w j ^ 2) := by ring
      _ ≤ eps * (m.dx * ∑ i ∈ Finset.range (m.M + 1),
            (dtErrW m ex S k i) ^ 2) := by simpa [w] using hdx'
      _ ≤ eps * (2 * normL2Sq m (dtErrW m ex S k)) :=
          mul_le_mul_of_nonneg_left hnormW (le_of_lt heps)
      _ = 2 * eps * normL2Sq m (dtErrW m ex S k) := by ring
  have hconst : m.dx * ((1 / (4 * eps)) * ∑ j ∈ s, YD j ^ 2
        + (1 / (4 * eps)) * ∑ j ∈ s, YW j ^ 2)
      = J4diffYoungConst hyp ex S reg k / eps := by
    unfold J4diffYoungConst
    have hscalar : (1 / (4 * eps)) = (1 / 4 : ℝ) / eps := by
      field_simp [ne_of_gt heps]
    dsimp only [YD, YW, s]
    rw [hscalar]
    rw [Finset.sum_add_distrib]
    ring
  have hfinal : m.dx * ((∑ j ∈ s, YD j * c j) + (∑ j ∈ s, YW j * w j))
      ≤ 2 * eps * (normL2Sq m (dtErrCa m ex S k)
          + normL2Sq m (dtErrW m ex S k))
        + J4diffYoungConst hyp ex S reg k / eps := by
    have hrhs : m.dx * ((eps * ∑ j ∈ s, c j ^ 2
          + (1 / (4 * eps)) * ∑ j ∈ s, YD j ^ 2)
        + (eps * ∑ j ∈ s, w j ^ 2
          + (1 / (4 * eps)) * ∑ j ∈ s, YW j ^ 2))
        = m.dx * (eps * ∑ j ∈ s, c j ^ 2)
          + m.dx * (eps * ∑ j ∈ s, w j ^ 2)
          + m.dx * ((1 / (4 * eps)) * ∑ j ∈ s, YD j ^ 2
            + (1 / (4 * eps)) * ∑ j ∈ s, YW j ^ 2) := by ring
    rw [hrhs] at hm
    nlinarith [hm, h1, h2, hconst]
  rw [hEq]
  simpa [YD, YW, c, w, s] using hfinal


theorem abs_J4_le_young (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k + 1 < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {eps : ℝ} (heps : 0 < eps) :
    |J4 m pm ex S k|
      ≤ 8 * eps * Tdiss m ex S k
        + (J4convYoungConst hyp ex S reg k + J4diffYoungConst hyp ex S reg k) / eps := by
  have hbase := abs_J4_le_timeBounds hyp ex S reg hrange hk hbox hx0 hxL ht0 htTe
  have hc := J4convTimeBound_le_young hyp ex S reg k heps
  have hd := J4diffTimeBound_le_young hyp ex S reg k heps
  have hsum := hbase.trans (add_le_add hc hd)
  have hT := normL2Sq_dtErrT_le_Tdiss m ex S k
  have hC := normL2Sq_dtErrCa_le_Tdiss m ex S k
  have hW := normL2Sq_dtErrW_le_Tdiss m ex S k
  have hE : (J4convYoungConst hyp ex S reg k + J4diffYoungConst hyp ex S reg k) / eps
      = J4convYoungConst hyp ex S reg k / eps
        + J4diffYoungConst hyp ex S reg k / eps := by ring
  rw [hE]
  nlinarith [hsum, hT, hC, hW, heps]


noncomputable def J4YoungConst (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) : ℝ :=
  J4convYoungConst hyp ex S reg k + J4diffYoungConst hyp ex S reg k

theorem J4YoungConst_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (k : ℕ) :
    0 ≤ J4YoungConst hyp ex S reg k := by
  unfold J4YoungConst J4convYoungConst J4diffYoungConst
  apply add_nonneg
  · apply mul_nonneg (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
    apply Finset.sum_nonneg
    intro j hj
    positivity
  · apply mul_nonneg (div_nonneg (le_of_lt m.dx_pos) (by norm_num))
    apply Finset.sum_nonneg
    intro j hj
    positivity


theorem abs_J4_le_young_named (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {k : ℕ} (hk : k + 1 < m.N)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    {eps : ℝ} (heps : 0 < eps) :
    |J4 m pm ex S k|
      ≤ 8 * eps * Tdiss m ex S k + J4YoungConst hyp ex S reg k / eps := by
  simpa [J4YoungConst] using abs_J4_le_young hyp ex S reg hrange hk hbox hx0 hxL ht0 htTe heps


theorem MainH1Bound_abs_errW_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 n) {j : ℕ} (hj : j ≤ m.M) :
    |errW ex S n j| ≤ Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0) := by
  have hp := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m (v := errW ex S n) hj
  have h1 := normL2Sq_le_normH1Sq m (errW ex S n)
  have h2 := MainH1Bound_errW ex S h
  have hroot := Real.sqrt_le_sqrt (h1.trans h2)
  exact hp.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))

theorem MainH1Bound_abs_errT_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 n) {j : ℕ} (hj : j ≤ m.M) :
    |errT ex S n j| ≤ Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0) := by
  have hp := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m (v := errT ex S n) hj
  have h1 := normL2Sq_le_normH1Sq m (errT ex S n)
  have h2 := MainH1Bound_errT ex S h
  have hroot := Real.sqrt_le_sqrt (h1.trans h2)
  exact hp.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))

theorem MainH1Bound_abs_errCa_le (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {n : ℕ}
    (h : MainH1Bound m pm ex S E0 n) {j : ℕ} (hj : j ≤ m.M) :
    |errCa ex S n j| ≤ Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0) := by
  have hp := abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m (v := errCa ex S n) hj
  have h1 := normL2Sq_le_normH1Sq m (errCa ex S n)
  have h2 := MainH1Bound_errCa ex S h
  have hroot := Real.sqrt_le_sqrt (h1.trans h2)
  exact hp.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))


theorem epsFaceDiffBound_le_sqrt (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {k : ℕ} (h : MainH1Bound m pm ex S E0 k)
    {j : ℕ} (hj : j < m.M) :
    epsFaceDiffBound hyp ex S k j
      ≤ hyp.epsLip * (Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0)) := by
  have h0 := MainH1Bound_abs_errW_le hyp ex S h (j := j) (le_of_lt hj)
  have h1 := MainH1Bound_abs_errW_le hyp ex S h (j := j + 1) (Nat.succ_le_of_lt hj)
  have hnn : 0 ≤ Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0) := by positivity
  unfold epsFaceDiffBound avg
  have hs : |errW ex S k j| + |errW ex S k (j + 1)|
      ≤ 2 * (Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0)) := by linarith
  have hsdiv := div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)
  have hcore : (|errW ex S k j| + |errW ex S k (j + 1)|) / 2
      ≤ Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0) := by linarith
  exact mul_le_mul_of_nonneg_left hcore hyp.epsLip_nonneg


theorem uDiscDiffBound_le_sqrt (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) {E0 : ℝ} {k : ℕ} (h : MainH1Bound m pm ex S E0 k)
    {j : ℕ} (hj : j < m.M) :
    uDiscDiffBound hyp ex S k j
      ≤ |pm.Kx_mu * pm.Rv| *
        (2 * (Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0))
          * (TBoundAbs hyp + CaBoundAbs hyp) / m.dx) := by
  let A := Real.sqrt (2 / m.dx) * Real.sqrt (mainRHS m E0)
  have hA : 0 ≤ A := by positivity
  have ht0 := MainH1Bound_abs_errT_le hyp ex S h (j := j) (le_of_lt hj)
  have ht1 := MainH1Bound_abs_errT_le hyp ex S h (j := j + 1) (Nat.succ_le_of_lt hj)
  have hc0 := MainH1Bound_abs_errCa_le hyp ex S h (j := j) (le_of_lt hj)
  have hc1 := MainH1Bound_abs_errCa_le hyp ex S h (j := j + 1) (Nat.succ_le_of_lt hj)
  have hT := TBoundAbs_nonneg hyp
  have hC := CaBoundAbs_nonneg hyp
  have hnum : TBoundAbs hyp * (|errCa ex S k j| + |errCa ex S k (j + 1)|)
        + CaBoundAbs hyp * (|errT ex S k j| + |errT ex S k (j + 1)|)
      ≤ 2 * A * (TBoundAbs hyp + CaBoundAbs hyp) := by
    dsimp only [A]
    nlinarith [ht0, ht1, hc0, hc1, hA, hT, hC]
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt m.dx_pos)
  have hmul := mul_le_mul_of_nonneg_left hdiv (abs_nonneg (pm.Kx_mu * pm.Rv))
  exact hmul


end E2E
end FVMNew
