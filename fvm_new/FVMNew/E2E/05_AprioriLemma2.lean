import FVMNew.E2E.«04_ErrorEquations»
import FVMNew.SobolevDisc

/-!
# E2E 05: a priori Lemma 2

Blueprint module 5.  This file defines the paper's small-mesh constants and
induction predicate, converts the new norms to the existing `l2sq/slopeSq`
lemmas, and starts the pointwise `L^infty` and slope conclusions of Lemma 2.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- The paper's macro range margin `δ`. -/
def deltaA (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm) : ℝ :=
  min 1 (min (hyp.Tmin / 2)
    (min (hyp.Camin / 2) (min (hyp.Wmin / 2)
      (1 / 2 * (pm.rhow * pm.eps0 / (pm.rho * (1 - pm.eps0)) - hyp.Wmax)))))

/-- The paper's bound-water margin `δ_f`. -/
def deltaF (hyp : H1H2H3 m pm) : ℝ :=
  min 1 (hyp.Cfmin / 2)

/-- `s_0 = sqrt(E_0) (dx^2 + dt + dr^2)`. -/
def s0 (m : MeshSpec) (E0 : ℝ) : ℝ :=
  Real.sqrt E0 * (m.dx ^ 2 + m.dt + m.dr ^ 2)

/-- Apriori step condition `eq:apriori_cond`. -/
def AprioriStepCond (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (E0 : ℝ) : Prop :=
  s0 m E0 / Real.sqrt m.dx ≤
      min (deltaA m pm hyp / Real.sqrt (1 + 1 / m.L))
        (min 1 (m.Rf * deltaF hyp / 4)) ∧
  tb.cavg * m.dr ^ 2 ≤ deltaF hyp / 2

/-- Right-hand side `E_0 (dx^2 + dt + dr^2)^2`. -/
def mainRHS (m : MeshSpec) (E0 : ℝ) : ℝ :=
  E0 * (m.dx ^ 2 + m.dt + m.dr ^ 2) ^ 2

/-- The paper's discrete `H^1` bound at layer `n`. -/
def MainH1Bound (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (E0 : ℝ) (n : ℕ) : Prop :=
  normH1Sq m (errT ex S n) + normH1Sq m (errCa ex S n)
      + normH1Sq m (errW ex S n)
      + normXRSq m (fun j => errEta ex S n j)
      + normDrXRSq m (fun j => errEta ex S n j)
      + m.dt * ∑ k ∈ Finset.range n,
          (Tdiss m ex S k + normL2Sq m (fun j => qEta m pm ex S k j))
    ≤ mainRHS m E0

/-- Induction hypothesis `IndHyp E0 l`. -/
def IndHyp (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (E0 : ℝ) (l : ℕ) : Prop :=
  ∀ n ≤ l, MainH1Bound m pm ex S E0 n

/-- New macro `L²` norm equals the existing Sobolev `l2sq`. -/
theorem normL2Sq_eq_l2sq (m : MeshSpec) (v : Grid) :
    normL2Sq m v = FVMNew.l2sq m.M m.dx v := by
  unfold normL2Sq FVM.ip FVMNew.l2sq FVMNew.wMac FVM.trapW
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- New macro `H¹` semi-norm equals the existing `slopeSq`. -/
theorem normDxSq_eq_slopeSq (hm : m.dx ≠ 0) (v : Grid) :
    normDxSq m v = FVMNew.slopeSq m.M m.dx v := by
  unfold normDxSq FVM.ipGrad FVMNew.slopeSq FVM.dxDiff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hm]

/-- The macro range margin is strictly positive. -/
theorem deltaA_pos (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm) :
    0 < deltaA m pm hyp := by
  unfold deltaA
  have hgap : 0 < pm.rhow * pm.eps0 / (pm.rho * (1 - pm.eps0)) - hyp.Wmax := by
    have hden : 0 < pm.rho * (1 - pm.eps0) :=
      mul_pos hyp.rho_pos (by linarith [hyp.eps0_lt_one])
    rw [sub_pos]
    exact hyp.Wgap
  refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · linarith [hyp.Tmin_pos]
  · linarith [hyp.Camin_pos]
  · linarith [hyp.Wmin_pos]
  · linarith

/-- The bound-water margin is strictly positive. -/
theorem deltaF_pos (hyp : H1H2H3 m pm) : 0 < deltaF hyp := by
  unfold deltaF
  exact lt_min (by norm_num) (by linarith [hyp.Cfmin_pos])

/-- `s_0` is nonnegative. -/
theorem s0_nonneg (m : MeshSpec) {E0 : ℝ} (hE0 : 0 ≤ E0) : 0 ≤ s0 m E0 := by
  unfold s0
  have hdt : 0 ≤ m.dt := le_of_lt m.dt_pos
  positivity

/-- The macro `L²` energy is nonnegative. -/
theorem normL2Sq_nonneg (m : MeshSpec) (v : Grid) : 0 ≤ normL2Sq m v := by
  unfold normL2Sq FVM.ip
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j _
  have hw : 0 ≤ FVM.trapW m.M j := FVM.trapW_nonneg m.M j
  have h := mul_nonneg hw (sq_nonneg (v j))
  nlinarith

/-- The macro gradient energy is nonnegative. -/
theorem normDxSq_nonneg (m : MeshSpec) (v : Grid) : 0 ≤ normDxSq m v := by
  unfold normDxSq FVM.ipGrad
  apply mul_nonneg (le_of_lt m.dx_pos)
  apply Finset.sum_nonneg
  intro j _
  exact mul_self_nonneg _

/-- The macro discrete `H¹` norm squared is nonnegative. -/
theorem normH1Sq_nonneg (m : MeshSpec) (v : Grid) : 0 ≤ normH1Sq m v := by
  unfold normH1Sq
  exact add_nonneg (normL2Sq_nonneg m v) (normDxSq_nonneg m v)

end E2E
end FVMNew
