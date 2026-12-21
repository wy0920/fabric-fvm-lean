import FVMNew.E2E.«10_TestedPrefix»
import FVMNew.E2E.«10_J6FaceBudget»
import FVMNew.E2E.«10_J6BndBound»

/-! Both spatial corrections in the time-SBP identity. In particular the
vapor endpoint remainder uses a share of the same Young budget, not a
mesh-only forcing term. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

theorem TestedPrefix.macro_nonneg (p : TestedPrefix h tb ex S E r) {k : ℕ} (hk : k ≤ r) :
    0 ≤ HmacroNext m pm ex S k :=
  HmacroNext_nonneg h ex S k (p.box hk) (fun _ hj => (tested_node_x hj).1)
    (fun _ hj => (tested_node_x hj).2) (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le)
    (node_t_le m (hk.trans p.time_lt.le))

theorem TestedPrefix.lag_nonneg (p : TestedPrefix h tb ex S E r) {k : ℕ} (hk : k ≤ r) :
    0 ≤ j2Lag (HmacroNext m pm ex S) k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact p.macro_nonneg (by omega : k ≤ r)

def j6CorrCE (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) (ε : ℝ) :=
  j6SpatialCE h reg (ε/2) + j6BndCoef h reg ^ 2 / (2*(ε/2)) * (2/j2VolCmin h)

theorem j6CorrCE_nonneg (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ j6CorrCE h reg ε := by
  have := j2VolCmin_pos h
  unfold j6CorrCE j6SpatialCE
  positivity

theorem abs_j6Corr_prefix (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {ε : ℝ} (hε : 0 < ε) :
    |m.dt*∑ k ∈ Finset.range (r+1), (j6SpatialCorr m pm ex S k - J6bnd m pm ex S k)| ≤
      ε*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) + j6CorrCE h reg ε*m.dt*
      (∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k)) := by
  have half : 0 < ε/2 := by positivity
  have hs : 0 ≤ j6SpatialCE h reg (ε/2) := by unfold j6SpatialCE; positivity
  have hz := j2VolCmin_pos h
  have hb : 0 ≤ j6BndCoef h reg ^ 2 / (2*(ε/2))*(2/j2VolCmin h) := by positivity
  have row (k : ℕ) (hk : k ≤ r) : |j6SpatialCorr m pm ex S k - J6bnd m pm ex S k| ≤
      ε*Tdiss m ex S k + j6CorrCE h reg ε*(j2Lag (HmacroNext m pm ex S) k + E0 m ex S k) := by
    have a := abs_j6SpatialCorr_le h tb ex S reg p.ranges p.quad p.energy_nonneg (hk.trans_lt p.time_lt)
      (p.previous k hk) p.mesh p.dx_le hmesh (p.box hk) half
    have b := abs_J6bnd_le_j2Lag h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh p.dx_le
      (hk.trans_lt p.time_lt) (fun i hi => p.previous i (hi.trans hk)) p.initial half
    have s := mul_le_mul_of_nonneg_left (j6FaceOld_le_E0 ex S k) hs
    have z := mul_nonneg hs (p.lag_nonneg hk)
    have u := mul_nonneg hb (E0_nonneg ex S k)
    refine (abs_sub _ _).trans ?_
    unfold j6CorrCE
    linarith only [a,b,s,z,u]
  rw [abs_mul, abs_of_pos m.dt_pos]
  have sum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.range (r+1))
    (fun k hk => row k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sum ⊢
  linarith only [mul_le_mul_of_nonneg_left sum m.dt_pos.le]

end FVMNew.E2E
