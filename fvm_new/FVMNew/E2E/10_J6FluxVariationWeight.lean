import FVMNew.E2E.«10_J6FluxVariationNorm»
import FVMNew.E2E.«09i_CleanJ2VolRate»

noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j6WeightSlope (t w : ℝ) := 2 * |t| + |w|
private theorem affine_bound {a t w x y z b : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) (hz : |z| ≤ b) :
    a+t*|x|+t*|y|+w*|z| ≤ |a| + j6WeightSlope t w * b := by
  calc _ ≤ |a| + |t| * b + |t| * b + |w| * b := by
             have ht := le_abs_self t; have hw := le_abs_self w; have ha := le_abs_self a; gcongr
       _ = _ := by unfold j6WeightSlope; ring

private theorem face_bound {v₀ v₁ t a b : ℝ} {f g : Grid} {j : ℕ} (ht : 0 ≤ t)
    (hh : |v₁-v₀| ≤ (t*f j+t*f (j+1))/2) (h₀ : f j ≤ a+b*g j) (h₁ : f (j+1) ≤ a+b*g (j+1)) :
    |v₁-v₀| ≤ t*(a+b*avg g j) := by
  apply hh.trans
  calc _ ≤ (t*(a+b*g j)+t*(a+b*g (j+1)))/2 := by gcongr
       _ = _ := by unfold avg; ring

theorem j6MuC_inc (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k j : ℕ} (hk : k < m.N) (hj : j < m.M)
    (b₀ : LayerInExpanded m pm h S k) (b₁ : LayerInExpanded m pm h S (k+1)) :
    |avg (muC m pm S (k+1)) j-avg (muC m pm S k) j| ≤ m.dt*(|muCTimeA0 h reg| +
      j6WeightSlope (muCTimeACT h) (muCTimeACW h) * avg (j6Amp ex S k) j) := by
  have hμ := abs_avg_muC_time_step_le h ex S reg hk hj b₀ b₁
  have hh : |avg (muC m pm S (k+1)) j-avg (muC m pm S k) j| ≤ (muCTimeBound h ex S reg k j+muCTimeBound h ex S reg k (j+1))/2 := by
    dsimp only [muCTimeBound]; convert hμ using 2 <;> ring
  simp_rw [muCTimeBound_eq_dt_mul_rate] at hh
  have node (i : ℕ) : j2MuCRate h ex S reg k i ≤ |muCTimeA0 h reg| + j6WeightSlope (muCTimeACT h) (muCTimeACW h)*j6Amp ex S k i := by
    have H := (j6Amp_bounds ex S k i).2.2
    exact affine_bound H.1 H.2.1 H.2.2.1
  exact face_bound m.dt_pos.le hh (node j) (node (j+1))

theorem j6_node_x_le (m : MeshSpec) (i : ℕ) (hi : i ≤ m.M) : (i : ℝ)*m.dx ≤ m.L := by
  cases i with
  | zero => simpa using m.hL.le
  | succ i => exact node_x_succ_le m hi

theorem j6MuT_inc (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {k j : ℕ} (hk : k < m.N) (hj : j < m.M)
    (b₀ : LayerInExpanded m pm h S k) (b₁ : LayerInExpanded m pm h S (k+1)) :
    |avg (muT m pm S (k+1)) j-avg (muT m pm S k) j| ≤ m.dt*(|muTTimeA0 h reg| +
      j6WeightSlope (muTTimeAT h) (muTTimeAW h) * avg (j6Amp ex S k) j) := by
  have hμ := abs_avg_muT_time_step_le h ex S reg hk hj b₀ b₁
    (fun i _ => mul_nonneg (Nat.cast_nonneg i) m.dx_pos.le) (j6_node_x_le m)
  have hh : |avg (muT m pm S (k+1)) j-avg (muT m pm S k) j| ≤ (muTTimeBound h ex S reg k j+muTTimeBound h ex S reg k (j+1))/2 := by
    dsimp only [muTTimeBound]; convert hμ using 2 <;> ring
  simp_rw [muTTimeBound_eq_dt_mul_rate] at hh
  have node (i : ℕ) : j2MuTRate h ex S reg k i ≤ |muTTimeA0 h reg| + j6WeightSlope (muTTimeAT h) (muTTimeAW h)*j6Amp ex S k i := by
    have H := (j6Amp_bounds ex S k i).2.2
    exact affine_bound H.1 H.2.1 H.2.2.1
  exact face_bound m.dt_pos.le hh (node j) (node (j+1))
end FVMNew.E2E
