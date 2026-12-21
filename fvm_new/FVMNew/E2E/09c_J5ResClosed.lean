import FVMNew.E2E.«09c_TruncationHyp»
import FVMNew.E2E.«09c_CleanJ4»
import FVMNew.E2E.«08b_MasterAssembly»

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Young absorption for one actual interior defect; the spatial measure costs at most L. -/
private theorem res_channel (m : MeshSpec) (b v : Grid) {C ρ ε : ℝ} (hε : 0 < ε)
    (hb : ∀ j ∈ Finset.Icc 1 (m.M-1), |b j| ≤ C * ρ) :
    |m.dx * ∑ j ∈ Finset.Icc 1 (m.M-1), b j * v j| ≤
      ε * normL2Sq m v + m.L * (C * ρ)^2 / (4*ε) := by
  let I := Finset.Icc 1 (m.M-1)
  let D := (C * ρ)^2 / (4*ε)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpt (j : ℕ) (hj : j ∈ I) : |b j * v j| ≤ ε * v j ^ 2 + D := by
    have h1 := mul_le_mul_of_nonneg_right (hb j hj) (abs_nonneg (v j))
    rw [abs_mul]
    refine h1.trans ?_
    have hy := young_abs_le (a := v j) (b := C * ρ) hε
    have hpos := (abs_nonneg (b j)).trans (hb j hj)
    simpa only [abs_mul, abs_of_nonneg hpos, mul_comm (C*ρ), D] using hy
  calc _ ≤ m.dx * ∑ j ∈ I, |b j * v j| := by
          rw [abs_mul, abs_of_pos m.dx_pos]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) m.dx_pos.le
       _ ≤ m.dx * ∑ j ∈ I, (ε * v j ^ 2 + D) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) m.dx_pos.le
       _ = ε * (m.dx * ∑ j ∈ I, v j ^ 2) + (m.dx * I.card) * D := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
       _ ≤ ε * normL2Sq m v + m.L * D := add_le_add
          (mul_le_mul_of_nonneg_left (dx_sum_Icc_sq_le_normL2Sq m v) hε.le)
          (mul_le_mul_of_nonneg_right (dx_card_Icc_le_L m) hD)
       _ = _ := by dsimp only [D]; ring

def j5ResCE (hyp : H1H2H3 m pm) (tb : TruncationBounds) (ε : ℝ) : ℝ :=
  m.L * ((tb.c1 * (hyp.alphaTMax / (hyp.lamMin * (1-pm.eps0))))^2 +
    (tb.c2 * (hyp.alphaCaMax / (1-pm.eps0)))^2 + tb.c3^2) / (4*ε)

set_option maxHeartbeats 2000000 in
theorem abs_J5res_le_closed (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (tr : TruncationHyp m pm ex tb)
    {k : ℕ} (hk : k < m.N) (box : LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε) :
    |J5res m pm ex S k| ≤ ε * Tdiss m ex S k + j5ResCE hyp tb ε * (m.dx^2 + m.dt)^2 := by
  let T := hyp.alphaTMax / (hyp.lamMin * (1-pm.eps0))
  let C := hyp.alphaCaMax / (1-pm.eps0)
  let ρ := m.dx^2 + m.dt
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity [m.dt_pos]
  have hb (j : ℕ) (hj : j ∈ Finset.Icc 1 (m.M-1)) : |muT m pm S k j| ≤ T ∧ |muC m pm S k j| ≤ C := by
    have hM := m.hM
    have h := (Finset.mem_Icc.mp hj).2
    have hjM : j ≤ m.M := by omega
    have hxL : (j : ℝ)*m.dx ≤ m.L := by
      cases j with
      | zero => simpa using m.hL.le
      | succ i => exact node_x_succ_le m hjM
    exact ⟨abs_muT_le hyp S k j (box.T_low j hjM) (box.T_high j hjM) (box.Ca_low j hjM)
      (box.Ca_high j hjM) (box.W_low j hjM) (box.W_high j hjM) (by positivity [m.dx_pos]) hxL
      (by positivity [m.dt_pos]) (node_t_le m hk.le), abs_muC_le hyp S k j (box.T_low j hjM)
      (box.T_high j hjM) (box.Ca_low j hjM) (box.Ca_high j hjM) (box.W_low j hjM) (box.W_high j hjM)⟩
  have hT := res_channel m (fun j => R1ex m pm ex k j * muT m pm S k j) (dtErrT m ex S k)
    (C := tb.c1*T) (ρ := ρ) hε (by
      intro j hj
      rw [abs_mul]
      calc _ ≤ (tb.c1 * ρ) * T := mul_le_mul (tr.interiorT k hk j hj) (hb j hj).1 (abs_nonneg _) (mul_nonneg tb.c1_nonneg hρ)
           _ = _ := by ring)
  have hC := res_channel m (fun j => R2ex m pm ex k j * muC m pm S k j) (dtErrCa m ex S k)
    (C := tb.c2*C) (ρ := ρ) hε (by
      intro j hj
      rw [abs_mul]
      calc _ ≤ (tb.c2 * ρ) * C := mul_le_mul (tr.interiorC k hk j hj) (hb j hj).2 (abs_nonneg _) (mul_nonneg tb.c2_nonneg hρ)
           _ = _ := by ring)
  have hW := res_channel m (R3ex m pm ex k) (dtErrW m ex S k) (hε := hε) (tr.interiorW k hk)
  unfold J5res
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  have hend := add_le_add (add_le_add hT hC) hW
  refine hend.trans ?_
  have hrad := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have ht : 0 ≤ ε * (2 / m.Rf^2) * normXRSq m (fun j => dtErrEta m ex S k j) := by positivity
  dsimp only [ρ, T, C, j5ResCE, Tdiss]
  convert (le_add_of_nonneg_right ht : _ ≤ _ + ε * (2 / m.Rf^2) * normXRSq m (fun j => dtErrEta m ex S k j)) using 1
  ring

end FVMNew.E2E
