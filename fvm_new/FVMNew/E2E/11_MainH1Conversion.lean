import FVMNew.E2E.«09c_OldGradient»
import FVMNew.E2E.«10_TestedPrefix»
import FVMNew.E2E.«10_ZeroInitEndpoint»
import FVMNew.E2E.«11_LocalSchemeRows»

/-! # Conversion of the tested energy into the physical H¹ estimate

At the new node nothing is assumed about the solution except the tested
energy bound. The coefficients of the new gradients are evaluated on the
previous node, where the induction has already supplied its box. The flux
history uses the actual radial PDE consistency, including the centre row.
-/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Coercivity of the full energy: masses, three macro gradients, and radial gradient. -/
def mainH1cY (h : H1H2H3 m pm) : ℝ := min 1 (min (j2VolCmin h/2) (pm.df/m.Rf^2))

theorem mainH1cY_pos (h : H1H2H3 m pm) : 0 < mainH1cY h :=
  lt_min one_pos (lt_min (half_pos (j2VolCmin_pos h)) (div_pos h.df_pos (sq_pos_of_pos m.hRf)))

/-- Actual spatial part of the printed `MainH1Bound`. -/
def mainSpatial (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (n : ℕ) :=
  normH1Sq m (errT ex S n) + normH1Sq m (errCa ex S n) + normH1Sq m (errW ex S n) +
  normXRSq m (fun j => errEta ex S n j) + normDrXRSq m (fun j => errEta ex S n j)

theorem mainH1cY_mul_spatial_le_Y (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) {r : ℕ} (hr : r ≤ m.N) (box : LayerInExpanded m pm h S r) :
    mainH1cY h * mainSpatial ex S (r+1) ≤ Y m pm ex S (r+1) := by
  have h1 : mainH1cY h ≤ 1 := min_le_left _ _
  have h2 : mainH1cY h ≤ j2VolCmin h/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : mainH1cY h ≤ pm.df/m.Rf^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hgrad := oldGrad_succ_le_Hmacro h ex S reg hr box
  have hK := j2VolCmin_pos h
  rw [div_mul_eq_mul_div, le_div_iff₀ hK] at hgrad
  have gn : 0 ≤ oldGrad ex S (r+1) := add_nonneg (add_nonneg (normDxSq_nonneg m _) (normDxSq_nonneg m _)) (normDxSq_nonneg m _)
  have ha := mul_le_mul_of_nonneg_right h1 (E0_nonneg ex S (r+1))
  have hb := mul_le_mul_of_nonneg_right h2 gn
  have hc := mul_le_mul_of_nonneg_right h3 (normDrXRSq_nonneg m (errEta ex S (r+1)))
  unfold mainSpatial normH1Sq Y Hnext
  unfold E0 at *; unfold oldGrad at hgrad hb
  linarith only [ha,hb,hc,hgrad]

/-- A single coefficient multiplying the Gronwall bound; `max` charges the
spatial and temporal parts just once. The last term includes the integrated
radial truncation, independent of every mesh count. -/
def mainH1EStar (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (d : ExactRadialPDEData m pm ex) (G c0 : ℝ) :=
  max (1/mainH1cY h) ((2 + max 1 (m.Rf^2/2))/c0) * G + 2*m.Te*m.L*d.c4^2

theorem mainH1EStar_nonneg (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (d : ExactRadialPDEData m pm ex)
    {G c0 : ℝ} (hG : 0 ≤ G) : 0 ≤ mainH1EStar h d G c0 := by
  have hK := (div_nonneg zero_le_one (mainH1cY_pos h).le).trans (le_max_left (1/mainH1cY h) ((2 + max 1 (m.Rf^2/2))/c0))
  exact add_nonneg (mul_nonneg hK hG) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) m.hTe.le) m.hL.le) (sq_nonneg _))

private theorem flux_sq_from_rows (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (d : ExactRadialPDEData m pm ex)
    (reg : ExactRegularity m pm ex) {k : ℕ} (hk : k < m.N)
    (hq : ∀ j ≤ m.M, (qEta m pm ex S k j)^2 ≤ 2 * (2/m.Rf^2) * (normRadSq m (dtErrEta m ex S k j) +
      ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R4exInt m pm ex k j i)^2)) :
    normL2Sq m (qEta m pm ex S k) ≤ 2 * Tdiss m ex S k + 2*m.L*d.c4^2*(m.dx^2 + m.dt + m.dr^2)^2 := by
  let D := dtErrEta m ex S k
  let V j := ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R4exInt m pm ex k j i)^2
  let c := 2/m.Rf^2
  have hsq := (j1_radial_consistency_consequences ex reg hk (mul_nonneg d.c4_nonneg (add_nonneg (sq_nonneg _) m.dt_pos.le))
    (fun j hj i hi => abs_R4exInt_le_of_radialPDE d hk hj hi)).2
  have hs : normL2Sq m (qEta m pm ex S k) ≤ 2*(c*normXRSq m D) + 2*j1RadResidualSq m pm ex k := by
    calc _ ≤ m.dx * ∑ j ∈ Finset.range (m.M+1), trapW m.M j * (2*c*(normRadSq m (D j)+V j)) := by
              unfold normL2Sq ip; apply mul_le_mul_of_nonneg_left _ m.dx_pos.le; apply Finset.sum_le_sum
              intro j hj; rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left (hq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (trapW_nonneg _ _)
         _ = _ := by
              unfold normXRSq j1RadResidualSq
              change _ = 2*(c*(m.dx * _)) + 2*(c*(m.dx * (∑ j ∈ Finset.range (m.M+1), trapW m.M j * V j)))
              have hp (j : ℕ) : trapW m.M j * (2*c*(normRadSq m (D j) + V j)) = (2*c)*(trapW m.M j * normRadSq m (D j)) + (2*c)*(trapW m.M j * V j) := by ring
              simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hr : 0 ≤ m.dr^2+m.dt := add_nonneg (sq_nonneg _) m.dt_pos.le
  have ht : (m.dr^2+m.dt)^2 ≤ (m.dx^2+m.dt+m.dr^2)^2 := pow_le_pow_left₀ hr (by nlinarith [sq_nonneg m.dx]) 2
  have hdiff : c * normXRSq m D ≤ Tdiss m ex S k := by
    unfold Tdiss; dsimp only [c,D]; linarith only [normL2Sq_nonneg m (dtErrT m ex S k),normL2Sq_nonneg m (dtErrCa m ex S k),normL2Sq_nonneg m (dtErrW m ex S k)]
  rw [mul_pow] at hsq
  linarith only [hs,hdiff,hsq,mul_le_mul_of_nonneg_left ht (mul_nonneg m.hL.le (sq_nonneg d.c4))]

/-- Dissipation in the typeset theorem: the radial time error is *unweighted*. -/
def paperTdiss (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :=
  normL2Sq m (dtErrT m ex S k) + normL2Sq m (dtErrCa m ex S k) + normL2Sq m (dtErrW m ex S k) + normXRSq m (dtErrEta m ex S k)

def PaperMainH1Bound (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (E : ℝ) (n : ℕ) : Prop :=
  mainSpatial ex S n + m.dt * ∑ k ∈ Finset.range n, (paperTdiss ex S k + normL2Sq m (qEta m pm ex S k)) ≤ mainRHS m E

theorem paperTdiss_le_scaled (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    paperTdiss ex S k ≤ max 1 (m.Rf^2/2) * Tdiss m ex S k := by
  let A := normL2Sq m (dtErrT m ex S k) + normL2Sq m (dtErrCa m ex S k) + normL2Sq m (dtErrW m ex S k)
  let B := normXRSq m (dtErrEta m ex S k)
  let z := max 1 (m.Rf^2/2)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (normL2Sq_nonneg m _) (normL2Sq_nonneg m _)) (normL2Sq_nonneg m _)
  have hB : 0 ≤ B := normXRSq_nonneg m _
  have hz : 1 ≤ z*(2/m.Rf^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos m.hRf)]
    linarith only [le_max_right 1 (m.Rf^2/2)]
  change A+B ≤ z*(A+(2/m.Rf^2)*B)
  linarith only [mul_le_mul_of_nonneg_right (le_max_left 1 (m.Rf^2/2)) hA, mul_le_mul_of_nonneg_right hz hB]

private theorem mainH1_conversion (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) {r : ℕ} (hr : r < m.N)
    (box : LayerInExpanded m pm h S r) {G c0 : ℝ} (hc : 0 < c0)
    (hq : ∀ k ≤ r, ∀ j ≤ m.M, (qEta m pm ex S k j)^2 ≤ 2 * (2/m.Rf^2) * (normRadSq m (dtErrEta m ex S k j) +
      ∑ i ∈ Finset.range m.Mr, e2eRadW m i * (R4exInt m pm ex k j i)^2))
    (hgr : Y m pm ex S (r+1) + c0 * (m.dt * ∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤ G*(m.dx^2+m.dt+m.dr^2)^2) :
    MainH1Bound m pm ex S (mainH1EStar h d G c0) (r+1) ∧ PaperMainH1Bound m pm ex S (mainH1EStar h d G c0) (r+1) := by
  let z := max 1 (m.Rf^2/2)
  let K := max (1/mainH1cY h) ((2+z)/c0)
  let ρ := m.dx^2 + m.dt + m.dr^2
  let D := m.dt * ∑ k ∈ Finset.range (r+1), Tdiss m ex S k
  let X := mainSpatial ex S (r+1)
  let V := Y m pm ex S (r+1)
  let C := 2*m.L*d.c4^2
  have hdt := m.dt_pos.le
  have hD : 0 ≤ D := mul_nonneg hdt (Finset.sum_nonneg (fun k _ => Tdiss_nonneg ex S k))
  have hY := mainH1cY_mul_spatial_le_Y h ex S reg hr.le box
  change mainH1cY h * X ≤ V at hY
  have hV : 0 ≤ V := Y_succ_nonneg h ex S r box (fun _ hi => (tested_node_x hi).1) (fun _ hi => (tested_node_x hi).2)
    (mul_nonneg (Nat.cast_nonneg _) hdt) (node_t_le m hr.le)
  have hX : X ≤ K*V := by
    have hl : X ≤ V/mainH1cY h := (le_div_iff₀ (mainH1cY_pos h)).mpr (by rwa [mul_comm X])
    rw [div_eq_inv_mul] at hl
    exact hl.trans (by simpa only [K,one_div] using mul_le_mul_of_nonneg_right (le_max_left (1/mainH1cY h) ((2+z)/c0)) hV)
  have hK₀ : 0 ≤ K := (div_nonneg zero_le_one (mainH1cY_pos h).le).trans (le_max_left _ _)
  have hc' : 2+z ≤ K*c0 := (div_le_iff₀ hc).mp (le_max_right _ _)
  change V+c0*D ≤ G*ρ^2 at hgr
  have hcore : X+(2+z)*D ≤ (K*G)*ρ^2 := by
    linarith only [hX,mul_le_mul_of_nonneg_right hc' hD,mul_le_mul_of_nonneg_left hgr hK₀]
  have htime : m.dt * ((r+1:ℕ):ℝ) ≤ m.Te := by rw [mul_comm]; exact node_t_le m hr
  have hF (k : ℕ) (hk : k ≤ r) : normL2Sq m (qEta m pm ex S k) ≤ 2*Tdiss m ex S k+C*ρ^2 :=
    flux_sq_from_rows ex S d reg (hk.trans_lt hr) (hq k hk)
  have integrated (t : ℕ → ℝ) (ht : ∀ k, t k ≤ z * Tdiss m ex S k) :
      X + m.dt * ∑ k ∈ Finset.range (r+1), (t k + normL2Sq m (qEta m pm ex S k)) ≤ mainRHS m (mainH1EStar h d G c0) := by
    have hs := Finset.sum_le_sum (s := Finset.range (r+1)) (fun k hk => show t k + normL2Sq m (qEta m pm ex S k) ≤ (2+z)*Tdiss m ex S k + C*ρ^2 by
      linarith only [ht k, hF k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))])
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hp := mul_le_mul_of_nonneg_left hs hdt
    have hR := mul_le_mul_of_nonneg_right htime (show 0 ≤ C*ρ^2 from mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) m.hL.le) (sq_nonneg _)) (sq_nonneg _))
    change _ ≤ (K*G + 2*m.Te*m.L*d.c4^2)*ρ^2
    dsimp only [D] at hcore
    dsimp only [C] at hp hR
    rw [Finset.sum_add_distrib]
    linarith only [hp,hR,hcore]
  exact ⟨integrated _ (fun k => by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (m.Rf^2/2)) (Tdiss_nonneg ex S k)), integrated _ (paperTdiss_le_scaled ex S)⟩

/-- End-to-end conversion on a prefix. The radial flux estimate is derived
from the rows on this prefix; no information about a future row is required. -/
theorem mainH1Bounds_of_gronwall (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) {r : ℕ} (hr : r < m.N)
    (rows : SchemeOnPrefix m pm S r) (box : LayerInExpanded m pm h S r) {G c0 : ℝ} (hc : 0 < c0)
    (hgr : Y m pm ex S (r+1) + c0 * m.dt * (∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤ G*(m.dx^2+m.dt+m.dr^2)^2) :
    MainH1Bound m pm ex S (mainH1EStar h d G c0) (r+1) ∧ PaperMainH1Bound m pm ex S (mainH1EStar h d G c0) (r+1) :=
  mainH1_conversion h ex S reg d hr box hc
    (fun _ hk _ hj => PrefixRows.qEta_sq_le_radial ex S rows (hk.trans_lt hr) hj hk) (by rwa [← mul_assoc])

theorem mainH1Bounds_zero_of_initial (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hi : InitialMatch ex S) {E : ℝ} (hE : 0 ≤ E) : MainH1Bound m pm ex S E 0 ∧ PaperMainH1Bound m pm ex S E 0 := by
  have hm : E0 m ex S 0 ≤ 0 := by simpa only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using E0_zero_init_endpoint ex S hi 0 zero_lt_one
  have hg := oldGrad_zero_of_initialMatch hi
  have hf := normDrXRSq_zero_of_match hi
  unfold E0 at hm; unfold oldGrad at hg
  have he := mul_nonneg hE (sq_nonneg (m.dx^2+m.dt+m.dr^2))
  constructor <;> simp only [PaperMainH1Bound,mainSpatial,MainH1Bound,normH1Sq,mainRHS,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] <;> linarith only [hm,hg,hf,he]

end FVMNew.E2E
