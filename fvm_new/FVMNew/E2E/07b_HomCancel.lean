import FVMNew.E2E.«07b_RadialHomEnergy»
import FVMNew.E2E.«07b_HomMacroTest»

/-! # Coupled homogeneous energy budget (eq. `hom_T_Ca`)

The three shared fields identify the macro and radial tests. No estimate of the
normal boundary flux is used. The remainder retains the signs of all seven terms.
-/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {S : FourVarSolution m pm} {l : ℕ}

/-- Signed remainder after cancellation, in the order of the macro test. -/
def homThermalRemainder (Z : HomogeneousMacro m pm S l) :=
  let u := Z.dT; let v := Z.dCa; let t := muT m pm S l; let c := muC m pm S l
  let K := keFace m pm S.W S.Cfp l; let D := Dface pm S.W l
  homAdv m (Acoef m pm S.T S.Ca S.W S.Cfp l) t u + homAdv m (Bcoef m pm S.T S.Ca S.W l) c v -
    homWeight m K t u - homWeight m D c v + homDBnd m D (Dnode pm S.W l) c v - homDInt m D c v + homPhase m pm S l Z

private theorem hx (j : ℕ) (hj : j ≤ m.M) : 0 ≤ (j:ℝ)*m.dx ∧ (j:ℝ)*m.dx ≤ m.L := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
  cases j with
  | zero => simpa using m.hL.le
  | succ j => exact node_x_succ_le m hj

/-- Surface power with the *same* perturbation is precisely minus the two radial energies,
scaled for the macro test. -/
theorem hom_sorption_radial (h : H1H2H3 m pm) (Z : HomogeneousMacro m pm S l) (R : HomogeneousRadial m pm S l)
    (hT : R.dT = Z.dT) (hCa : R.dCa = Z.dCa) (hF : R.dCfp = Z.dCfp) (hl : l ≤ m.N) (box : LayerInExpanded m pm h S l) :
    homSorption m pm S l Z = -((2/m.Rf^2)*normXRSq m Z.dCfp/m.dt + (2*pm.df/m.Rf^2)*normDrXRSq m Z.dCfp) := by
  have hc := Z.sorption_cancel (fun j hj => (h.lamMin_pos.trans_le (h.lam_ge _ _ (hx j hj).1 (hx j hj).2 (mul_nonneg (Nat.cast_nonneg l) m.dt_pos.le) (node_t_le m hl))).ne')
    (fun j hj => (one_sub_epsN_pos h S l j (box.W_low j hj) (box.W_high j hj)).ne')
  have hr := R.energy
  rw [hT,hCa,hF] at hr
  rw [hc]; congr 1
  linear_combination (norm := (field_simp [m.dt_pos.ne',m.hRf.ne']; ring)) -m.dt * hr

private theorem store_lower (m : MeshSpec) (a μ u : Grid) {b : ℝ} (h : ∀ i ≤ m.M, b ≤ a i * μ i) :
    b * normL2Sq m u / m.dt ≤ homStore m a μ u := by
  unfold normL2Sq homStore ip
  rw [show b * (m.dx * ∑ j ∈ Finset.range (m.M+1), trapW m.M j*u j*u j)/m.dt = m.dx * ((b/m.dt) * ∑ j ∈ Finset.range (m.M+1), trapW m.M j*u j*u j) by ring, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ m.dx_pos.le; apply Finset.sum_le_sum; intro j hj
  have H := mul_le_mul_of_nonneg_right (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (div_nonneg (mul_nonneg (trapW_nonneg m.M j) (sq_nonneg (u j))) m.dt_pos.le)
  convert H using 1 <;> ring

private theorem grad_lower (m : MeshSpec) (a μ u : Grid) {b : ℝ} (h : ∀ i < m.M, b ≤ avg μ i * a i) :
    b * normDxSq m u ≤ homGrad m a μ u := by
  unfold normDxSq homGrad ipGrad; rw [mul_left_comm b m.dx,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ m.dx_pos.le; apply Finset.sum_le_sum; intro j hj
  linarith only [mul_le_mul_of_nonneg_right (h j (Finset.mem_range.mp hj)) (sq_nonneg (dxDiff m.dx u j))]

private theorem robin_nonneg (m : MeshSpec) (μ u : Grid) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hμ : ∀ i ≤ m.M, 0 ≤ μ i) : 0 ≤ homRobin m μ u r s := by
  unfold homRobin
  have f (i : ℕ) (hi : i ≤ m.M) (a : ℝ) (ha : 0 < a) : 0 ≤ u i/a*(μ i*u i) := by
    rw [show u i/a*(μ i*u i) = μ i*(u i)^2/a by ring]; positivity [hμ i hi]
  exact add_nonneg (f _ (Nat.zero_le _) _ hr) (f _ le_rfl _ hs)

/-- Signed primary estimate at the normalization of the macro tests. -/
theorem hom_T_Ca_test (h : H1H2H3 m pm) (Z : HomogeneousMacro m pm S l) (R : HomogeneousRadial m pm S l)
    (hT : R.dT = Z.dT) (hCa : R.dCa = Z.dCa) (hF : R.dCfp = Z.dCfp) (hl : l ≤ m.N) (box : LayerInExpanded m pm h S l) :
    cmac h * (normL2Sq m Z.dT + normL2Sq m Z.dCa) / m.dt + (2/m.Rf^2)*normXRSq m Z.dCfp / m.dt +
      (j3KappaT h * normDxSq m Z.dT + j3KappaC h * normDxSq m Z.dCa) ≤ homThermalRemainder Z := by
  have ht : 0 ≤ (l:ℝ)*m.dt := mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le
  have ht' := node_t_le m hl
  have coeff (j : ℕ) (hj : j ≤ m.M) := storage_coeff_ge h S l j (box.T_low j hj) (box.T_high j hj) (box.Ca_low j hj) (box.Ca_high j hj)
    (box.W_low j hj) (box.W_high j hj) (box.Cf_low j hj) (box.Cf_high j hj) (hx j hj).1 (hx j hj).2 ht ht'
  have st := store_lower m _ _ Z.dT (fun j hj => (coeff j hj).1)
  have sc := store_lower m _ _ Z.dCa (fun j hj => (coeff j hj).2.1)
  have gt := grad_lower m _ _ Z.dT (fun j hj => j3WeightT_ge h S box hj hx ht ht')
  have gc := grad_lower m _ _ Z.dCa (fun j hj => j3WeightC_ge h S box hj)
  have rt := robin_nonneg m _ Z.dT h.Rt0_pos (add_pos h.Rt1_pos (one_div_pos.mpr h.ht_pos)) (fun i hi => muT_nonneg_of_expanded h S box hi hx ht ht')
  have rc := robin_nonneg m _ Z.dCa h.Rd0_pos (add_pos h.Rd1_pos (one_div_pos.mpr h.hc_pos)) (fun i hi => muC_nonneg_of_expanded h S box hi)
  have rad := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) h.df_pos.le) (sq_nonneg m.Rf)) (normDrXRSq_nonneg m Z.dCfp)
  have eq := Z.macro_test; dsimp only at eq
  rw [hom_sorption_radial h Z R hT hCa hF hl box] at eq
  unfold homThermalRemainder; dsimp only; rw [mul_add,add_div]
  linarith only [st,sc,gt,gc,rt,rc,rad,eq]

/-- Denominator-free mass form; the remaining RHS is `dt` times the signed Young budget. -/
theorem hom_T_Ca_raw (h : H1H2H3 m pm) (Z : HomogeneousMacro m pm S l) (R : HomogeneousRadial m pm S l)
    (hT : R.dT = Z.dT) (hCa : R.dCa = Z.dCa) (hF : R.dCfp = Z.dCfp) (hl : l ≤ m.N) (box : LayerInExpanded m pm h S l) :
    cmac h * (normL2Sq m Z.dT + normL2Sq m Z.dCa) + (2/m.Rf^2)*normXRSq m Z.dCfp +
      m.dt*(j3KappaT h * normDxSq m Z.dT + j3KappaC h * normDxSq m Z.dCa) ≤ m.dt * homThermalRemainder Z := by
  have hh := mul_le_mul_of_nonneg_left (hom_T_Ca_test h Z R hT hCa hF hl box) m.dt_pos.le
  have hc (a : ℝ) : m.dt * (a/m.dt) = a := by field_simp [m.dt_pos.ne']
  simpa only [mul_add m.dt, hc] using hh

end FVMNew.E2E
