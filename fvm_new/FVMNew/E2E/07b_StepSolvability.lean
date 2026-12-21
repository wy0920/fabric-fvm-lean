import FVMNew.E2E.«07b_HomCancel»
import FVMNew.E2E.«07b_HomMacroBounds»
import FVMNew.E2E.«07b_HomCoercivity»
import FVMNew.E2E.«07b_HomWater»
import FVMNew.E2E.«07b_StepRHS»
import FVMNew.E2E.«09b_EstJ2_Closed»

/-! Unique solvability on physical nodes for the frozen four-field step.
Only the already constructed layer needs an error estimate. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}

/-- The Young parameter used for the homogeneous macro remainder: one third of
the weaker thermal/vapor gradient coercivity. -/
def homEta (h : H1H2H3 m pm) := min (j3KappaT h) (j3KappaC h) / 3

theorem homEta_pos (h : H1H2H3 m pm) : 0 < homEta h :=
  div_pos (lt_min (j3KappaT_pos h) (j3KappaC_pos h)) (by norm_num)

/-- Explicit frozen-step solvability threshold from thermal/vapor coercivity
and the macro Young constant. -/
def stepDtSol (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) :=
  homDtCap (cmac h) (homMacroCoeff h reg (homEta h))

theorem stepDtSol_pos (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) : 0 < stepDtSol h reg :=
  homDtCap_pos (cmac_pos h) _

/-- A homogeneous step has only the zero physical-node vector. Temperature and
vapor vanish by the multi-scale tested inequality; water then vanishes by the
discrete maximum principle. -/
theorem step_kernel_trivial (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (S : FourVarSolution m pm) (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx ≤ 1)
    {l : ℕ} (hl : l < m.N) (hm : MainH1Bound m pm ex S E l) (ht : m.dt ≤ stepDtSol h reg)
    (x : StepNodes m) (hx : StepHomogeneous m pm S l x) : x = 0 := by
  obtain ⟨⟨Z, zt, zc, zw, zf⟩, ⟨R, rt, rc, _, rf⟩⟩ := hx
  have box := layerInExpanded_of_main h tb ex S hr hq hE hc hdx hl.le hm
  have ha := hom_T_Ca_raw h Z R (rt.trans zt.symm) (rc.trans zc.symm) (rf.trans zf.symm) hl.le box
  have hb := hom_macro_RHS_bound h tb ex S reg hr hE hm hc hdx hl.le box Z (homEta_pos h)
  change homThermalRemainder Z ≤ _ at hb
  have h3 : 3 * homEta h = min (j3KappaT h) (j3KappaC h) := by unfold homEta; ring
  have g := add_le_add (mul_le_mul_of_nonneg_right (h3.le.trans (min_le_left _ _)) (normDxSq_nonneg m Z.dT))
    (mul_le_mul_of_nonneg_right (h3.le.trans (min_le_right _ _)) (normDxSq_nonneg m Z.dCa))
  rw [← mul_add] at g
  obtain ⟨htc, hf⟩ := hom_thermal_nodes_zero (u := Z.dT) (v := Z.dCa) (F := Z.dCfp)
    (b := 2 / m.Rf^2) (by positivity [m.hRf]) ht (by
      nlinarith only [ha.trans (mul_le_mul_of_nonneg_left hb m.dt_pos.le), mul_le_mul_of_nonneg_left g m.dt_pos.le])
  have hw := Z.water_zero_of_gas_zero h box htc
  apply stepNodes_eq_zero
  intro j hj
  simpa only [← zt, ← zc, ← zw, ← zf] using And.intro (htc j hj).1 ⟨(htc j hj).2, hw j hj, hf j hj⟩

/-- Existence and uniqueness for the actual twelve rows, not just the
linear operator or the homogeneous equations. No equation at a future
layer, and no candidate solution of the current step, is assumed. -/
theorem step_existsUnique (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex)
    (S : FourVarSolution m pm) (hr : ExactInRanges m pm h ex) (hq : ExactCfQuad m pm ex tb)
    {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx ≤ 1)
    {l : ℕ} (hl : l < m.N) (hm : MainH1Bound m pm ex S E l) (ht : m.dt ≤ stepDtSol h reg) :
    ∃! x : StepNodes m, SchemeAt m pm (stepInstall S l x) l := by
  obtain ⟨x,hx,hu⟩ := stepOp_existsUnique m pm S l
    (step_kernel_trivial h tb reg S hr hq hE hc hdx hl hm ht) (stepRHS S l)
  exact ⟨x,(stepOp_eq_rhs_iff_schemeAt S l x).mp hx, fun y hy => hu y ((stepOp_eq_rhs_iff_schemeAt S l y).mpr hy)⟩

end FVMNew.E2E
