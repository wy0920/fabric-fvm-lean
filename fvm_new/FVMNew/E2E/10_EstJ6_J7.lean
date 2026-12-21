import FVMNew.E2E.«10_J6SpatialPrefix»
import FVMNew.E2E.«10_J6TimeSBPHistory»
import FVMNew.E2E.«10_J7Closed»

/-! Closed prefix estimates for the two terms which require time summation
by parts. `abs_sum_J7_closed` is re-exported from the six-channel assembly. -/
noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

def j6PrefixHist (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) (ε : ℝ) :=
  j6CorrCE h reg ε + j6HistoryCE h reg ε

theorem j6PrefixHist_nonneg (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ j6PrefixHist h reg ε := add_nonneg (j6CorrCE_nonneg h reg hε) (j6HistoryCE_nonneg h reg hε)

theorem abs_sum_J6_closed (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (hdx : m.dx < 1) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF) {ε : ℝ} (hε : 0 < ε) :
    |m.dt*∑ k ∈ Finset.range (r+1), J6Master m pm ex S k| ≤
      ε*HmacroNext m pm ex S r + j6TerminalCE h reg ε*E0 m ex S r +
      2*ε*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) + j6PrefixHist h reg ε*m.dt*
      (∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k)) := by
  have terminal := abs_j6Terminal_sum_le h tb ex S reg p.ranges p.quad hmesh p.time_lt (p.box le_rfl) hε
  have old := mul_le_mul_of_nonneg_left (j6FaceOld_le_E0 ex S r) (j6TerminalCE_nonneg h reg hε)
  have hist := abs_j6History_prefix_closed p reg hdx hε
  have corr := abs_j6Corr_prefix p reg hmesh hε
  have last := mul_nonneg (mul_nonneg hε.le m.dt_pos.le) (Tdiss_nonneg ex S r)
  rw [J6Master_prefix_sbp m pm ex S p.initial r]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  unfold j6PrefixHist
  rw [Finset.sum_range_succ (f := Tdiss m ex S)] at corr ⊢
  linarith only [terminal,old,hist,corr,last]

end FVMNew.E2E
