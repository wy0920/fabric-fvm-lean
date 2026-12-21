import FVMNew.E2E.«10_MasterSummedAssembly»
import FVMNew.E2E.«10_EstJ6_J7»

/-! # Actual master inequality on every shorter prefix
All coefficients depend on model, domain, regularity and the Young parameter;
none depends on the induction constant or the number of time layers. -/
noncomputable section
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

def masterCE (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) (ε : ℝ) := j6TerminalCE h reg ε + j7NeuL2 h ε

def masterCsum (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) (ε : ℝ) := masterHistoryBase h tb reg d ε + j6PrefixHist h reg ε

theorem masterCE_nonneg (h : H1H2H3 m pm) (reg : ExactRegularity m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ masterCE h reg ε :=
  add_nonneg (j6TerminalCE_nonneg h reg he) (j7NeuL2_nonneg h he)

theorem masterCsum_nonneg (h : H1H2H3 m pm) (tb : TruncationBounds) (reg : ExactRegularity m pm ex) (d : ExactRadialPDEData m pm ex) {ε : ℝ} (he : 0 < ε) : 0 ≤ masterCsum h tb reg d ε :=
  add_nonneg (masterHistoryBase_nonneg h tb reg d he) (j6PrefixHist_nonneg h reg he)

theorem TestedPrefix.masterSummed (p : TestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb) {ε : ℝ} (hdx : m.dx < 1) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF)
    (hκ : j1TanLag h*m.dx ≤ (ε/2)^2) (hΓ : j5TanCGamma h*m.dt ≤ ε) (he : 0 < ε) :
    FVMNew.MasterSummed (Hshift m pm ex S) (E0 m ex S) (Tdiss m ex S) (c0E2E h) (masterCE h reg ε) (masterCsum h tb reg d ε) (masterM2 h tb reg d ε) ((m.dx^2+m.dt+m.dr^2)^2) ε m.dt r := by
  intro i hi
  have q : TestedPrefix h tb ex S E i := { p with time_lt := hi.trans_lt p.time_lt, previous := fun k hk => p.previous k (hk.trans hi) }
  exact q.masterRow reg d tr he hdx hκ hΓ (j6PrefixHist_nonneg h reg he) (j6TerminalCE_nonneg h reg he) (abs_sum_J6_closed q reg hdx hmesh he)

end FVMNew.E2E
