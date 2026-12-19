import FVMNew.E2E.«09c_CleanJ4»

set_option maxHeartbeats 1000000

/-!
# Replace `d0` in the clean `J4` bound by the Lemma 2 endpoint smallness

The local `DwC2Local` package carries an error-dependent majorant `d0`.
Keeping only the analytic `P2/DP` fields and using `apriori_Linf_all` at the
same layer gives `d0 = deltaA * sqrt(dx)`, so the `J4` diff estimate no
longer has a free `d0` parameter.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

def DwC2Local.withSmallD0 (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) {E0 : ℝ}
    {k : ℕ} (hE0 : 0 ≤ E0) (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0)
    (data : DwC2Local m pm hyp ex S k) : DwC2Local m pm hyp ex S k := by
  let D : ℝ := deltaA m pm hyp * Real.sqrt m.dx
  have hD : 0 ≤ D := mul_nonneg (deltaA_pos m pm hyp).le (Real.sqrt_nonneg _)
  have hlin := apriori_Linf_all hyp tb ex S hE0 hmain hcond
  exact { data with
    d0 := D
    d0_nonneg := hD
    err_bound := hlin.2.2 }

theorem abs_J4diff_le_clean_energy_smallD0 (hyp : H1H2H3 m pm)
    (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k + 1 < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (data : DwC2Local m pm hyp ex S k) {δ : ℝ} (hδ : 0 < δ) :
    |J4diff m pm ex S k|
      ≤ δ / 2 * (
          ((pm.Da / pm.tau) * hyp.epsSlope * reg.ECa
              * (hyp.alphaCaMax / (1 - pm.eps0)))
            + reg.EW * (data.M1 + data.M2 * (deltaA m pm hyp * Real.sqrt m.dx)))
          * (m.dx * (∑ i ∈ Finset.range m.M,
              (dxDiff m.dx (errW ex S k) i) ^ 2))
        + (((pm.Da / pm.tau) * hyp.epsSlope * reg.ECa
              * (hyp.alphaCaMax / (1 - pm.eps0))) / (2 * δ))
            * normL2Sq m (dtErrCa m ex S k)
        + (reg.EW * (data.M1 + data.M2 * (deltaA m pm hyp * Real.sqrt m.dx))
              / (2 * δ) + δ)
            * normL2Sq m (dtErrW m ex S k)
        + m.L * (reg.EW * (data.M2 * (deltaA m pm hyp * Real.sqrt m.dx)
            * (reg.EW + 1))) ^ 2 / (4 * δ) := by
  let data' := data.withSmallD0 (m := m) (pm := pm) hyp tb ex S hE0 hmain hcond
  have h := abs_J4diff_le_clean_energy (m := m) (pm := pm) hyp tb ex S reg hrange
    hE0 hmain hcond hdx1 hk hbox data' hδ
  simpa only [data', DwC2Local.withSmallD0] using h

end E2E
end FVMNew
