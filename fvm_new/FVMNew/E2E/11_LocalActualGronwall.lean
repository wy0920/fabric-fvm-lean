import FVMNew.E2E.«11_ActualGronwall»
import FVMNew.E2E.«11_LocalSchemePrefix»

/-! # Grönwall with scheme equations only on the constructed prefix -/
noncomputable section
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}
variable {h : H1H2H3 m pm} {tb : TruncationBounds} {E : ℝ} {r : ℕ}

/-- Identical error bound for a partial solution: no rows at indices greater
than `r` are needed, and the energies refer to the actual arrays. -/
theorem LocalTestedPrefix.actualGronwall (p : LocalTestedPrefix h tb ex S E r) (reg : ExactRegularity m pm ex)
    (d : ExactRadialPDEData m pm ex) (tr : TruncationHyp m pm ex tb)
    (hdx : m.dx < 1) (hmesh : tb.cavg*m.dr^2 ≤ h.deltaF)
    (hκ : j1TanLag h*m.dx ≤ (epsE2E h/2)^2) (hΓ : j5TanCGamma h*m.dt ≤ epsE2E h)
    (hsmall : actualM0 h tb reg d * m.dt ≤ 1/4) :
    Y m pm ex S (r+1) + c0E2E h*m.dt*(∑ k ∈ Finset.range (r+1), Tdiss m ex S k) ≤
      actualGronwallC h tb reg d * (m.dx^2+m.dt+m.dr^2)^2 :=
  actualGronwall_of_rows reg d p.initial p.time_lt p.box
    (p.masterSummed reg d tr hdx hmesh hκ hΓ (epsE2E_pos h)) hsmall

end FVMNew.E2E
