import FVMNew.BridgeSampling
import FVMNew.EnergyTelescope

/-!
# First conditional discharges of endpoint hypotheses via the sampling bridge

These lemmas do not yet remove hypotheses from `Theorem1Endpoint` (the main
endpoint still takes `hWepsT` and `hδW1` as inputs), but they identify
concrete sufficient conditions under which those two inputs follow from
the `H2` sampling interface:

* `co.eps = sampledEps p Wtilde dx dt` and sampled `Wtilde ≥ 0`
  imply `∀ k j, co.eps k j ≤ p.eps0` (`hWepsT`);
* `co.Dw = sampledDw p Wtilde dx dt`, sampled `Wtilde ∈ Ω_W`, a global
  time-horizon bound `(k+1)dt ≤ Te`, and spatial bounds imply
  `|coeffW co k i - coeffW co (k+1) i| ≤ dt * (LDw * LW)` (`hδW1`,
  with `vW := LDw * LW`).

The missing hypothesis is the identification of the discrete `co` arrays
with the sampled continuous coefficients (the G2 gap).
-/

namespace FVMNew

open FVM

/-- `hWepsT` from the sampled-epsilon identification and nonnegative sampled
`Wtilde`. -/
theorem H2.hWepsT_of_sampled_eps {p : Params} {R : PhysRange}
    {Wtot Wtilde : ℝ → ℝ → ℝ} (h2 : FVM.H2 p R Wtot Wtilde)
    {M N : ℕ} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hco : co.eps = sampledEps p Wtilde dx dt)
    (hW0 : ∀ k j, 0 ≤ sample2 Wtilde dx dt k j) :
    ∀ k j, co.eps k j ≤ p.eps0 := by
  intro k j
  have hk := congrFun (congrFun hco k) j
  rw [hk]
  simp only [sampledEps]
  have hle := FVM.eps_antitone p (hW0 k j)
  simpa [FVM.eps] using hle

/-- `hδW1` from the sampled-`Dw` identification, `Ω_W` membership, time
horizon and spatial grid bounds. -/
theorem H2.hδW1_of_sampled_Dw {p : Params} {R : PhysRange}
    {Wtot Wtilde : ℝ → ℝ → ℝ} (h2 : FVM.H2 p R Wtot Wtilde)
    {M N : ℕ} {co : DiscCoeffs M N} {dx dt : ℝ}
    (hcoDw : co.Dw = sampledDw p Wtilde dx dt) (hdt : 0 < dt)
    (hTe : ∀ k, ((k + 1 : ℕ) : ℝ) * dt ≤ p.Te)
    (hx0 : ∀ i ∈ Finset.range M, 0 ≤ (i : ℝ) * dx)
    (hxL : ∀ i ∈ Finset.range M, (i : ℝ) * dx ≤ p.L)
    (hWmem : ∀ k i, i ∈ Finset.range M → sample2 Wtilde dx dt k i ∈ FVM.OmegaW R) :
    ∀ k i, i ∈ Finset.range M →
      |coeffW co k i - coeffW co (k + 1) i| ≤ dt * (h2.LDw * h2.LW) := by
  intro k i hi
  have hDwk : coeffW co k i = sampledDw p Wtilde dx dt k i := by
    simp only [coeffW]
    exact congrFun (congrFun hcoDw k) i
  have hDwk1 : coeffW co (k + 1) i = sampledDw p Wtilde dx dt (k + 1) i := by
    simp only [coeffW]
    exact congrFun (congrFun hcoDw (k + 1)) i
  rw [hDwk, hDwk1]
  simp only [sampledDw]
  have hlip := h2.Dw_lip (sample2 Wtilde dx dt k i) (sample2 Wtilde dx dt (k + 1) i)
    (hWmem k i hi) (hWmem (k + 1) i hi)
  have hstep := H2.sample_Wtilde_step_lip h2 (dx := dx) (dt := dt) (k := k) (j := i)
    hdt (hTe k) (hx0 i hi) (hxL i hi)
  have hstep' : |sample2 Wtilde dx dt k i - sample2 Wtilde dx dt (k + 1) i|
      ≤ h2.LW * dt := by
    simpa [abs_sub_comm] using hstep
  calc |p.Dw (sample2 Wtilde dx dt k i) - p.Dw (sample2 Wtilde dx dt (k + 1) i)|
      ≤ h2.LDw * |sample2 Wtilde dx dt k i - sample2 Wtilde dx dt (k + 1) i| := hlip
    _ ≤ h2.LDw * (h2.LW * dt) := mul_le_mul_of_nonneg_left hstep' h2.LDw_nonneg
    _ = dt * (h2.LDw * h2.LW) := by ring

end FVMNew
