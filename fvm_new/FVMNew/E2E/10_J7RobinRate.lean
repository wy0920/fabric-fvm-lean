import FVMNew.E2E.«08b_MasterAssembly»

noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Once multiplied by the known-layer trace, each nodal rate loses no mesh power. -/
private theorem retainedRate (f : Grid) {j : ℕ} (hj : j ≤ m.M) {δ v D : ℝ} (_hδ : 0 ≤ δ)
    (hv : |v| ≤ δ*Real.sqrt m.dx) (hf : normL2Sq m f ≤ D) :
    |f j| * |v| ≤ (Real.sqrt 2 * δ)*Real.sqrt D := by
  have hd := m.dx_pos
  have hcancel : Real.sqrt (2/m.dx)*Real.sqrt m.dx = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hd.ne']
  calc _ ≤ (Real.sqrt (2/m.dx)*Real.sqrt D)*(δ*Real.sqrt m.dx) := by
             apply mul_le_mul _ hv (abs_nonneg _) (by positivity)
             exact (abs_le_sqrt_two_div_dx_mul_sqrt_normL2Sq m hj).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) (Real.sqrt_nonneg _))
       _ = (Real.sqrt (2/m.dx)*Real.sqrt m.dx)*(δ*Real.sqrt D) := by ring
       _ = _ := by rw [hcancel]; ring

/-- Mesh-independent coefficient of `sqrt Tdiss` for an affine absolute rate. -/
def robinRateK (a b δ : ℝ) := (2*|a| + |b|)*(Real.sqrt 2*δ)

theorem robinRate_retain {ex : ExactSolutionData m pm} {S : FourVarSolution m pm} {k j : ℕ}
    (hj : j ≤ m.M) {δ z v A a b : ℝ} (hδ : 0 ≤ δ) (hv : |v| ≤ δ*Real.sqrt m.dx)
    (hz : |z| ≤ m.dt*(A+a*|dtErrT m ex S k j|+a*|dtErrCa m ex S k j|+b*|dtErrW m ex S k j|)) :
    |z/m.dt| * |v| ≤ |A| * |v| + robinRateK a b δ * Real.sqrt (Tdiss m ex S k) := by
  have h0 := normL2Sq_nonneg m (dtErrT m ex S k)
  have h1 := normL2Sq_nonneg m (dtErrCa m ex S k)
  have h2 := normL2Sq_nonneg m (dtErrW m ex S k)
  have h3 := mul_nonneg (by positivity : 0 ≤ 2/m.Rf^2) (normXRSq_nonneg m (dtErrEta m ex S k))
  have hT := retainedRate (dtErrT m ex S k) hj hδ hv (show _ ≤ Tdiss m ex S k by unfold Tdiss; linarith only [h1,h2,h3])
  have hC := retainedRate (dtErrCa m ex S k) hj hδ hv (show _ ≤ Tdiss m ex S k by unfold Tdiss; linarith only [h0,h2,h3])
  have hW := retainedRate (dtErrW m ex S k) hj hδ hv (show _ ≤ Tdiss m ex S k by unfold Tdiss; linarith only [h0,h1,h3])
  rw [abs_div, abs_of_pos m.dt_pos]
  have hh := (div_le_iff₀ m.dt_pos).mpr (by simpa only [mul_comm m.dt] using hz)
  apply (mul_le_mul_of_nonneg_right hh (abs_nonneg v)).trans
  simp only [add_mul,mul_assoc]
  calc _ ≤ |A| * |v| + |a| * ((Real.sqrt 2*δ)*Real.sqrt (Tdiss m ex S k)) +
      |a| * ((Real.sqrt 2*δ)*Real.sqrt (Tdiss m ex S k)) + |b| * ((Real.sqrt 2*δ)*Real.sqrt (Tdiss m ex S k)) := by
            gcongr <;> apply le_abs_self
       _ = _ := by unfold robinRateK; ring

end FVMNew.E2E
