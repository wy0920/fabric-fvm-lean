import FVMNew.E2E.«09d_CleanJ7»

set_option maxHeartbeats 1000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem single_le_sum_abs_range {N : ℕ} {f : ℕ → ℝ} {k : ℕ} (hk : k ∈ Finset.range N) :
    |f k| ≤ ∑ j ∈ Finset.range N, |f j| := by
  exact Finset.single_le_sum (fun j hj => abs_nonneg (f j)) hk

theorem single_le_sum_abs_range' {N : ℕ} {f : ℕ → ℝ} {k : ℕ} (hk : k ∈ Finset.range N) :
    |f k| ≤ ∑ j ∈ Finset.range N, |f j| := by
  exact Finset.single_le_sum (fun j hj => abs_nonneg (f j)) hk

/-- For any finite real sequence, the two finite sums of absolute values and
of adjacent differences give the two required kinds of SBP bounds with one
constant. -/
theorem finite_sequence_sbp_constants (a : ℕ → ℝ) (r : ℕ)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) :
    let SA := ∑ k ∈ Finset.range (r + 1), |a k|
    let SD := ∑ k ∈ Finset.range r, |a (k + 1) - a k|
    let c := SA / rho + SD / (dt * rho)
    0 ≤ c ∧ (∀ k ≤ r, |a k| ≤ c * rho)
      ∧ (∀ k < r, |a (k + 1) - a k| ≤ c * dt * rho) := by
  intro SA SD c
  have hSA : 0 ≤ SA := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hSD : 0 ≤ SD := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hc : 0 ≤ c := by
    dsimp only [c]
    have h1 : 0 ≤ SA / rho := div_nonneg hSA hrho.le
    have h2 : 0 ≤ SD / (dt * rho) := div_nonneg hSD (mul_nonneg hdt.le hrho.le)
    exact add_nonneg h1 h2
  refine ⟨hc, ?_, ?_⟩
  · intro k hk
    have hk' : k ∈ Finset.range (r + 1) := by
      rw [Finset.mem_range]
      omega
    have h1 : |a k| ≤ SA := single_le_sum_abs_range hk'
    have hpart : 0 ≤ SD / (dt * rho) := div_nonneg hSD (mul_nonneg hdt.le hrho.le)
    have hc' : 0 ≤ SA / rho := div_nonneg hSA hrho.le
    dsimp only [c]
    calc |a k| ≤ SA := h1
      _ = (SA / rho) * rho := by field_simp [ne_of_gt hrho]
      _ ≤ (SA / rho + SD / (dt * rho)) * rho := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hpart) hrho.le
      _ = (SA / rho + SD / (dt * rho)) * rho := rfl
  · intro k hk
    have hkr : k ∈ Finset.range r := Finset.mem_range.mpr hk
    have h1 : |a (k + 1) - a k| ≤ SD := single_le_sum_abs_range' hkr
    have hpart : 0 ≤ SA / rho := div_nonneg hSA hrho.le
    have hc' : 0 ≤ SD / (dt * rho) := div_nonneg hSD (mul_nonneg hdt.le hrho.le)
    have hdt' : 0 ≤ dt * rho := mul_nonneg hdt.le hrho.le
    dsimp only [c]
    calc |a (k + 1) - a k| ≤ SD := h1
      _ = (SD / (dt * rho)) * (dt * rho) := by
        field_simp [ne_of_gt (mul_pos hdt hrho), ne_of_gt hdt, ne_of_gt hrho]
      _ ≤ (SA / rho + SD / (dt * rho)) * (dt * rho) := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hpart) hdt'
      _ = (SA / rho + SD / (dt * rho)) * dt * rho := by ring

/-- Boundary SBP data can always be manufactured for a finite time prefix;
the price is that the resulting `c` is a finite ratio and has not yet been
shown bounded uniformly in the mesh or in the exact-solution regularity. -/
noncomputable def boundarySBPDataOf (m : MeshSpec) (pm : PhysModel)
    (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) : BoundarySBPData m pm hyp ex S r := by
  let aTL : ℕ → ℝ := fun k => muT m pm S k 0 * (m.dx / 2 * R1Lex m pm ex k)
  let aTR : ℕ → ℝ := fun k => muT m pm S k m.M * (m.dx / 2 * R1Rex m pm ex k)
  let aCL : ℕ → ℝ := fun k => muC m pm S k 0 * (m.dx / 2 * R2Lex m pm ex k)
  let aCR : ℕ → ℝ := fun k => muC m pm S k m.M * (m.dx / 2 * R2Rex m pm ex k)
  let aWL : ℕ → ℝ := fun k => m.dx / 2 * R3Lex m pm ex k
  let aWR : ℕ → ℝ := fun k => m.dx / 2 * R3Rex m pm ex k
  let rho : ℝ := m.dx ^ 2 + m.dt
  have hrho : 0 < rho := by
    dsimp only [rho]
    have hsq : 0 ≤ m.dx ^ 2 := sq_nonneg _
    linarith [m.dt_pos, hsq]
  let SA : ℝ :=
    (∑ k ∈ Finset.range (r + 1), |aTL k|)
      + (∑ k ∈ Finset.range (r + 1), |aTR k|)
      + (∑ k ∈ Finset.range (r + 1), |aCL k|)
      + (∑ k ∈ Finset.range (r + 1), |aCR k|)
      + (∑ k ∈ Finset.range (r + 1), |aWL k|)
      + (∑ k ∈ Finset.range (r + 1), |aWR k|)
  let SD : ℝ :=
    (∑ k ∈ Finset.range r, |aTL (k + 1) - aTL k|)
      + (∑ k ∈ Finset.range r, |aTR (k + 1) - aTR k|)
      + (∑ k ∈ Finset.range r, |aCL (k + 1) - aCL k|)
      + (∑ k ∈ Finset.range r, |aCR (k + 1) - aCR k|)
      + (∑ k ∈ Finset.range r, |aWL (k + 1) - aWL k|)
      + (∑ k ∈ Finset.range r, |aWR (k + 1) - aWR k|)
  let c : ℝ := SA / rho + SD / (m.dt * rho)
  have hSA : 0 ≤ SA := by
    dsimp only [SA]
    positivity
  have hSD : 0 ≤ SD := by
    dsimp only [SD]
    positivity
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact add_nonneg (div_nonneg hSA hrho.le)
      (div_nonneg hSD (mul_nonneg m.dt_pos.le hrho.le))
  have hpartAbs : ∀ (a : ℕ → ℝ), (∑ k ∈ Finset.range (r + 1), |a k|) ≤ SA →
      ∀ k ≤ r, |a k| ≤ c * rho := by
    intro a ha k hk
    have hk' : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have h1 : |a k| ≤ ∑ j ∈ Finset.range (r + 1), |a j| :=
      single_le_sum_abs_range hk'
    have h2 : |a k| ≤ SA := le_trans h1 ha
    have hpart : 0 ≤ SD / (m.dt * rho) :=
      div_nonneg hSD (mul_nonneg m.dt_pos.le hrho.le)
    dsimp only [c]
    calc |a k| ≤ SA := h2
      _ = (SA / rho) * rho := by field_simp [ne_of_gt hrho]
      _ ≤ (SA / rho + SD / (m.dt * rho)) * rho :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hpart) hrho.le
  have hpartDiff : ∀ (a : ℕ → ℝ), (∑ k ∈ Finset.range r, |a (k + 1) - a k|) ≤ SD →
      ∀ k < r, |a (k + 1) - a k| ≤ c * m.dt * rho := by
    intro a ha k hk
    have hkr : k ∈ Finset.range r := Finset.mem_range.mpr hk
    have h1 : |a (k + 1) - a k| ≤ ∑ j ∈ Finset.range r, |a (j + 1) - a j| :=
      single_le_sum_abs_range' hkr
    have h2 : |a (k + 1) - a k| ≤ SD := le_trans h1 ha
    have hpart : 0 ≤ SA / rho := div_nonneg hSA hrho.le
    have hdt' : 0 ≤ m.dt * rho := mul_nonneg m.dt_pos.le hrho.le
    dsimp only [c]
    calc |a (k + 1) - a k| ≤ SD := h2
      _ = (SD / (m.dt * rho)) * (m.dt * rho) := by
        field_simp [ne_of_gt (mul_pos m.dt_pos hrho), ne_of_gt m.dt_pos, ne_of_gt hrho]
      _ ≤ (SA / rho + SD / (m.dt * rho)) * (m.dt * rho) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hpart) hdt'
      _ = (SA / rho + SD / (m.dt * rho)) * m.dt * rho := by ring
  have hATL : 0 ≤ ∑ k ∈ Finset.range (r + 1), |aTL k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aTL k))
  have hATR : 0 ≤ ∑ k ∈ Finset.range (r + 1), |aTR k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aTR k))
  have hACL : 0 ≤ ∑ k ∈ Finset.range (r + 1), |aCL k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aCL k))
  have hACR : 0 ≤ ∑ k ∈ Finset.range (r + 1), |aCR k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aCR k))
  have hAWL : 0 ≤ ∑ k ∈ Finset.range (r + 1), |aWL k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aWL k))
  have hAWR : 0 ≤ ∑ k ∈ Finset.range (r + 1), |aWR k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aWR k))
  have hDTL : 0 ≤ ∑ k ∈ Finset.range r, |aTL (k + 1) - aTL k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aTL (k + 1) - aTL k))
  have hDTR : 0 ≤ ∑ k ∈ Finset.range r, |aTR (k + 1) - aTR k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aTR (k + 1) - aTR k))
  have hDCL : 0 ≤ ∑ k ∈ Finset.range r, |aCL (k + 1) - aCL k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aCL (k + 1) - aCL k))
  have hDCR : 0 ≤ ∑ k ∈ Finset.range r, |aCR (k + 1) - aCR k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aCR (k + 1) - aCR k))
  have hDWL : 0 ≤ ∑ k ∈ Finset.range r, |aWL (k + 1) - aWL k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aWL (k + 1) - aWL k))
  have hDWR : 0 ≤ ∑ k ∈ Finset.range r, |aWR (k + 1) - aWR k| :=
    Finset.sum_nonneg (fun k hk => abs_nonneg (aWR (k + 1) - aWR k))
  refine {
    c := c
    c_nonneg := hc
    aTL := aTL
    aTR := aTR
    aCL := aCL
    aCR := aCR
    aWL := aWL
    aWR := aWR
    aTL_eq := fun k hk => rfl
    aTR_eq := fun k hk => rfl
    aCL_eq := fun k hk => rfl
    aCR_eq := fun k hk => rfl
    aWL_eq := fun k hk => rfl
    aWR_eq := fun k hk => rfl
    rho := rho
    rho_def := rfl
    rho_nonneg := hrho.le
    abs_TL := hpartAbs aTL (by dsimp only [SA]; nlinarith [hATR, hACL, hACR, hAWL, hAWR])
    abs_TR := hpartAbs aTR (by dsimp only [SA]; nlinarith [hATL, hACL, hACR, hAWL, hAWR])
    abs_CL := hpartAbs aCL (by dsimp only [SA]; nlinarith [hATL, hATR, hACR, hAWL, hAWR])
    abs_CR := hpartAbs aCR (by dsimp only [SA]; nlinarith [hATL, hATR, hACL, hAWL, hAWR])
    abs_WL := hpartAbs aWL (by dsimp only [SA]; nlinarith [hATL, hATR, hACL, hACR, hAWR])
    abs_WR := hpartAbs aWR (by dsimp only [SA]; nlinarith [hATL, hATR, hACL, hACR, hAWL])
    diff_TL := hpartDiff aTL (by dsimp only [SD]; nlinarith [hDTR, hDCL, hDCR, hDWL, hDWR])
    diff_TR := hpartDiff aTR (by dsimp only [SD]; nlinarith [hDTL, hDCL, hDCR, hDWL, hDWR])
    diff_CL := hpartDiff aCL (by dsimp only [SD]; nlinarith [hDTL, hDTR, hDCR, hDWL, hDWR])
    diff_CR := hpartDiff aCR (by dsimp only [SD]; nlinarith [hDTL, hDTR, hDCL, hDWL, hDWR])
    diff_WL := hpartDiff aWL (by dsimp only [SD]; nlinarith [hDTL, hDTR, hDCL, hDCR, hDWR])
    diff_WR := hpartDiff aWR (by dsimp only [SD]; nlinarith [hDTL, hDTR, hDCL, hDCR, hDWL])
  }

theorem boundarySBPData_exists (m : MeshSpec) (pm : PhysModel)
    (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (r : ℕ) : Nonempty (BoundarySBPData m pm hyp ex S r) :=
  ⟨boundarySBPDataOf m pm hyp ex S r⟩

end E2E
end FVMNew
