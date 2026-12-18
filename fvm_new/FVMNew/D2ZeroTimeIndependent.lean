import FVMNew.D2ZeroM1

/-!
# Time independence in the `D2 = 0` branch

The necessary conditions from `D2ZeroBranch.lean` and `D2ZeroM1.lean` give
pointwise vanishing of `dtDiff` for the exact coefficient arrays.  When the
exact family shares common arrays `Tex,Caex,Wex`, this upgrades to genuine
time independence: all layers equal the initial layer.
-/

noncomputable section

namespace FVMNew

open FVM

/-- If `dt > 0` and every time difference of a grid sequence `v` vanishes
on `j ≤ M`, then all layers equal layer zero. -/
theorem grid_time_independent_of_dtDiff_eq_zero
    {M : ℕ} {dt : ℝ} {v : ℕ → Grid}
    (hdt : 0 < dt)
    (hstep : ∀ k j, j ≤ M → dtDiff dt v k j = 0) :
    ∀ k j, j ≤ M → v k j = v 0 j := by
  have hstep' : ∀ k j, j ≤ M → v (k + 1) j = v k j := by
    intro k j hj
    have h := hstep k j hj
    unfold dtDiff at h
    have hsub : v (k + 1) j - v k j = 0 := by
      field_simp [ne_of_gt hdt] at h
      simpa using h
    linarith
  intro k
  induction k with
  | zero =>
      intro j _
      rfl
  | succ n ih =>
      intro j hj
      rw [hstep' n j hj, ih j hj]

/-- Under `M=1`, `D2=0`, and common exact arrays, all three exact arrays
are time-independent. -/
theorem exact_time_independent_of_hD2b_D2_zero_M1
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {hfam : ∀ k, ExactInteriorData p M N dx dt co k}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps c1 c2 c3 CD D2 K1s K2s K3s : ℝ}
    (hM1 : M = 1) (hdt : 0 < dt) (heps : 0 < eps) (hdx : 0 < dx)
    (hD2 : D2 = 0)
    (hTex : ∀ k, (hfam k).Tex = Tex)
    (hCaex : ∀ k, (hfam k).Caex = Caex)
    (hWex : ∀ k, (hfam k).Wex = Wex)
    (hD2b : ∀ k,
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k))
      + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
          * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    ∀ k j, j ≤ M →
      Tex k j = Tex 0 j ∧ Caex k j = Caex 0 j ∧ Wex k j = Wex 0 j := by
  have hzero := dtDiff_eq_zero_all_of_hD2b_D2_zero_M1 hM1 heps hdx hD2 hD2b hc1 hc2 hc3
  have hstepTex : ∀ k j, j ≤ M → dtDiff dt Tex k j = 0 := by
    intro k j hj
    have h := (hzero k j hj).1
    rw [hTex k] at h
    exact h
  have hstepCa : ∀ k j, j ≤ M → dtDiff dt Caex k j = 0 := by
    intro k j hj
    have h := (hzero k j hj).2.1
    rw [hCaex k] at h
    exact h
  have hstepW : ∀ k j, j ≤ M → dtDiff dt Wex k j = 0 := by
    intro k j hj
    have h := (hzero k j hj).2.2
    rw [hWex k] at h
    exact h
  have hT := grid_time_independent_of_dtDiff_eq_zero hdt hstepTex
  have hC := grid_time_independent_of_dtDiff_eq_zero hdt hstepCa
  have hW := grid_time_independent_of_dtDiff_eq_zero hdt hstepW
  intro k j hj
  exact ⟨hT k j hj, hC k j hj, hW k j hj⟩

/-- The `2 ≤ M` counterpart of the time-independence corollary. -/
theorem exact_time_independent_of_hD2b_D2_zero
    {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {hfam : ∀ k, ExactInteriorData p M N dx dt co k}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps c1 c2 c3 CD D2 K1s K2s K3s : ℝ}
    (hM2 : 2 ≤ M) (hdt : 0 < dt) (heps : 0 < eps) (hdx : 0 < dx)
    (hD2 : D2 = 0)
    (hTex : ∀ k, (hfam k).Tex = Tex)
    (hCaex : ∀ k, (hfam k).Caex = Caex)
    (hWex : ∀ k, (hfam k).Wex = Wex)
    (hD2b : ∀ k,
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
        + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k))
      + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
          * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) ≤ CD * D2)
    (hdKe6 : ∀ k j, j ∈ Finset.range M → (dKeT (hfam k) j) ^ 2 ≤ K1s)
    (hdD6 : ∀ k j, j ∈ Finset.range M → (dDCa (hfam k) j) ^ 2 ≤ K2s)
    (hdDw6 : ∀ k j, j ∈ Finset.range M → (dDwW (hfam k) j) ^ 2 ≤ K3s)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    ∀ k j, j ≤ M →
      Tex k j = Tex 0 j ∧ Caex k j = Caex 0 j ∧ Wex k j = Wex 0 j := by
  have hzero := dtDiff_eq_zero_all_of_hD2b_D2_zero hM2 heps hdx hD2 hD2b
    hdKe6 hdD6 hdDw6 hc1 hc2 hc3
  have hstepTex : ∀ k j, j ≤ M → dtDiff dt Tex k j = 0 := by
    intro k j hj
    have h := (hzero k j hj).1
    rw [hTex k] at h
    exact h
  have hstepCa : ∀ k j, j ≤ M → dtDiff dt Caex k j = 0 := by
    intro k j hj
    have h := (hzero k j hj).2.1
    rw [hCaex k] at h
    exact h
  have hstepW : ∀ k j, j ≤ M → dtDiff dt Wex k j = 0 := by
    intro k j hj
    have h := (hzero k j hj).2.2
    rw [hWex k] at h
    exact h
  have hT := grid_time_independent_of_dtDiff_eq_zero hdt hstepTex
  have hC := grid_time_independent_of_dtDiff_eq_zero hdt hstepCa
  have hW := grid_time_independent_of_dtDiff_eq_zero hdt hstepW
  intro k j hj
  exact ⟨hT k j hj, hC k j hj, hW k j hj⟩

end FVMNew
