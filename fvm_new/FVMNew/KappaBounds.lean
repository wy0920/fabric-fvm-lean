import FVMNew.Kappa

/-!
# D.4（续）：`κ_r` 的双边界

`κ_r = (2Δr/(R_f²Δt))(Σ_{i<M_r} radW_iφ_i + radW_{M_r})`（`kappaR_eq`），
配合 `0 < φ_i < 1`（D.3）与 `Σ_{i≤M_r} Δr·radW_i = R_f²/2`（B.2）得

`2·(Δr·radW_{M_r})/(R_f²Δt) < κ_r < 1/Δt`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `Σ_{i<M_r} radW_iφ_i > 0`。 -/
theorem sum_radW_phi_pos {Mr : ℕ} {dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdr : 0 < dr) (hpos : ∀ i, i ≤ Mr - 1 → 0 < phi i) :
    0 < ∑ i ∈ Finset.range Mr, radW Mr dr i * phi i := by
  have hterm : ∀ i ∈ Finset.range Mr, 0 ≤ radW Mr dr i * phi i := by
    intro i hi
    have hiM : i < Mr := Finset.mem_range.mp hi
    exact mul_nonneg (le_of_lt (radW_pos hdr (i := i) (le_of_lt hiM)))
      (le_of_lt (hpos i (by omega)))
  have hsingle : radW Mr dr 0 * phi 0
      ≤ ∑ i ∈ Finset.range Mr, radW Mr dr i * phi i :=
    Finset.single_le_sum hterm (Finset.mem_range.mpr (by omega))
  have h0 : 0 < radW Mr dr 0 * phi 0 :=
    mul_pos (radW_pos hdr (i := 0) (by omega)) (hpos 0 (by omega))
  linarith

/-- `Σ_{i<M_r} radW_iφ_i < Σ_{i<M_r} radW_i`（`φ_i < 1`）。 -/
theorem sum_radW_phi_lt {Mr : ℕ} {dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdr : 0 < dr) (hlt : ∀ i, i ≤ Mr - 1 → phi i < 1) :
    ∑ i ∈ Finset.range Mr, radW Mr dr i * phi i
      < ∑ i ∈ Finset.range Mr, radW Mr dr i := by
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · have hiM : i < Mr := Finset.mem_range.mp hi
    have hw : 0 < radW Mr dr i := radW_pos hdr (i := i) (le_of_lt hiM)
    nlinarith [hlt i (by omega)]
  · have hw : 0 < radW Mr dr 0 := radW_pos hdr (i := 0) (by omega)
    nlinarith [hlt 0 (by omega)]

/-- `Σ_{i≤M_r} radW_i = M_r²Δr/2`（B.2 除以 `Δr`）。 -/
theorem sum_radW_all {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) (hdr : 0 < dr) :
    ∑ i ∈ Finset.range (Mr + 1), radW Mr dr i = (Mr : ℝ) ^ 2 * dr / 2 := by
  have hsum := radW_sum (Mr := Mr) (dr := dr) hMr
  field_simp [ne_of_gt hdr] at hsum
  linarith [hsum]

/-- **D.4（双边界）**：`2(Δr·radW_{M_r})/(R_f²Δt) < κ_r < 1/Δt`。 -/
theorem kappaR_bounds {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hphi : phi Mr = 1)
    (hrow0 : Ar Mr df dt dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr phi i = 0)
    (hstep_last : FluxLastStep Mr df dt dr phi)
    (hpos : ∀ i, i ≤ Mr - 1 → 0 < phi i)
    (hlt : ∀ i, i ≤ Mr - 1 → phi i < 1) :
    (2 * (dr * radW Mr dr Mr)) / (((Mr : ℝ) * dr) ^ 2 * dt) < kappaR Mr df dt dr phi
      ∧ kappaR Mr df dt dr phi < 1 / dt := by
  have heq := kappaR_eq hMr hdf hdt hdr hphi hrow0 hrow hstep_last
  set S := ∑ i ∈ Finset.range Mr, radW Mr dr i * phi i with hS
  set W := radW Mr dr Mr with hW
  have hSpos : 0 < S := sum_radW_phi_pos hMr hdr hpos
  have hSlt : S < ∑ i ∈ Finset.range Mr, radW Mr dr i := sum_radW_phi_lt hMr hdr hlt
  have hall := sum_radW_all (Mr := Mr) (dr := dr) hMr hdr
  have hpeel : (∑ i ∈ Finset.range (Mr + 1), radW Mr dr i)
      = (∑ i ∈ Finset.range Mr, radW Mr dr i) + W := by
    rw [hW]; exact Finset.sum_range_succ _ _
  rw [hpeel] at hall
  have hK : 0 < 2 / (((Mr : ℝ) * dr) ^ 2 * dt) := by positivity
  constructor
  · rw [heq]
    rw [show 2 * (dr * W) / (((Mr : ℝ) * dr) ^ 2 * dt)
        = (2 / (((Mr : ℝ) * dr) ^ 2 * dt)) * (dr * W) by ring]
    apply mul_lt_mul_of_pos_left _ hK
    nlinarith [hSpos, hdr]
  · rw [heq]
    have hbound : (2 / (((Mr : ℝ) * dr) ^ 2 * dt)) * (dr * (S + W))
        < (2 / (((Mr : ℝ) * dr) ^ 2 * dt)) * (dr * ((Mr : ℝ) ^ 2 * dr / 2)) := by
      apply mul_lt_mul_of_pos_left _ hK
      nlinarith [hSlt, hall, hdr]
    have hval : (2 / (((Mr : ℝ) * dr) ^ 2 * dt)) * (dr * ((Mr : ℝ) ^ 2 * dr / 2)) = 1 / dt := by
      field_simp <;> ring
    linarith [hbound, hval]

end FVMNew
