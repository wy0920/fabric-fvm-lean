import FVMNew.Assembly

/-!
# Section 4 · Module 1：精确离散质量守恒（Lemma 1.2(1)）
-/

noncomputable section

open FVM

namespace FVMNew

/-- `ipRGrad y (fun _ => 1) = 0`。 -/
theorem ipRGrad_one {Mr : ℕ} {dr : ℝ} (y : Grid) :
    ipRGrad Mr dr y (fun _ => 1) = 0 := by
  unfold ipRGrad
  simp [radDiff]

/-- **Lemma 1.2(1)（精确离散质量守恒）**：
`Σ_{i≤M_r} radW_i δ_t C'_i = d_f(M_r−1/2)δ_r C'_{M_r−1} + radW_{M_r}δ_t C'_{M_r}`。 -/
theorem radial_mass_conservation {Mr : ℕ} {df dt dr : ℝ} (C' : ℕ → Grid) {k : ℕ}
    (hMr : 2 ≤ Mr) (hdr : 0 < dr) (_hdt : 0 < dt)
    (hrow0 : dtDiff dt C' k 0 = radOp0 df dr (C' (k + 1)))
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      dtDiff dt C' k i = radLap df dr (C' (k + 1)) i) :
    (∑ i ∈ Finset.range (Mr + 1), radW Mr dr i * dtDiff dt C' k i)
      = df * ((Mr : ℝ) - 1 / 2) * radDiff dr (C' (k + 1)) (Mr - 1)
        + radW Mr dr Mr * dtDiff dt C' k Mr := by
  have hMr1 : 1 ≤ Mr := by omega
  have hdr0 : dr ≠ 0 := ne_of_gt hdr
  have hsplit : (∑ i ∈ Finset.range (Mr + 1), radW Mr dr i * dtDiff dt C' k i)
      = (∑ i ∈ Finset.range Mr, radW Mr dr i * dtDiff dt C' k i)
        + radW Mr dr Mr * dtDiff dt C' k Mr :=
    Finset.sum_range_succ _ _
  rw [hsplit]
  congr 1
  have hstep : (∑ i ∈ Finset.range Mr, radW Mr dr i * dtDiff dt C' k i)
      = ∑ i ∈ Finset.range Mr, radW Mr dr i * radLap df dr (C' (k + 1)) i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiM : i < Mr := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]
      have hL : radLap df dr (C' (k + 1)) 0 = radOp0 df dr (C' (k + 1)) := by
        unfold radLap
        simp
      rw [hrow0, hL]
    · rw [hrow i hpos (by omega)]
  rw [hstep]
  -- 与径向 SBP 对接
  have h1 : dr * (∑ i ∈ Finset.range Mr, radW Mr dr i * radLap df dr (C' (k + 1)) i)
      = ipRint Mr dr (radLap df dr (C' (k + 1))) (fun _ => 1) := by
    unfold ipRint
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsbp := sbp_radial_surface (Mr := Mr) (df := df) (dr := dr) hMr hdr0
    (C' (k + 1)) (fun _ => 1)
  rw [ipRGrad_one] at hsbp
  have hL : dr * (∑ i ∈ Finset.range Mr, radW Mr dr i * radLap df dr (C' (k + 1)) i)
      = df * (((Mr : ℝ) - 1 / 2) * dr) * radDiff dr (C' (k + 1)) (Mr - 1) := by
    rw [h1, hsbp]
    ring
  field_simp at hL ⊢
  linarith [hL]

/-- **Lemma 1.2(2)（气液相变精确抵消）**：水蒸气方程（`−Γ_ce`）与自由液态水方程（`+Γ_ce`）
逐节点相加，源项精确消去。 -/
theorem phase_change_cancel {x y G : ℝ} : (x - G) + (y + G) = x + y := by
  ring

/-- **Lemma 1.2(2)（同一 `Γ_ce`）**：`Γ_ce` 在两侧取同一表达式时抵消（代入式）。 -/
theorem phase_change_cancel_apply {T Ca W x y : ℝ} (G : ℝ) :
    (x - G) + (y + G) = x + y := phase_change_cancel

end FVMNew
