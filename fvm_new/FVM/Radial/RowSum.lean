import FVM.Discrete.SBPRadial

/-!
# `radLap` 的行展开与零行和

* 中心：`radLap u 0 = (4d_f/Δr²)(u_1−u_0)`；
* 内部（`i≥1`）：`radLap u i = a_i u_{i-1} + c_i u_i + b_i u_{i+1}`，其中
  `a_i = d_f(i−1/2)/(iΔr²)`、`c_i = −2d_f/Δr²`、`b_i = d_f(i+1/2)/(iΔr²)`，且 `a_i+c_i+b_i=0`；
* 因此 `radLap (fun _ => 1) i = 0`（`L_r` 的零行和），这是 `LInf` 最大值原理的根据。
-/

noncomputable section

namespace FVM

/-- 中心行：`radLap u 0 = (4d_f/Δr²)(u_1 − u_0)`。 -/
theorem radLap_center_row {df dr : ℝ} (hdr : dr ≠ 0) (u : Grid) :
    radLap df dr u 0 = (4 * df / dr ^ 2) * (u 1 - u 0) := by
  have hlap : radLap df dr u 0 = radOp0 df dr u := by
    unfold radLap
    simp
  rw [hlap]
  unfold radOp0 radDiff
  field_simp [hdr]

/-- 内部行展开（`1 ≤ i`）。 -/
theorem radLap_interior_row {df dr : ℝ} (hdr : dr ≠ 0) {u : Grid} {i : ℕ} (hi : 1 ≤ i) :
    radLap df dr u i
      = (df * ((i : ℝ) - 1 / 2) / ((i : ℝ) * dr ^ 2)) * u (i - 1)
        + (-(2 * df / dr ^ 2)) * u i
        + (df * ((i : ℝ) + 1 / 2) / ((i : ℝ) * dr ^ 2)) * u (i + 1) := by
  have hi0 : i ≠ 0 := by omega
  have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
  have hlap : radLap df dr u i = (df / ((i : ℝ) * dr)) * radDiv dr u i := by
    unfold radLap
    simp [hi0]
  rw [hlap]
  unfold radDiv radDiff
  rw [Nat.sub_add_cancel hi]
  field_simp [hdr, hcast]
  ring

/-- `L_r` 的零行和：`radLap (fun _ => 1) i = 0`。 -/
theorem radLap_const {df dr : ℝ} (hdr : dr ≠ 0) (i : ℕ) :
    radLap df dr (fun _ => (1 : ℝ)) i = 0 := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [radLap_center_row hdr]
    ring
  · rw [radLap_interior_row hdr hpos]
    have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    field_simp [hdr, hcast]
    ring

end FVM
