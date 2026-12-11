import FVMNew.SobolevDisc

/-!
# `section_4_lean_4.md` · Module 2.2（内部辅助引理 H2）：零初值 `L²` 吸收

标量版本（对应 md 第 66–75 行）：若 `v_0 = 0`，则

`v_m² ≤ εΔt Σ_{k<m} ((v_{k+1}−v_k)/Δt)² + (Δt/(2ε)) Σ_{k<m} (v_{k+1}² + v_k²)`。

证明：裂项 `v_m² = Σ_{k<m}(v_{k+1}² − v_k²) = Σ (v_{k+1}−v_k)(v_{k+1}+v_k)`，
对每项用 Young 不等式（`uw ≤ εu² + w²/(4ε)`，`u := δ_tv`、`w := v_{k+1}+v_k`）
与 `(v_{k+1}+v_k)² ≤ 2(v_{k+1}² + v_k²)`。
-/

noncomputable section

namespace FVMNew

/-- Young 不等式的差商形式：`(a−b)(a+b) ≤ εΔt·((a−b)/Δt)² + (Δt/(4ε))·(a+b)²`。 -/
theorem young_diff {dt eps a b : ℝ} (hdt : 0 < dt) (heps : 0 < eps) :
    (a - b) * (a + b) ≤ eps * dt * ((a - b) / dt) ^ 2 + dt / (4 * eps) * (a + b) ^ 2 := by
  set u := (a - b) / dt with hu
  set w := a + b with hw
  have hdtu : dt * u = a - b := by
    rw [hu]; field_simp
  have h2 : u * w ≤ eps * u ^ 2 + w ^ 2 / (4 * eps) := by
    have h := sq_nonneg (u - w / (2 * eps))
    have h4 : (0 : ℝ) < 4 * eps ^ 2 := by positivity
    have he : eps ≠ 0 := ne_of_gt heps
    field_simp at h ⊢
    nlinarith [h, heps]
  calc (a - b) * (a + b) = dt * (u * w) := by
        rw [← hdtu]; ring
    _ ≤ dt * (eps * u ^ 2 + w ^ 2 / (4 * eps)) := by
        exact mul_le_mul_of_nonneg_left h2 (le_of_lt hdt)
    _ = eps * dt * ((a - b) / dt) ^ 2 + dt / (4 * eps) * (a + b) ^ 2 := by
        rw [hu, hw]; ring

/-- **内部辅助引理 H2（零初值 `L²` 吸收，标量版）**。 -/
theorem zero_init_L2_absorb {v : ℕ → ℝ} {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (hv0 : v 0 = 0) {m : ℕ} :
    (v m) ^ 2
      ≤ eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) - v k) / dt) ^ 2)
        + dt / (2 * eps) * (∑ k ∈ Finset.range m, ((v (k + 1)) ^ 2 + (v k) ^ 2)) := by
  have htel : (v m) ^ 2 = ∑ k ∈ Finset.range m, ((v (k + 1)) ^ 2 - (v k) ^ 2) := by
    have h := Finset.sum_range_sub (fun k => (v k) ^ 2) m
    rw [h, hv0]
    ring
  rw [htel]
  have hterm : ∀ k, (v (k + 1)) ^ 2 - (v k) ^ 2
      ≤ eps * dt * ((v (k + 1) - v k) / dt) ^ 2
        + dt / (2 * eps) * ((v (k + 1)) ^ 2 + (v k) ^ 2) := by
    intro k
    have hy := young_diff (dt := dt) (eps := eps) (a := v (k + 1)) (b := v k) hdt heps
    have hs : ((v (k + 1) + v k)) ^ 2 ≤ 2 * ((v (k + 1)) ^ 2 + (v k) ^ 2) := by
      nlinarith [sq_nonneg (v (k + 1) - v k)]
    have hfac : (0 : ℝ) < dt / (4 * eps) := by positivity
    have h2 : dt / (4 * eps) * ((v (k + 1) + v k)) ^ 2
        ≤ dt / (2 * eps) * ((v (k + 1)) ^ 2 + (v k) ^ 2) := by
      calc dt / (4 * eps) * ((v (k + 1) + v k)) ^ 2
          ≤ dt / (4 * eps) * (2 * ((v (k + 1)) ^ 2 + (v k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hs (le_of_lt hfac)
        _ = dt / (2 * eps) * ((v (k + 1)) ^ 2 + (v k) ^ 2) := by ring
    have hsq : (v (k + 1)) ^ 2 - (v k) ^ 2
        = (v (k + 1) - v k) * (v (k + 1) + v k) := by ring
    rw [hsq]
    linarith [hy, h2]
  calc ∑ k ∈ Finset.range m, ((v (k + 1)) ^ 2 - (v k) ^ 2)
      ≤ ∑ k ∈ Finset.range m, (eps * dt * ((v (k + 1) - v k) / dt) ^ 2
          + dt / (2 * eps) * ((v (k + 1)) ^ 2 + (v k) ^ 2)) :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) - v k) / dt) ^ 2)
          + dt / (2 * eps) * (∑ k ∈ Finset.range m, ((v (k + 1)) ^ 2 + (v k) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end FVMNew
