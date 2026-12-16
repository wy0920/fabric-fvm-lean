import FVMNew.JDefs

/-!
# 把 `avg` 型平方和接到耗散范数上

`J_2` 的权变余项与正项界里出现 `Σ_{j<M} (avg δ_t e_j)²`（`avg f_j = (f_j+f_{j+1})/2`）。
论文的耗散是 `‖δ_t e‖² = l2sq`。两条比较：

* `sum_avg_sq_le`：`Σ_{j<M} (avg f_j)² ≤ Σ_{j≤M} f_j²`；
* `half_dx_sum_le_l2sq`：`(Δx/2)Σ_{j≤M} f_j² ≤ l2sq M dx f`。

合起来：`Δx Σ_{j<M} (avg f_j)² ≤ 2·l2sq`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`avg` 的平方和界**：`Σ_{j<M} ((f_j+f_{j+1})/2)² ≤ Σ_{j≤M} f_j²`。 -/
theorem sum_avg_sq_le {M : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range M, ((f j + f (j + 1)) / 2) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), (f j) ^ 2 := by
  have h1 : ∀ j ∈ Finset.range M,
      ((f j + f (j + 1)) / 2) ^ 2 ≤ ((f j) ^ 2 + (f (j + 1)) ^ 2) / 2 := by
    intro j _
    nlinarith [sq_nonneg (f j - f (j + 1))]
  have h2 : (∑ j ∈ Finset.range M, ((f j + f (j + 1)) / 2) ^ 2)
      ≤ (∑ j ∈ Finset.range M, ((f j) ^ 2 + (f (j + 1)) ^ 2)) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum h1
  have h3 : (∑ j ∈ Finset.range M, ((f j) ^ 2 + (f (j + 1)) ^ 2))
      = (∑ j ∈ Finset.range M, (f j) ^ 2) + (∑ j ∈ Finset.range M, (f (j + 1)) ^ 2) :=
    Finset.sum_add_distrib
  have h4 : (∑ j ∈ Finset.range M, (f (j + 1)) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), (f j) ^ 2 := by
    have hs := Finset.sum_range_succ' (fun j => (f j) ^ 2) M
    nlinarith [hs, sq_nonneg (f 0)]
  have h5 : (∑ j ∈ Finset.range M, (f j) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), (f j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hx)))
      (fun x _ _ => sq_nonneg (f x))
  linarith [h2, h3, h4, h5]

/-- **加权范数下界**：`(Δx/2)·Σ_{j≤M} f_j² ≤ l2sq M dx f`（`Δx > 0`）。 -/
theorem half_dx_sum_le_l2sq {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (f : Grid) :
    (dx / 2) * (∑ j ∈ Finset.range (M + 1), (f j) ^ 2) ≤ l2sq M dx f := by
  unfold l2sq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw : dx / 2 ≤ wMac M dx j := wMac_ge hdx j
  have hf : 0 ≤ (f j) ^ 2 := sq_nonneg _
  nlinarith [hw, hf]

/-- 合并：`Δx·Σ_{j<M} (avg f_j)² ≤ 2·l2sq M dx f`。 -/
theorem dx_avg_sq_le_two_l2sq {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (f : Grid) :
    dx * (∑ j ∈ Finset.range M, ((f j + f (j + 1)) / 2) ^ 2) ≤ 2 * l2sq M dx f := by
  have h1 := sum_avg_sq_le (M := M) f
  have h2 := half_dx_sum_le_l2sq (M := M) hdx f
  have hdx0 : 0 ≤ dx := le_of_lt hdx
  have hmul : dx * (∑ j ∈ Finset.range M, ((f j + f (j + 1)) / 2) ^ 2)
      ≤ dx * (∑ j ∈ Finset.range (M + 1), (f j) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hdx0
  nlinarith [hmul, h2]

/-- **`Δx·Σ(δ_x v_j)² = slopeSq v`**（常数系数 `1` 的 `HEngStep.gradTerm_eq_slopeSq` 特例）。 -/
theorem dx_sum_dxDiff_sq {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (v : Grid) :
    dx * (∑ j ∈ Finset.range M, (dxDiff dx v j) ^ 2) = slopeSq M dx v := by
  unfold slopeSq dxDiff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- **离散 Poincaré 型界**：`‖δ_x v‖² ≤ (8/Δx²)‖v‖²`。 -/
theorem slopeSq_le_l2sq {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    slopeSq M dx v ≤ 8 / dx ^ 2 * l2sq M dx v := by
  have hpoint : ∀ j, (v (j + 1) - v j) ^ 2 ≤ 2 * ((v (j + 1)) ^ 2 + (v j) ^ 2) := by
    intro j
    nlinarith [sq_nonneg (v (j + 1) + v j)]
  have hsum1 : (∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2)
      ≤ 2 * ((∑ j ∈ Finset.range M, (v (j + 1)) ^ 2)
          + (∑ j ∈ Finset.range M, (v j) ^ 2)) := by
    have h := Finset.sum_le_sum (s := Finset.range M) (fun j _ => hpoint j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    exact h
  have hle1 : (∑ j ∈ Finset.range M, (v (j + 1)) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), (v j) ^ 2 := by
    have hs := Finset.sum_range_succ' (fun j => (v j) ^ 2) M
    nlinarith [hs, sq_nonneg (v 0)]
  have hle2 : (∑ j ∈ Finset.range M, (v j) ^ 2)
      ≤ ∑ j ∈ Finset.range (M + 1), (v j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hx)))
      (fun x _ _ => sq_nonneg (v x))
  have hfull : (∑ j ∈ Finset.range (M + 1), (v j) ^ 2)
      ≤ 2 / dx * l2sq M dx v := by
    have h := half_dx_sum_le_l2sq (M := M) hdx v
    have hpos : 0 ≤ 2 / dx := by positivity
    have hmul := mul_le_mul_of_nonneg_left h hpos
    have heq : 2 / dx * (dx / 2 * (∑ j ∈ Finset.range (M + 1), (v j) ^ 2))
        = ∑ j ∈ Finset.range (M + 1), (v j) ^ 2 := by
      field_simp
    linarith [hmul, heq.le, heq.ge]
  have hsum : (∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2)
      ≤ 8 / dx * l2sq M dx v := by
    have hscale : 4 * (2 / dx * l2sq M dx v) = 8 / dx * l2sq M dx v := by ring
    linarith [hsum1, hle1, hle2, hfull, hscale.le, hscale.ge]
  unfold slopeSq
  rw [← Finset.sum_div]
  calc (∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2) / dx
      ≤ (8 / dx * l2sq M dx v) / dx :=
        div_le_div_of_nonneg_right hsum (le_of_lt hdx)
    _ = 8 / dx ^ 2 * l2sq M dx v := by field_simp

/-- **内点和的加权界**：`Δx·Σ_{j∈Ico 1 M} f_j² ≤ l2sq M dx f`（`Δx > 0`）。 -/
theorem dx_Ico_sum_le_l2sq {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (f : Grid) :
    dx * (∑ j ∈ Finset.Ico 1 M, (f j) ^ 2) ≤ l2sq M dx f := by
  have hw : ∀ j ∈ Finset.Ico 1 M, wMac M dx j = dx := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    unfold wMac
    have h0 : j ≠ 0 := by omega
    have hM : j ≠ M := by omega
    simp [h0, hM]
  have hcong : (∑ j ∈ Finset.Ico 1 M, dx * (f j) ^ 2)
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * (f j) ^ 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hw j hj]
  rw [Finset.mul_sum, hcong]
  unfold l2sq
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_range]
    omega
  · intro j _ _
    have hwj : 0 ≤ wMac M dx j := le_trans (by linarith [hdx]) (wMac_ge hdx j)
    exact mul_nonneg hwj (sq_nonneg (f j))

/-- **内点中心差分的斜率界**：`Σ_{j∈Ico 1 M} (Δ_x v_j)² ≤ slopeSq v / Δx`。 -/
theorem Ico_DeltaX_sq_le_slopeSq {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2) ≤ slopeSq M dx v / dx := by
  have hterm : ∀ j ∈ Finset.Ico 1 M,
      (DeltaX dx v j) ^ 2
        ≤ ((v (j + 1) - v j) ^ 2 + (v j - v (j - 1)) ^ 2) / (2 * dx ^ 2) := by
    intro j _
    have hsq : (v (j + 1) - v (j - 1)) ^ 2
        ≤ 2 * ((v (j + 1) - v j) ^ 2 + (v j - v (j - 1)) ^ 2) := by
      nlinarith [sq_nonneg ((v (j + 1) - v j) - (v j - v (j - 1)))]
    have hdx2 : 0 < (2 * dx) ^ 2 := by positivity
    unfold DeltaX
    calc ((v (j + 1) - v (j - 1)) / (2 * dx)) ^ 2
        = (v (j + 1) - v (j - 1)) ^ 2 / (2 * dx) ^ 2 := by field_simp
      _ ≤ (2 * ((v (j + 1) - v j) ^ 2 + (v j - v (j - 1)) ^ 2)) / (2 * dx) ^ 2 :=
          div_le_div_of_nonneg_right hsq (le_of_lt hdx2)
      _ = ((v (j + 1) - v j) ^ 2 + (v j - v (j - 1)) ^ 2) / (2 * dx ^ 2) := by
          field_simp
  have hsum : (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2)
      ≤ ∑ j ∈ Finset.Ico 1 M,
          ((v (j + 1) - v j) ^ 2 + (v j - v (j - 1)) ^ 2) / (2 * dx ^ 2) :=
    Finset.sum_le_sum hterm
  have hsplit : (∑ j ∈ Finset.Ico 1 M,
        ((v (j + 1) - v j) ^ 2 + (v j - v (j - 1)) ^ 2) / (2 * dx ^ 2))
      = (1 / (2 * dx ^ 2)) * ((∑ j ∈ Finset.Ico 1 M, (v (j + 1) - v j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (v j - v (j - 1)) ^ 2)) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    field_simp
  have hS1 : (∑ j ∈ Finset.Ico 1 M, (v (j + 1) - v j) ^ 2)
      ≤ ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]
      omega
    · intro j _ _
      exact sq_nonneg _
  have hS2 : (∑ j ∈ Finset.Ico 1 M, (v j - v (j - 1)) ^ 2)
      ≤ ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 := by
    have hinj : ∀ a ∈ Finset.Ico 1 M, ∀ b ∈ Finset.Ico 1 M, a - 1 = b - 1 → a = b := by
      intro a ha b hb h
      simp only [Finset.mem_Ico] at ha hb
      omega
    have hImg := Finset.sum_image (s := Finset.Ico 1 M) (g := fun j : ℕ => j - 1)
      (f := fun i => (v (i + 1) - v i) ^ 2) hinj
    have hEq : (∑ j ∈ Finset.Ico 1 M, (v j - v (j - 1)) ^ 2)
        = ∑ i ∈ Finset.image (fun j : ℕ => j - 1) (Finset.Ico 1 M),
            (v (i + 1) - v i) ^ 2 := by
      rw [hImg]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have h1 : j - 1 + 1 = j := by omega
      rw [h1]
    rw [hEq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]
      omega
    · intro i _ _
      exact sq_nonneg _
  have hDelta : (∑ i ∈ Finset.range M, (v (i + 1) - v i) ^ 2) = dx * slopeSq M dx v := by
    unfold slopeSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [hsplit] at hsum
  calc (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2)
      ≤ (1 / (2 * dx ^ 2)) * ((∑ j ∈ Finset.Ico 1 M, (v (j + 1) - v j) ^ 2)
          + (∑ j ∈ Finset.Ico 1 M, (v j - v (j - 1)) ^ 2)) := hsum
    _ ≤ (1 / (2 * dx ^ 2)) * (2 * (∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hS1, hS2]
    _ = slopeSq M dx v / dx := by
        rw [hDelta]
        field_simp

/-- 单项界：`(δ_x f_0)² ≤ Σ_{j<M} (δ_x f_j)²`（`M > 0`）。 -/
theorem dxDiff_zero_sq_le_sum {M : ℕ} (hM : 0 < M) {dx : ℝ} (f : Grid) :
    (dxDiff dx f 0) ^ 2 ≤ ∑ j ∈ Finset.range M, (dxDiff dx f j) ^ 2 := by
  have h := Finset.single_le_sum (s := Finset.range M)
    (f := fun j => (dxDiff dx f j) ^ 2) (by intro j _; exact sq_nonneg _)
    (Finset.mem_range.mpr hM)
  simpa using h

/-- 单项界（末项）：`(δ_x f_{M−1})² ≤ Σ_{j<M} (δ_x f_j)²`（`M > 0`）。 -/
theorem dxDiff_last_sq_le_sum {M : ℕ} (hM : 0 < M) {dx : ℝ} (f : Grid) :
    (dxDiff dx f (M - 1)) ^ 2 ≤ ∑ j ∈ Finset.range M, (dxDiff dx f j) ^ 2 := by
  have h := Finset.single_le_sum (s := Finset.range M) (a := M - 1)
    (f := fun j => (dxDiff dx f j) ^ 2) (by intro j _; exact sq_nonneg _)
    (Finset.mem_range.mpr (by omega))
  simpa using h

end FVMNew
