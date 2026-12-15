import FVMNew.H2Grid

/-!
# Stage D2c：由逐层 H2 得到 `H2Absorb`（含 `Kmax` 因子）

`h2Absorb_of_h2`：若对 `M ≤ l+1`

`E M ≤ (c₀/(16 C_end))Δt ΣT^{k+1/2} + Kmax·(Δt/(2·c₀/(16C_end))) Σ(E^{k+1}+E^k)`，

（`C_end = 1/2 + C_E`、`Kmax ≥ 1`），则

`C_end(E^{m+1}+E^m) ≤ (c₀/8)Δt Σ_{k≤m}T + (Kmax·16C_end²/c₀)Δt Σ_{k≤m}(E^{k+1}+E^k)`，即 `H2Absorb`（`K := Kmax·16C_end²/c₀`）。

`Kmax` 吸收 D2d 中 `η` 分量的 `R_f²/2` 因子（`Kmax = max{1, R_f²/2}`）。
-/

noncomputable section

namespace FVMNew

/-- **D2c（含 `Kmax`）**：逐层 H2 ⟹ `H2Absorb`，`K := Kmax·16 C_end²/c₀`。 -/
theorem h2Absorb_of_h2 {E T : ℕ → ℝ} {c0 CE dt Kmax : ℝ} {l : ℕ}
    (hc0 : 0 < c0) (hCend : 0 < 1 / 2 + CE) (hdt : 0 ≤ dt) (hKmax : 1 ≤ Kmax)
    (hTnn : ∀ k, 0 ≤ T k) (hEnn : ∀ k, 0 ≤ E k)
    (h2 : ∀ M, M ≤ l + 1 →
      E M ≤ (c0 / (16 * (1 / 2 + CE))) * dt * (∑ k ∈ Finset.range M, T k)
        + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
            * (∑ k ∈ Finset.range M, (E (k + 1) + E k))) :
    H2Absorb E T c0 CE (Kmax * 16 * (1 / 2 + CE) ^ 2 / c0) dt l := by
  have hC : 0 ≤ 1 / 2 + CE := le_of_lt hCend
  intro m hm
  have hA := h2 m (by omega)
  have hB := h2 (m + 1) (by omega)
  have sT : (∑ k ∈ Finset.range m, T k) ≤ (∑ k ∈ Finset.range (m + 1), T k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.le_succ m))
    · intro x _ _
      exact hTnn x
  have sE : (∑ k ∈ Finset.range m, (E (k + 1) + E k))
      ≤ (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.le_succ m))
    · intro x _ _
      have := hEnn x
      have := hEnn (x + 1)
      linarith
  have hden : (0 : ℝ) < 16 * (1 / 2 + CE) := by linarith
  have hεnn : 0 ≤ c0 / (16 * (1 / 2 + CE)) := div_nonneg (le_of_lt hc0) (le_of_lt hden)
  have hc1 : 0 ≤ (1 / 2 + CE) * (c0 / (16 * (1 / 2 + CE))) * dt :=
    mul_nonneg (mul_nonneg hC hεnn) hdt
  have hc2 : 0 ≤ (1 / 2 + CE) * (Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))) := by
    apply mul_nonneg hC
    apply mul_nonneg (by linarith [hKmax]) 
    apply div_nonneg hdt
    apply mul_nonneg (by norm_num)
    exact hεnn
  have hA' : (1 / 2 + CE) * E m
      ≤ (1 / 2 + CE) * ((c0 / (16 * (1 / 2 + CE))) * dt
            * (∑ k ∈ Finset.range (m + 1), T k)
          + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
            * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) := by
    have hmul := mul_le_mul_of_nonneg_left hA hC
    have := mul_le_mul_of_nonneg_left sT hc1
    have := mul_le_mul_of_nonneg_left sE hc2
    nlinarith [hmul, this, this]
  have hB' : (1 / 2 + CE) * E (m + 1)
      ≤ (1 / 2 + CE) * ((c0 / (16 * (1 / 2 + CE))) * dt
            * (∑ k ∈ Finset.range (m + 1), T k)
          + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
            * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) :=
    mul_le_mul_of_nonneg_left hB hC
  have hadd := add_le_add hA' hB'
  have hT1 : (1 / 2 + CE) * (c0 / (16 * (1 / 2 + CE))) = c0 / 16 := by
    have hcne : (1 / 2 + CE) ≠ 0 := ne_of_gt hCend
    have h2 : (1 + 2 * CE) ≠ 0 := by linarith
    field_simp
  have hE1 : (1 / 2 + CE) * (Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE))))))
      = Kmax * (8 * (1 / 2 + CE) ^ 2 * dt / c0) := by
    have hcne : (1 / 2 + CE) ≠ 0 := ne_of_gt hCend
    have h2 : (1 + 2 * CE) ≠ 0 := by linarith
    have hc0ne : c0 ≠ 0 := ne_of_gt hc0
    field_simp
    ring
  have hCA : (1 / 2 + CE) * ((c0 / (16 * (1 / 2 + CE))) * dt
        * (∑ k ∈ Finset.range (m + 1), T k))
      = (c0 / 16) * dt * (∑ k ∈ Finset.range (m + 1), T k) := by
    rw [show (1 / 2 + CE) * ((c0 / (16 * (1 / 2 + CE))) * dt
          * (∑ k ∈ Finset.range (m + 1), T k))
        = ((1 / 2 + CE) * (c0 / (16 * (1 / 2 + CE)))) * dt
          * (∑ k ∈ Finset.range (m + 1), T k) by ring, hT1]
  have hCB : (1 / 2 + CE) * (Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
        * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      = Kmax * (8 * (1 / 2 + CE) ^ 2 * dt / c0)
        * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by
    rw [show (1 / 2 + CE) * (Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
        = ((1 / 2 + CE) * (Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))))
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) by ring, hE1]
  rw [mul_add] at hadd
  rw [hCA, hCB] at hadd
  have hR2 : ((c0 / 16) * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + Kmax * (8 * (1 / 2 + CE) ^ 2 * dt / c0)
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      + ((c0 / 16) * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + Kmax * (8 * (1 / 2 + CE) ^ 2 * dt / c0)
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      = c0 / 8 * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + Kmax * 16 * (1 / 2 + CE) ^ 2 / c0 * dt
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by ring
  rw [hR2] at hadd
  have hL : (1 / 2 + CE) * (E (m + 1) + E m)
      = (1 / 2 + CE) * E m + (1 / 2 + CE) * E (m + 1) := by ring
  linarith [hadd, hL]

end FVMNew
