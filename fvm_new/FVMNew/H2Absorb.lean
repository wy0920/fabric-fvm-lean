import FVMNew.H2Grid

/-!
# Stage D2c：由逐层 H2 得到 `H2Absorb`

md §4.3 第 2 步：取 `ε = c₀/(16 C_end)`（`C_end = 1/2 + C_E`），把 H2 应用于
`m` 与 `m+1` 两个水平并相加（`Σ` 延拓到 `range (m+1)`），得

`C_end(𝓔₀^{m+1}+𝓔₀^m) ≤ (c₀/8)Δt Σ_{k≤m}𝓣 + (16 C_end²/c₀)Δt Σ_{k≤m}(𝓔₀^{k+1}+𝓔₀^k)`

即 `H2Absorb`（`K := 16 C_end²/c₀`）。
-/

noncomputable section

namespace FVMNew

/-- **D2c**：逐层 H2（参数 `ε = c₀/(16 C_end)`）⟹ `H2Absorb`。 -/
theorem h2Absorb_of_h2 {E T : ℕ → ℝ} {c0 CE dt : ℝ} {l : ℕ}
    (hc0 : 0 < c0) (hCend : 0 < 1 / 2 + CE) (hdt : 0 ≤ dt)
    (hTnn : ∀ k, 0 ≤ T k) (hEnn : ∀ k, 0 ≤ E k)
    (h2 : ∀ M, M ≤ l + 1 →
      E M ≤ (c0 / (16 * (1 / 2 + CE))) * dt * (∑ k ∈ Finset.range M, T k)
        + dt / (2 * (c0 / (16 * (1 / 2 + CE))))
            * (∑ k ∈ Finset.range M, (E (k + 1) + E k))) :
    H2Absorb E T c0 CE (16 * (1 / 2 + CE) ^ 2 / c0) dt l := by
  have hC : 0 ≤ 1 / 2 + CE := le_of_lt hCend
  intro m hm
  have hA := h2 m (by omega)
  have hB := h2 (m + 1) (by omega)
  -- 求和延拓：`range m ⊆ range (m+1)`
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
  have hc2 : 0 ≤ (1 / 2 + CE) * (dt / (2 * (c0 / (16 * (1 / 2 + CE))))) := by
    apply mul_nonneg hC
    apply div_nonneg hdt
    apply mul_nonneg (by norm_num)
    exact hεnn
  have hA' : (1 / 2 + CE) * E m
      ≤ (1 / 2 + CE) * ((c0 / (16 * (1 / 2 + CE))) * dt
            * (∑ k ∈ Finset.range (m + 1), T k)
          + dt / (2 * (c0 / (16 * (1 / 2 + CE))))
            * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) := by
    have hmul := mul_le_mul_of_nonneg_left hA hC
    have := mul_le_mul_of_nonneg_left sT hc1
    have := mul_le_mul_of_nonneg_left sE hc2
    nlinarith [hmul, this, this]
  have hB' : (1 / 2 + CE) * E (m + 1)
      ≤ (1 / 2 + CE) * ((c0 / (16 * (1 / 2 + CE))) * dt
            * (∑ k ∈ Finset.range (m + 1), T k)
          + dt / (2 * (c0 / (16 * (1 / 2 + CE))))
            * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) :=
    mul_le_mul_of_nonneg_left hB hC
  have hadd := add_le_add hA' hB'
  have hT1 : (1 / 2 + CE) * (c0 / (16 * (1 / 2 + CE))) = c0 / 16 := by
    have hcne : (1 / 2 + CE) ≠ 0 := ne_of_gt hCend
    have h2 : (1 + 2 * CE) ≠ 0 := by linarith
    field_simp
  have hE1 : (1 / 2 + CE) * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
      = 8 * (1 / 2 + CE) ^ 2 * dt / c0 := by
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
  have hCB : (1 / 2 + CE) * (dt / (2 * (c0 / (16 * (1 / 2 + CE))))
        * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      = 8 * (1 / 2 + CE) ^ 2 * dt / c0
        * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by
    rw [show (1 / 2 + CE) * (dt / (2 * (c0 / (16 * (1 / 2 + CE))))
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
        = ((1 / 2 + CE) * (dt / (2 * (c0 / (16 * (1 / 2 + CE))))))
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) by ring, hE1]
  rw [mul_add] at hadd
  rw [hCA, hCB] at hadd
  have hR2 : ((c0 / 16) * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + 8 * (1 / 2 + CE) ^ 2 * dt / c0 * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      + ((c0 / 16) * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + 8 * (1 / 2 + CE) ^ 2 * dt / c0 * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      = c0 / 8 * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + 16 * (1 / 2 + CE) ^ 2 / c0 * dt
          * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by ring
  rw [hR2] at hadd
  have hL : (1 / 2 + CE) * (E (m + 1) + E m)
      = (1 / 2 + CE) * E m + (1 / 2 + CE) * E (m + 1) := by ring
  linarith [hadd, hL]

end FVMNew