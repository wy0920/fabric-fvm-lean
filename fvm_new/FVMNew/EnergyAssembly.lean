import FVMNew.PerStepFromSum

/-!
# Stage D2（第一块）：`pre_absorb` 型不等式 + H2 吸收 ⟹ `SumStep`

md §4.3 第 2 步。两条假设的 Prop 形式 + 装配定理 `sumStep_of_preAbsorb`。
-/

noncomputable section

namespace FVMNew

/-- **`eq:pre_absorb`**：求和 `J_1^k`–`J_7^k` 之后的原始不等式。 -/
def PreAbsorb (H E T : ℕ → ℝ) (c0 CE Csum M2 D2 dt : ℝ) (l : ℕ) : Prop :=
  ∀ m, m ≤ l →
    (1 / 2) * H (m + 1) + (3 * c0 / 8) * dt * (∑ k ∈ Finset.range (m + 1), T k)
      ≤ CE * (E (m + 1) + E m)
        + Csum * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + M2 * D2

/-- **H2 的吸收形式**：`C_end(𝓔₀^{m+1}+𝓔₀^m) ≤ (c₀/8)Δt Σ𝓣 + K Δt Σ(𝓔₀^{k+1}+𝓔₀^k)`。 -/
def H2Absorb (E T : ℕ → ℝ) (c0 CE K dt : ℝ) (l : ℕ) : Prop :=
  ∀ m, m ≤ l →
    (1 / 2 + CE) * (E (m + 1) + E m)
      ≤ (c0 / 8) * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + K * dt * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))

/-- **D2 吸收装配**：`PreAbsorb` + `H2Absorb` + 非负性 ⟹ `SumStep`，其中
`M_0 := C_sum + K`、`𝓨^k := 𝓗^k + 𝓔₀^k`。 -/
theorem sumStep_of_preAbsorb {H E T : ℕ → ℝ} {c0 CE Csum K M2 D2 dt : ℝ} {l : ℕ}
    (hc0 : 0 ≤ c0) (hdt : 0 ≤ dt) (hCsum : 0 ≤ Csum) (hK : 0 ≤ K)
    (hHnn : ∀ k, 0 ≤ H k) (hEnn : ∀ k, 0 ≤ E k) (hTnn : ∀ k, 0 ≤ T k)
    (hp : PreAbsorb H E T c0 CE Csum M2 D2 dt l)
    (ha : H2Absorb E T c0 CE K dt l) :
    SumStep (fun k => H k + E k) T (Csum + K) M2 D2 c0 dt l := by
  intro m hm
  have h1 := hp m hm
  have h2 := ha m hm
  -- 求和恒等式
  have hY : (∑ k ∈ Finset.range (m + 1), ((H (k + 1) + E (k + 1)) + (H k + E k)))
      = (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hH : (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
      = (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), E k) := by
    rw [← Finset.sum_add_distrib]
  have hE0 : (∑ k ∈ Finset.range (m + 1), E k)
      ≤ (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)) := by
    apply Finset.sum_le_sum
    intro k _
    have h1 := hEnn k
    have h2 := hEnn (k + 1)
    linarith
  have hhalf : (1 / 2) * E (m + 1) ≤ (1 / 2) * (E (m + 1) + E m) := by
    have := hEnn m
    linarith
  rw [hY]
  -- 由 `h1` 加 `½E(m+1)`，再由 `h2` 吸收
  have hcomb : (1 / 2) * (H (m + 1) + E (m + 1)) + (3 * c0 / 8) * dt
        * (∑ k ∈ Finset.range (m + 1), T k)
      ≤ (1 / 2 + CE) * (E (m + 1) + E m)
        + Csum * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
            + (∑ k ∈ Finset.range (m + 1), E k))
        + M2 * D2 := by
    rw [← hH]
    nlinarith [h1, hhalf]
  have hcomb2 : (1 / 2) * (H (m + 1) + E (m + 1)) + (3 * c0 / 8) * dt
        * (∑ k ∈ Finset.range (m + 1), T k)
      ≤ (c0 / 8) * dt * (∑ k ∈ Finset.range (m + 1), T k)
        + K * dt * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))
        + Csum * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
            + (∑ k ∈ Finset.range (m + 1), E k))
        + M2 * D2 := by
    nlinarith [hcomb, h2]
  -- 收尾：把 `S0 ≤ SE` 与 `(c0/8) ≤ (c0/4)` 用上
  have hSTnn : 0 ≤ ∑ k ∈ Finset.range (m + 1), T k :=
    Finset.sum_nonneg (fun k _ => hTnn k)
  have hSE0 : 0 ≤ ∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k) :=
    Finset.sum_nonneg (fun k _ => by have := hEnn k; have := hEnn (k + 1); linarith)
  have hSH0 : 0 ≤ ∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k) :=
    Finset.sum_nonneg (fun k _ => by have := hHnn k; have := hHnn (k + 1); linarith)
  have hfin1 : (c0 / 8) * dt * (∑ k ∈ Finset.range (m + 1), T k)
      ≤ (c0 / 4) * dt * (∑ k ∈ Finset.range (m + 1), T k) := by
    have hx : 0 ≤ (c0 / 8) * dt * (∑ k ∈ Finset.range (m + 1), T k) :=
      mul_nonneg (mul_nonneg (by linarith) hdt) hSTnn
    nlinarith [hx]
  have hfin2 : Csum * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), E k))
      ≤ Csum * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) := by
    have hcd : 0 ≤ Csum * dt := mul_nonneg hCsum hdt
    have := mul_le_mul_of_nonneg_left (by linarith [hE0])
      hcd
    nlinarith [this]
  have hfin3 : K * dt * (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))
      ≤ K * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) := by
    have hk : 0 ≤ K * dt := mul_nonneg hK hdt
    have := mul_le_mul_of_nonneg_left (by linarith [hSH0]) hk
    nlinarith [this]
  have hfin4 : Csum * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      + K * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k)))
      = (Csum + K) * dt * ((∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k))
        + (∑ k ∈ Finset.range (m + 1), (E (k + 1) + E k))) := by ring
  linarith [hcomb2, hfin1, hfin2, hfin3, hfin4]

end FVMNew