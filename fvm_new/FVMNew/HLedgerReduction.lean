import FVMNew.LedgerCombine

/-!
# `hC` 的逐层吸收归约

若 `C₁+…+C₅` 的逐层界具有“能量差 + H/E 预算 + D² 常数”的形式，且 `C₆+C₇`
的端点界也是同型，则时间求和并望远镜后即得 theorem1 的 `hC`，其中
`CE' = a·Δt+a₆`、`Csum' = b·Δt+b₆`、`M2' = c·Δt·(l+1)+c₆`。
-/

noncomputable section

namespace FVMNew

theorem hC_of_telescoping_bounds {E H C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt a b c a6 b6 c6 : ℝ} {l : ℕ}
    (hdt : 0 ≤ dt) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha6 : 0 ≤ a6) (hb6 : 0 ≤ b6) (hc6 : 0 ≤ c6)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k) (hHnn : ∀ k, 0 ≤ H k)
    (hD2 : 0 ≤ D2)
    (hC15 : ∀ k ≤ l,
      C1 k + C2 k + C3 k + C4 k + C5 k
        ≤ a * (E (k + 1) - E k)
          + b * dt * (H (k + 1) + H k + E k)
          + c * D2)
    (hC67 : ∀ m ≤ l,
      C6 m + C7 m
        ≤ a6 * (E (m + 1) + E m)
          + b6 * dt * (H (m + 1) + H m + E m)
          + c6 * D2) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ (a * dt + a6) * (E (m + 1) + E m)
          + (b * dt + b6) * dt
              * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + (c * dt * (l + 1) + c6) * D2 := by
  intro m hm
  have hsum := Finset.sum_le_sum
    (s := Finset.range (m + 1))
    (fun k hk => hC15 k (by
      have := Finset.mem_range.mp hk
      omega))
  have hmul := mul_le_mul_of_nonneg_left hsum hdt
  have htel : (∑ k ∈ Finset.range (m + 1), (E (k + 1) - E k))
      = E (m + 1) - E 0 := by
    exact Finset.sum_range_sub (fun k => E k) (m + 1)
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1),
          (a * (E (k + 1) - E k)
            + b * dt * (H (k + 1) + H k + E k)
            + c * D2))
        = a * (E (m + 1) - E 0)
          + b * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + (m : ℝ) * (c * D2) + c * D2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, htel]
    simp [Finset.sum_range_succ]
    ring
  rw [hsum_eq] at hmul
  have h67 := hC67 m hm
  have hEpos : 0 ≤ E m := hEnn m
  have hEpos1 : 0 ≤ E (m + 1) := hEnn (m + 1)
  have hSnn : 0 ≤ ∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k) := by
    apply Finset.sum_nonneg
    intro k _
    have h1 := hHnn k
    have h2 := hHnn (k + 1)
    have h3 := hEnn k
    linarith
  have hmem : (m ∈ Finset.range (m + 1)) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hterm_le : H (m + 1) + H m + E m
      ≤ ∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k) := by
    exact Finset.single_le_sum (f := fun k => H (k + 1) + H k + E k)
      (fun k _ => by
        have h1 := hHnn k
        have h2 := hHnn (k + 1)
        have h3 := hEnn k
        linarith)
      hmem
  have hdtS : 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k)) :=
    mul_nonneg hdt hSnn
  have hbp : b * dt * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
      = b * dt * (dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))) := by ring
  have hle1 : a * dt * (E (m + 1) - E 0) ≤ a * dt * (E (m + 1) + E m) := by
    have hE' : E (m + 1) - E 0 ≤ E (m + 1) + E m := by linarith
    exact mul_le_mul_of_nonneg_left hE' (mul_nonneg ha hdt)
  have hle2 : b6 * dt * (H (m + 1) + H m + E m)
      ≤ b6 * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k)) := by
    exact mul_le_mul_of_nonneg_left hterm_le (mul_nonneg hb6 hdt)
  have hle3 : (m : ℝ) * (c * D2) + c * D2
      ≤ (l : ℝ) * (c * D2) + c * D2 := by
    have hmle : (m : ℝ) ≤ l := by exact_mod_cast hm
    have hcD : 0 ≤ c * D2 := mul_nonneg hc hD2
    nlinarith
  have e1 : dt * (a * (E (m + 1) - E 0)
        + b * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + (m : ℝ) * (c * D2) + c * D2)
      = a * dt * (E (m + 1) - E 0)
        + b * dt * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + dt * ((m : ℝ) * (c * D2) + c * D2) := by ring
  rw [e1] at hmul
  have e3 : (c * dt * ((l : ℝ) + 1) + c6) * D2
      = dt * ((l : ℝ) * (c * D2) + c * D2) + c6 * D2 := by ring
  rw [e3]
  -- split the `c` part
  have hcle : dt * ((m : ℝ) * (c * D2) + c * D2)
      ≤ dt * ((l : ℝ) * (c * D2) + c * D2) :=
    mul_le_mul_of_nonneg_left hle3 hdt
  nlinarith [hmul, h67, hle1, hle2, hcle]

/-- 常数型 `C` 界的吸收：若 `C₁+…+C₅ ≤ K15` 逐层、`C₆+C₇ ≤ K67` 端点，
且 `lΔt ≤ Te`、`D2>0`，则把全部常数项吸收到 `M2'·D2`（`CE'=Csum'=0`）。 -/
theorem hC_of_constant_bounds {E H C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te K15 K67 : ℝ} {l : ℕ}
    (hdt : 0 ≤ dt) (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te)
    (hK15 : 0 ≤ K15)
    (hC15 : ∀ k ≤ l,
      C1 k + C2 k + C3 k + C4 k + C5 k ≤ K15)
    (hC67 : ∀ m ≤ l, C6 m + C7 m ≤ K67) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ 0 * (E (m + 1) + E m)
          + 0 * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + (((Te + dt) * K15 + K67) / D2) * D2 := by
  intro m hm
  have hsum := Finset.sum_le_sum (s := Finset.range (m + 1))
    (fun k hk => hC15 k (by
      have := Finset.mem_range.mp hk
      omega))
  have hsum' : (∑ k ∈ Finset.range (m + 1),
      (C1 k + C2 k + C3 k + C4 k + C5 k)) ≤ ((m : ℝ) + 1) * K15 := by
    calc (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k))
        ≤ ∑ _k ∈ Finset.range (m + 1), K15 := hsum
      _ = ((m : ℝ) + 1) * K15 := by simp
  have hmul := mul_le_mul_of_nonneg_left hsum' hdt
  have hmle : ((m : ℝ) + 1) * dt ≤ Te + dt := by
    have hml : (m : ℝ) ≤ l := by exact_mod_cast hm
    nlinarith [hTe]
  have hconst : dt * (((m : ℝ) + 1) * K15) ≤ (Te + dt) * K15 := by
    have := mul_le_mul_of_nonneg_right hmle hK15
    nlinarith [this]
  have h67 := hC67 m hm
  have hD2ne : D2 ≠ 0 := ne_of_gt hD2pos
  have hdiv : (((Te + dt) * K15 + K67) / D2) * D2 = (Te + dt) * K15 + K67 := by
    field_simp [hD2ne]
  rw [hdiv]
  nlinarith [hmul, hconst, h67]

/-- 混合吸收：`C₁+…+C₅` 为能量差 + H/E 预算 + 常数 `K15`，`C₆+C₇` 为端点型 + 常数
`K67`；状态项进 `CE',Csum'`，常数项整体吸收进 `M2'·D2`。 -/
theorem hC_of_mixed_bounds {E H C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te a b a6 b6 K15 K67 : ℝ} {l : ℕ}
    (hdt : 0 ≤ dt) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha6 : 0 ≤ a6) (hb6 : 0 ≤ b6)
    (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te) (hK15 : 0 ≤ K15)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k) (hHnn : ∀ k, 0 ≤ H k)
    (hC15 : ∀ k ≤ l,
      C1 k + C2 k + C3 k + C4 k + C5 k
        ≤ a * (E (k + 1) - E k)
          + b * dt * (H (k + 1) + H k + E k)
          + K15)
    (hC67 : ∀ m ≤ l,
      C6 m + C7 m
        ≤ a6 * (E (m + 1) + E m)
          + b6 * dt * (H (m + 1) + H m + E m)
          + K67) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ (a * dt + a6) * (E (m + 1) + E m)
          + (b * dt + b6) * dt
              * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + (((Te + dt) * K15 + K67) / D2) * D2 := by
  intro m hm
  have hsum := Finset.sum_le_sum (s := Finset.range (m + 1))
    (fun k hk => hC15 k (by
      have := Finset.mem_range.mp hk
      omega))
  have htel : (∑ k ∈ Finset.range (m + 1), (E (k + 1) - E k))
      = E (m + 1) - E 0 := Finset.sum_range_sub (fun k => E k) (m + 1)
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1),
          (a * (E (k + 1) - E k)
            + b * dt * (H (k + 1) + H k + E k)
            + K15))
        = a * (E (m + 1) - E 0)
          + b * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + ((m : ℝ) + 1) * K15 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, htel]
    simp
  rw [hsum_eq] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hdt
  have h67 := hC67 m hm
  have hSnn : 0 ≤ ∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k) := by
    apply Finset.sum_nonneg
    intro k _
    have h1 := hHnn k
    have h2 := hHnn (k + 1)
    have h3 := hEnn k
    linarith
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hterm_le : H (m + 1) + H m + E m
      ≤ ∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k) := by
    exact Finset.single_le_sum (f := fun k => H (k + 1) + H k + E k)
      (fun k _ => by
        have h1 := hHnn k
        have h2 := hHnn (k + 1)
        have h3 := hEnn k
        linarith)
      hmem
  have hle1 : a * dt * (E (m + 1) - E 0) ≤ a * dt * (E (m + 1) + E m) := by
    have hE' : E (m + 1) - E 0 ≤ E (m + 1) + E m := by linarith [hEnn m]
    exact mul_le_mul_of_nonneg_left hE' (mul_nonneg ha hdt)
  have hle2 : b6 * dt * (H (m + 1) + H m + E m)
      ≤ b6 * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k)) := by
    exact mul_le_mul_of_nonneg_left hterm_le (mul_nonneg hb6 hdt)
  have hmle : ((m : ℝ) + 1) * dt ≤ Te + dt := by
    have hml : (m : ℝ) ≤ l := by exact_mod_cast hm
    nlinarith [hTe]
  have hconst : dt * (((m : ℝ) + 1) * K15) ≤ (Te + dt) * K15 := by
    have := mul_le_mul_of_nonneg_right hmle hK15
    nlinarith [this]
  have e1 : dt * (a * (E (m + 1) - E 0)
        + b * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + ((m : ℝ) + 1) * K15)
      = a * dt * (E (m + 1) - E 0)
        + b * dt * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + dt * (((m : ℝ) + 1) * K15) := by ring
  have hD2ne : D2 ≠ 0 := ne_of_gt hD2pos
  have hdiv : (((Te + dt) * K15 + K67) / D2) * D2
      = (Te + dt) * K15 + K67 := by
    field_simp [hD2ne]
  rw [e1] at hmul
  rw [hdiv]
  nlinarith [hmul, h67, hle1, hle2, hconst]

end FVMNew
