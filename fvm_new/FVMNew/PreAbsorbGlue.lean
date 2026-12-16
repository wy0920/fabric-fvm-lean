import FVMNew.EnergyAssembly
import FVMNew.LedgerCombine

/-!
# 账本收尾：`ledger_sum7` 的逐层求和与 `MasterSummed → PreAbsorb`

`MasterSummed` 是论文 `eq:pre_absorb` 前一步的系数形式：
`(1−3ε)𝓗^{m+1} + (c₀−11ε)Δt Σ𝓣 ≤ ...`。
本文件：

* `preAbsorb_of_masterSummed`：把 `preAbsorb_ledger` 包装成 `PreAbsorb`；
* `ledger_sum7_summed`：`J_1`–`J_5` 的逐层界求和、`J_6`,`J_7` 的时间求和界，
  合成 `ledger_sum7` 的 `3ε𝓗 + 7εT₁ + 4εT₂` 预算。
-/

noncomputable section

namespace FVMNew

/-- 论文 `eq:pre_absorb` 前的系数形式（已代入 `J_1`–`J_7` 的 `ε` 预算）。 -/
def MasterSummed (H E T : ℕ → ℝ) (c0 CE Csum M2 D2 eps dt : ℝ) (l : ℕ) : Prop :=
  ∀ m, m ≤ l →
    (1 - 3 * eps) * H (m + 1) + (c0 - 11 * eps) * dt * (∑ k ∈ Finset.range (m + 1), T k)
      ≤ CE * (E (m + 1) + E m)
        + Csum * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + M2 * D2

/-- **`ε` 账本收尾**：`MasterSummed ⟹ PreAbsorb`。 -/
theorem preAbsorb_of_masterSummed {H E T : ℕ → ℝ} {c0 CE Csum M2 D2 eps dt : ℝ} {l : ℕ}
    (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hpos : 0 < eps) (h6 : eps ≤ 1 / 6)
    (h32 : eps ≤ c0 / 32) (hdt : 0 ≤ dt)
    (hHnn : ∀ k, 0 ≤ H k) (hTnn : ∀ k, 0 ≤ T k)
    (hmaster : MasterSummed H E T c0 CE Csum M2 D2 eps dt l) :
    PreAbsorb H E T c0 CE Csum M2 D2 dt l := by
  intro m hm
  have h := hmaster m hm
  have h' : (1 - 3 * eps) * H (m + 1)
        + (c0 - 11 * eps) * (dt * (∑ k ∈ Finset.range (m + 1), T k))
      ≤ CE * (E (m + 1) + E m)
        + Csum * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + M2 * D2 := by
    simpa [mul_assoc] using h
  have hH : 0 ≤ H (m + 1) := hHnn (m + 1)
  have hT : 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), T k) :=
    mul_nonneg hdt (Finset.sum_nonneg (fun k _ => hTnn k))
  have hres := preAbsorb_ledger hc0 hc1 hpos h6 h32 hH hT h'
  simpa [mul_assoc] using hres

/-- **论文的 `c₀,ε` 选法**：`c₀ := min{c_mac,3/4}`、`ε := min{1/6,c₀/32}` 时
`MasterSummed ⟹ PreAbsorb`。 -/
theorem preAbsorb_of_masterSummed_epsLedger {H E T : ℕ → ℝ}
    {cMac CE Csum M2 D2 dt : ℝ} {l : ℕ}
    (hcMac : 0 < cMac) (hdt : 0 ≤ dt)
    (hHnn : ∀ k, 0 ≤ H k) (hTnn : ∀ k, 0 ≤ T k)
    (hmaster : MasterSummed H E T (c0Ledger cMac) CE Csum M2 D2
      (epsLedger (c0Ledger cMac)) dt l) :
    PreAbsorb H E T (c0Ledger cMac) CE Csum M2 D2 dt l := by
  refine preAbsorb_of_masterSummed ?_ ?_ ?_ ?_ ?_ hdt hHnn hTnn hmaster
  · exact c0Ledger_pos hcMac
  · exact c0Ledger_le_one cMac
  · exact epsLedger_pos (c0Ledger_pos hcMac)
  · exact epsLedger_le_sixth _
  · exact epsLedger_le_c0 _

/-- 求和后的 master tested inequality（`J_1`–`J_5` 留在时间求和内，`J_6`,`J_7` 已时间求和）。 -/
def RawMaster (H E T1 J1 J2 J3 J4 J5 J6 J7 : ℕ → ℝ)
    (c0 CE Csum M2 D2 dt : ℝ) (l : ℕ) : Prop :=
  ∀ m, m ≤ l →
    H (m + 1) + c0 * dt * (∑ k ∈ Finset.range (m + 1), T1 k)
      ≤ CE * (E (m + 1) + E m)
        + Csum * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + M2 * D2
        + dt * (∑ k ∈ Finset.range (m + 1), (J1 k + J2 k + J3 k + J4 k + J5 k))
        + J6 m + J7 m

/-- **`ledger_sum7` 的时间求和版**：`J_1`–`J_5` 逐层界对 `k ≤ m` 求和（乘 `Δt`），
`J_6`,`J_7` 取已时间求和（含端点 `H^{m+1}`）的界，得到论文的
`3εH^{m+1} + 7εΔtΣT₁ + 4εΔtΣT₂ + C` 总预算。 -/
theorem ledger_sum7_summed {m : ℕ} {eps dt : ℝ} (hdt : 0 ≤ dt)
    {J1 J2 J3 J4 J5 J6 J7 T1 T2 H C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    (h1 : ∀ k ≤ m, J1 k ≤ eps * (T1 k + T2 k) + C1 k)
    (h2 : ∀ k ≤ m, J2 k ≤ eps * (T1 k + T2 k) + C2 k)
    (h3 : ∀ k ≤ m, J3 k ≤ eps * T1 k + C3 k)
    (h4 : ∀ k ≤ m, J4 k ≤ eps * T1 k + C4 k)
    (h5 : ∀ k ≤ m, J5 k ≤ 2 * eps * T1 k + C5 k)
    (h6 : J6 m ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), T2 k))) + eps * H (m + 1) + C6 m)
    (h7 : J7 m ≤ 2 * eps * H (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + C7 m) :
    dt * (∑ k ∈ Finset.range (m + 1), (J1 k + J2 k + J3 k + J4 k + J5 k)) + J6 m + J7 m
      ≤ 3 * eps * H (m + 1)
        + 7 * eps * (dt * (∑ k ∈ Finset.range (m + 1), T1 k))
        + 4 * eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k))
        + (dt * (∑ k ∈ Finset.range (m + 1), (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m) := by
  have hsingle : ∀ (J C : ℕ → ℝ) (α : ℝ),
      (∀ k ≤ m, J k ≤ α * T1 k + C k) →
      dt * (∑ k ∈ Finset.range (m + 1), J k)
        ≤ α * (dt * (∑ k ∈ Finset.range (m + 1), T1 k))
          + dt * (∑ k ∈ Finset.range (m + 1), C k) := by
    intro J C α hJC
    have hsum := Finset.sum_le_sum (s := Finset.range (m + 1)) (fun k hk => hJC k (by
      have hk' := Finset.mem_range.mp hk
      omega))
    have hdtmul := mul_le_mul_of_nonneg_left hsum hdt
    have heq : (∑ k ∈ Finset.range (m + 1), (α * T1 k + C k))
        = α * (∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), C k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have heq2 : dt * (α * (∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), C k))
        = α * (dt * (∑ k ∈ Finset.range (m + 1), T1 k))
          + dt * (∑ k ∈ Finset.range (m + 1), C k) := by ring
    rw [heq, heq2] at hdtmul
    exact hdtmul
  have hdouble : ∀ (J C : ℕ → ℝ) (α : ℝ),
      (∀ k ≤ m, J k ≤ α * (T1 k + T2 k) + C k) →
      dt * (∑ k ∈ Finset.range (m + 1), J k)
        ≤ α * (dt * (∑ k ∈ Finset.range (m + 1), T1 k)
            + dt * (∑ k ∈ Finset.range (m + 1), T2 k))
          + dt * (∑ k ∈ Finset.range (m + 1), C k) := by
    intro J C α hJC
    have hsum := Finset.sum_le_sum (s := Finset.range (m + 1)) (fun k hk => hJC k (by
      have hk' := Finset.mem_range.mp hk
      omega))
    have hdtmul := mul_le_mul_of_nonneg_left hsum hdt
    have heq : (∑ k ∈ Finset.range (m + 1), (α * (T1 k + T2 k) + C k))
        = α * ((∑ k ∈ Finset.range (m + 1), T1 k)
            + (∑ k ∈ Finset.range (m + 1), T2 k))
          + (∑ k ∈ Finset.range (m + 1), C k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have heq2 : dt * (α * ((∑ k ∈ Finset.range (m + 1), T1 k)
            + (∑ k ∈ Finset.range (m + 1), T2 k))
          + (∑ k ∈ Finset.range (m + 1), C k))
        = α * (dt * (∑ k ∈ Finset.range (m + 1), T1 k)
            + dt * (∑ k ∈ Finset.range (m + 1), T2 k))
          + dt * (∑ k ∈ Finset.range (m + 1), C k) := by ring
    rw [heq, heq2] at hdtmul
    exact hdtmul
  have h1s := hdouble J1 C1 eps h1
  have h2s := hdouble J2 C2 eps h2
  have h3s := hsingle J3 C3 eps h3
  have h4s := hsingle J4 C4 eps h4
  have h5s := hsingle J5 C5 (2 * eps) h5
  have h6' : J6 m ≤ eps * (dt * (∑ k ∈ Finset.range (m + 1), T1 k)
        + dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + eps * H (m + 1) + C6 m := by
    have heq : eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), T2 k)))
        = eps * (dt * (∑ k ∈ Finset.range (m + 1), T1 k)
          + dt * (∑ k ∈ Finset.range (m + 1), T2 k)) := by ring
    rw [heq] at h6
    exact h6
  have hled := ledger_sum7 (J1 := dt * (∑ k ∈ Finset.range (m + 1), J1 k))
    (J2 := dt * (∑ k ∈ Finset.range (m + 1), J2 k))
    (J3 := dt * (∑ k ∈ Finset.range (m + 1), J3 k))
    (J4 := dt * (∑ k ∈ Finset.range (m + 1), J4 k))
    (J5 := dt * (∑ k ∈ Finset.range (m + 1), J5 k))
    (J6 := J6 m) (J7 := J7 m)
    (T1 := dt * (∑ k ∈ Finset.range (m + 1), T1 k))
    (T2 := dt * (∑ k ∈ Finset.range (m + 1), T2 k))
    (H := H (m + 1)) (eps := eps)
    (C1 := dt * (∑ k ∈ Finset.range (m + 1), C1 k))
    (C2 := dt * (∑ k ∈ Finset.range (m + 1), C2 k))
    (C3 := dt * (∑ k ∈ Finset.range (m + 1), C3 k))
    (C4 := dt * (∑ k ∈ Finset.range (m + 1), C4 k))
    (C5 := dt * (∑ k ∈ Finset.range (m + 1), C5 k))
    (C6 := C6 m) (C7 := C7 m)
    h1s h2s h3s h4s h5s h6' h7
  have hL : dt * (∑ k ∈ Finset.range (m + 1), (J1 k + J2 k + J3 k + J4 k + J5 k))
      = dt * (∑ k ∈ Finset.range (m + 1), J1 k)
        + dt * (∑ k ∈ Finset.range (m + 1), J2 k)
        + dt * (∑ k ∈ Finset.range (m + 1), J3 k)
        + dt * (∑ k ∈ Finset.range (m + 1), J4 k)
        + dt * (∑ k ∈ Finset.range (m + 1), J5 k) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    ring
  have hR : dt * (∑ k ∈ Finset.range (m + 1), (C1 k + C2 k + C3 k + C4 k + C5 k))
      = dt * (∑ k ∈ Finset.range (m + 1), C1 k)
        + dt * (∑ k ∈ Finset.range (m + 1), C2 k)
        + dt * (∑ k ∈ Finset.range (m + 1), C3 k)
        + dt * (∑ k ∈ Finset.range (m + 1), C4 k)
        + dt * (∑ k ∈ Finset.range (m + 1), C5 k) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    ring
  rw [hL, hR]
  linarith [hled]

/-- **由原始 master 不等式与七项 `J` 估计得到 `MasterSummed`**：
`RawMaster` + `ledger_sum7_summed` + `T₂` 的半整数移位 `T₂ ≤ T₁`
（`sum_half_shift_le` 提供）+ 常数项吸收，得到系数 `(1−3ε),(c0−11ε)`。 -/
theorem masterSummed_of_raw {H E T1 T2 : ℕ → ℝ}
    {J1 J2 J3 J4 J5 J6 J7 C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {c0 CE Csum M2 D2 eps dt CE' Csum' M2' : ℝ} {l : ℕ}
    (hdt : 0 ≤ dt) (heps : 0 < eps)
    (hT2le : ∀ m, m ≤ l → dt * (∑ k ∈ Finset.range (m + 1), T2 k)
      ≤ dt * (∑ k ∈ Finset.range (m + 1), T1 k))
    (hraw : RawMaster H E T1 J1 J2 J3 J4 J5 J6 J7 c0 CE Csum M2 D2 dt l)
    (h1 : ∀ k ≤ l, J1 k ≤ eps * (T1 k + T2 k) + C1 k)
    (h2 : ∀ k ≤ l, J2 k ≤ eps * (T1 k + T2 k) + C2 k)
    (h3 : ∀ k ≤ l, J3 k ≤ eps * T1 k + C3 k)
    (h4 : ∀ k ≤ l, J4 k ≤ eps * T1 k + C4 k)
    (h5 : ∀ k ≤ l, J5 k ≤ 2 * eps * T1 k + C5 k)
    (h6 : ∀ m ≤ l, J6 m ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), T2 k))) + eps * H (m + 1) + C6 m)
    (h7 : ∀ m ≤ l, J7 m ≤ 2 * eps * H (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + C7 m)
    (hC : ∀ m ≤ l, dt * (∑ k ∈ Finset.range (m + 1),
            (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
          ≤ CE' * (E (m + 1) + E m)
            + Csum' * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
            + M2' * D2) :
    MasterSummed H E T1 c0 (CE + CE') (Csum + Csum') (M2 + M2') D2 eps dt l := by
  unfold MasterSummed
  intro m hm
  have hled := ledger_sum7_summed (m := m) hdt
    (J1 := J1) (J2 := J2) (J3 := J3) (J4 := J4) (J5 := J5)
    (J6 := J6) (J7 := J7) (T1 := T1) (T2 := T2) (H := H)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5)
    (C6 := C6) (C7 := C7) (eps := eps) (dt := dt)
    (fun k hk => h1 k (le_trans hk hm))
    (fun k hk => h2 k (le_trans hk hm))
    (fun k hk => h3 k (le_trans hk hm))
    (fun k hk => h4 k (le_trans hk hm))
    (fun k hk => h5 k (le_trans hk hm))
    (h6 m hm) (h7 m hm)
  have hT2 := hT2le m hm
  have hT2' : 4 * eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k))
      ≤ 4 * eps * (dt * (∑ k ∈ Finset.range (m + 1), T1 k)) :=
    mul_le_mul_of_nonneg_left hT2 (by positivity)
  have hrawm := hraw m hm
  have hCm := hC m hm
  have hR : (CE + CE') * (E (m + 1) + E m)
        + (Csum + Csum') * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
        + (M2 + M2') * D2
      = (CE * (E (m + 1) + E m)
          + Csum * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + M2 * D2)
        + (CE' * (E (m + 1) + E m)
          + Csum' * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + M2' * D2) := by ring
  rw [hR]
  linarith [hrawm, hled, hT2', hCm]

end FVMNew
