import FVMNew.LedgerCombine
import FVMNew.LedgerReductions

/-!
# `hC` 的逐层吸收归约

若 `C₁+…+C₅` 的逐层界具有“能量差 + H/E 预算 + D² 常数”的形式，且 `C₆+C₇`
的端点界也是同型，则时间求和并望远镜后即得 theorem1 的 `hC`，其中
`CE' = a·Δt+a₆`、`Csum' = b·Δt+b₆`、`M2' = c·Δt·(l+1)+c₆`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `hC` 最终吸收常数 `CE'`（对应 `hC_of_named_component_bounds*` 的组装结果）。 -/
noncomputable def hCCE (eps CG cTm cC dt Ec cT : ℝ) : ℝ :=
  (C1coef eps CG cTm cC dt + C5coef eps Ec cT cTm cC dt) * dt

/-- `hC` 最终吸收常数 `Csum'`（`hvar` 驱动的 `C₂` 系数口径）。 -/
noncomputable def hCCsum (eps CG cTm cC dt Ec cT K3 C Cvar : ℝ) : ℝ :=
  (2 * C1coef eps CG cTm cC dt / dt
    + (C + 1 / dt + C * (dt * Cvar)) / dt + K3 / dt
    + 2 * C5coef eps Ec cT cTm cC dt / dt) * dt

/-- `hC` 最终吸收常数 `M2'`。 -/
noncomputable def hCM2 (D2 dt Te K1 K4 K5 K6 K7 : ℝ) : ℝ :=
  ((Te + dt) * (K1 + K4 + K5) + (K6 + K7)) / D2

/-- `hCCE ≥ 0`。 -/
theorem hCCE_nonneg {eps CG cTm cC dt Ec cT : ℝ}
    (hdt : 0 ≤ dt) (hC1 : 0 ≤ C1coef eps CG cTm cC dt)
    (hC5 : 0 ≤ C5coef eps Ec cT cTm cC dt) :
    0 ≤ hCCE eps CG cTm cC dt Ec cT := by
  unfold hCCE
  exact mul_nonneg (add_nonneg hC1 hC5) hdt

/-- `hCCsum ≥ 0`。 -/
theorem hCCsum_nonneg {eps CG cTm cC dt Ec cT K3 C Cvar : ℝ}
    (hdt : 0 < dt) (hC1 : 0 ≤ C1coef eps CG cTm cC dt)
    (hC5 : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hC : 0 ≤ C) (hK3 : 0 ≤ K3) (hCvar : 0 ≤ Cvar) :
    0 ≤ hCCsum eps CG cTm cC dt Ec cT K3 C Cvar := by
  have h1 : 0 ≤ 2 * C1coef eps CG cTm cC dt / dt :=
    div_nonneg (by linarith) (le_of_lt hdt)
  have h5 : 0 ≤ 2 * C5coef eps Ec cT cTm cC dt / dt :=
    div_nonneg (by linarith) (le_of_lt hdt)
  have h3 : 0 ≤ K3 / dt := div_nonneg hK3 (le_of_lt hdt)
  have h2 : 0 ≤ (C + 1 / dt + C * (dt * Cvar)) / dt := by
    apply div_nonneg
    · have h1' : 0 ≤ 1 / dt := div_nonneg (by norm_num) (le_of_lt hdt)
      have h2' : 0 ≤ C * (dt * Cvar) :=
        mul_nonneg hC (mul_nonneg (le_of_lt hdt) hCvar)
      linarith
    · linarith
  unfold hCCsum
  exact mul_nonneg (by linarith) (le_of_lt hdt)

/-- `hCM2 ≥ 0`。 -/
theorem hCM2_nonneg {D2 dt Te K1 K4 K5 K6 K7 : ℝ}
    (hD2 : 0 < D2) (hTe : 0 ≤ Te) (hdt : 0 ≤ dt)
    (hK1 : 0 ≤ K1) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hK6 : 0 ≤ K6) (hK7 : 0 ≤ K7) :
    0 ≤ hCM2 D2 dt Te K1 K4 K5 K6 K7 := by
  unfold hCM2
  apply div_nonneg
  · have hsum : 0 ≤ K1 + K4 + K5 := by linarith
    have hprod : 0 ≤ (Te + dt) * (K1 + K4 + K5) :=
      mul_nonneg (by linarith) hsum
    have hsum2 : 0 ≤ K6 + K7 := by linarith
    linarith
  · linarith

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

/-- 分项版混合吸收：对 `C₁,…,C₇` 分别给出界，逐项相加后套用 `hC_of_mixed_bounds`。 -/
theorem hC_of_component_bounds {E H C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te : ℝ} {l : ℕ}
    {a1 b1 K1 a2 b2 K2 a3 b3 K3 a4 b4 K4 a5 b5 K5 a6 b6 K6 a7 b7 K7 : ℝ}
    (hdt : 0 ≤ dt)
    (ha : 0 ≤ a1 + a2 + a3 + a4 + a5) (hb : 0 ≤ b1 + b2 + b3 + b4 + b5)
    (ha6 : 0 ≤ a6 + a7) (hb6 : 0 ≤ b6 + b7)
    (hK15 : 0 ≤ K1 + K2 + K3 + K4 + K5)
    (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k) (hHnn : ∀ k, 0 ≤ H k)
    (hC1 : ∀ k ≤ l, C1 k ≤ a1 * (E (k + 1) - E k)
        + b1 * dt * (H (k + 1) + H k + E k) + K1)
    (hC2 : ∀ k ≤ l, C2 k ≤ a2 * (E (k + 1) - E k)
        + b2 * dt * (H (k + 1) + H k + E k) + K2)
    (hC3 : ∀ k ≤ l, C3 k ≤ a3 * (E (k + 1) - E k)
        + b3 * dt * (H (k + 1) + H k + E k) + K3)
    (hC4 : ∀ k ≤ l, C4 k ≤ a4 * (E (k + 1) - E k)
        + b4 * dt * (H (k + 1) + H k + E k) + K4)
    (hC5 : ∀ k ≤ l, C5 k ≤ a5 * (E (k + 1) - E k)
        + b5 * dt * (H (k + 1) + H k + E k) + K5)
    (hC6 : ∀ m ≤ l, C6 m ≤ a6 * (E (m + 1) + E m)
        + b6 * dt * (H (m + 1) + H m + E m) + K6)
    (hC7 : ∀ m ≤ l, C7 m ≤ a7 * (E (m + 1) + E m)
        + b7 * dt * (H (m + 1) + H m + E m) + K7) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ ((a1 + a2 + a3 + a4 + a5) * dt + (a6 + a7)) * (E (m + 1) + E m)
          + ((b1 + b2 + b3 + b4 + b5) * dt + (b6 + b7)) * dt
              * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + (((Te + dt) * (K1 + K2 + K3 + K4 + K5) + (K6 + K7)) / D2) * D2 := by
  refine hC_of_mixed_bounds (E := E) (H := H) (D2 := D2) (dt := dt) (Te := Te)
    (a := a1 + a2 + a3 + a4 + a5) (b := b1 + b2 + b3 + b4 + b5)
    (a6 := a6 + a7) (b6 := b6 + b7) (K15 := K1 + K2 + K3 + K4 + K5)
    (K67 := K6 + K7) (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4)
    (C5 := C5) (C6 := C6) (C7 := C7) (l := l)
    hdt ha hb ha6 hb6 hD2pos hTe hK15 hE0 hEnn hHnn ?_ ?_
  · intro k hk
    have h1 := hC1 k hk
    have h2 := hC2 k hk
    have h3 := hC3 k hk
    have h4 := hC4 k hk
    have h5 := hC5 k hk
    nlinarith [h1, h2, h3, h4, h5]
  · intro m hm
    have h6 := hC6 m hm
    have h7 := hC7 m hm
    nlinarith [h6, h7]


/-- 把七条已归约的组件界（`C1_mixed_absorption`、`C2_mixed_absorption`、`C3` 的
`Hglob` 界、`C4/C6/C7` 的常数界、`C5_mixed_absorption`）直接汇成一般 `hC`，
给出显式的 `CE', Csum', M2'`。 -/
theorem hC_of_named_component_bounds {E H C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te eps CG cTm cC C Ec cT K1 K3 K4 K5 K6 K7 : ℝ} {l : ℕ}
    (hdt : 0 < dt) (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te)
    (hC1nn : 0 ≤ C1coef eps CG cTm cC dt)
    (hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hC : 0 ≤ C) (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4)
    (hK5 : 0 ≤ K5) (hK6 : 0 ≤ K6) (hK7 : 0 ≤ K7)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k) (hHnn : ∀ k, 0 ≤ H k)
    (hC1 : ∀ k ≤ l,
      C1 k ≤ C1coef eps CG cTm cC dt * (E (k + 1) - E k)
        + (2 * C1coef eps CG cTm cC dt / dt) * dt
            * (H (k + 1) + H k + E k)
        + K1)
    (hC2 : ∀ k ≤ l,
      C2 k ≤ (C + 1 / dt) * (H (k + 1) + H k + E k))
    (hC3 : ∀ k ≤ l,
      C3 k ≤ K3 * (H (k + 1) + H k + E k))
    (hC4 : ∀ k ≤ l, C4 k ≤ K4)
    (hC5 : ∀ k ≤ l,
      C5 k ≤ C5coef eps Ec cT cTm cC dt * (E (k + 1) - E k)
        + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
            * (H (k + 1) + H k + E k)
        + K5)
    (hC6 : ∀ m ≤ l, C6 m ≤ K6)
    (hC7 : ∀ m ≤ l, C7 m ≤ K7) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ ((C1coef eps CG cTm cC dt + C5coef eps Ec cT cTm cC dt) * dt)
            * (E (m + 1) + E m)
          + ((2 * C1coef eps CG cTm cC dt / dt + (C + 1 / dt) / dt + K3 / dt
              + 2 * C5coef eps Ec cT cTm cC dt / dt) * dt) * dt
              * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
          + (((Te + dt) * (K1 + K4 + K5) + (K6 + K7)) / D2) * D2 := by
  have hb1 : 0 ≤ 2 * C1coef eps CG cTm cC dt / dt :=
    div_nonneg (by linarith) (le_of_lt hdt)
  have hb5 : 0 ≤ 2 * C5coef eps Ec cT cTm cC dt / dt :=
    div_nonneg (by linarith) (le_of_lt hdt)
  have hb3 : 0 ≤ K3 / dt := div_nonneg hK3 (le_of_lt hdt)
  have hb2 : 0 ≤ (C + 1 / dt) / dt :=
    div_nonneg (by positivity) (le_of_lt hdt)
  have h := hC_of_component_bounds (E := E) (H := H)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5)
    (C6 := C6) (C7 := C7) (D2 := D2) (dt := dt) (Te := Te) (l := l)
    (a1 := C1coef eps CG cTm cC dt) (b1 := 2 * C1coef eps CG cTm cC dt / dt)
    (K1 := K1)
    (a2 := 0) (b2 := (C + 1 / dt) / dt) (K2 := 0)
    (a3 := 0) (b3 := K3 / dt) (K3 := 0)
    (a4 := 0) (b4 := 0) (K4 := K4)
    (a5 := C5coef eps Ec cT cTm cC dt)
    (b5 := 2 * C5coef eps Ec cT cTm cC dt / dt) (K5 := K5)
    (a6 := 0) (b6 := 0) (K6 := K6)
    (a7 := 0) (b7 := 0) (K7 := K7)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) hD2pos hTe hE0 hEnn hHnn ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simpa using h m hm
  · intro k hk
    simpa using hC1 k hk
  · intro k hk
    have h2 := hC2 k hk
    have hdtne : dt ≠ 0 := ne_of_gt hdt
    have hEq : (C + 1 / dt) / dt * dt * (H (k + 1) + H k + E k)
        = (C + 1 / dt) * (H (k + 1) + H k + E k) := by
      field_simp [hdtne]
    rw [hEq]
    simpa using h2
  · intro k hk
    have h3 := hC3 k hk
    have hdtne : dt ≠ 0 := ne_of_gt hdt
    have hcoef : K3 / dt * dt = K3 := by field_simp [hdtne]
    simpa [hcoef] using h3
  · intro k hk
    simpa using hC4 k hk
  · intro k hk
    simpa using hC5 k hk
  · intro m hm
    simpa using hC6 m hm
  · intro m hm
    simpa using hC7 m hm

/-- 把 `C₂` 槽位由 `hvar` 驱动的 `C2_variable_absorption` 填上后的名称化 `hC` 组装：
`C₂` 系数为 `C+1/Δt+C·Δt·Cvar`，其余槽位同 `hC_of_named_component_bounds`。 -/
theorem hC_of_named_component_bounds_hvar {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {E C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te eps CG cTm cC C Ec cT K1 K3 K4 K5 K6 K7 Cvar : ℝ} {l : ℕ}
    (hdt : 0 < dt) (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te)
    (hC1nn : 0 ≤ C1coef eps CG cTm cC dt)
    (hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hC : 0 ≤ C) (hCvar : 0 ≤ Cvar)
    (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4)
    (hK5 : 0 ≤ K5) (hK6 : 0 ≤ K6) (hK7 : 0 ≤ K7)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hC1 : ∀ k ≤ l,
      C1 k ≤ C1coef eps CG cTm cC dt * (E (k + 1) - E k)
        + (2 * C1coef eps CG cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)
        + K1)
    (hC3 : ∀ k ≤ l,
      C3 k ≤ K3 * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
    (hC4 : ∀ k ≤ l, C4 k ≤ K4)
    (hC5 : ∀ k ≤ l,
      C5 k ≤ C5coef eps Ec cT cTm cC dt * (E (k + 1) - E k)
        + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)
        + K5)
    (hC6 : ∀ m ≤ l, C6 m ≤ K6)
    (hC7 : ∀ m ≤ l, C7 m ≤ K7)
    (hC2eq : ∀ k ≤ l,
      C2 k = C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
              (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k))
    (hHg1nn : ∀ k ≤ l, 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1))
    (hBnd1nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k (k + 1))
    (hBnd0nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k k)
    (hvar : ∀ j < l, |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
      ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ ((C1coef eps CG cTm cC dt + C5coef eps Ec cT cTm cC dt) * dt)
            * (E (m + 1) + E m)
          + ((2 * C1coef eps CG cTm cC dt / dt
              + (C + 1 / dt + C * (dt * Cvar)) / dt + K3 / dt
              + 2 * C5coef eps Ec cT cTm cC dt / dt) * dt) * dt
              * (∑ k ∈ Finset.range (m + 1),
                (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                  + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
          + (((Te + dt) * (K1 + K4 + K5) + (K6 + K7)) / D2) * D2 := by
  have hC2b : ∀ k ≤ l,
      C2 k ≤ (C + 1 / dt + C * (dt * Cvar))
        * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k + E k) := by
    intro k hk
    have hv := C2_variable_absorption (Cvar := Cvar) (etaSq := fun _ => 0)
      (C := C) (E0k := E k) hdt hC hCvar (hEnn k) (hHnn k) (hHnn (k + 1))
      (Hgrad_le_Hglob_succ (hBnd1nn k hk))
      (Bnd_le_Hglob_succ (hHg1nn k hk)) (hBnd0nn k hk) hk hvar
    have hv' : dt * C2 k
        ≤ (C + 1 / dt + C * (dt * Cvar)) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k) := by
      simpa [hC2eq k hk] using hv
    have h' : dt * C2 k
        ≤ dt * ((C + 1 / dt + C * (dt * Cvar))
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)) := by
      calc dt * C2 k ≤ (C + 1 / dt + C * (dt * Cvar)) * dt
              * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k + E k) := hv'
        _ = dt * ((C + 1 / dt + C * (dt * Cvar))
              * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)) := by ring
    exact le_of_mul_le_mul_left h' hdt
  have hB2nn : 0 ≤ C + 1 / dt + C * (dt * Cvar) := by
    have h1 : 0 ≤ 1 / dt := div_nonneg (by norm_num) (le_of_lt hdt)
    have h2 : 0 ≤ C * (dt * Cvar) :=
      mul_nonneg hC (mul_nonneg (le_of_lt hdt) hCvar)
    linarith
  have hb2 : 0 ≤ (C + 1 / dt + C * (dt * Cvar)) / dt :=
    div_nonneg hB2nn (le_of_lt hdt)
  have hb1 : 0 ≤ 2 * C1coef eps CG cTm cC dt / dt :=
    div_nonneg (by linarith) (le_of_lt hdt)
  have hb5 : 0 ≤ 2 * C5coef eps Ec cT cTm cC dt / dt :=
    div_nonneg (by linarith) (le_of_lt hdt)
  have hb3 : 0 ≤ K3 / dt := div_nonneg hK3 (le_of_lt hdt)
  have h := hC_of_component_bounds (E := E)
    (H := fun k => Hglob p dx co nc Tex T Caex Ca Wex W k)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5)
    (C6 := C6) (C7 := C7) (D2 := D2) (dt := dt) (Te := Te) (l := l)
    (a1 := C1coef eps CG cTm cC dt) (b1 := 2 * C1coef eps CG cTm cC dt / dt)
    (K1 := K1)
    (a2 := 0) (b2 := (C + 1 / dt + C * (dt * Cvar)) / dt) (K2 := 0)
    (a3 := 0) (b3 := K3 / dt) (K3 := 0)
    (a4 := 0) (b4 := 0) (K4 := K4)
    (a5 := C5coef eps Ec cT cTm cC dt)
    (b5 := 2 * C5coef eps Ec cT cTm cC dt / dt) (K5 := K5)
    (a6 := 0) (b6 := 0) (K6 := K6)
    (a7 := 0) (b7 := 0) (K7 := K7)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) hD2pos hTe hE0 hEnn hHnn ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simpa using h m hm
  · intro k hk
    simpa using hC1 k hk
  · intro k hk
    have h2 := hC2b k hk
    have hcoef : (C + dt⁻¹ + C * (dt * Cvar)) / dt * dt
        = C + dt⁻¹ + C * (dt * Cvar) := by
      field_simp [ne_of_gt hdt]
      try ring
    simpa [hcoef] using h2
  · intro k hk
    have h3 := hC3 k hk
    have hcoef : K3 / dt * dt = K3 := by field_simp [ne_of_gt hdt]
    simpa [hcoef] using h3
  · intro k hk
    simpa using hC4 k hk
  · intro k hk
    simpa using hC5 k hk
  · intro m hm
    simpa using hC6 m hm
  · intro m hm
    simpa using hC7 m hm

/-- `hC_of_named_component_bounds_hvar` 在 `C2 := C2expr ...` 下的版本：
`hC2eq` 由 `C2expr_eq` 自动给出，其余槽位同 hvar 版。 -/
theorem hC_of_named_component_bounds_hvar_C2expr {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {E C1 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te eps CG cTm cC C Ec cT K1 K3 K4 K5 K6 K7 Cvar : ℝ} {l : ℕ}
    (hdt : 0 < dt) (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te)
    (hC1nn : 0 ≤ C1coef eps CG cTm cC dt)
    (hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hC : 0 ≤ C) (hCvar : 0 ≤ Cvar)
    (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4)
    (hK5 : 0 ≤ K5) (hK6 : 0 ≤ K6) (hK7 : 0 ≤ K7)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hC1 : ∀ k ≤ l,
      C1 k ≤ C1coef eps CG cTm cC dt * (E (k + 1) - E k)
        + (2 * C1coef eps CG cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)
        + K1)
    (hC3 : ∀ k ≤ l,
      C3 k ≤ K3 * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
    (hC4 : ∀ k ≤ l, C4 k ≤ K4)
    (hC5 : ∀ k ≤ l,
      C5 k ≤ C5coef eps Ec cT cTm cC dt * (E (k + 1) - E k)
        + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)
        + K5)
    (hC6 : ∀ m ≤ l, C6 m ≤ K6)
    (hC7 : ∀ m ≤ l, C7 m ≤ K7)
    (hHg1nn : ∀ k ≤ l, 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1))
    (hBnd1nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k (k + 1))
    (hBnd0nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k k)
    (hvar : ∀ j < l, |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
      ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2expr (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
                (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
                (Wex := Wex) (W := W) k C
            + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ ((C1coef eps CG cTm cC dt + C5coef eps Ec cT cTm cC dt) * dt)
            * (E (m + 1) + E m)
          + ((2 * C1coef eps CG cTm cC dt / dt
              + (C + 1 / dt + C * (dt * Cvar)) / dt + K3 / dt
              + 2 * C5coef eps Ec cT cTm cC dt / dt) * dt) * dt
              * (∑ k ∈ Finset.range (m + 1),
                (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                  + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
          + (((Te + dt) * (K1 + K4 + K5) + (K6 + K7)) / D2) * D2 := by
  exact hC_of_named_component_bounds_hvar
    (E := E) (C1 := C1) (C3 := C3) (C4 := C4) (C5 := C5) (C6 := C6) (C7 := C7)
    (C2 := fun k => C2expr (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W) k C)
    (hC2eq := by intro k hk; exact C2expr_eq k C)
    hdt hD2pos hTe hC1nn hC5nn hC hCvar hK1 hK3 hK4 hK5 hK6 hK7 hE0 hEnn hHnn
    hC1 hC3 hC4 hC5 hC6 hC7 hHg1nn hBnd1nn hBnd0nn hvar
/-- `hC_of_named_component_bounds_hvar_C2expr` 的命名常数版结论：
`CE'=hCCE`、`Csum'=hCCsum`、`M2'=hCM2`。 -/
theorem hC_of_named_component_bounds_hvar_C2expr_named {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {E C1 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {D2 dt Te eps CG cTm cC C Ec cT K1 K3 K4 K5 K6 K7 Cvar : ℝ} {l : ℕ}
    (hdt : 0 < dt) (hD2pos : 0 < D2) (hTe : (l : ℝ) * dt ≤ Te)
    (hC1nn : 0 ≤ C1coef eps CG cTm cC dt)
    (hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hC : 0 ≤ C) (hCvar : 0 ≤ Cvar)
    (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4)
    (hK5 : 0 ≤ K5) (hK6 : 0 ≤ K6) (hK7 : 0 ≤ K7)
    (hE0 : 0 ≤ E 0) (hEnn : ∀ k, 0 ≤ E k)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hC1 : ∀ k ≤ l,
      C1 k ≤ C1coef eps CG cTm cC dt * (E (k + 1) - E k)
        + (2 * C1coef eps CG cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)
        + K1)
    (hC3 : ∀ k ≤ l,
      C3 k ≤ K3 * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
    (hC4 : ∀ k ≤ l, C4 k ≤ K4)
    (hC5 : ∀ k ≤ l,
      C5 k ≤ C5coef eps Ec cT cTm cC dt * (E (k + 1) - E k)
        + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)
        + K5)
    (hC6 : ∀ m ≤ l, C6 m ≤ K6)
    (hC7 : ∀ m ≤ l, C7 m ≤ K7)
    (hHg1nn : ∀ k ≤ l, 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1))
    (hBnd1nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k (k + 1))
    (hBnd0nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k k)
    (hvar : ∀ j < l, |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
      ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1 k + C2expr (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
                (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
                (Wex := Wex) (W := W) k C
            + C3 k + C4 k + C5 k)) + C6 m + C7 m
        ≤ hCCE eps CG cTm cC dt Ec cT * (E (m + 1) + E m)
          + hCCsum eps CG cTm cC dt Ec cT K3 C Cvar * dt
              * (∑ k ∈ Finset.range (m + 1),
                (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                  + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
          + hCM2 D2 dt Te K1 K4 K5 K6 K7 * D2 := by
  have h := hC_of_named_component_bounds_hvar_C2expr (E := E)
    (C1 := C1) (C3 := C3) (C4 := C4) (C5 := C5) (C6 := C6) (C7 := C7)
    hdt hD2pos hTe hC1nn hC5nn hC hCvar hK1 hK3 hK4 hK5 hK6 hK7 hE0 hEnn hHnn
    hC1 hC3 hC4 hC5 hC6 hC7 hHg1nn hBnd1nn hBnd0nn hvar
  intro m hm
  simpa [hCCE, hCCsum, hCM2] using h m hm
end FVMNew
