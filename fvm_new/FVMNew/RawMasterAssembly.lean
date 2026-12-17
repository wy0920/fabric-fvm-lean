import FVMNew.EnergyTelescope
import FVMNew.PreAbsorbGlue
import FVMNew.Theorem1Closure

/-!
# 由能量不等式得到 `RawMaster`

`rawMaster_of_energy` 把 `energy_inequality_of_master_and_J2` 得到的
`Hglob(m+1) + c₀ Δt Σ𝓣 ≤ Δt Σ(J₁+J₂RHS+J₃+…+J₇) + Δt·C·ΣHbdy` 整理成
`RawMaster` 的形式：取 `H := Hglob`、`E := 0`、`J₆/J₇` 为时间求和序列，并把
`C·ΣHbdy j(j+1)` 吸收进 `Csum Δt Σ(H+E)`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **由能量不等式得到 `RawMaster`**（`H := Hglob`，`J₆`/`J₇` 为时间求和，
`C·ΣHbdy` 吸收进 `Csum Δt Σ(H+E)`）。 -/
theorem rawMaster_of_energy {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ}
    {dtEtaSq J1 J2RHS J3 J4 J5 J6 J7 E : ℕ → ℝ} {c0 Cvar D2 : ℝ}
    (hdt : 0 ≤ dt) (hCvar : 0 ≤ Cvar)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hEnn : ∀ k, 0 ≤ E k)
    (hEn : ∀ m ≤ l,
      Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        + c0 * dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ dt * (∑ k ∈ Finset.range (m + 1),
            (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + dt * Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))) :
    RawMaster (fun k => Hglob p dx co nc Tex T Caex Ca Wex W k) E
      (fun k => Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      J1 J2RHS J3 J4 J5
      (fun m => dt * ∑ k ∈ Finset.range (m + 1), J6 k)
      (fun m => dt * ∑ k ∈ Finset.range (m + 1), J7 k)
      c0 0 (max Cvar 0) 0 D2 dt l := by
  unfold RawMaster
  intro m hm
  have h := hEn m hm
  have hsum_split : (∑ k ∈ Finset.range (m + 1),
        (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
      = (∑ k ∈ Finset.range (m + 1),
          (J1 k + J2RHS k + J3 k + J4 k + J5 k))
        + (∑ k ∈ Finset.range (m + 1), J6 k)
        + (∑ k ∈ Finset.range (m + 1), J7 k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hHsum : (∑ j ∈ Finset.range m,
        Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
      ≤ ∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k) := by
    have hEq : (∑ j ∈ Finset.range m,
          Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
        = ∑ j ∈ Finset.range m,
            Hglob p dx co nc Tex T Caex Ca Wex W (j + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (Hglob_succ j).symm
    rw [hEq]
    have h1 : (∑ j ∈ Finset.range m, Hglob p dx co nc Tex T Caex Ca Wex W (j + 1))
        ≤ ∑ k ∈ Finset.range (m + 1),
            Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
      have hsucc : (∑ k ∈ Finset.range (m + 1),
            Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
          = (∑ k ∈ Finset.range m, Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
            + Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) := by
        rw [Finset.sum_range_succ]
      rw [hsucc]
      linarith [hHnn (m + 1)]
    have h2 : (∑ k ∈ Finset.range (m + 1),
          Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k) := by
      apply Finset.sum_le_sum
      intro k _
      linarith [hHnn k]
    exact le_trans h1 h2
  have hCsum : dt * Cvar * (∑ j ∈ Finset.range m,
        Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
      ≤ (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by
    have hSnn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
        (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k) :=
      Finset.sum_nonneg (fun k _ => by linarith [hHnn (k + 1), hHnn k])
    have h1 : dt * Cvar * (∑ j ∈ Finset.range m,
          Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
        ≤ dt * Cvar * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by
      apply mul_le_mul_of_nonneg_left hHsum
      exact mul_nonneg hdt hCvar
    have h2 : dt * Cvar * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k))
        ≤ (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by
      have hle : Cvar ≤ max Cvar 0 := le_max_left _ _
      have hdtSnn : 0 ≤ dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k)) := mul_nonneg hdt hSnn
      have := mul_le_mul_of_nonneg_right hle hdtSnn
      have heq1 : Cvar * (dt * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)))
          = dt * Cvar * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by ring
      have heq2 : (max Cvar 0) * (dt * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)))
          = (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by ring
      linarith [this, heq1.le, heq1.ge, heq2.le, heq2.ge]
    exact le_trans h1 h2
  have hCsumE : dt * Cvar * (∑ j ∈ Finset.range m,
        Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
      ≤ (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k + E k)) := by
    have hsumE : (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k + E k) := by
      apply Finset.sum_le_sum
      intro k _
      linarith [hEnn k]
    have hcoef : 0 ≤ (max Cvar 0) * dt :=
      mul_nonneg (le_max_right _ _) hdt
    exact le_trans hCsum (mul_le_mul_of_nonneg_left hsumE hcoef)
  have hR : dt * (∑ k ∈ Finset.range (m + 1),
        (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
      = dt * (∑ k ∈ Finset.range (m + 1),
          (J1 k + J2RHS k + J3 k + J4 k + J5 k))
        + dt * (∑ k ∈ Finset.range (m + 1), J6 k)
        + dt * (∑ k ∈ Finset.range (m + 1), J7 k) := by
    rw [hsum_split]
    ring
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  linarith [h, hR, hCsumE]

/-- **由能量不等式直接得到 Theorem 1**：把 `rawMaster_of_energy` 与
`theorem1_of_rawMaster` 串接；条件包括能量不等式、`J₁–J₇` 估计、`hC` 与 `H2Absorb`。 -/
theorem theorem1_of_energy_inequality {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ}
    {dtEtaSq E T2 J1 J2RHS J3 J4 J5 J6 J7
      C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {c0 Cvar eps Te K CE' Csum' M2' D2 : ℝ}
    (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (heps : 0 < eps) (heps6 : eps ≤ 1 / 6)
    (heps32 : eps ≤ c0 / 32) (hdt0 : 0 ≤ dt) (hdt : 0 < dt)
    (hTe : (l : ℝ) * dt ≤ Te)
    (hCvar : 0 ≤ Cvar) (hD2 : 0 ≤ D2) (hM2' : 0 ≤ M2')
    (hCsum' : 0 ≤ Csum') (hK : 0 ≤ K)
    (hM0pos : 0 < ((max Cvar 0) + Csum') + K)
    (hsmall : (((max Cvar 0) + Csum') + K) * dt ≤ 1 / 4)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hEnn : ∀ k, 0 ≤ E k)
    (hT1nn : ∀ k, 0 ≤ Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hY0 : Hglob p dx co nc Tex T Caex Ca Wex W 0 + E 0 = 0)
    (hEn : ∀ m ≤ l,
      Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        + c0 * dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ dt * (∑ k ∈ Finset.range (m + 1),
            (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + dt * Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)))
    (hT2le : ∀ m, m ≤ l →
      dt * (∑ k ∈ Finset.range (m + 1), T2 k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k))
    (h1 : ∀ k ≤ l, J1 k ≤ eps * (Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2 k) + C1 k)
    (h2 : ∀ k ≤ l, J2RHS k ≤ eps * (Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2 k) + C2 k)
    (h3 : ∀ k ≤ l, J3 k ≤ eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C3 k)
    (h4 : ∀ k ≤ l, J4 k ≤ eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C4 k)
    (h5 : ∀ k ≤ l, J5 k ≤ 2 * eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C5 k)
    (h6 : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), J6 k)
        ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
              (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
            + (∑ k ∈ Finset.range (m + 1), T2 k)))
          + eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) + C6 m)
    (h7 : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), J7 k)
        ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + C7 m)
    (hC : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), (C1 k + C2 k + C3 k + C4 k + C5 k))
          + C6 m + C7 m
        ≤ CE' * (E (m + 1) + E m)
          + Csum' * dt * (∑ k ∈ Finset.range (m + 1),
              (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
          + M2' * D2)
    (hH2 : H2Absorb E (fun k => Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) c0 CE' K dt l) :
    Hglob p dx co nc Tex T Caex Ca Wex W (l + 1) + E (l + 1)
        + c0 * dt * (∑ k ∈ Finset.range (l + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ 4 * M2' * Real.exp (8 * (((max Cvar 0) + Csum') + K) * Te) * D2 := by
  have hraw := rawMaster_of_energy (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (l := l) (dtEtaSq := dtEtaSq)
    (J1 := J1) (J2RHS := J2RHS) (J3 := J3) (J4 := J4) (J5 := J5)
    (J6 := J6) (J7 := J7) (E := E) (c0 := c0) (Cvar := Cvar) (D2 := D2)
    hdt0 hCvar hHnn hEnn hEn
  have h := theorem1_of_rawMaster (H := fun k => Hglob p dx co nc Tex T Caex Ca Wex W k)
    (E := E) (T1 := fun k => Tseq M dx Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (T2 := T2) (J1 := J1) (J2 := J2RHS) (J3 := J3) (J4 := J4) (J5 := J5)
    (J6 := fun m => dt * ∑ k ∈ Finset.range (m + 1), J6 k)
    (J7 := fun m => dt * ∑ k ∈ Finset.range (m + 1), J7 k)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5) (C6 := C6) (C7 := C7)
    (c0 := c0) (CE := 0) (Csum := max Cvar 0) (M2 := 0) (D2 := D2)
    (eps := eps) (dt := dt) (Te := Te) (K := K) (CE' := CE') (Csum' := Csum')
    (M2' := M2')
    hc0 hc01 heps heps6 heps32 hdt hTe (le_refl 0) hM2' hD2
    (le_max_right Cvar 0) hCsum' hK hM0pos hsmall hHnn hEnn hT1nn hY0 hraw
    hT2le h1 h2 h3 h4 h5 h6 h7 hC (by simpa using hH2)
  simpa using h

/-- **由求和 master 不等式与 `J₂` 账本界直接得到 Theorem 1**：把
`energy_inequality_of_master_and_J2` 与 `theorem1_of_energy_inequality` 串接。 -/
theorem theorem1_of_master_and_J2 {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ}
    {radLHS dtEtaSq E T2 J1 J2 J2RHS J3 J4 J5 J6 J7
      C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {c0 Cvar eps Te K CE' Csum' M2' D2 : ℝ}
    (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (heps : 0 < eps) (heps6 : eps ≤ 1 / 6)
    (heps32 : eps ≤ c0 / 32) (hdt : 0 < dt)
    (hTe : (l : ℝ) * dt ≤ Te)
    (hCvar : 0 ≤ Cvar) (hD2 : 0 ≤ D2) (hM2' : 0 ≤ M2')
    (hCsum' : 0 ≤ Csum') (hK : 0 ≤ K)
    (hM0pos : 0 < ((max Cvar 0) + Csum') + K)
    (hsmall : (((max Cvar 0) + Csum') + K) * dt ≤ 1 / 4)
    (hH0 : Hglob p dx co nc Tex T Caex Ca Wex W 0 = 0)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hEnn : ∀ k, 0 ≤ E k)
    (hT1nn : ∀ k, 0 ≤ Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hY0 : Hglob p dx co nc Tex T Caex Ca Wex W 0 + E 0 = 0)
    (hsum : ∀ m ≤ l,
      (∑ k ∈ Finset.range (m + 1),
          (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
              (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
            + radLHS k))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (J1 k + J2 k + J3 k + J4 k + J5 k + J6 k + J7 k))
    (hTseq : ∀ k ≤ l,
      c0 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k)
    (hJ2 : ∀ k ≤ l,
      J2 k + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W k k) ≤ J2RHS k)
    (hvar : ∀ j < l,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
    (hT2le : ∀ m, m ≤ l →
      dt * (∑ k ∈ Finset.range (m + 1), T2 k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k))
    (h1 : ∀ k ≤ l, J1 k ≤ eps * (Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2 k) + C1 k)
    (h2 : ∀ k ≤ l, J2RHS k ≤ eps * (Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2 k) + C2 k)
    (h3 : ∀ k ≤ l, J3 k ≤ eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C3 k)
    (h4 : ∀ k ≤ l, J4 k ≤ eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C4 k)
    (h5 : ∀ k ≤ l, J5 k ≤ 2 * eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C5 k)
    (h6 : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), J6 k)
        ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
              (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
            + (∑ k ∈ Finset.range (m + 1), T2 k)))
          + eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) + C6 m)
    (h7 : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), J7 k)
        ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + C7 m)
    (hC : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), (C1 k + C2 k + C3 k + C4 k + C5 k))
          + C6 m + C7 m
        ≤ CE' * (E (m + 1) + E m)
          + Csum' * dt * (∑ k ∈ Finset.range (m + 1),
              (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
          + M2' * D2)
    (hH2 : H2Absorb E (fun k => Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) c0 CE' K dt l) :
    Hglob p dx co nc Tex T Caex Ca Wex W (l + 1) + E (l + 1)
        + c0 * dt * (∑ k ∈ Finset.range (l + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ 4 * M2' * Real.exp (8 * (((max Cvar 0) + Csum') + K) * Te) * D2 := by
  have hEn : ∀ m ≤ l,
      Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        + c0 * dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ dt * (∑ k ∈ Finset.range (m + 1),
            (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + dt * Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
    intro m hm
    have hE := energy_inequality_of_master_and_J2 (M := M) (p := p) (dx := dx) (dt := dt)
      (Rf := Rf) (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
      (Wex := Wex) (W := W) (m := m) (radLHS := radLHS) (tq := fun _ => 0)
      (tR := fun _ => 0) (J1 := J1) (J2 := J2) (J3 := J3) (J4 := J4) (J5 := J5)
      (J6 := J6) (J7 := J7) (J2RHS := J2RHS) (c0 := c0) (Cvar := Cvar)
      (dtEtaSq := dtEtaSq) hdt (hsum m hm)
      (fun k hk => hTseq k (le_trans hk hm))
      (fun k hk => hJ2 k (le_trans hk hm))
      (fun j hj => hvar j (lt_of_lt_of_le hj hm))
    have hmul := mul_le_mul_of_nonneg_left hE (le_of_lt hdt)
    have hsplit : (∑ k ∈ Finset.range (m + 1),
          (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + (∑ k ∈ Finset.range (m + 1), J2RHS k)
        = ∑ k ∈ Finset.range (m + 1),
            (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hleft : dt * (c0 * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
          + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
              - Hglob p dx co nc Tex T Caex Ca Wex W 0))
        = Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + c0 * dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
              (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) := by
      rw [hH0]
      field_simp
      ring
    have hright : dt * ((∑ k ∈ Finset.range (m + 1),
            (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
          + (∑ k ∈ Finset.range (m + 1), J2RHS k)
          + Cvar * (∑ j ∈ Finset.range m,
              Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)))
        = dt * (∑ k ∈ Finset.range (m + 1),
            (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
          + dt * Cvar * (∑ j ∈ Finset.range m,
              Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
      rw [hsplit]
      ring
    linarith [hmul, hleft, hright]
  exact theorem1_of_energy_inequality (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (l := l) (dtEtaSq := dtEtaSq) (E := E) (T2 := T2)
    (J1 := J1) (J2RHS := J2RHS) (J3 := J3) (J4 := J4) (J5 := J5)
    (J6 := J6) (J7 := J7) (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4)
    (C5 := C5) (C6 := C6) (C7 := C7) (c0 := c0) (Cvar := Cvar)
    (eps := eps) (Te := Te) (K := K) (CE' := CE') (Csum' := Csum')
    (M2' := M2') (D2 := D2)
    hc0 hc01 heps heps6 heps32 (le_of_lt hdt) hdt hTe hCvar hD2 hM2' hCsum' hK
    hM0pos hsmall hHnn hEnn hT1nn hY0 hEn hT2le h1 h2 h3 h4 h5 h6 h7 hC hH2

end FVMNew
