import FVMNew.Monotone2

/-!
# Proposition 1(i) 的紧上界：`φ_i ≤ γ_r/(1+γ_r) < 1`

论文（`JSC261208_NEW.tex` 348 行）断言 `0 < φ_0 < … < φ_{M_r−1} ≤ γ_r/(1+γ_r) < 1`，
其中 `γ_r := β_{M_r−1}`（`A_r` 末行的额外行和）。

证明走 M-矩阵比较：令 `c := γ_r/(1+γ_r)`、`ψ_i := c − φ_i`。由 `A_r φ` 的三行值

* 行 `0`：`A_r φ_0 = 0` ⇒ `A_r ψ_0 = c`；
* 内点：`A_r φ_i = 0` ⇒ `A_r ψ_i = c`；
* 末行：`A_r φ_{M_r−1} = γ_r` ⇒ `A_r ψ_{M_r−1} = c(1+γ_r) − γ_r = 0`，

故 `A_r ψ ≥ 0`。设 `ψ` 在 `i₀` 处取最小，若 `ψ_{i₀} < 0`，则逐行（按 `i₀ = 0` / 内点 / `i₀ = M_r−1`）
用"对角线项压过非对角项"得 `ψ_{i₀} ≥ 0`，矛盾。故 `ψ ≥ 0`，即 `φ_i ≤ c`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `A_r` 行 `0` 的展开（无需零右端）。 -/
theorem Ar_zero_expand (Mr : ℕ) (df dt dr : ℝ) (v : Grid) :
    Ar Mr df dt dr v 0
      = (1 + lamR df dt dr) * v 0 - lamR df dt dr * v 1 := by
  unfold Ar
  rw [if_pos rfl]

/-- `A_r` 内点的展开（`1 ≤ i ≤ M_r−2`，无需零右端）。 -/
theorem Ar_mid_expand (Mr : ℕ) (df dt dr : ℝ) (v : Grid) {i : ℕ}
    (hi0 : i ≠ 0) (hiM : i ≠ Mr - 1) :
    Ar Mr df dt dr v i
      = -alphaR df dt dr i * v (i - 1)
        + (1 + alphaR df dt dr i + betaR df dt dr i) * v i
        - betaR df dt dr i * v (i + 1) := by
  unfold Ar
  rw [if_neg hi0, if_neg hiM]

/-- `A_r` 末行的展开（`i = M_r−1`，无需零右端）。 -/
theorem Ar_last_expand (Mr : ℕ) (df dt dr : ℝ) (v : Grid) (hMr : 2 ≤ Mr)
    (hiM : i = Mr - 1) :
    Ar Mr df dt dr v i
      = -alphaR df dt dr i * v (i - 1)
        + (1 + alphaR df dt dr i + betaR df dt dr i) * v i := by
  subst hiM
  have h0 : ¬(Mr - 1 = 0) := by omega
  unfold Ar
  rw [if_neg h0, if_pos rfl]

/-- **Prop 1(i)（紧上界）**：`φ_i ≤ γ_r/(1+γ_r)`，`γ_r = β_{M_r−1}`。 -/
theorem phi_le_gamma {Mr : ℕ} {df dt dr : ℝ} {phi : Grid} (hMr : 2 ≤ Mr)
    (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hrow0 : Ar Mr df dt dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr phi i = 0)
    (hlast : Ar Mr df dt dr phi (Mr - 1) = betaR df dt dr (Mr - 1)) :
    ∀ i, i < Mr → phi i
      ≤ betaR df dt dr (Mr - 1) / (1 + betaR df dt dr (Mr - 1)) := by
  classical
  set b := betaR df dt dr (Mr - 1) with hb
  have hbpos : 0 < b := betaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr
    (i := Mr - 1) (by omega)
  have h1b : (0 : ℝ) < 1 + b := by linarith
  set c := b / (1 + b) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcval : c * (1 + b) = b := by
    rw [hc]
    field_simp <;> ring
  -- 差向量
  set psi : Grid := fun j => c - phi j with hpsi
  have hlam := lamR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr
  -- 三行的 `A_r ψ` 值
  have hpsi0 : Ar Mr df dt dr psi 0 = c := by
    rw [Ar_zero_expand]
    have h0 : (1 + lamR df dt dr) * phi 0 - lamR df dt dr * phi 1 = 0 := by
      rw [← Ar_zero_expand]; exact hrow0
    simp only [hpsi]
    nlinarith [h0]
  have hpsimid : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr psi i = c := by
    intro i hi1 hi2
    rw [Ar_mid_expand Mr df dt dr psi (by omega) (by omega)]
    have h0 : -alphaR df dt dr i * phi (i - 1)
        + (1 + alphaR df dt dr i + betaR df dt dr i) * phi i
        - betaR df dt dr i * phi (i + 1) = 0 := by
      rw [← Ar_mid_expand Mr df dt dr phi (by omega) (by omega)]
      exact hrow i hi1 hi2
    simp only [hpsi]
    nlinarith [h0]
  have hpsilast : Ar Mr df dt dr psi (Mr - 1) = 0 := by
    rw [Ar_last_expand Mr df dt dr psi hMr rfl]
    have hα := alphaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr
      (i := Mr - 1) (by omega)
    have h0 : -alphaR df dt dr (Mr - 1) * phi (Mr - 1 - 1)
        + (1 + alphaR df dt dr (Mr - 1) + betaR df dt dr (Mr - 1)) * phi (Mr - 1)
        = b := by
      rw [← hb, ← Ar_last_expand Mr df dt dr phi hMr rfl]
      exact hlast
    simp only [hpsi]
    nlinarith [h0, hcval]
  -- 最小值原理
  have hne : (Finset.range Mr).Nonempty := ⟨0, by simp; omega⟩
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.range Mr) (fun j => psi j) hne
  have hi0lt : i0 < Mr := Finset.mem_range.mp hi0
  have hmin' : ∀ j, j < Mr → psi i0 ≤ psi j := fun j hj => hmin j (Finset.mem_range.mpr hj)
  have hkey : 0 ≤ psi i0 := by
    rcases Nat.eq_zero_or_pos i0 with h0 | hpos
    · subst h0
      have hA : 0 ≤ Ar Mr df dt dr psi 0 := by rw [hpsi0]; exact hc0
      rw [Ar_zero_expand] at hA
      have hmin1 := hmin' 1 (by omega)
      nlinarith [hA, hmin1, hlam]
    · by_cases hlast_i : i0 = Mr - 1
      · have hA : 0 ≤ Ar Mr df dt dr psi (Mr - 1) := by rw [hpsilast]
        rw [Ar_last_expand Mr df dt dr psi hMr rfl] at hA
        have hα := alphaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr
          (i := Mr - 1) (by omega)
        subst hlast_i
        have hmin2 := hmin' (Mr - 1 - 1) (by omega)
        nlinarith [hA, hmin2, hα, hbpos]
      · have hA : 0 ≤ Ar Mr df dt dr psi i0 := by
          rw [hpsimid i0 hpos (by omega)]
          exact hc0
        rw [Ar_mid_expand Mr df dt dr psi (by omega) hlast_i] at hA
        have hα := alphaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := i0) (by omega)
        have hβ := betaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := i0) (by omega)
        have hm1 := hmin' (i0 - 1) (by omega)
        have hp1 := hmin' (i0 + 1) (by omega)
        nlinarith [hA, hm1, hp1, hα, hβ]
  intro i hi
  have hle := hmin' i hi
  have : psi i ≥ 0 := le_trans hkey hle
  simp only [hpsi] at this
  linarith

/-- **Prop 1(i) 收尾**：`γ_r/(1+γ_r) < 1`，故 `φ_i < 1`。 -/
theorem phi_le_gamma_lt_one {Mr : ℕ} {df dt dr : ℝ} {phi : Grid} (hMr : 2 ≤ Mr)
    (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hrow0 : Ar Mr df dt dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr phi i = 0)
    (hlast : Ar Mr df dt dr phi (Mr - 1) = betaR df dt dr (Mr - 1)) :
    ∀ i, i < Mr → phi i < 1 := by
  intro i hi
  have hb : 0 < betaR df dt dr (Mr - 1) :=
    betaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := Mr - 1) (by omega)
  have h1b : (0 : ℝ) < 1 + betaR df dt dr (Mr - 1) := by linarith
  have hle := phi_le_gamma hMr hdf hdt hdr hrow0 hrow hlast i hi
  have hlt : betaR df dt dr (Mr - 1) / (1 + betaR df dt dr (Mr - 1)) < 1 := by
    rw [div_lt_one h1b]
    linarith
  linarith

end FVMNew