import FVMNew.Section2

/-!
# Module D：径向三对角矩阵 `A_r`（M-矩阵、可逆性）

对应 `section_2_3_lean.md`：
* `alphaR = d_fΔt(i−1/2)/(iΔr²)`、`betaR = d_fΔt(i+1/2)/(iΔr²)`、`lamR = 4d_fΔt/Δr²`；
* `Ar`：行 `0`、内点、末行 `M_r−1`（无 `v_{i+1}` 项，表面项移到右端）；
* **D.1**：行方程改写 + 最大值原理 ⇒ `Ar v = 0 ⇒ v = 0`（M-矩阵可逆，无需谱理论）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `α_i = d_fΔt·r_{i−1/2}/(r_iΔr²)`（`i ≥ 1`）。 -/
def alphaR (df dt dr : ℝ) (i : ℕ) : ℝ :=
  df * dt * ((i : ℝ) - 1 / 2) / ((i : ℝ) * dr ^ 2)

/-- `β_i = d_fΔt·r_{i+1/2}/(r_iΔr²)`（`i ≥ 1`）。 -/
def betaR (df dt dr : ℝ) (i : ℕ) : ℝ :=
  df * dt * ((i : ℝ) + 1 / 2) / ((i : ℝ) * dr ^ 2)

/-- `λ_0 = 4d_fΔt/Δr²`。 -/
def lamR (df dt dr : ℝ) : ℝ := 4 * df * dt / dr ^ 2

/-- 径向三对角矩阵 `A_r` 的逐行作用。 -/
def Ar (Mr : ℕ) (df dt dr : ℝ) (v : Grid) (i : ℕ) : ℝ :=
  if i = 0 then (1 + lamR df dt dr) * v 0 - lamR df dt dr * v 1
  else if i = Mr - 1 then
    -alphaR df dt dr i * v (i - 1) + (1 + alphaR df dt dr i + betaR df dt dr i) * v i
  else
    -alphaR df dt dr i * v (i - 1) + (1 + alphaR df dt dr i + betaR df dt dr i) * v i
      - betaR df dt dr i * v (i + 1)

theorem alphaR_pos {df dt dr : ℝ} (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr) {i : ℕ}
    (hi : 1 ≤ i) : 0 < alphaR df dt dr i := by
  unfold alphaR
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h1 : (0 : ℝ) < (i : ℝ) - 1 / 2 := by linarith
  have h2 : (0 : ℝ) < (i : ℝ) * dr ^ 2 := by positivity
  exact div_pos (by positivity) h2

theorem betaR_pos {df dt dr : ℝ} (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr) {i : ℕ}
    (hi : 1 ≤ i) : 0 < betaR df dt dr i := by
  unfold betaR
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h1 : (0 : ℝ) < (i : ℝ) + 1 / 2 := by linarith
  have h2 : (0 : ℝ) < (i : ℝ) * dr ^ 2 := by positivity
  exact div_pos (by positivity) h2

theorem lamR_pos {df dt dr : ℝ} (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr) :
    0 < lamR df dt dr := by
  unfold lamR
  positivity

/-- 行 `0`：`(1+λ_0)v_0 = λ_0 v_1`。 -/
theorem Ar_row0 {Mr : ℕ} {df dt dr : ℝ} {v : Grid} (h : Ar Mr df dt dr v 0 = 0) :
    (1 + lamR df dt dr) * v 0 = lamR df dt dr * v 1 := by
  unfold Ar at h
  simp at h
  linarith

/-- 内点行：`(1+α+β)v_i = α v_{i−1} + β v_{i+1}`。 -/
theorem Ar_row_mid {Mr : ℕ} {df dt dr : ℝ} {v : Grid} {i : ℕ}
    (hi0 : i ≠ 0) (hiM : i ≠ Mr - 1) (h : Ar Mr df dt dr v i = 0) :
    (1 + alphaR df dt dr i + betaR df dt dr i) * v i
      = alphaR df dt dr i * v (i - 1) + betaR df dt dr i * v (i + 1) := by
  unfold Ar at h
  simp only [hi0, if_false, hiM] at h
  linarith

/-- 末行：`(1+α+β)v_i = α v_{i−1}`。 -/
theorem Ar_row_last {Mr : ℕ} {df dt dr : ℝ} {v : Grid} {i : ℕ} (hMr : 2 ≤ Mr)
    (hiM : i = Mr - 1) (h : Ar Mr df dt dr v i = 0) :
    (1 + alphaR df dt dr i + betaR df dt dr i) * v i = alphaR df dt dr i * v (i - 1) := by
  unfold Ar at h
  have h0 : ¬(Mr - 1 = 0) := by omega
  rw [hiM] at h ⊢
  simp only [if_neg h0, if_true] at h
  linarith

/-- **D.1（M-矩阵可逆性）**：`A_r v = 0 ⇒ v = 0`（`0 ≤ i < M_r`）。 -/
theorem Ar_injective {Mr : ℕ} {df dt dr : ℝ} (hMr : 2 ≤ Mr)
    (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr) {v : Grid}
    (hker : ∀ i, i < Mr → Ar Mr df dt dr v i = 0) :
    ∀ i, i < Mr → v i = 0 := by
  have hne : (Finset.range Mr).Nonempty := ⟨0, by simp; omega⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range Mr) (fun i => |v i|) hne
  have hi0lt : i0 < Mr := Finset.mem_range.mp hi0
  have hmax' : ∀ j, j < Mr → |v j| ≤ |v i0| := fun j hj => hmax j (Finset.mem_range.mpr hj)
  have hkey : |v i0| ≤ 0 := by
    rcases Nat.eq_zero_or_pos i0 with h0 | hpos
    · have hrow := Ar_row0 (hker 0 (by omega))
      have hlam := lamR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr
      have h1 : (1 + lamR df dt dr) * |v 0| = lamR df dt dr * |v 1| := by
        have habs := congrArg abs hrow
        rwa [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + lamR df dt dr),
          abs_of_pos hlam] at habs
      have hv1 : |v 1| ≤ |v 0| := by
        have := hmax' 1 (by omega)
        rwa [h0] at this
      rw [h0]
      nlinarith [hlam, hv1, h1, abs_nonneg (v 0)]
    · by_cases hlast : i0 = Mr - 1
      · have hrow := Ar_row_last hMr hlast (hker i0 hi0lt)
        have hα := alphaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := i0) (by omega)
        have hβ := betaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := i0) (by omega)
        have h1 : (1 + alphaR df dt dr i0 + betaR df dt dr i0) * |v i0|
            = alphaR df dt dr i0 * |v (i0 - 1)| := by
          have habs := congrArg abs hrow
          rwa [abs_mul, abs_mul,
            abs_of_pos (by linarith : (0 : ℝ) < 1 + alphaR df dt dr i0 + betaR df dt dr i0),
            abs_of_pos hα] at habs
        have hv : |v (i0 - 1)| ≤ |v i0| := hmax' (i0 - 1) (by omega)
        nlinarith [hα, hβ, hv, h1, abs_nonneg (v i0)]
      · have hrow := Ar_row_mid (by omega) hlast (hker i0 hi0lt)
        have hα := alphaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := i0) (by omega)
        have hβ := betaR_pos (df := df) (dt := dt) (dr := dr) hdf hdt hdr (i := i0) (by omega)
        have h1 : (1 + alphaR df dt dr i0 + betaR df dt dr i0) * |v i0|
            = |alphaR df dt dr i0 * v (i0 - 1) + betaR df dt dr i0 * v (i0 + 1)| := by
          have habs := congrArg abs hrow
          rwa [abs_mul,
            abs_of_pos (by linarith : (0 : ℝ) < 1 + alphaR df dt dr i0 + betaR df dt dr i0)]
            at habs
        have h2 : |alphaR df dt dr i0 * v (i0 - 1) + betaR df dt dr i0 * v (i0 + 1)|
            ≤ alphaR df dt dr i0 * |v (i0 - 1)| + betaR df dt dr i0 * |v (i0 + 1)| := by
          calc |alphaR df dt dr i0 * v (i0 - 1) + betaR df dt dr i0 * v (i0 + 1)|
              ≤ |alphaR df dt dr i0 * v (i0 - 1)| + |betaR df dt dr i0 * v (i0 + 1)| :=
                abs_add_le _ _
            _ = alphaR df dt dr i0 * |v (i0 - 1)| + betaR df dt dr i0 * |v (i0 + 1)| := by
                rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ]
        have hv1 : |v (i0 - 1)| ≤ |v i0| := hmax' (i0 - 1) (by omega)
        have hv2 : |v (i0 + 1)| ≤ |v i0| := hmax' (i0 + 1) (by omega)
        nlinarith [hα, hβ, hv1, hv2, h1, h2, abs_nonneg (v i0)]
  intro i hi
  have hle := hmax' i hi
  have hzero : |v i| = 0 := le_antisymm (le_trans hle hkey) (abs_nonneg _)
  exact abs_eq_zero.mp hzero

end FVMNew
