import FVMNew.UniqueSol

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_1`：吸湿-解吸交叉项的 Young 估计

md §4.1(1) 的 `eq:est_J1` 用到两处纯代数：

1. `|q̂_η·R_b| ≤ ε|q̂_η|² + |R_b|²/(4ε)`（取 `ε = 1/16` 即 `(1/16)q̂² + 4R_b²`，与论文一致）；
2. `|q̂_η| ≤ (√2/R_f)(‖δ_tη‖_r + ‖R̂_4‖_{r,int})` ⟹
   `|q̂_η|² ≤ (4/R_f²)(‖δ_tη‖_r² + ‖R̂_4‖²)`。
-/

noncomputable section

namespace FVMNew

/-- **Young（AM–GM）**：`|q·R| ≤ εq² + R²/(4ε)`，`ε > 0`。 -/
theorem abs_mul_le_young {q R eps : ℝ} (heps : 0 < eps) :
    |q * R| ≤ eps * q ^ 2 + R ^ 2 / (4 * eps) := by
  have h4 : 0 < 4 * eps := by positivity
  have hkey : 0 ≤ 4 * eps ^ 2 * q ^ 2 + R ^ 2 - 4 * eps * (|q| * |R|) := by
    nlinarith [sq_nonneg (2 * eps * |q| - |R|), sq_abs q, sq_abs R]
  have hexp : eps * q ^ 2 + R ^ 2 / (4 * eps) - |q| * |R|
      = (4 * eps ^ 2 * q ^ 2 + R ^ 2 - 4 * eps * (|q| * |R|)) / (4 * eps) := by
    field_simp <;> ring
  have hmain : 0 ≤ eps * q ^ 2 + R ^ 2 / (4 * eps) - |q| * |R| := by
    rw [hexp]
    exact div_nonneg hkey (le_of_lt h4)
  calc |q * R| = |q| * |R| := abs_mul q R
    _ ≤ eps * q ^ 2 + R ^ 2 / (4 * eps) := by linarith

/-- **由 `|q̂_η|` 界得平方界**：`|q| ≤ (√2/R_f)(n₁+n₂)` ⟹ `q² ≤ (4/R_f²)(n₁²+n₂²)`。 -/
theorem qeta_sq_le {Rf q n1 n2 : ℝ} (hRf : 0 < Rf) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (h : |q| ≤ Real.sqrt 2 / Rf * (n1 + n2)) :
    q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2) := by
  have hsq : |q| ^ 2 = q ^ 2 := sq_abs q
  have h2pos : 0 ≤ Real.sqrt 2 / Rf * (n1 + n2) := by positivity
  have h1 : q ^ 2 ≤ (Real.sqrt 2 / Rf * (n1 + n2)) ^ 2 := by
    rw [← hsq]
    exact pow_le_pow_left₀ (abs_nonneg q) h 2
  have h2 : (Real.sqrt 2 / Rf * (n1 + n2)) ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2) := by
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsum : (n1 + n2) ^ 2 ≤ 2 * (n1 ^ 2 + n2 ^ 2) := by
      nlinarith [sq_nonneg (n1 - n2)]
    calc (Real.sqrt 2 / Rf * (n1 + n2)) ^ 2
        = 2 / Rf ^ 2 * (n1 + n2) ^ 2 := by
          field_simp
          nlinarith [hs2]
      _ ≤ 2 / Rf ^ 2 * (2 * (n1 ^ 2 + n2 ^ 2)) := by
          have hc : 0 ≤ 2 / Rf ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hsum hc
      _ = 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2) := by ring
  linarith [h1, h2]

/-- **`J_1` 的交叉项估计（`ε = 1/16` 特例）**：`|q̂·R_b| ≤ (1/16)q̂² + 4R_b²`。 -/
theorem j1_cross_young {q R : ℝ} : |q * R| ≤ 1 / 16 * q ^ 2 + 4 * R ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|q| / 4 - 2 * |R|), sq_abs q, sq_abs R]

end FVMNew