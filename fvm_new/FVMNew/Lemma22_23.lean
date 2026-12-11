import FVMNew.Lemma21Interior

/-!
# Section 4 · Module 2：Lemma 2.2（`q̂` 截断）与 Lemma 2.3（求积误差）的常数组合
-/

noncomputable section

namespace FVMNew

/-- **Lemma 2.2（合成）**。 -/
theorem lemma22_combine {Rf df Mr3 Mtr Mtt dr dt I1 I2 I3 : ℝ} (hRf : 0 < Rf)
    (hI1 : |I1| ≤ df * Rf / 24 * Mr3 * dr ^ 2)
    (hI2 : |I2| ≤ Rf / 4 * Mtr * dr ^ 2)
    (hI3 : |I3| ≤ Rf / 4 * Mtt * dr * dt) :
    |(2 / Rf ^ 2) * (I1 + I2 + I3)|
      ≤ (df / (12 * Rf) * Mr3 + 1 / (2 * Rf) * Mtr) * dr ^ 2
        + 1 / (2 * Rf) * Mtt * (dr * dt) := by
  have hsum : |I1 + I2 + I3| ≤ |I1| + |I2| + |I3| := by
    have a := abs_add_le I1 I2
    have b := abs_add_le (I1 + I2) I3
    have n1 := abs_nonneg I1
    have n2 := abs_nonneg I2
    have n3 := abs_nonneg I3
    linarith
  have hbound : |I1 + I2 + I3|
      ≤ df * Rf / 24 * Mr3 * dr ^ 2 + Rf / 4 * Mtr * dr ^ 2 + Rf / 4 * Mtt * dr * dt := by
    linarith [hI1, hI2, hI3]
  have hfac : |(2 / Rf ^ 2) * (I1 + I2 + I3)|
      = (2 / Rf ^ 2) * |I1 + I2 + I3| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Rf ^ 2)]
  rw [hfac]
  have h2 : 0 < 2 / Rf ^ 2 := by positivity
  have hmain : (2 / Rf ^ 2) * |I1 + I2 + I3|
      ≤ (2 / Rf ^ 2) * (df * Rf / 24 * Mr3 * dr ^ 2 + Rf / 4 * Mtr * dr ^ 2
          + Rf / 4 * Mtt * dr * dt) :=
    mul_le_mul_of_nonneg_left hbound (le_of_lt h2)
  have heq : (2 / Rf ^ 2) * (df * Rf / 24 * Mr3 * dr ^ 2 + Rf / 4 * Mtr * dr ^ 2
        + Rf / 4 * Mtt * dr * dt)
      = (df / (12 * Rf) * Mr3 + 1 / (2 * Rf) * Mtr) * dr ^ 2
        + 1 / (2 * Rf) * Mtt * (dr * dt) := by
    field_simp
    ring
  linarith [hmain, heq.le, heq.ge]

/-- **Lemma 2.3（合成）**：中心段用 `Δr⁴ ≤ R_f²Δr²`，其余两段乘 `2/R_f²` 后合并。 -/
theorem lemma23_combine {Rf Mr1 Mr2 dr Qc Qi Qo : ℝ} (hRf : 0 < Rf)
    (hMr2 : 0 ≤ Mr2) (hdr : 0 ≤ dr)
    (hQc : |Qc| ≤ Rf ^ 2 * Mr2 * dr ^ 2 / 128)
    (hQi : |Qi| ≤ Rf / 12 * Mr1 * dr ^ 2 + Rf ^ 2 / 48 * Mr2 * dr ^ 2)
    (hQo : |Qo| ≤ Rf / 4 * Mr1 * dr ^ 2) :
    |(2 / Rf ^ 2) * (Qc + Qi + Qo)|
      ≤ (2 / (3 * Rf) * Mr1 + 1 / 16 * Mr2) * dr ^ 2 := by
  have hsum : |Qc + Qi + Qo| ≤ |Qc| + |Qi| + |Qo| := by
    have a := abs_add_le Qc Qi
    have b := abs_add_le (Qc + Qi) Qo
    have n1 := abs_nonneg Qc
    have n2 := abs_nonneg Qi
    have n3 := abs_nonneg Qo
    linarith
  have hbound : |Qc + Qi + Qo|
      ≤ Rf ^ 2 * Mr2 * dr ^ 2 / 128
        + (Rf / 12 * Mr1 * dr ^ 2 + Rf ^ 2 / 48 * Mr2 * dr ^ 2)
        + Rf / 4 * Mr1 * dr ^ 2 := by
    linarith [hQc, hQi, hQo]
  have hfac : |(2 / Rf ^ 2) * (Qc + Qi + Qo)|
      = (2 / Rf ^ 2) * |Qc + Qi + Qo| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Rf ^ 2)]
  rw [hfac]
  have h2 : 0 < 2 / Rf ^ 2 := by positivity
  have hmain : (2 / Rf ^ 2) * |Qc + Qi + Qo|
      ≤ (2 / Rf ^ 2) * (Rf ^ 2 * Mr2 * dr ^ 2 / 128
          + (Rf / 12 * Mr1 * dr ^ 2 + Rf ^ 2 / 48 * Mr2 * dr ^ 2)
          + Rf / 4 * Mr1 * dr ^ 2) :=
    mul_le_mul_of_nonneg_left hbound (le_of_lt h2)
  have hkey : (2 / Rf ^ 2) * (Rf ^ 2 * Mr2 * dr ^ 2 / 128
        + (Rf / 12 * Mr1 * dr ^ 2 + Rf ^ 2 / 48 * Mr2 * dr ^ 2)
        + Rf / 4 * Mr1 * dr ^ 2)
      = (2 / (3 * Rf) * Mr1 + 11 / 192 * Mr2) * dr ^ 2 := by
    field_simp
    ring
  have hle : (2 / (3 * Rf) * Mr1 + 11 / 192 * Mr2) * dr ^ 2
      ≤ (2 / (3 * Rf) * Mr1 + 1 / 16 * Mr2) * dr ^ 2 := by
    have hd2 : 0 ≤ dr ^ 2 := sq_nonneg dr
    nlinarith [hMr2, hd2]
  linarith [hmain, hkey.le, hkey.ge, hle]

end FVMNew