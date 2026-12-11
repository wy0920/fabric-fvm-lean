import FVMNew.J3Pattern

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_3`：对流项（逐点 + 求和）

md 第 247 行。逐点部分用**显式的 `abs_mul` 辅助等式**分步重写，避免嵌套 `abs_mul` 的匹配问题。
-/

noncomputable section

namespace FVMNew

/-- **`J_3` 逐点界**：`|(a g)(μ d)| ≤ εd² + (A_max²μ_max²/(4ε))g²`。 -/
theorem j3_point {a mu g d Amax muMax eps : ℝ} (heps : 0 < eps)
    (hAmax : 0 ≤ Amax) (hmuMax : 0 ≤ muMax)
    (ha : |a| ≤ Amax) (hmu : |mu| ≤ muMax) :
    |(a * g) * (mu * d)| ≤ eps * d ^ 2 + (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * g ^ 2 := by
  have h1 : |a * mu| ≤ Amax * muMax := by
    rw [abs_mul]
    exact mul_le_mul ha hmu (abs_nonneg _) hAmax
  have hgd : |g * d| = |g| * |d| := abs_mul g d
  have heq : (a * g) * (mu * d) = (a * mu) * (g * d) := by ring
  have step1 : |(a * g) * (mu * d)| = |a * mu| * (|g| * |d|) := by
    rw [heq, abs_mul, hgd]
  have step2 : |a * mu| * (|g| * |d|) ≤ (Amax * muMax) * (|g| * |d|) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have step3 : (Amax * muMax) * (|g| * |d|) = |d| * ((Amax * muMax) * |g|) := by ring
  have hy := abs_mul_le_young (q := |d|) (R := (Amax * muMax) * |g|) heps
  have habs : abs (|d| * ((Amax * muMax) * |g|)) = |d| * ((Amax * muMax) * |g|) :=
    abs_of_nonneg (by positivity)
  rw [habs] at hy
  have h4 : ((Amax * muMax) * |g|) ^ 2 / (4 * eps)
      = (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * g ^ 2 := by
    rw [mul_pow, sq_abs g]
    field_simp <;> ring
  have h5 : |d| ^ 2 = d ^ 2 := sq_abs d
  calc |(a * g) * (mu * d)| = |a * mu| * (|g| * |d|) := step1
    _ ≤ (Amax * muMax) * (|g| * |d|) := step2
    _ = |d| * ((Amax * muMax) * |g|) := step3
    _ ≤ eps * |d| ^ 2 + ((Amax * muMax) * |g|) ^ 2 / (4 * eps) := hy
    _ = eps * d ^ 2 + (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * g ^ 2 := by rw [h5, h4]

/-- **`J_3`（对流项，求和级）**。 -/
theorem j3_convection {ι : Type*} (s : Finset ι) (aT muT gde dtE : ι → ℝ)
    {Amax muMax eps : ℝ} (heps : 0 < eps)
    (hAmax : 0 ≤ Amax) (hmuMax : 0 ≤ muMax)
    (ha : ∀ i ∈ s, |aT i| ≤ Amax) (hmu : ∀ i ∈ s, |muT i| ≤ muMax) :
    |∑ i ∈ s, (aT i * gde i) * (muT i * dtE i)|
      ≤ eps * (∑ i ∈ s, (dtE i) ^ 2)
        + (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * (∑ i ∈ s, (gde i) ^ 2) := by
  have h1 : |∑ i ∈ s, (aT i * gde i) * (muT i * dtE i)|
      ≤ ∑ i ∈ s, |(aT i * gde i) * (muT i * dtE i)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ i ∈ s, |(aT i * gde i) * (muT i * dtE i)|)
      ≤ ∑ i ∈ s, (eps * (dtE i) ^ 2 + (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * (gde i) ^ 2) :=
    Finset.sum_le_sum (fun i hi => j3_point heps hAmax hmuMax (ha i hi) (hmu i hi))
  have h3 : (∑ i ∈ s, (eps * (dtE i) ^ 2 + (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * (gde i) ^ 2))
      = eps * (∑ i ∈ s, (dtE i) ^ 2)
        + (Amax ^ 2 * muMax ^ 2 / (4 * eps)) * (∑ i ∈ s, (gde i) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  linarith [h1, h2, h3.le, h3.ge]

end FVMNew
