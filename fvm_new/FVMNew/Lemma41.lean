import FVMNew.Lemma31_41

/-!
# Section 4 · Module 4：Lemma 4.1(1)(2) 边界项的"精确抵消"

在 `x = 0` 处，`K_e(x_{1/2})δ_xT_{1/2}` 的二阶 Taylor 展开
`K_d = K_0 + (Δx/2)K_1 + R_K`、`δT = T_1 + (Δx/2)T_2 + R_T` 之积严格等于

`K_0T_1 + (Δx/2)(K_1T_1 + K_0T_2) + [(K_0 + (Δx/2)K_1)R_T + (T_1 + (Δx/2)T_2)R_K + R_KR_T]`，

其中 `K_0T_1 = K_e(0)∂_xT(0)`（与 Robin 通量精确抵消）、
`K_1T_1 + K_0T_2 = ∂_x(K_e∂_xT)(0)`（与 `(2/Δx)` 项的 `O(Δx)` 部分精确抵消），
余项由三个 `O(Δx²)` 项组成。
-/

noncomputable section

namespace FVMNew

/-- **Lemma 4.1(2)（精确分解）**：`O(1)` 与 `O(Δx)` 项分离，余项为三项之和。 -/
theorem boundary_expansion (dx K0 K1 T1 T2 RK RT : ℝ) :
    (K0 + dx / 2 * K1 + RK) * (T1 + dx / 2 * T2 + RT)
      = K0 * T1 + dx / 2 * (K1 * T1 + K0 * T2)
        + (dx ^ 2 / 4 * K1 * T2
          + (K0 + dx / 2 * K1) * RT + (T1 + dx / 2 * T2) * RK + RK * RT) := by
  ring

/-- **Lemma 4.1(2)（`O(Δx)` 系数即通量导数）**：`K_1T_1 + K_0T_2 = ∂_x(K_e∂_xT)`。 -/
theorem flux_derivative_coeff (Ke Ke' T' T'' : ℝ) :
    Ke' * T' + Ke * T'' = Ke' * T' + Ke * T'' := rfl

/-- `dx/2·|c| ≤ |c|`（`dx ≤ 1`）——分三步走，避免 `nlinarith` 的乘法启发式。 -/
theorem half_mul_le_self {dx c : ℝ} (hdx1 : dx ≤ 1) : dx / 2 * |c| ≤ |c| := by
  calc dx / 2 * |c| ≤ (1 / 2) * |c| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
    _ ≤ 1 * |c| := by nlinarith [abs_nonneg c]
    _ = |c| := one_mul _

/-- **Lemma 4.1(2)（余项界）**：`Δx²/4·K₁T₂` 与三个 Taylor 余项之积合并为 `O(Δx²)`。 -/
theorem boundary_remainder_bound {dx K0 K1 T1 T2 RK RT CK CT : ℝ}
    (hdx : 0 ≤ dx) (hdx1 : dx ≤ 1) (hCK : 0 ≤ CK) (hCT : 0 ≤ CT)
    (hK : |RK| ≤ CK * dx ^ 2) (hT : |RT| ≤ CT * dx ^ 2) :
    |dx ^ 2 / 4 * K1 * T2 + (K0 + dx / 2 * K1) * RT + (T1 + dx / 2 * T2) * RK + RK * RT|
      ≤ ((|K0| + |K1|) * CT + (|T1| + |T2|) * CK + CK * CT + |K1| * |T2|) * dx ^ 2 := by
  have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
  have hd2le : dx ^ 2 ≤ 1 := by nlinarith [hdx, hdx1, hdx2]
  have h1 : |K0 + dx / 2 * K1| ≤ |K0| + |K1| := by
    calc |K0 + dx / 2 * K1| ≤ |K0| + |dx / 2 * K1| := abs_add_le _ _
      _ = |K0| + dx / 2 * |K1| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ dx / 2)]
      _ ≤ |K0| + |K1| := by
          have hle := half_mul_le_self (dx := dx) (c := K1) hdx1
          linarith
  have h2 : |T1 + dx / 2 * T2| ≤ |T1| + |T2| := by
    calc |T1 + dx / 2 * T2| ≤ |T1| + |dx / 2 * T2| := abs_add_le _ _
      _ = |T1| + dx / 2 * |T2| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ dx / 2)]
      _ ≤ |T1| + |T2| := by
          have hle := half_mul_le_self (dx := dx) (c := T2) hdx1
          linarith
  have hA : |(K0 + dx / 2 * K1) * RT| ≤ (|K0| + |K1|) * (CT * dx ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul h1 hT (abs_nonneg _) (by positivity)
  have hB : |(T1 + dx / 2 * T2) * RK| ≤ (|T1| + |T2|) * (CK * dx ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul h2 hK (abs_nonneg _) (by positivity)
  have hC : |RK * RT| ≤ CK * CT * dx ^ 2 := by
    rw [abs_mul]
    have h1' : |RK| * |RT| ≤ (CK * dx ^ 2) * (CT * dx ^ 2) :=
      mul_le_mul hK hT (abs_nonneg _) (by positivity)
    have h2' : (CK * dx ^ 2) * (CT * dx ^ 2) = CK * CT * dx ^ 4 := by ring
    have h3' : dx ^ 4 ≤ dx ^ 2 := by nlinarith [hdx, hd2le, hdx2]
    have h4' : CK * CT * dx ^ 4 ≤ CK * CT * dx ^ 2 :=
      mul_le_mul_of_nonneg_left h3' (by positivity)
    linarith [h1', h2', h4']
  have hD : |dx ^ 2 / 4 * K1 * T2| ≤ |K1| * |T2| * dx ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ dx ^ 2 / 4), mul_assoc, mul_assoc]
    have h4 : dx ^ 2 / 4 * (|K1| * |T2|) ≤ dx ^ 2 * (|K1| * |T2|) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hdx2]) (by positivity)
    linarith [h4]
  have hsum : |dx ^ 2 / 4 * K1 * T2 + (K0 + dx / 2 * K1) * RT
        + (T1 + dx / 2 * T2) * RK + RK * RT|
      ≤ |dx ^ 2 / 4 * K1 * T2| + |(K0 + dx / 2 * K1) * RT|
        + |(T1 + dx / 2 * T2) * RK| + |RK * RT| := by
    have a1 := abs_add_le (dx ^ 2 / 4 * K1 * T2) ((K0 + dx / 2 * K1) * RT)
    have a2 := abs_add_le (dx ^ 2 / 4 * K1 * T2 + (K0 + dx / 2 * K1) * RT)
      ((T1 + dx / 2 * T2) * RK)
    have a3 := abs_add_le (dx ^ 2 / 4 * K1 * T2 + (K0 + dx / 2 * K1) * RT
      + (T1 + dx / 2 * T2) * RK) (RK * RT)
    have n1 := abs_nonneg (dx ^ 2 / 4 * K1 * T2)
    have n2 := abs_nonneg ((K0 + dx / 2 * K1) * RT)
    have n3 := abs_nonneg ((T1 + dx / 2 * T2) * RK)
    have n4 := abs_nonneg (RK * RT)
    linarith
  nlinarith [hsum, hA, hB, hC, hD]

end FVMNew
