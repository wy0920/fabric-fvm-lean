import FVMNew.JInst

/-!
# 时间求和账本包装

把逐层的 `|J|` 估计求和，得到 `ledger_sum7_summed` 所需的 `J₆`/`J₇` 时间求和账本形状：

* `abs_time_sum_le_ledger`：通用 `|F^k| ≤ ε T₁^k + C` 的逐层界求和；
* `J7_time_sum_le_ledger`：由 `J7_time_sum_bound` 得到 `J₇` 的 `m` 层账本界。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 逐层 `|F k| ≤ ε T₁ k + C` 求和，得到 `J₆` 账本形状（含可选的 `T₂,H` 非负余项）。 -/
theorem abs_time_sum_le_ledger {m : ℕ} {F T1 T2 H : ℕ → ℝ} {eps C dt : ℝ}
    (hF : ∀ k ≤ m, |F k| ≤ eps * T1 k + C)
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (hT2nn : ∀ k, 0 ≤ T2 k) (hHnn : 0 ≤ H (m + 1)) :
    dt * (∑ k ∈ Finset.range (m + 1), |F k|)
      ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), T2 k)))
        + eps * H (m + 1)
        + dt * (((m + 1 : ℕ) : ℝ) * C) := by
  have hsum : (∑ k ∈ Finset.range (m + 1), |F k|)
      ≤ ∑ k ∈ Finset.range (m + 1), (eps * T1 k + C) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    exact hF k hk'
  have hsumR : (∑ k ∈ Finset.range (m + 1), (eps * T1 k + C))
      = eps * (∑ k ∈ Finset.range (m + 1), T1 k) + ((m + 1 : ℕ) : ℝ) * C := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
    simp [nsmul_eq_mul]
  have h1 : dt * (∑ k ∈ Finset.range (m + 1), |F k|)
      ≤ dt * (eps * (∑ k ∈ Finset.range (m + 1), T1 k) + ((m + 1 : ℕ) : ℝ) * C) := by
    exact mul_le_mul_of_nonneg_left (le_trans hsum (le_of_eq hsumR)) hdt
  have hT2sum : 0 ≤ ∑ k ∈ Finset.range (m + 1), T2 k :=
    Finset.sum_nonneg (fun k _ => hT2nn k)
  have hx : eps * (dt * (∑ k ∈ Finset.range (m + 1), T1 k))
      ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), T2 k))) := by
    apply mul_le_mul_of_nonneg_left _ heps
    apply mul_le_mul_of_nonneg_left _ hdt
    linarith
  have hH : 0 ≤ eps * H (m + 1) := mul_nonneg heps hHnn
  calc dt * (∑ k ∈ Finset.range (m + 1), |F k|)
      ≤ dt * (eps * (∑ k ∈ Finset.range (m + 1), T1 k)
          + ((m + 1 : ℕ) : ℝ) * C) := h1
    _ = eps * (dt * (∑ k ∈ Finset.range (m + 1), T1 k))
          + dt * (((m + 1 : ℕ) : ℝ) * C) := by ring
    _ ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
            + (∑ k ∈ Finset.range (m + 1), T2 k)))
          + eps * H (m + 1)
          + dt * (((m + 1 : ℕ) : ℝ) * C) := by
        linarith [hx, hH]

/-- 由 `J7_time_sum_bound` 得到 `J₇` 的时间求和账本界。 -/
theorem J7_time_sum_le_ledger {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ} {dt dx c Te eps : ℝ}
    {H T2 : ℕ → ℝ}
    (rT0 rTM rC0 rCM rW0 rWM : ℕ → ℝ)
    (hdt : 0 ≤ dt) (hc : 0 ≤ c) (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (heps : 0 ≤ eps) (hHnn : 0 ≤ H (m + 1)) (hT2nn : ∀ k, 0 ≤ T2 k)
    (hJ7 : ∀ k, k ≤ m →
      |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|
        ≤ c * (dx ^ 2 + dt)) :
    dt * (∑ k ∈ Finset.range (m + 1),
        |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|)
      ≤ 2 * eps * H (m + 1)
        + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k))
        + Te * (c * (dx ^ 2 + dt)) := by
  have h := J7_time_sum_bound (M := M) (co := co) (nc := nc) (T := T) (Ca := Ca)
    (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (m := m) (dt := dt) (dx := dx)
    (c := c) (Te := Te) (rT0 := rT0) (rTM := rTM) (rC0 := rC0) (rCM := rCM)
    (rW0 := rW0) (rWM := rWM) hdt hc hTe hJ7
  have hx1 : 0 ≤ 2 * eps * H (m + 1) := by
    exact mul_nonneg (mul_nonneg (by norm_num) heps) hHnn
  have hx2 : 0 ≤ eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) :=
    mul_nonneg heps (mul_nonneg hdt (Finset.sum_nonneg (fun k _ => hT2nn k)))
  linarith [h, hx1, hx2]

end FVMNew
