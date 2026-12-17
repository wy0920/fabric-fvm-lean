import FVMNew.MasterRows
import FVMNew.J2Main

/-!
# 梯度能量 `H` 的跨层望远镜与层间系数差

`J₂` 的账本形状使用 `Hbdy k (k+1) - Hbdy k k`（同一层 `k` 的系数），而论文的全局
`𝓗^{k+1}` 使用层 `k` 的系数、`𝓗^k` 使用层 `k−1` 的系数。本文件给出精确的求和恒等式：

`Σ_{k≤m} (Hbdy k (k+1) - Hbdy k k)
   = Hglob (m+1) - Hglob 0 + Σ_{j<m} (Hbdy j (j+1) - Hbdy (j+1) (j+1))`

其中 `Hglob (k+1) = Hbdy k (k+1)`（即全局 `𝓗^{k+1}`），最后一项是层间系数差
（论文中由权变化项吸收）。这把 `J₂` 的 H 望远镜缺口显式分离出来。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 通用望远镜恒等式：`Σ_{k≤m}(A(k+1)−B k) = A(m+1)−A 0 + Σ_{j<m}(A(j+1)−B(j+1))`（当 `A 0 = B 0`）。 -/
theorem sum_range_succ_sub_of_zero {A B : ℕ → ℝ} (h0 : A 0 = B 0) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (A (k + 1) - B k))
      = A (m + 1) - A 0
        + ∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1)) := by
  induction m with
  | zero => simp [h0]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- 全局梯度能量 `𝓗^{m}`：`m ≥ 1` 时取层 `m−1` 的系数与时刻 `m` 的误差；`m=0` 取 `Hbdy 0 0`。 -/
def Hglob {M N : ℕ} (p : Params) (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Tex T Caex Ca Wex W : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then Hbdy p dx co nc Tex T Caex Ca Wex W 0 0
  else Hbdy p dx co nc Tex T Caex Ca Wex W (m - 1) m

theorem Hglob_zero {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} :
    Hglob p dx co nc Tex T Caex Ca Wex W 0
      = Hbdy p dx co nc Tex T Caex Ca Wex W 0 0 := by
  simp [Hglob]

theorem Hglob_succ {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} (k : ℕ) :
    Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
      = Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
  simp [Hglob]

/-- **`J₂` 的跨层望远镜分解**：把同一层 `k` 的 `Hbdy` 差改写为全局 `Hglob`
望远镜加层间差项。 -/
theorem sum_Hbdy_diff_eq {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W k k))
      = Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        - Hglob p dx co nc Tex T Caex Ca Wex W 0
        + ∑ j ∈ Finset.range m,
            (Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
              - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)) := by
  have h := sum_range_succ_sub_of_zero
    (A := fun k => Hglob p dx co nc Tex T Caex Ca Wex W k)
    (B := fun k => Hbdy p dx co nc Tex T Caex Ca Wex W k k)
    (by rw [Hglob_zero]) m
  simpa [Hglob_succ] using h

/-- 抽象望远镜引理：若逐层 `J2 k + (1/Δt)(A(k+1)−B k) ≤ RHS k`，则
`ΣJ2 + (1/Δt)(A(m+1)−A 0) ≤ ΣRHS + (1/Δt)Σ|A(j+1)−B(j+1)|`。 -/
theorem sum_telescope_le_add_abs {m : ℕ} {A B J2 RHS : ℕ → ℝ} {dt : ℝ}
    (hdt : 0 < dt) (h0 : A 0 = B 0)
    (hJ2 : ∀ k ≤ m, J2 k + (1 / dt) * (A (k + 1) - B k) ≤ RHS k) :
    (∑ k ∈ Finset.range (m + 1), J2 k) + (1 / dt) * (A (m + 1) - A 0)
      ≤ (∑ k ∈ Finset.range (m + 1), RHS k)
        + (1 / dt) * (∑ j ∈ Finset.range m, |A (j + 1) - B (j + 1)|) := by
  have hsum := Finset.sum_le_sum (s := Finset.range (m + 1)) (fun k hk => hJ2 k (by
    have hk' := Finset.mem_range.mp hk
    omega))
  have hL : (∑ k ∈ Finset.range (m + 1), (J2 k + (1 / dt) * (A (k + 1) - B k)))
      = (∑ k ∈ Finset.range (m + 1), J2 k)
        + (1 / dt) * (∑ k ∈ Finset.range (m + 1), (A (k + 1) - B k)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htele := sum_range_succ_sub_of_zero h0 m
  have hneg : - ((1 / dt) * (∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1))))
      ≤ (1 / dt) * (∑ j ∈ Finset.range m, |A (j + 1) - B (j + 1)|) := by
    have h1 : - (∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1)))
        ≤ ∑ j ∈ Finset.range m, |A (j + 1) - B (j + 1)| := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      exact neg_le_abs _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hdt))
    have heq : - ((1 / dt) * (∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1))))
        = (1 / dt) * (- (∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1)))) := by ring
    linarith [h2, heq]
  rw [hL, htele] at hsum
  have hdist : (1 / dt) * (A (m + 1) - A 0
        + ∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1)))
      = (1 / dt) * (A (m + 1) - A 0)
        + (1 / dt) * (∑ j ∈ Finset.range m, (A (j + 1) - B (j + 1))) := by ring
  rw [hdist] at hsum
  linarith [hsum, hneg]

/-- **`J₂` 的全局 `H` 望远镜**：把 `J2_le_ledger` 的逐层界与 `Hglob` 结合，得到
`ΣJ2 + (1/Δt)(Hglob(m+1)−Hglob 0) ≤ ΣRHS + (1/Δt)Σ|层间差|`。 -/
theorem sum_J2_telescope_globalH {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {m : ℕ}
    {J2 RHS : ℕ → ℝ} (hdt : 0 < dt)
    (hJ2 : ∀ k ≤ m,
      J2 k + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W k k) ≤ RHS k) :
    (∑ k ∈ Finset.range (m + 1), J2 k)
      + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          - Hglob p dx co nc Tex T Caex Ca Wex W 0)
      ≤ (∑ k ∈ Finset.range (m + 1), RHS k)
        + (1 / dt) * (∑ j ∈ Finset.range m,
            |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
              - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|) := by
  have h := sum_telescope_le_add_abs
    (A := fun k => Hglob p dx co nc Tex T Caex Ca Wex W k)
    (B := fun k => Hbdy p dx co nc Tex T Caex Ca Wex W k k)
    (J2 := J2) (RHS := RHS) hdt (by rw [Hglob_zero])
    (fun k hk => by simpa [Hglob_succ k] using hJ2 k hk)
  simpa [Hglob_succ] using h

end FVMNew
