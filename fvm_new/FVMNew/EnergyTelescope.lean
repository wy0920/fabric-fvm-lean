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

/-! ### 层间系数差的显式估计 -/

/-- `T` 行半节点能量系数 `K_e · μ̄_T`。 -/
def coeffT {M N : ℕ} (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k i : ℕ) : ℝ :=
  co.Ke k i * ((muT co nc k i + muT co nc k (i + 1)) / 2)

/-- `Ca` 行半节点能量系数 `D · μ̄_C`。 -/
def coeffC {M N : ℕ} (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k i : ℕ) : ℝ :=
  co.D_half k i * ((muC co nc k i + muC co nc k (i + 1)) / 2)

/-- `W` 行半节点能量系数 `D_w`。 -/
def coeffW {M N : ℕ} (co : DiscCoeffs M N) (k i : ℕ) : ℝ :=
  co.Dw k i

def bcT0 {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k : ℕ) : ℝ :=
  muT co nc k 0 / (2 * p.Rt0)

def bcTM {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k : ℕ) : ℝ :=
  muT co nc k M / (2 * RtM p)

def bcC0 {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k : ℕ) : ℝ :=
  muC co nc k 0 / (2 * p.Rd0)

def bcCM {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k : ℕ) : ℝ :=
  muC co nc k M / (2 * RdM p)

theorem gradT_eq_sum {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Tex T : ℕ → ℕ → ℝ) (k m : ℕ) :
    gradT dx co nc Tex T k m
      = ∑ i ∈ Finset.range M, coeffT co nc k i * (dxDiff dx (sub2 Tex T m) i) ^ 2 * dx := by
  rfl

theorem gradC_eq_sum {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (Caex Ca : ℕ → ℕ → ℝ) (k m : ℕ) :
    gradC dx co nc Caex Ca k m
      = ∑ i ∈ Finset.range M, coeffC co nc k i * (dxDiff dx (sub2 Caex Ca m) i) ^ 2 * dx := by
  rfl

theorem gradW_eq_sum {M N : ℕ} (dx : ℝ) (co : DiscCoeffs M N)
    (Wex W : ℕ → ℕ → ℝ) (k m : ℕ) :
    gradW dx co Wex W k m
      = ∑ i ∈ Finset.range M, coeffW co k i * (dxDiff dx (sub2 Wex W m) i) ^ 2 * dx := by
  rfl

/-- 加权梯度和的系数差界：`|Σ a_i w_i − Σ b_i w_i| ≤ δ Σ w_i`。 -/
theorem abs_weighted_grad_diff_le {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {a b : ℕ → ℝ} {f : Grid} {δ : ℝ}
    (hδ : ∀ i ∈ Finset.range M, |a i - b i| ≤ δ) :
    |(∑ i ∈ Finset.range M, a i * (dxDiff dx f i) ^ 2 * dx)
      - (∑ i ∈ Finset.range M, b i * (dxDiff dx f i) ^ 2 * dx)|
      ≤ δ * (∑ i ∈ Finset.range M, (dxDiff dx f i) ^ 2 * dx) := by
  have hdiff : (∑ i ∈ Finset.range M, a i * (dxDiff dx f i) ^ 2 * dx)
        - (∑ i ∈ Finset.range M, b i * (dxDiff dx f i) ^ 2 * dx)
      = ∑ i ∈ Finset.range M, (a i - b i) * ((dxDiff dx f i) ^ 2 * dx) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdiff]
  calc |∑ i ∈ Finset.range M, (a i - b i) * ((dxDiff dx f i) ^ 2 * dx)|
      ≤ ∑ i ∈ Finset.range M, |(a i - b i) * ((dxDiff dx f i) ^ 2 * dx)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range M, δ * ((dxDiff dx f i) ^ 2 * dx) := by
        apply Finset.sum_le_sum
        intro i hi
        have hw : 0 ≤ (dxDiff dx f i) ^ 2 * dx := by positivity
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right (hδ i hi) hw
    _ = δ * (∑ i ∈ Finset.range M, (dxDiff dx f i) ^ 2 * dx) := by
        rw [Finset.mul_sum]

/-- 梯度项系数差的吸收：`c X ≤ grad`、`grad ≤ 2H` ⟹ `(1/2)δX ≤ (δ/c)H`。 -/
theorem grad_weighted_change_le {c δ X grad H : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hXc : c * X ≤ grad) (hgradH : grad ≤ 2 * H) :
    (1 / 2) * (δ * X) ≤ (δ / c) * H := by
  have hX : X ≤ grad / c := by
    rw [le_div_iff₀ hc]
    simpa [mul_comm] using hXc
  have h1 : δ * X ≤ δ * (grad / c) := mul_le_mul_of_nonneg_left hX hδ
  have h2 : δ * (grad / c) = (δ / c) * grad := by ring
  have h3 : (δ / c) * grad ≤ (δ / c) * (2 * H) := by
    have hc' : 0 ≤ δ / c := by positivity
    exact mul_le_mul_of_nonneg_left hgradH hc'
  have h4 : (δ / c) * (2 * H) = 2 * ((δ / c) * H) := by ring
  linarith [h1, h2, h3, h4]

/-- 边界项系数差的吸收：`cB ≤ b`、`b e² ≤ H` ⟹ `δ e² ≤ (δ/cB) H`。 -/
theorem boundary_change_le {b cB δ e H : ℝ} (hcB : 0 < cB) (hδ : 0 ≤ δ)
    (hb : cB ≤ b) (hH : b * e ^ 2 ≤ H) :
    δ * e ^ 2 ≤ (δ / cB) * H := by
  have hratio : 1 ≤ b / cB := by
    rw [one_le_div hcB]
    exact hb
  have he : 0 ≤ e ^ 2 := sq_nonneg e
  have h1 : δ * (1 * e ^ 2) ≤ δ * ((b / cB) * e ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hδ
    exact mul_le_mul_of_nonneg_right hratio he
  have h2 : δ * ((b / cB) * e ^ 2) = (δ / cB) * (b * e ^ 2) := by ring
  have h3 : (δ / cB) * (b * e ^ 2) ≤ (δ / cB) * H := by
    have hc : 0 ≤ δ / cB := by positivity
    exact mul_le_mul_of_nonneg_left hH hc
  linarith [h1, h2, h3]

/-- **`Hbdy` 的层间差估计**：在系数下界与时间变化界下，
`|Hbdy j m − Hbdy (j+1) m| ≤ (Σ δ_i/c_i) · Hbdy j m`。 -/
theorem abs_Hbdy_layer_change_le {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {j m : ℕ}
    {δT δC δW δbT0 δbTM δbC0 δbCM cT cC cW cB_T0 cB_TM cB_C0 cB_CM : ℝ}
    (hdx : 0 < dx)
    (hδT : ∀ i ∈ Finset.range M, |coeffT co nc j i - coeffT co nc (j + 1) i| ≤ δT)
    (hδC : ∀ i ∈ Finset.range M, |coeffC co nc j i - coeffC co nc (j + 1) i| ≤ δC)
    (hδW : ∀ i ∈ Finset.range M, |coeffW co j i - coeffW co (j + 1) i| ≤ δW)
    (hδbT0 : |bcT0 p co nc j - bcT0 p co nc (j + 1)| ≤ δbT0)
    (hδbTM : |bcTM p co nc j - bcTM p co nc (j + 1)| ≤ δbTM)
    (hδbC0 : |bcC0 p co nc j - bcC0 p co nc (j + 1)| ≤ δbC0)
    (hδbCM : |bcCM p co nc j - bcCM p co nc (j + 1)| ≤ δbCM)
    (hδTnn : 0 ≤ δT) (hδCnn : 0 ≤ δC) (hδWnn : 0 ≤ δW)
    (hδbT0nn : 0 ≤ δbT0) (hδbTMnn : 0 ≤ δbTM)
    (hδbC0nn : 0 ≤ δbC0) (hδbCMnn : 0 ≤ δbCM)
    (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hcB_T0 : 0 < cB_T0) (hcB_TM : 0 < cB_TM)
    (hcB_C0 : 0 < cB_C0) (hcB_CM : 0 < cB_CM)
    (hlT : ∀ i ∈ Finset.range M, cT ≤ coeffT co nc j i)
    (hlC : ∀ i ∈ Finset.range M, cC ≤ coeffC co nc j i)
    (hlW : ∀ i ∈ Finset.range M, cW ≤ coeffW co j i)
    (hlbT0 : cB_T0 ≤ bcT0 p co nc j) (hlbTM : cB_TM ≤ bcTM p co nc j)
    (hlbC0 : cB_C0 ≤ bcC0 p co nc j) (hlbCM : cB_CM ≤ bcCM p co nc j) :
    |Hbdy p dx co nc Tex T Caex Ca Wex W j m
      - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m|
      ≤ (δT / cT + δC / cC + δW / cW
          + δbT0 / cB_T0 + δbTM / cB_TM + δbC0 / cB_C0 + δbCM / cB_CM)
        * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
  set XT : ℝ := ∑ i ∈ Finset.range M, (dxDiff dx (sub2 Tex T m) i) ^ 2 * dx with hXT
  set XC : ℝ := ∑ i ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca m) i) ^ 2 * dx with hXC
  set XW : ℝ := ∑ i ∈ Finset.range M, (dxDiff dx (sub2 Wex W m) i) ^ 2 * dx with hXW
  set B : ℝ := (1 / 2) * (δT * XT + δC * XC + δW * XW)
      + δbT0 * (sub2 Tex T m 0) ^ 2 + δbTM * (sub2 Tex T m M) ^ 2
      + δbC0 * (sub2 Caex Ca m 0) ^ 2 + δbCM * (sub2 Caex Ca m M) ^ 2 with hB
  have hT : |gradT dx co nc Tex T j m - gradT dx co nc Tex T (j + 1) m| ≤ δT * XT := by
    rw [gradT_eq_sum, gradT_eq_sum, hXT]
    exact abs_weighted_grad_diff_le (M := M) (dx := dx) hdx
      (a := fun i => coeffT co nc j i) (b := fun i => coeffT co nc (j + 1) i)
      (f := sub2 Tex T m) (δ := δT) hδT
  have hC : |gradC dx co nc Caex Ca j m - gradC dx co nc Caex Ca (j + 1) m| ≤ δC * XC := by
    rw [gradC_eq_sum, gradC_eq_sum, hXC]
    exact abs_weighted_grad_diff_le (M := M) (dx := dx) hdx
      (a := fun i => coeffC co nc j i) (b := fun i => coeffC co nc (j + 1) i)
      (f := sub2 Caex Ca m) (δ := δC) hδC
  have hW : |gradW dx co Wex W j m - gradW dx co Wex W (j + 1) m| ≤ δW * XW := by
    rw [gradW_eq_sum, gradW_eq_sum, hXW]
    exact abs_weighted_grad_diff_le (M := M) (dx := dx) hdx
      (a := fun i => coeffW co j i) (b := fun i => coeffW co (j + 1) i)
      (f := sub2 Wex W m) (δ := δW) hδW
  have hbT0 : |bcT0 p co nc j * (sub2 Tex T m 0) ^ 2
        - bcT0 p co nc (j + 1) * (sub2 Tex T m 0) ^ 2|
      ≤ δbT0 * (sub2 Tex T m 0) ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (sub2 Tex T m 0))]
    exact mul_le_mul_of_nonneg_right hδbT0 (sq_nonneg _)
  have hbTM : |bcTM p co nc j * (sub2 Tex T m M) ^ 2
        - bcTM p co nc (j + 1) * (sub2 Tex T m M) ^ 2|
      ≤ δbTM * (sub2 Tex T m M) ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (sub2 Tex T m M))]
    exact mul_le_mul_of_nonneg_right hδbTM (sq_nonneg _)
  have hbC0 : |bcC0 p co nc j * (sub2 Caex Ca m 0) ^ 2
        - bcC0 p co nc (j + 1) * (sub2 Caex Ca m 0) ^ 2|
      ≤ δbC0 * (sub2 Caex Ca m 0) ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (sub2 Caex Ca m 0))]
    exact mul_le_mul_of_nonneg_right hδbC0 (sq_nonneg _)
  have hbCM : |bcCM p co nc j * (sub2 Caex Ca m M) ^ 2
        - bcCM p co nc (j + 1) * (sub2 Caex Ca m M) ^ 2|
      ≤ δbCM * (sub2 Caex Ca m M) ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (sub2 Caex Ca m M))]
    exact mul_le_mul_of_nonneg_right hδbCM (sq_nonneg _)
  have hdiff_eq : Hbdy p dx co nc Tex T Caex Ca Wex W j m
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m
      = (1 / 2) * (gradT dx co nc Tex T j m - gradT dx co nc Tex T (j + 1) m)
        + (1 / 2) * (gradC dx co nc Caex Ca j m - gradC dx co nc Caex Ca (j + 1) m)
        + (1 / 2) * (gradW dx co Wex W j m - gradW dx co Wex W (j + 1) m)
        + (bcT0 p co nc j - bcT0 p co nc (j + 1)) * (sub2 Tex T m 0) ^ 2
        + (bcTM p co nc j - bcTM p co nc (j + 1)) * (sub2 Tex T m M) ^ 2
        + (bcC0 p co nc j - bcC0 p co nc (j + 1)) * (sub2 Caex Ca m 0) ^ 2
        + (bcCM p co nc j - bcCM p co nc (j + 1)) * (sub2 Caex Ca m M) ^ 2 := by
    unfold Hbdy Hgrad bcT0 bcTM bcC0 bcCM
    ring
  have hTle : gradT dx co nc Tex T j m - gradT dx co nc Tex T (j + 1) m ≤ δT * XT :=
    (le_abs_self _).trans hT
  have hTge : -(gradT dx co nc Tex T j m - gradT dx co nc Tex T (j + 1) m) ≤ δT * XT :=
    (neg_le_abs _).trans hT
  have hCle : gradC dx co nc Caex Ca j m - gradC dx co nc Caex Ca (j + 1) m ≤ δC * XC :=
    (le_abs_self _).trans hC
  have hCge : -(gradC dx co nc Caex Ca j m - gradC dx co nc Caex Ca (j + 1) m) ≤ δC * XC :=
    (neg_le_abs _).trans hC
  have hWle : gradW dx co Wex W j m - gradW dx co Wex W (j + 1) m ≤ δW * XW :=
    (le_abs_self _).trans hW
  have hWge : -(gradW dx co Wex W j m - gradW dx co Wex W (j + 1) m) ≤ δW * XW :=
    (neg_le_abs _).trans hW
  have hbT0le : (bcT0 p co nc j - bcT0 p co nc (j + 1)) * (sub2 Tex T m 0) ^ 2
      ≤ δbT0 * (sub2 Tex T m 0) ^ 2 := by
    have heq : (bcT0 p co nc j - bcT0 p co nc (j + 1)) * (sub2 Tex T m 0) ^ 2
        = bcT0 p co nc j * (sub2 Tex T m 0) ^ 2
          - bcT0 p co nc (j + 1) * (sub2 Tex T m 0) ^ 2 := by ring
    rw [heq]
    exact (le_abs_self _).trans hbT0
  have hbT0ge : -((bcT0 p co nc j - bcT0 p co nc (j + 1)) * (sub2 Tex T m 0) ^ 2)
      ≤ δbT0 * (sub2 Tex T m 0) ^ 2 := by
    have heq : (bcT0 p co nc j - bcT0 p co nc (j + 1)) * (sub2 Tex T m 0) ^ 2
        = bcT0 p co nc j * (sub2 Tex T m 0) ^ 2
          - bcT0 p co nc (j + 1) * (sub2 Tex T m 0) ^ 2 := by ring
    rw [heq]
    exact (neg_le_abs _).trans hbT0
  have hbTMle : (bcTM p co nc j - bcTM p co nc (j + 1)) * (sub2 Tex T m M) ^ 2
      ≤ δbTM * (sub2 Tex T m M) ^ 2 := by
    have heq : (bcTM p co nc j - bcTM p co nc (j + 1)) * (sub2 Tex T m M) ^ 2
        = bcTM p co nc j * (sub2 Tex T m M) ^ 2
          - bcTM p co nc (j + 1) * (sub2 Tex T m M) ^ 2 := by ring
    rw [heq]
    exact (le_abs_self _).trans hbTM
  have hbTMge : -((bcTM p co nc j - bcTM p co nc (j + 1)) * (sub2 Tex T m M) ^ 2)
      ≤ δbTM * (sub2 Tex T m M) ^ 2 := by
    have heq : (bcTM p co nc j - bcTM p co nc (j + 1)) * (sub2 Tex T m M) ^ 2
        = bcTM p co nc j * (sub2 Tex T m M) ^ 2
          - bcTM p co nc (j + 1) * (sub2 Tex T m M) ^ 2 := by ring
    rw [heq]
    exact (neg_le_abs _).trans hbTM
  have hbC0le : (bcC0 p co nc j - bcC0 p co nc (j + 1)) * (sub2 Caex Ca m 0) ^ 2
      ≤ δbC0 * (sub2 Caex Ca m 0) ^ 2 := by
    have heq : (bcC0 p co nc j - bcC0 p co nc (j + 1)) * (sub2 Caex Ca m 0) ^ 2
        = bcC0 p co nc j * (sub2 Caex Ca m 0) ^ 2
          - bcC0 p co nc (j + 1) * (sub2 Caex Ca m 0) ^ 2 := by ring
    rw [heq]
    exact (le_abs_self _).trans hbC0
  have hbC0ge : -((bcC0 p co nc j - bcC0 p co nc (j + 1)) * (sub2 Caex Ca m 0) ^ 2)
      ≤ δbC0 * (sub2 Caex Ca m 0) ^ 2 := by
    have heq : (bcC0 p co nc j - bcC0 p co nc (j + 1)) * (sub2 Caex Ca m 0) ^ 2
        = bcC0 p co nc j * (sub2 Caex Ca m 0) ^ 2
          - bcC0 p co nc (j + 1) * (sub2 Caex Ca m 0) ^ 2 := by ring
    rw [heq]
    exact (neg_le_abs _).trans hbC0
  have hbCMle : (bcCM p co nc j - bcCM p co nc (j + 1)) * (sub2 Caex Ca m M) ^ 2
      ≤ δbCM * (sub2 Caex Ca m M) ^ 2 := by
    have heq : (bcCM p co nc j - bcCM p co nc (j + 1)) * (sub2 Caex Ca m M) ^ 2
        = bcCM p co nc j * (sub2 Caex Ca m M) ^ 2
          - bcCM p co nc (j + 1) * (sub2 Caex Ca m M) ^ 2 := by ring
    rw [heq]
    exact (le_abs_self _).trans hbCM
  have hbCMge : -((bcCM p co nc j - bcCM p co nc (j + 1)) * (sub2 Caex Ca m M) ^ 2)
      ≤ δbCM * (sub2 Caex Ca m M) ^ 2 := by
    have heq : (bcCM p co nc j - bcCM p co nc (j + 1)) * (sub2 Caex Ca m M) ^ 2
        = bcCM p co nc j * (sub2 Caex Ca m M) ^ 2
          - bcCM p co nc (j + 1) * (sub2 Caex Ca m M) ^ 2 := by ring
    rw [heq]
    exact (neg_le_abs _).trans hbCM
  have hup : Hbdy p dx co nc Tex T Caex Ca Wex W j m
      - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m ≤ B := by
    rw [hdiff_eq, hB]
    linarith [hTle, hCle, hWle, hbT0le, hbTMle, hbC0le, hbCMle]
  have hlow : -(Hbdy p dx co nc Tex T Caex Ca Wex W j m
      - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m) ≤ B := by
    have hneg : -(Hbdy p dx co nc Tex T Caex Ca Wex W j m
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m)
        = -((1 / 2) * (gradT dx co nc Tex T j m - gradT dx co nc Tex T (j + 1) m)
          + (1 / 2) * (gradC dx co nc Caex Ca j m - gradC dx co nc Caex Ca (j + 1) m)
          + (1 / 2) * (gradW dx co Wex W j m - gradW dx co Wex W (j + 1) m)
          + (bcT0 p co nc j - bcT0 p co nc (j + 1)) * (sub2 Tex T m 0) ^ 2
          + (bcTM p co nc j - bcTM p co nc (j + 1)) * (sub2 Tex T m M) ^ 2
          + (bcC0 p co nc j - bcC0 p co nc (j + 1)) * (sub2 Caex Ca m 0) ^ 2
          + (bcCM p co nc j - bcCM p co nc (j + 1)) * (sub2 Caex Ca m M) ^ 2) := by
      rw [hdiff_eq]
    rw [hneg, hB]
    linarith [hTge, hCge, hWge, hbT0ge, hbTMge, hbC0ge, hbCMge]
  have hBbound : |Hbdy p dx co nc Tex T Caex Ca Wex W j m
      - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m| ≤ B :=
    abs_le.mpr ⟨by linarith [hlow], hup⟩
  have hgradT_nonneg : 0 ≤ gradT dx co nc Tex T j m := by
    rw [gradT_eq_sum]
    apply Finset.sum_nonneg
    intro i hi
    have hc : 0 ≤ coeffT co nc j i := le_trans (le_of_lt hcT) (hlT i hi)
    exact mul_nonneg (mul_nonneg hc (sq_nonneg _)) (le_of_lt hdx)
  have hgradC_nonneg : 0 ≤ gradC dx co nc Caex Ca j m := by
    rw [gradC_eq_sum]
    apply Finset.sum_nonneg
    intro i hi
    have hc : 0 ≤ coeffC co nc j i := le_trans (le_of_lt hcC) (hlC i hi)
    exact mul_nonneg (mul_nonneg hc (sq_nonneg _)) (le_of_lt hdx)
  have hgradW_nonneg : 0 ≤ gradW dx co Wex W j m := by
    rw [gradW_eq_sum]
    apply Finset.sum_nonneg
    intro i hi
    have hc : 0 ≤ coeffW co j i := le_trans (le_of_lt hcW) (hlW i hi)
    exact mul_nonneg (mul_nonneg hc (sq_nonneg _)) (le_of_lt hdx)
  have hHgrad_nonneg : 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W j m := by
    unfold Hgrad
    linarith [hgradT_nonneg, hgradC_nonneg, hgradW_nonneg]
  have hbT0_nn : 0 ≤ bcT0 p co nc j := le_trans (le_of_lt hcB_T0) hlbT0
  have hbTM_nn : 0 ≤ bcTM p co nc j := le_trans (le_of_lt hcB_TM) hlbTM
  have hbC0_nn : 0 ≤ bcC0 p co nc j := le_trans (le_of_lt hcB_C0) hlbC0
  have hbCM_nn : 0 ≤ bcCM p co nc j := le_trans (le_of_lt hcB_CM) hlbCM
  have ht0_nn : 0 ≤ bcT0 p co nc j * (sub2 Tex T m 0) ^ 2 := mul_nonneg hbT0_nn (sq_nonneg _)
  have htM_nn : 0 ≤ bcTM p co nc j * (sub2 Tex T m M) ^ 2 := mul_nonneg hbTM_nn (sq_nonneg _)
  have hc0_nn : 0 ≤ bcC0 p co nc j * (sub2 Caex Ca m 0) ^ 2 := mul_nonneg hbC0_nn (sq_nonneg _)
  have hcM_nn : 0 ≤ bcCM p co nc j * (sub2 Caex Ca m M) ^ 2 := mul_nonneg hbCM_nn (sq_nonneg _)
  have hHbdy_eq : Hbdy p dx co nc Tex T Caex Ca Wex W j m
      = Hgrad dx co nc Tex T Caex Ca Wex W j m
        + bcT0 p co nc j * (sub2 Tex T m 0) ^ 2
        + bcTM p co nc j * (sub2 Tex T m M) ^ 2
        + bcC0 p co nc j * (sub2 Caex Ca m 0) ^ 2
        + bcCM p co nc j * (sub2 Caex Ca m M) ^ 2 := by
    unfold Hbdy bcT0 bcTM bcC0 bcCM
    ring
  have hHbdy_nonneg : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]
    linarith [hHgrad_nonneg, ht0_nn, htM_nn, hc0_nn, hcM_nn]
  have hgradT_le : gradT dx co nc Tex T j m ≤ 2 * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]
    unfold Hgrad
    linarith [hgradC_nonneg, hgradW_nonneg, ht0_nn, htM_nn, hc0_nn, hcM_nn]
  have hgradC_le : gradC dx co nc Caex Ca j m ≤ 2 * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]
    unfold Hgrad
    linarith [hgradT_nonneg, hgradW_nonneg, ht0_nn, htM_nn, hc0_nn, hcM_nn]
  have hgradW_le : gradW dx co Wex W j m ≤ 2 * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]
    unfold Hgrad
    linarith [hgradT_nonneg, hgradC_nonneg, ht0_nn, htM_nn, hc0_nn, hcM_nn]
  have hXTc : cT * XT ≤ gradT dx co nc Tex T j m := by
    rw [hXT, gradT_eq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hw : 0 ≤ (dxDiff dx (sub2 Tex T m) i) ^ 2 * dx :=
      mul_nonneg (sq_nonneg _) (le_of_lt hdx)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hlT i hi) hw
  have hXCc : cC * XC ≤ gradC dx co nc Caex Ca j m := by
    rw [hXC, gradC_eq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hw : 0 ≤ (dxDiff dx (sub2 Caex Ca m) i) ^ 2 * dx :=
      mul_nonneg (sq_nonneg _) (le_of_lt hdx)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hlC i hi) hw
  have hXWc : cW * XW ≤ gradW dx co Wex W j m := by
    rw [hXW, gradW_eq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hw : 0 ≤ (dxDiff dx (sub2 Wex W m) i) ^ 2 * dx :=
      mul_nonneg (sq_nonneg _) (le_of_lt hdx)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hlW i hi) hw
  have hTterm : (1 / 2) * (δT * XT)
      ≤ (δT / cT) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    grad_weighted_change_le hcT hδTnn hXTc hgradT_le
  have hCterm : (1 / 2) * (δC * XC)
      ≤ (δC / cC) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    grad_weighted_change_le hcC hδCnn hXCc hgradC_le
  have hWterm : (1 / 2) * (δW * XW)
      ≤ (δW / cW) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    grad_weighted_change_le hcW hδWnn hXWc hgradW_le
  have hbT0H : bcT0 p co nc j * (sub2 Tex T m 0) ^ 2
      ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]; linarith [hHgrad_nonneg, htM_nn, hc0_nn, hcM_nn]
  have hbTMH : bcTM p co nc j * (sub2 Tex T m M) ^ 2
      ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]; linarith [hHgrad_nonneg, ht0_nn, hc0_nn, hcM_nn]
  have hbC0H : bcC0 p co nc j * (sub2 Caex Ca m 0) ^ 2
      ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]; linarith [hHgrad_nonneg, ht0_nn, htM_nn, hcM_nn]
  have hbCMH : bcCM p co nc j * (sub2 Caex Ca m M) ^ 2
      ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hHbdy_eq]; linarith [hHgrad_nonneg, ht0_nn, htM_nn, hc0_nn]
  have hbT0term : δbT0 * (sub2 Tex T m 0) ^ 2
      ≤ (δbT0 / cB_T0) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    boundary_change_le hcB_T0 hδbT0nn hlbT0 hbT0H
  have hbTMterm : δbTM * (sub2 Tex T m M) ^ 2
      ≤ (δbTM / cB_TM) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    boundary_change_le hcB_TM hδbTMnn hlbTM hbTMH
  have hbC0term : δbC0 * (sub2 Caex Ca m 0) ^ 2
      ≤ (δbC0 / cB_C0) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    boundary_change_le hcB_C0 hδbC0nn hlbC0 hbC0H
  have hbCMterm : δbCM * (sub2 Caex Ca m M) ^ 2
      ≤ (δbCM / cB_CM) * Hbdy p dx co nc Tex T Caex Ca Wex W j m :=
    boundary_change_le hcB_CM hδbCMnn hlbCM hbCMH
  have hB_le : B ≤ (δT / cT + δC / cC + δW / cW
      + δbT0 / cB_T0 + δbTM / cB_TM + δbC0 / cB_C0 + δbCM / cB_CM)
        * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
    rw [hB]
    have hcomb : (δT / cT + δC / cC + δW / cW
        + δbT0 / cB_T0 + δbTM / cB_TM + δbC0 / cB_C0 + δbCM / cB_CM)
          * Hbdy p dx co nc Tex T Caex Ca Wex W j m
        = (δT / cT) * Hbdy p dx co nc Tex T Caex Ca Wex W j m
          + (δC / cC) * Hbdy p dx co nc Tex T Caex Ca Wex W j m
          + (δW / cW) * Hbdy p dx co nc Tex T Caex Ca Wex W j m
          + (δbT0 / cB_T0) * Hbdy p dx co nc Tex T Caex Ca Wex W j m
          + (δbTM / cB_TM) * Hbdy p dx co nc Tex T Caex Ca Wex W j m
          + (δbC0 / cB_C0) * Hbdy p dx co nc Tex T Caex Ca Wex W j m
          + (δbCM / cB_CM) * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by ring
    rw [hcomb]
    linarith [hTterm, hCterm, hWterm, hbT0term, hbTMterm, hbC0term, hbCMterm]
  exact le_trans hBbound hB_le

/-- **`Δt` 阶层间系数差版本**：若各系数差为 `Δt·vᵢ` 且系数有正下界，则
`|Hbdy j m − Hbdy (j+1) m| ≤ Δt·(Σ vᵢ/cᵢ)·Hbdy j m`。 -/
theorem abs_Hbdy_layer_change_le_of_dt {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {j m : ℕ}
    {vT vC vW vbT0 vbTM vbC0 vbCM cT cC cW cB_T0 cB_TM cB_C0 cB_CM : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hvT : 0 ≤ vT) (hvC : 0 ≤ vC) (hvW : 0 ≤ vW)
    (hvbT0 : 0 ≤ vbT0) (hvbTM : 0 ≤ vbTM)
    (hvbC0 : 0 ≤ vbC0) (hvbCM : 0 ≤ vbCM)
    (hδT : ∀ i ∈ Finset.range M, |coeffT co nc j i - coeffT co nc (j + 1) i| ≤ dt * vT)
    (hδC : ∀ i ∈ Finset.range M, |coeffC co nc j i - coeffC co nc (j + 1) i| ≤ dt * vC)
    (hδW : ∀ i ∈ Finset.range M, |coeffW co j i - coeffW co (j + 1) i| ≤ dt * vW)
    (hδbT0 : |bcT0 p co nc j - bcT0 p co nc (j + 1)| ≤ dt * vbT0)
    (hδbTM : |bcTM p co nc j - bcTM p co nc (j + 1)| ≤ dt * vbTM)
    (hδbC0 : |bcC0 p co nc j - bcC0 p co nc (j + 1)| ≤ dt * vbC0)
    (hδbCM : |bcCM p co nc j - bcCM p co nc (j + 1)| ≤ dt * vbCM)
    (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hcB_T0 : 0 < cB_T0) (hcB_TM : 0 < cB_TM)
    (hcB_C0 : 0 < cB_C0) (hcB_CM : 0 < cB_CM)
    (hlT : ∀ i ∈ Finset.range M, cT ≤ coeffT co nc j i)
    (hlC : ∀ i ∈ Finset.range M, cC ≤ coeffC co nc j i)
    (hlW : ∀ i ∈ Finset.range M, cW ≤ coeffW co j i)
    (hlbT0 : cB_T0 ≤ bcT0 p co nc j) (hlbTM : cB_TM ≤ bcTM p co nc j)
    (hlbC0 : cB_C0 ≤ bcC0 p co nc j) (hlbCM : cB_CM ≤ bcCM p co nc j) :
    |Hbdy p dx co nc Tex T Caex Ca Wex W j m
      - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) m|
      ≤ dt * (vT / cT + vC / cC + vW / cW
          + vbT0 / cB_T0 + vbTM / cB_TM + vbC0 / cB_C0 + vbCM / cB_CM)
        * Hbdy p dx co nc Tex T Caex Ca Wex W j m := by
  have h := abs_Hbdy_layer_change_le (M := M) (p := p) (dx := dx)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (j := j) (m := m)
    (δT := dt * vT) (δC := dt * vC) (δW := dt * vW)
    (δbT0 := dt * vbT0) (δbTM := dt * vbTM)
    (δbC0 := dt * vbC0) (δbCM := dt * vbCM)
    (cT := cT) (cC := cC) (cW := cW)
    (cB_T0 := cB_T0) (cB_TM := cB_TM) (cB_C0 := cB_C0) (cB_CM := cB_CM)
    hdx hδT hδC hδW hδbT0 hδbTM hδbC0 hδbCM
    (mul_nonneg hdt hvT) (mul_nonneg hdt hvC) (mul_nonneg hdt hvW)
    (mul_nonneg hdt hvbT0) (mul_nonneg hdt hvbTM)
    (mul_nonneg hdt hvbC0) (mul_nonneg hdt hvbCM)
    hcT hcC hcW hcB_T0 hcB_TM hcB_C0 hcB_CM hlT hlC hlW hlbT0 hlbTM hlbC0 hlbCM
  have hEq : dt * vT / cT + dt * vC / cC + dt * vW / cW
        + dt * vbT0 / cB_T0 + dt * vbTM / cB_TM
        + dt * vbC0 / cB_C0 + dt * vbCM / cB_CM
      = dt * (vT / cT + vC / cC + vW / cW
          + vbT0 / cB_T0 + vbTM / cB_TM + vbC0 / cB_C0 + vbCM / cB_CM) := by ring
  rw [hEq] at h
  exact h

/-- **全局层间差界**：若所有层的系数变化为 `Δt·vᵢ`、系数有正下界，则
`hvar`（对所有 `j<l`）成立。 -/
theorem hvar_of_layer_bounds {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ}
    {vT vC vW vbT0 vbTM vbC0 vbCM cT cC cW cB_T0 cB_TM cB_C0 cB_CM : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hvT : 0 ≤ vT) (hvC : 0 ≤ vC) (hvW : 0 ≤ vW)
    (hvbT0 : 0 ≤ vbT0) (hvbTM : 0 ≤ vbTM)
    (hvbC0 : 0 ≤ vbC0) (hvbCM : 0 ≤ vbCM)
    (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hcB_T0 : 0 < cB_T0) (hcB_TM : 0 < cB_TM)
    (hcB_C0 : 0 < cB_C0) (hcB_CM : 0 < cB_CM)
    (hδT : ∀ k i, i ∈ Finset.range M →
      |coeffT co nc k i - coeffT co nc (k + 1) i| ≤ dt * vT)
    (hδC : ∀ k i, i ∈ Finset.range M →
      |coeffC co nc k i - coeffC co nc (k + 1) i| ≤ dt * vC)
    (hδW : ∀ k i, i ∈ Finset.range M →
      |coeffW co k i - coeffW co (k + 1) i| ≤ dt * vW)
    (hδbT0 : ∀ k, |bcT0 p co nc k - bcT0 p co nc (k + 1)| ≤ dt * vbT0)
    (hδbTM : ∀ k, |bcTM p co nc k - bcTM p co nc (k + 1)| ≤ dt * vbTM)
    (hδbC0 : ∀ k, |bcC0 p co nc k - bcC0 p co nc (k + 1)| ≤ dt * vbC0)
    (hδbCM : ∀ k, |bcCM p co nc k - bcCM p co nc (k + 1)| ≤ dt * vbCM)
    (hlT : ∀ k i, i ∈ Finset.range M → cT ≤ coeffT co nc k i)
    (hlC : ∀ k i, i ∈ Finset.range M → cC ≤ coeffC co nc k i)
    (hlW : ∀ k i, i ∈ Finset.range M → cW ≤ coeffW co k i)
    (hlbT0 : ∀ k, cB_T0 ≤ bcT0 p co nc k) (hlbTM : ∀ k, cB_TM ≤ bcTM p co nc k)
    (hlbC0 : ∀ k, cB_C0 ≤ bcC0 p co nc k) (hlbCM : ∀ k, cB_CM ≤ bcCM p co nc k) :
    ∀ j < l,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * (vT / cT + vC / cC + vW / cW
            + vbT0 / cB_T0 + vbTM / cB_TM + vbC0 / cB_C0 + vbCM / cB_CM)
          * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
  intro j _
  exact abs_Hbdy_layer_change_le_of_dt (M := M) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (j := j) (m := j + 1)
    hdx hdt hvT hvC hvW hvbT0 hvbTM hvbC0 hvbCM
    (hδT j) (hδC j) (hδW j) (hδbT0 j) (hδbTM j) (hδbC0 j) (hδbCM j)
    hcT hcC hcW hcB_T0 hcB_TM hcB_C0 hcB_CM
    (hlT j) (hlC j) (hlW j) (hlbT0 j) (hlbTM j) (hlbC0 j) (hlbCM j)

/-- **层间差吸收后的 `J₂` 全局 `H` 望远镜**：若层间差 `|Hbdy j(j+1)−Hbdy (j+1)(j+1)| ≤ Δt·C·Hbdy j(j+1)`，
则 `ΣJ₂ + (1/Δt)(Hglob(m+1)−Hglob 0) ≤ ΣRHS + C·ΣHbdy j(j+1)`。 -/
theorem sum_J2_telescope_globalH_of_var {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {m : ℕ}
    {J2 RHS : ℕ → ℝ} {Cvar : ℝ} (hdt : 0 < dt)
    (hJ2 : ∀ k ≤ m,
      J2 k + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W k k) ≤ RHS k)
    (hvar : ∀ j < m,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    (∑ k ∈ Finset.range (m + 1), J2 k)
      + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          - Hglob p dx co nc Tex T Caex Ca Wex W 0)
      ≤ (∑ k ∈ Finset.range (m + 1), RHS k)
        + Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
  have h := sum_J2_telescope_globalH (M := M) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (m := m) (J2 := J2) (RHS := RHS) hdt hJ2
  have hvar_sum : (1 / dt) * (∑ j ∈ Finset.range m,
        |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|)
      ≤ Cvar * (∑ j ∈ Finset.range m,
          Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
    calc (1 / dt) * (∑ j ∈ Finset.range m,
          |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|)
        = ∑ j ∈ Finset.range m, (1 / dt) *
            |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
              - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range m, Cvar *
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hdtinv : 0 ≤ 1 / dt := le_of_lt (one_div_pos.mpr hdt)
          have h1 := mul_le_mul_of_nonneg_left (hvar j hjm) hdtinv
          have heq : (1 / dt) * (dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
              = Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
            field_simp
          linarith [h1, heq.le, heq.ge]
      _ = Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
          rw [Finset.mul_sum]
  linarith [h, hvar_sum]

/-- 若层 `m` 的系数满足常数上界，则 `Hglob (m+1) ≤ Henergy`。 -/
theorem Hglob_succ_le_Henergy {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {m : ℕ}
    {aT aC aW bT0 bTM bC0 bCM : ℝ}
    (hdx : 0 < dx)
    (hT : ∀ j ∈ Finset.range M, coeffT co nc m j ≤ 2 * aT)
    (hC : ∀ j ∈ Finset.range M, coeffC co nc m j ≤ 2 * aC)
    (hW : ∀ j ∈ Finset.range M, coeffW co m j ≤ 2 * aW)
    (hbT0 : bcT0 p co nc m ≤ bT0) (hbTM : bcTM p co nc m ≤ bTM)
    (hbC0 : bcC0 p co nc m ≤ bC0) (hbCM : bcCM p co nc m ≤ bCM) :
    Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
      ≤ Henergy M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1)) (sub2 Wex W (m + 1))
          aT aC aW bT0 bTM bC0 bCM := by
  rw [Hglob_succ]
  simpa [coeffT, coeffC, coeffW, bcT0, bcTM, bcC0, bcCM] using
    Hbdy_le_Henergy (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
      (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
      (k := m) (m := m + 1) (aT := aT) (aC := aC) (aW := aW)
      (bT0 := bT0) (bTM := bTM) (bC0 := bC0) (bCM := bCM)
      hdx hT hC hW hbT0 hbTM hbC0 hbCM

/-- 反向比较：若层 `m` 的系数满足逐点下界 `2a ≤ coeff` 且边界下界 `b ≤ bc`，
则 `Henergy ≤ Hglob (m+1)`。 -/
theorem Henergy_le_Hglob_succ {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {m : ℕ}
    {aT aC aW bT0 bTM bC0 bCM : ℝ}
    (hdx : 0 < dx)
    (hT : ∀ j ∈ Finset.range M, 2 * aT ≤ coeffT co nc m j)
    (hC : ∀ j ∈ Finset.range M, 2 * aC ≤ coeffC co nc m j)
    (hW : ∀ j ∈ Finset.range M, 2 * aW ≤ coeffW co m j)
    (hbT0 : bT0 ≤ bcT0 p co nc m) (hbTM : bTM ≤ bcTM p co nc m)
    (hbC0 : bC0 ≤ bcC0 p co nc m) (hbCM : bCM ≤ bcCM p co nc m) :
    Henergy M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1)) (sub2 Wex W (m + 1))
        aT aC aW bT0 bTM bC0 bCM
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) := by
  rw [Hglob_succ]
  have hTsum : aT * (∑ j ∈ Finset.range M,
        (sub2 Tex T (m + 1) (j + 1) - sub2 Tex T (m + 1) j) ^ 2 / dx)
      ≤ (∑ j ∈ Finset.range M, co.Ke m j
          * ((muT co nc m j + muT co nc m (j + 1)) / 2)
          * (dxDiff dx (sub2 Tex T (m + 1)) j) ^ 2 * dx) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hh : 2 * aT ≤ co.Ke m j * ((muT co nc m j + muT co nc m (j + 1)) / 2) := by
      simpa [coeffT] using hT j hj
    have hw : 0 ≤ (dxDiff dx (sub2 Tex T (m + 1)) j) ^ 2 * dx := by positivity
    have hstep := mul_le_mul_of_nonneg_right hh hw
    calc aT * ((sub2 Tex T (m + 1) (j + 1) - sub2 Tex T (m + 1) j) ^ 2 / dx)
        = (2 * aT) * ((dxDiff dx (sub2 Tex T (m + 1)) j) ^ 2 * dx) / 2 := by
            unfold dxDiff
            field_simp
      _ ≤ (co.Ke m j * ((muT co nc m j + muT co nc m (j + 1)) / 2))
            * ((dxDiff dx (sub2 Tex T (m + 1)) j) ^ 2 * dx) / 2 := by linarith
      _ = co.Ke m j * ((muT co nc m j + muT co nc m (j + 1)) / 2)
            * (dxDiff dx (sub2 Tex T (m + 1)) j) ^ 2 * dx / 2 := by ring
  have hCsum : aC * (∑ j ∈ Finset.range M,
        (sub2 Caex Ca (m + 1) (j + 1) - sub2 Caex Ca (m + 1) j) ^ 2 / dx)
      ≤ (∑ j ∈ Finset.range M, co.D_half m j
          * ((muC co nc m j + muC co nc m (j + 1)) / 2)
          * (dxDiff dx (sub2 Caex Ca (m + 1)) j) ^ 2 * dx) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hh : 2 * aC ≤ co.D_half m j * ((muC co nc m j + muC co nc m (j + 1)) / 2) := by
      simpa [coeffC] using hC j hj
    have hw : 0 ≤ (dxDiff dx (sub2 Caex Ca (m + 1)) j) ^ 2 * dx := by positivity
    have hstep := mul_le_mul_of_nonneg_right hh hw
    calc aC * ((sub2 Caex Ca (m + 1) (j + 1) - sub2 Caex Ca (m + 1) j) ^ 2 / dx)
        = (2 * aC) * ((dxDiff dx (sub2 Caex Ca (m + 1)) j) ^ 2 * dx) / 2 := by
            unfold dxDiff
            field_simp
      _ ≤ (co.D_half m j * ((muC co nc m j + muC co nc m (j + 1)) / 2))
            * ((dxDiff dx (sub2 Caex Ca (m + 1)) j) ^ 2 * dx) / 2 := by linarith
      _ = co.D_half m j * ((muC co nc m j + muC co nc m (j + 1)) / 2)
            * (dxDiff dx (sub2 Caex Ca (m + 1)) j) ^ 2 * dx / 2 := by ring
  have hWsum : aW * (∑ j ∈ Finset.range M,
        (sub2 Wex W (m + 1) (j + 1) - sub2 Wex W (m + 1) j) ^ 2 / dx)
      ≤ (∑ j ∈ Finset.range M, co.Dw m j
          * (dxDiff dx (sub2 Wex W (m + 1)) j) ^ 2 * dx) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hh : 2 * aW ≤ co.Dw m j := by
      simpa [coeffW] using hW j hj
    have hw : 0 ≤ (dxDiff dx (sub2 Wex W (m + 1)) j) ^ 2 * dx := by positivity
    have hstep := mul_le_mul_of_nonneg_right hh hw
    calc aW * ((sub2 Wex W (m + 1) (j + 1) - sub2 Wex W (m + 1) j) ^ 2 / dx)
        = (2 * aW) * ((dxDiff dx (sub2 Wex W (m + 1)) j) ^ 2 * dx) / 2 := by
            unfold dxDiff
            field_simp
      _ ≤ co.Dw m j * ((dxDiff dx (sub2 Wex W (m + 1)) j) ^ 2 * dx) / 2 := by linarith
      _ = co.Dw m j * (dxDiff dx (sub2 Wex W (m + 1)) j) ^ 2 * dx / 2 := by ring
  have hb0 := mul_le_mul_of_nonneg_right hbT0 (sq_nonneg (sub2 Tex T (m + 1) 0))
  have hbM := mul_le_mul_of_nonneg_right hbTM (sq_nonneg (sub2 Tex T (m + 1) M))
  have hc0 := mul_le_mul_of_nonneg_right hbC0 (sq_nonneg (sub2 Caex Ca (m + 1) 0))
  have hcM := mul_le_mul_of_nonneg_right hbCM (sq_nonneg (sub2 Caex Ca (m + 1) M))
  unfold Henergy Hbdy Hgrad gradT gradC gradW slopeSq
  unfold bcT0 at hb0
  unfold bcTM at hbM
  unfold bcC0 at hc0
  unfold bcCM at hcM
  linarith [hTsum, hCsum, hWsum, hb0, hbM, hc0, hcM]

/-- 网格层总能量 `Yseq = Henergy + E0` 的上界：在系数下界下
`Yseq (m+1) ≤ Hglob (m+1) + E0 (m+1)`。 -/
theorem Yseq_le_Hglob_add_E0 {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → Grid} {m : ℕ}
    {aT aC aW bT0 bTM bC0 bCM : ℝ} {etaSq : ℕ → ℝ}
    (hdx : 0 < dx)
    (hT : ∀ j ∈ Finset.range M, 2 * aT ≤ coeffT co nc m j)
    (hC : ∀ j ∈ Finset.range M, 2 * aC ≤ coeffC co nc m j)
    (hW : ∀ j ∈ Finset.range M, 2 * aW ≤ coeffW co m j)
    (hbT0 : bT0 ≤ bcT0 p co nc m) (hbTM : bTM ≤ bcTM p co nc m)
    (hbC0 : bC0 ≤ bcC0 p co nc m) (hbCM : bCM ≤ bcCM p co nc m) :
    Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM (m + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        + E0 M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1))
            (sub2 Wex W (m + 1)) (etaSq (m + 1)) := by
  have h := Henergy_le_Hglob_succ (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
    (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
    (m := m) (aT := aT) (aC := aC) (aW := aW) (bT0 := bT0) (bTM := bTM)
    (bC0 := bC0) (bCM := bCM) hdx hT hC hW hbT0 hbTM hbC0 hbCM
  unfold Yseq Yenergy errTseq errCaseq errWseq
  change Henergy M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1))
        (sub2 Wex W (m + 1)) aT aC aW bT0 bTM bC0 bCM
      + E0 M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1))
          (sub2 Wex W (m + 1)) (etaSq (m + 1))
    ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
      + E0 M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1))
          (sub2 Wex W (m + 1)) (etaSq (m + 1))
  linarith

/-- 零误差时 `Henergy = 0`。 -/
theorem Henergy_zero_eq_zero {M : ℕ} {dx : ℝ}
    {aT aC aW bT0 bTM bC0 bCM : ℝ} :
    Henergy M dx (fun _ => 0) (fun _ => 0) (fun _ => 0) aT aC aW bT0 bTM bC0 bCM = 0 := by
  unfold Henergy slopeSq
  simp

/-- 零误差与零径向能时 `E0 = 0`。 -/
theorem E0_zero_eq_zero {M : ℕ} {dx : ℝ} {etaSq : ℝ} (heta : etaSq = 0) :
    E0 M dx (fun _ => 0) (fun _ => 0) (fun _ => 0) etaSq = 0 := by
  unfold E0 l2sq
  simp [heta]

/-- 零初值误差（且 `etaSq 0 = 0`）时网格层总能量 `Yseq 0 = 0`。 -/
theorem Yseq_zero_eq_zero {M : ℕ} {dx : ℝ}
    {Tex Caex Wex : ℕ → Grid} {T Ca W : ℕ → ℕ → ℝ} {etaSq : ℕ → ℝ}
    {aT aC aW bT0 bTM bC0 bCM : ℝ}
    (hT0 : ∀ j, sub2 Tex T 0 j = 0)
    (hC0 : ∀ j, sub2 Caex Ca 0 j = 0)
    (hW0 : ∀ j, sub2 Wex W 0 j = 0)
    (heta0 : etaSq 0 = 0) :
    Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM 0 = 0 := by
  have hT : errTseq Tex T 0 = fun _ => 0 := funext hT0
  have hC : errCaseq Caex Ca 0 = fun _ => 0 := funext hC0
  have hW : errWseq Wex W 0 = fun _ => 0 := funext hW0
  unfold Yseq Yenergy
  rw [hT, hC, hW]
  unfold Henergy E0 slopeSq l2sq
  simp [heta0]

/-- 零初值误差使 `Hglob 0 = 0`。 -/
theorem Hglob_zero_eq_zero {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    (hT0 : ∀ j, j ≤ M → sub2 Tex T 0 j = 0)
    (hC0 : ∀ j, j ≤ M → sub2 Caex Ca 0 j = 0)
    (hW0 : ∀ j, j ≤ M → sub2 Wex W 0 j = 0) :
    Hglob p dx co nc Tex T Caex Ca Wex W 0 = 0 := by
  have hT : ∀ j ∈ Finset.range M, dxDiff dx (sub2 Tex T 0) j = 0 := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    unfold dxDiff
    rw [hT0 (j + 1) (by omega), hT0 j (by omega)]
    ring
  have hC : ∀ j ∈ Finset.range M, dxDiff dx (sub2 Caex Ca 0) j = 0 := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    unfold dxDiff
    rw [hC0 (j + 1) (by omega), hC0 j (by omega)]
    ring
  have hW : ∀ j ∈ Finset.range M, dxDiff dx (sub2 Wex W 0) j = 0 := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    unfold dxDiff
    rw [hW0 (j + 1) (by omega), hW0 j (by omega)]
    ring
  have hsumT : gradT dx co nc Tex T 0 0 = 0 := by
    rw [gradT_eq_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hT j hj]
    ring
  have hsumC : gradC dx co nc Caex Ca 0 0 = 0 := by
    rw [gradC_eq_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hC j hj]
    ring
  have hsumW : gradW dx co Wex W 0 0 = 0 := by
    rw [gradW_eq_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hW j hj]
    ring
  have hbnd0T : (muT co nc 0 0 / (2 * p.Rt0)) * (sub2 Tex T 0 0) ^ 2 = 0 := by
    rw [hT0 0 (by omega)]
    ring
  have hbndMT : (muT co nc 0 M / (2 * RtM p)) * (sub2 Tex T 0 M) ^ 2 = 0 := by
    rw [hT0 M le_rfl]
    ring
  have hbnd0C : (muC co nc 0 0 / (2 * p.Rd0)) * (sub2 Caex Ca 0 0) ^ 2 = 0 := by
    rw [hC0 0 (by omega)]
    ring
  have hbndMC : (muC co nc 0 M / (2 * RdM p)) * (sub2 Caex Ca 0 M) ^ 2 = 0 := by
    rw [hC0 M le_rfl]
    ring
  rw [Hglob_zero]
  unfold Hbdy Hgrad
  rw [hsumT, hsumC, hsumW, hbnd0T, hbndMT, hbnd0C, hbndMC]
  ring

/-- 系数非负时梯度能非负。 -/
theorem Hgrad_nonneg {M N : ℕ} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k m : ℕ}
    (hdx : 0 < dx)
    (hT : ∀ i ∈ Finset.range M, 0 ≤ coeffT co nc k i)
    (hC : ∀ i ∈ Finset.range M, 0 ≤ coeffC co nc k i)
    (hW : ∀ i ∈ Finset.range M, 0 ≤ coeffW co k i) :
    0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k m := by
  have hgT : 0 ≤ gradT dx co nc Tex T k m := by
    rw [gradT_eq_sum]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (hT i hi) (sq_nonneg _)) (le_of_lt hdx)
  have hgC : 0 ≤ gradC dx co nc Caex Ca k m := by
    rw [gradC_eq_sum]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (hC i hi) (sq_nonneg _)) (le_of_lt hdx)
  have hgW : 0 ≤ gradW dx co Wex W k m := by
    rw [gradW_eq_sum]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (hW i hi) (sq_nonneg _)) (le_of_lt hdx)
  unfold Hgrad
  linarith

/-- 系数与边界系数非负时 `Hbdy` 非负。 -/
theorem Hbdy_nonneg {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k m : ℕ}
    (hdx : 0 < dx)
    (hT : ∀ i ∈ Finset.range M, 0 ≤ coeffT co nc k i)
    (hC : ∀ i ∈ Finset.range M, 0 ≤ coeffC co nc k i)
    (hW : ∀ i ∈ Finset.range M, 0 ≤ coeffW co k i)
    (hbT0 : 0 ≤ bcT0 p co nc k) (hbTM : 0 ≤ bcTM p co nc k)
    (hbC0 : 0 ≤ bcC0 p co nc k) (hbCM : 0 ≤ bcCM p co nc k) :
    0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k m := by
  have hhg := Hgrad_nonneg (M := M) (dx := dx) (co := co) (nc := nc)
    (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
    (k := k) (m := m) hdx hT hC hW
  have ht0 : 0 ≤ bcT0 p co nc k * (sub2 Tex T m 0) ^ 2 := mul_nonneg hbT0 (sq_nonneg _)
  have htM : 0 ≤ bcTM p co nc k * (sub2 Tex T m M) ^ 2 := mul_nonneg hbTM (sq_nonneg _)
  have hc0 : 0 ≤ bcC0 p co nc k * (sub2 Caex Ca m 0) ^ 2 := mul_nonneg hbC0 (sq_nonneg _)
  have hcM : 0 ≤ bcCM p co nc k * (sub2 Caex Ca m M) ^ 2 := mul_nonneg hbCM (sq_nonneg _)
  have hHbdy_eq : Hbdy p dx co nc Tex T Caex Ca Wex W k m
      = Hgrad dx co nc Tex T Caex Ca Wex W k m
        + bcT0 p co nc k * (sub2 Tex T m 0) ^ 2
        + bcTM p co nc k * (sub2 Tex T m M) ^ 2
        + bcC0 p co nc k * (sub2 Caex Ca m 0) ^ 2
        + bcCM p co nc k * (sub2 Caex Ca m M) ^ 2 := by
    unfold Hbdy bcT0 bcTM bcC0 bcCM
    ring
  rw [hHbdy_eq]
  linarith [hhg, ht0, htM, hc0, hcM]

/-- 若所有层的系数和边界系数非负，则 `Hglob` 处处非负。 -/
theorem Hglob_nonneg_of_layer_bounds {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    (hdx : 0 < dx)
    (hT : ∀ k i, i ∈ Finset.range M → 0 ≤ coeffT co nc k i)
    (hC : ∀ k i, i ∈ Finset.range M → 0 ≤ coeffC co nc k i)
    (hW : ∀ k i, i ∈ Finset.range M → 0 ≤ coeffW co k i)
    (hbT0 : ∀ k, 0 ≤ bcT0 p co nc k) (hbTM : ∀ k, 0 ≤ bcTM p co nc k)
    (hbC0 : ∀ k, 0 ≤ bcC0 p co nc k) (hbCM : ∀ k, 0 ≤ bcCM p co nc k) :
    ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k := by
  intro k
  cases k with
  | zero =>
      rw [Hglob_zero]
      exact Hbdy_nonneg (k := 0) (m := 0) hdx (hT 0) (hC 0) (hW 0)
        (hbT0 0) (hbTM 0) (hbC0 0) (hbCM 0)
  | succ m =>
      rw [Hglob_succ]
      exact Hbdy_nonneg (k := m) (m := m + 1) hdx (hT m) (hC m) (hW m)
        (hbT0 m) (hbTM m) (hbC0 m) (hbCM m)

/-- 由系数正下界与边界非负性推出 `Hglob` 处处非负（`hHnn` 的系数界版）。 -/
theorem Hglob_nonneg_of_bounds {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {cT cC cW : ℝ}
    (hdx : 0 < dx) (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hT : ∀ k i, i ∈ Finset.range M → cT ≤ coeffT co nc k i)
    (hC : ∀ k i, i ∈ Finset.range M → cC ≤ coeffC co nc k i)
    (hW : ∀ k i, i ∈ Finset.range M → cW ≤ coeffW co k i)
    (hbT0 : ∀ k, 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : ∀ k, 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : ∀ k, 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : ∀ k, 0 ≤ muC co nc k M / (2 * RdM p)) :
    ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k := by
  refine Hglob_nonneg_of_layer_bounds (M := M) (p := p) (dx := dx)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) hdx ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k i hi
    exact le_trans (le_of_lt hcT) (hT k i hi)
  · intro k i hi
    exact le_trans (le_of_lt hcC) (hC k i hi)
  · intro k i hi
    exact le_trans (le_of_lt hcW) (hW k i hi)
  · intro k
    simpa [bcT0] using hbT0 k
  · intro k
    simpa [bcTM] using hbTM k
  · intro k
    simpa [bcC0] using hbC0 k
  · intro k
    simpa [bcCM] using hbCM k

/-- **能量不等式的总装**：把求和 master 不等式、`storageMac` 耗散下界与 `J₂` 的全局 `H`
望远镜合成为含 `Hglob(m+1) + c₀Σ𝓣` 的能量不等式。 -/
theorem energy_inequality_of_master_and_J2 {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {m : ℕ}
    {radLHS tq tR J1 J2 J3 J4 J5 J6 J7 J2RHS : ℕ → ℝ}
    {c0 Cvar : ℝ} {dtEtaSq : ℕ → ℝ}
    (hdt : 0 < dt)
    (hsum : (∑ k ∈ Finset.range (m + 1),
          (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
              (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
            + radLHS k))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (J1 k + J2 k + J3 k + J4 k + J5 k + J6 k + J7 k))
    (hTseq : ∀ k ≤ m,
      c0 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k)
    (hJ2 : ∀ k ≤ m,
      J2 k + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W k k) ≤ J2RHS k)
    (hvar : ∀ j < m,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    c0 * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
          (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          - Hglob p dx co nc Tex T Caex Ca Wex W 0)
      ≤ (∑ k ∈ Finset.range (m + 1),
          (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + (∑ k ∈ Finset.range (m + 1), J2RHS k)
        + Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
  have htele := sum_J2_telescope_globalH_of_var (M := M) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (m := m) (J2 := J2) (RHS := J2RHS)
    (Cvar := Cvar) hdt hJ2 hvar
  have hEq : (∑ k ∈ Finset.range (m + 1),
        (J1 k + J2 k + J3 k + J4 k + J5 k + J6 k + J7 k))
      = (∑ k ∈ Finset.range (m + 1),
          (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + (∑ k ∈ Finset.range (m + 1), J2 k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsum1 : (∑ k ∈ Finset.range (m + 1),
        (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k))
        + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
            - Hglob p dx co nc Tex T Caex Ca Wex W 0)
      ≤ (∑ k ∈ Finset.range (m + 1),
          (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + ((∑ k ∈ Finset.range (m + 1), J2 k)
          + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
              - Hglob p dx co nc Tex T Caex Ca Wex W 0)) := by
    have h1 : (∑ k ∈ Finset.range (m + 1),
        (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (J1 k + J2 k + J3 k + J4 k + J5 k + J6 k + J7 k) := hsum
    have h2 := add_le_add_right h1 ((1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          - Hglob p dx co nc Tex T Caex Ca Wex W 0))
    have h3 : (∑ k ∈ Finset.range (m + 1),
            (J1 k + J2 k + J3 k + J4 k + J5 k + J6 k + J7 k))
          + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
              - Hglob p dx co nc Tex T Caex Ca Wex W 0)
        = (∑ k ∈ Finset.range (m + 1),
            (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
          + ((∑ k ∈ Finset.range (m + 1), J2 k)
            + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
                - Hglob p dx co nc Tex T Caex Ca Wex W 0)) := by
      rw [hEq]
      ring
    linarith [h2, h3]
  have htot : (∑ k ∈ Finset.range (m + 1),
        (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k))
        + (1 / dt) * (Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
            - Hglob p dx co nc Tex T Caex Ca Wex W 0)
      ≤ (∑ k ∈ Finset.range (m + 1),
          (J1 k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + (∑ k ∈ Finset.range (m + 1), J2RHS k)
        + Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) := by
    linarith [hsum1, htele]
  have hTseq_sum : c0 * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ ∑ k ∈ Finset.range (m + 1),
          (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
              (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
            + radLHS k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    exact hTseq k hk'
  linarith [htot, hTseq_sum]

end FVMNew
