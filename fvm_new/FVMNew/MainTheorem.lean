import FVMNew.GronwallFinal
import FVMNew.ModelAndScheme
import FVMNew.Model

/-!
# Theorem 1 的归纳骨架（Stage A）

论文 §4.3 第 3 步：

* `𝓨^k := 𝓗^k + 𝓔₀^k`（`𝓨^0 = 0`）；
* 逐层能量不等式（§4.4 的产物，`0 ≤ m ≤ l`）：

  `𝓨^{m+1} + c_0 Δt Σ_{k≤m} 𝓣^{k+1/2} ≤ 8M_0 Δt Σ_{k≤m} 𝓨^k + 4M_2 D²`；

* `S_m := 4M_2 D² + 8M_0 Δt Σ_{k≤m} 𝓨^k`，于是 `S_{m+1} ≤ (1+8M_0Δt) S_m`；
* Gronwall（`gronwall_final`）：`S_l ≤ 4M_2 e^{8M_0 T_e} D²`；
* 从而 `𝓨^{l+1} + c_0 Δt Σ_{k≤l} 𝓣 ≤ 4M_2 e^{8M_0 T_e} D²`。

本文件给出：

1. `Henergy`（`𝓗`）与 `Yenergy`（`𝓨`）的**网格层定义**；
2. `Sseq`（`S_m`）与 `PerStep`（逐层能量不等式的 **Prop 形式**）；
3. `perStep_le_S`、`Sseq_growth`、`theorem1_of_perStep`（**归纳闭合**）。

**唯一未形式化的分析输入**是 `PerStep` 对真实误差序列的证明（Stage D）。
本文件的所有定理都已机器验证。
-/

noncomputable section

open FVM

namespace FVMNew

/-! ## 1. 网格层的 `𝓗` 与 `𝓨` -/

/-- `𝓗^k`：加权梯度能量（宏观 `δ_x` 三项 + 四个 Robin 边界项）。 -/
def Henergy (M : ℕ) (dx : ℝ) (e xi ze : Grid)
    (aT aC aW bT0 bTM bC0 bCM : ℝ) : ℝ :=
  aT * slopeSq M dx e + aC * slopeSq M dx xi + aW * slopeSq M dx ze
    + bT0 * (e 0) ^ 2 + bTM * (e M) ^ 2 + bC0 * (xi 0) ^ 2 + bCM * (xi M) ^ 2

/-- `𝓨^k := 𝓗^k + 𝓔₀^k`（md §4.3 第 3 步）。 -/
def Yenergy (M : ℕ) (dx : ℝ) (e xi ze : Grid) (etaSq : ℝ)
    (aT aC aW bT0 bTM bC0 bCM : ℝ) : ℝ :=
  Henergy M dx e xi ze aT aC aW bT0 bTM bC0 bCM + E0 M dx e xi ze etaSq

/-! ## 2. `S_m` 与逐层能量不等式 -/

/-- `S_m := 4M_2 D² + 8M_0 Δt Σ_{k=0}^m 𝓨^k`（md 第 504 行）。 -/
def Sseq (M0 M2 D2 dt : ℝ) (Y : ℕ → ℝ) (m : ℕ) : ℝ :=
  4 * M2 * D2 + 8 * M0 * dt * (∑ k ∈ Finset.range (m + 1), Y k)

/-- **§4.4 的逐层能量不等式**（Stage D 的形式化目标）：

对 `0 ≤ m ≤ l`，`𝓨^{m+1} + c_0 Δt Σ_{k≤m} 𝓣^{k+1/2} ≤ 8M_0 Δt Σ_{k≤m} 𝓨^k + 4M_2 D²`。 -/
def PerStep (Y Td : ℕ → ℝ) (M0 M2 D2 c0 dt : ℝ) (l : ℕ) : Prop :=
  ∀ m, m ≤ l → Y (m + 1) + c0 * dt * (∑ k ∈ Finset.range (m + 1), Td k)
    ≤ 8 * M0 * dt * (∑ k ∈ Finset.range (m + 1), Y k) + 4 * M2 * D2

/-! ## 3. 归纳闭合 -/

/-- `S_m` 的一步展开。 -/
theorem Sseq_succ (M0 M2 D2 dt : ℝ) (Y : ℕ → ℝ) (m : ℕ) :
    Sseq M0 M2 D2 dt Y (m + 1) = Sseq M0 M2 D2 dt Y m + 8 * M0 * dt * Y (m + 1) := by
  unfold Sseq
  rw [Finset.sum_range_succ]
  ring

/-- `S_0 = 4M_2D²`（当 `𝓨^0 = 0`）。 -/
theorem Sseq_zero (M0 M2 D2 dt : ℝ) (Y : ℕ → ℝ) (hY0 : Y 0 = 0) :
    Sseq M0 M2 D2 dt Y 0 = 4 * M2 * D2 := by
  unfold Sseq
  rw [Finset.range_one, Finset.sum_singleton, hY0]
  ring

/-- **逐层不等式 ⟹ `𝓨^{m+1} ≤ S_m`**。 -/
theorem perStep_le_S {Y Td : ℕ → ℝ} {M0 M2 D2 c0 dt : ℝ} {l : ℕ}
    (hc0 : 0 ≤ c0) (hdt : 0 ≤ dt) (hTd : ∀ k, 0 ≤ Td k)
    (h : PerStep Y Td M0 M2 D2 c0 dt l) :
    ∀ m, m ≤ l → Y (m + 1) ≤ Sseq M0 M2 D2 dt Y m := by
  intro m hm
  have h1 := h m hm
  have hsum : 0 ≤ c0 * dt * (∑ k ∈ Finset.range (m + 1), Td k) :=
    mul_nonneg (mul_nonneg hc0 hdt) (Finset.sum_nonneg (fun k _ => hTd k))
  unfold Sseq
  linarith [h1, hsum]

/-- **`S` 的增长递推**：`S_{m+1} ≤ (1+8M_0Δt) S_m`。 -/
theorem Sseq_growth {Y Td : ℕ → ℝ} {M0 M2 D2 c0 dt : ℝ} {l : ℕ}
    (hc0 : 0 ≤ c0) (hdt : 0 ≤ dt) (hM0 : 0 ≤ M0) (hTd : ∀ k, 0 ≤ Td k)
    (h : PerStep Y Td M0 M2 D2 c0 dt l) :
    ∀ m, m ≤ l → Sseq M0 M2 D2 dt Y (m + 1) ≤ (1 + 8 * M0 * dt) * Sseq M0 M2 D2 dt Y m := by
  intro m hm
  have hle := perStep_le_S (M0 := M0) (M2 := M2) (D2 := D2) (c0 := c0) (l := l)
    hc0 hdt hTd h m hm
  rw [Sseq_succ]
  have h8 : 0 ≤ 8 * M0 * dt := by positivity
  have := mul_le_mul_of_nonneg_left hle h8
  linarith [this]

/-- **Theorem 1 的归纳闭合（骨架）**。

若误差能量序列 `𝓨` 与耗散序列 `𝓣` 满足逐层能量不等式（`PerStep`）、`𝓨^0 = 0`、
且 `l Δt ≤ T_e`，则

`𝓨^{l+1} + c_0 Δt Σ_{k≤l} 𝓣^{k+1/2} ≤ 4M_2 e^{8M_0 T_e} D²`。 -/
theorem theorem1_of_perStep {Y Td : ℕ → ℝ} {M0 M2 D2 c0 dt Te : ℝ} {l : ℕ}
    (hM0 : 0 < M0) (hc0 : 0 < c0) (hdt : 0 < dt) (hM2 : 0 ≤ M2) (hD2 : 0 ≤ D2)
    (hTd : ∀ k, 0 ≤ Td k) (hY : ∀ k, 0 ≤ Y k) (hY0 : Y 0 = 0)
    (hTe : (l : ℝ) * dt ≤ Te)
    (hstep : PerStep Y Td M0 M2 D2 c0 dt l) :
    Y (l + 1) + c0 * dt * (∑ k ∈ Finset.range (l + 1), Td k)
      ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2 := by
  have hrec := Sseq_growth (Y := Y) (Td := Td) (M0 := M0) (M2 := M2) (D2 := D2)
    (c0 := c0) (dt := dt) (l := l) (le_of_lt hc0) (le_of_lt hdt) (le_of_lt hM0) hTd hstep
  have hS : ∀ k, 0 ≤ Sseq M0 M2 D2 dt Y k := by
    intro k
    unfold Sseq
    have h1 : 0 ≤ 4 * M2 * D2 := mul_nonneg (mul_nonneg (by norm_num) hM2) hD2
    have h2 : 0 ≤ 8 * M0 * dt * (∑ i ∈ Finset.range (k + 1), Y i) := by
      have h3 : 0 ≤ 8 * M0 * dt := by positivity
      exact mul_nonneg h3 (Finset.sum_nonneg (fun i _ => hY i))
    linarith [h1, h2]
  have hS0 : Sseq M0 M2 D2 dt Y 0 = 4 * M2 * D2 := Sseq_zero M0 M2 D2 dt Y hY0
  have hfinal := gronwall_final (S := Sseq M0 M2 D2 dt Y) (M0 := M0) (M2 := M2)
    (D2 := D2) (dt := dt) (Te := Te) (l := l) hM0 (le_of_lt hdt) hS hTe hS0 hrec
  have hlast := hstep l (le_refl l)
  have hle : Y (l + 1) + c0 * dt * (∑ k ∈ Finset.range (l + 1), Td k)
      ≤ Sseq M0 M2 D2 dt Y l := by
    unfold Sseq
    linarith [hlast]
  exact le_trans hle hfinal

/-! ## 4. 与格式解的对接：接口定义 -/

/-- 序列级格式解：`(T, Ca, W)` 满足每个时间步的离散方程（`CoupledSchemeNew` 本身
已对 `∀ k < N` 量化）。 -/
abbrev IsSchemeSolution (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N) (T Ca W : ℕ → ℕ → ℝ) : Prop :=
  CoupledSchemeNew p M N dx dt co nc T Ca W

end FVMNew
