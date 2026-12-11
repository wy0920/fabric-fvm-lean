import FVM.Discrete.Grid

/-!
# 差分算子（Operators）

论文 §3.1（261125 L215–229）的记号：

* `δ_t v_j^{k+1/2} = (v_j^{k+1} - v_j^k)/Δt`
* `δ_x v_{j+1/2} = (v_{j+1} - v_j)/Δx`
* `Δ_x v_j = (v_{j+1} - v_{j-1})/(2Δx)`
* `δ_x̄ v_j = (v_{j+1/2} - v_{j-1/2})/Δx`（这里 `v_{j+1/2}` 存成界面数组的第 `j` 项）
* `δ_r`, `δ_r̄` 同径向

索引约定（全工程统一）：
* 节点函数 `Grid = ℕ → ℝ`，第 `j` 项对应节点 `x_j`；
* 界面数组 `a : ℕ → ℝ`，第 `i` 项对应界面 `x_{i+1/2}`；
* 所以 `δ_x̄ a_j = (a_j - a_{j-1})/Δx`，`fluxDiv a v j` 用界面 `j` 与 `j-1`。

`j = 0` 处的 `j - 1` 是 Lean 的截断减法（等于 0），属于 junk；所有需要 `j-1` 的
引理都带 `1 ≤ j`。
-/

noncomputable section

namespace FVM

/-- 节点网格函数：只在 `j ≤ M` 上有意义，域外取 junk。 -/
abbrev Grid := ℕ → ℝ

/-! ## 1. 定义 -/

/-- 时间差商 `δ_t v_j^{k+1/2}`。 -/
def dtDiff (dt : ℝ) (v : ℕ → Grid) (k j : ℕ) : ℝ := (v (k + 1) j - v k j) / dt

/-- 空间差商 `δ_x v_{j+1/2}`（结果是界面量，下标 `j` 表示 `x_{j+1/2}`）。 -/
def dxDiff (dx : ℝ) (v : Grid) (j : ℕ) : ℝ := (v (j + 1) - v j) / dx

/-- 半节点平均 `v_{j+1/2} = (v_j + v_{j+1})/2`。 -/
def avg (v : Grid) (j : ℕ) : ℝ := (v j + v (j + 1)) / 2

/-- `δ_x̄ a_j = (a_j - a_{j-1})/Δx`（界面数组的散度，结果为节点量）。 -/
def divX (dx : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ := (a j - a (j - 1)) / dx

/-- 对流项的守恒写法 `δ_x̄(a v)_j`（半节点中心插值）。 -/
def fluxDiv (dx : ℝ) (a : ℕ → ℝ) (v : Grid) (j : ℕ) : ℝ :=
  (a j * avg v j - a (j - 1) * avg v (j - 1)) / dx

/-- 扩散项的守恒写法 `δ_x̄(K δ_x v)_j`（`K` 是半节点系数）。 -/
def diffDiv (dx : ℝ) (K : ℕ → ℝ) (v : Grid) (j : ℕ) : ℝ :=
  divX dx (fun i => K i * dxDiff dx v i) j

/-- 中心差分 `Δ_x v_j = (v_{j+1} - v_{j-1})/(2Δx)`。 -/
def DeltaX (dx : ℝ) (v : Grid) (j : ℕ) : ℝ := (v (j + 1) - v (j - 1)) / (2 * dx)

/-- 径向差商 `δ_r v_{i+1/2}`。 -/
def radDiff (dr : ℝ) (v : Grid) (i : ℕ) : ℝ := (v (i + 1) - v i) / dr

/-- 径向散度 `δ_r̄(r δ_r v)_i`，`1 ≤ i ≤ M_r - 1`。 -/
def radDiv (dr : ℝ) (v : Grid) (i : ℕ) : ℝ :=
  (((↑i : ℝ) + 1 / 2) * dr * radDiff dr v i
    - ((↑i : ℝ) - 1 / 2) * dr * radDiff dr v (i - 1)) / dr

/-- 径向 `i = 0` 半格的主项 `(4/Δr) δ_r v_{1/2}`（论文 `eq:FVM_1d_Cf_0_Mr`）。 -/
def radOp0 (df dr : ℝ) (v : Grid) : ℝ := (4 * df / dr) * radDiff dr v 0

/-- 纤维表面三点单边差商 `(3v_{M_r} - 4v_{M_r-1} + v_{M_r-2})/(2Δr)`
（论文 `eq:Gamma_s`）。 -/
def surfaceDiff (dr : ℝ) (v : Grid) (Mr : ℕ) : ℝ :=
  (3 * v Mr - 4 * v (Mr - 1) + v (Mr - 2)) / (2 * dr)

/-! ## 2. 线性性（误差方程作差要用） -/

theorem dtDiff_sub (dt : ℝ) (u v : ℕ → Grid) (k j : ℕ) :
    dtDiff dt (u - v) k j = dtDiff dt u k j - dtDiff dt v k j := by
  simp only [dtDiff, Pi.sub_apply, sub_div]
  ring

theorem dxDiff_sub (dx : ℝ) (u v : Grid) (j : ℕ) :
    dxDiff dx (u - v) j = dxDiff dx u j - dxDiff dx v j := by
  simp only [dxDiff, Pi.sub_apply, sub_div]
  ring

theorem avg_sub (u v : Grid) (j : ℕ) : avg (u - v) j = avg u j - avg v j := by
  simp only [avg, Pi.sub_apply]
  ring

theorem divX_sub (dx : ℝ) (a b : ℕ → ℝ) (j : ℕ) :
    divX dx (a - b) j = divX dx a j - divX dx b j := by
  simp only [divX, Pi.sub_apply, sub_div]
  ring

theorem fluxDiv_sub (dx : ℝ) (a : ℕ → ℝ) (u v : Grid) (j : ℕ) :
    fluxDiv dx a (u - v) j = fluxDiv dx a u j - fluxDiv dx a v j := by
  simp only [fluxDiv, avg_sub, mul_sub, sub_div]
  ring

theorem fluxDiv_sub_coef (dx : ℝ) (a b : ℕ → ℝ) (v : Grid) (j : ℕ) :
    fluxDiv dx (a - b) v j = fluxDiv dx a v j - fluxDiv dx b v j := by
  simp only [fluxDiv, Pi.sub_apply, sub_mul, sub_div]
  ring

theorem DeltaX_sub (dx : ℝ) (u v : Grid) (j : ℕ) :
    DeltaX dx (u - v) j = DeltaX dx u j - DeltaX dx v j := by
  simp only [DeltaX, Pi.sub_apply, sub_div]
  ring

theorem radDiff_sub (dr : ℝ) (u v : Grid) (i : ℕ) :
    radDiff dr (u - v) i = radDiff dr u i - radDiff dr v i := by
  simp only [radDiff, Pi.sub_apply, sub_div]
  ring

/-! ## 3. 乘回步长（伸缩求和要用；`dx ≠ 0` 不可省） -/

theorem mul_dxDiff (dx : ℝ) (h : dx ≠ 0) (v : Grid) (j : ℕ) :
    dx * dxDiff dx v j = v (j + 1) - v j := by
  unfold dxDiff
  field_simp [h]

theorem mul_divX (dx : ℝ) (h : dx ≠ 0) (a : ℕ → ℝ) (j : ℕ) :
    dx * divX dx a j = a j - a (j - 1) := by
  unfold divX
  field_simp [h]

theorem mul_radDiff (dr : ℝ) (h : dr ≠ 0) (v : Grid) (i : ℕ) :
    dr * radDiff dr v i = v (i + 1) - v i := by
  unfold radDiff
  field_simp [h]

/-! ## 4. 对流项 SBP 代数核心（论文 `eq:ErrorEquations_T_ek1_duiliu` 第一步）

`δ_x̄(a v)_j - v_j δ_x̄ a_j = ½(a_j δ_x v_{j+1/2} + a_{j-1} δ_x v_{j-1/2})`。
-/

theorem fluxDiv_sub_mul_divX (dx : ℝ) (a : ℕ → ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    fluxDiv dx a v j - v j * divX dx a j
      = (1 / 2) * (a j * dxDiff dx v j + a (j - 1) * dxDiff dx v (j - 1)) := by
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  unfold fluxDiv divX avg dxDiff
  rw [hsub]
  by_cases h : dx = 0
  · simp [h]
  · field_simp [h]
    ring

/-! ## 5. 表面三点差商与两个二点差商的恒等式（Lemma 3(iii) 最后一步）

`(3v_{M_r} - 4v_{M_r-1} + v_{M_r-2})/(2Δr)
   = (3/2) δ_r v_{M_r-1/2} - (1/2) δ_r v_{M_r-3/2}`。
-/

theorem surfaceDiff_eq (dr : ℝ) (v : Grid) (Mr : ℕ) (hMr : 2 ≤ Mr) :
    surfaceDiff dr v Mr
      = (3 / 2) * radDiff dr v (Mr - 1) - (1 / 2) * radDiff dr v (Mr - 2) := by
  have h1 : Mr - 1 + 1 = Mr := Nat.sub_add_cancel (by omega : 1 ≤ Mr)
  have h2 : Mr - 2 + 1 = Mr - 1 := by omega
  unfold surfaceDiff radDiff
  rw [h1, h2]
  by_cases h : dr = 0
  · simp [h]
  · field_simp [h]
    ring

end FVM
