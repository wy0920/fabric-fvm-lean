import Mathlib

/-!
# 网格（Grid）

论文 §3.1（261125 L211–229）：均匀空间网格、时间网格、径向网格，以及步长正性。

约定：
* 节点函数统一用 `ℕ → ℝ`（别名 `Grid`，在 `Discrete/Norms.lean` 里定义），只在
  `j ≤ M` 上有意义，域外为 junk；
* 步长用结构投影定义，`M * dx = L`、`N * dt = T_e`、`M_r * dr = R_f` 在这里一次证好，
  后面不再展开 `dx`/`dt`/`dr` 的定义。

对应论文：
* `Ω_h = {x_j = j Δx}`，`Δx = L/M`（261125 L213）；
* `Ω_τ = {t_k = k Δt}`，`Δt = T_e/N`（261125 L213）；
* `Ω_r = {r_i = i Δr}`，`Δr = R_f/M_r`（261125 L229）。
-/

noncomputable section

namespace FVM

/-- 空间网格：`[0, L]` 等分为 `M` 段，要求 `M ≥ 2`（保证内点集合非空、
表面三点差商合法）。 -/
structure Mesh where
  L : ℝ
  M : ℕ
  hL : 0 < L
  hM : 2 ≤ M

namespace Mesh

/-- `Δx = L / M`。 -/
def dx (m : Mesh) : ℝ := m.L / m.M

/-- 节点 `x_j = j Δx`。 -/
def x (m : Mesh) (j : ℕ) : ℝ := (j : ℝ) * m.dx

theorem M_pos (m : Mesh) : 0 < m.M :=
  lt_of_lt_of_le (by norm_num : 0 < 2) m.hM

theorem M_ge_one (m : Mesh) : 1 ≤ m.M :=
  le_trans (by norm_num : 1 ≤ 2) m.hM

/-- `M - 1 > 0`：内点下标集合 `1 .. M-1` 非空。 -/
theorem M_sub_one_pos (m : Mesh) : 0 < m.M - 1 :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2) m.hM)

theorem M_cast_pos (m : Mesh) : (0 : ℝ) < (m.M : ℝ) := by
  exact_mod_cast m.M_pos

theorem M_cast_ne_zero (m : Mesh) : (m.M : ℝ) ≠ 0 := ne_of_gt m.M_cast_pos

theorem dx_pos (m : Mesh) : 0 < m.dx := by
  unfold dx
  exact div_pos m.hL m.M_cast_pos

theorem dx_ne_zero (m : Mesh) : m.dx ≠ 0 := ne_of_gt m.dx_pos

theorem dx_nonneg (m : Mesh) : 0 ≤ m.dx := m.dx_pos.le

/-- `M Δx = L`。 -/
theorem M_mul_dx (m : Mesh) : (m.M : ℝ) * m.dx = m.L := by
  have hM : (m.M : ℝ) ≠ 0 := m.M_cast_ne_zero
  unfold dx
  field_simp [hM]

theorem dx_mul_M (m : Mesh) : m.dx * m.M = m.L := by
  rw [mul_comm, M_mul_dx]

theorem x_zero (m : Mesh) : m.x 0 = 0 := by simp [x]

theorem x_last (m : Mesh) : m.x m.M = m.L := by
  simp [x, M_mul_dx]

theorem x_nonneg (m : Mesh) (j : ℕ) : 0 ≤ m.x j := by
  unfold x
  exact mul_nonneg (by positivity) m.dx_nonneg

theorem x_le_L (m : Mesh) {j : ℕ} (hj : j ≤ m.M) : m.x j ≤ m.L := by
  unfold x
  rw [← m.M_mul_dx]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) m.dx_nonneg

theorem x_mono (m : Mesh) {j k : ℕ} (h : j ≤ k) : m.x j ≤ m.x k := by
  unfold x
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) m.dx_nonneg

end Mesh

/-- 时间网格：`[0, T_e]` 等分为 `N` 段，`N ≥ 1`。 -/
structure TimeGrid where
  Te : ℝ
  N : ℕ
  hTe : 0 < Te
  hN : 0 < N

namespace TimeGrid

/-- `Δt = T_e / N`。 -/
def dt (g : TimeGrid) : ℝ := g.Te / g.N

/-- 时间层 `t_k = k Δt`。 -/
def t (g : TimeGrid) (k : ℕ) : ℝ := (k : ℝ) * g.dt

theorem N_cast_pos (g : TimeGrid) : (0 : ℝ) < (g.N : ℝ) := by
  exact_mod_cast g.hN

theorem N_cast_ne_zero (g : TimeGrid) : (g.N : ℝ) ≠ 0 := ne_of_gt g.N_cast_pos

theorem dt_pos (g : TimeGrid) : 0 < g.dt := by
  unfold dt
  exact div_pos g.hTe g.N_cast_pos

theorem dt_ne_zero (g : TimeGrid) : g.dt ≠ 0 := ne_of_gt g.dt_pos

theorem dt_nonneg (g : TimeGrid) : 0 ≤ g.dt := g.dt_pos.le

/-- `N Δt = T_e`。 -/
theorem N_mul_dt (g : TimeGrid) : (g.N : ℝ) * g.dt = g.Te := by
  have hN : (g.N : ℝ) ≠ 0 := g.N_cast_ne_zero
  unfold dt
  field_simp [hN]

theorem t_zero (g : TimeGrid) : g.t 0 = 0 := by simp [t]

theorem t_nonneg (g : TimeGrid) (k : ℕ) : 0 ≤ g.t k := by
  unfold t
  exact mul_nonneg (by positivity) g.dt_nonneg

theorem t_mono (g : TimeGrid) {k l : ℕ} (h : k ≤ l) : g.t k ≤ g.t l := by
  unfold t
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.dt_nonneg

end TimeGrid

/-- 径向网格：`[0, R_f]` 等分为 `M_r` 段，要求 `M_r ≥ 2`（保证
`i = 0, M_r-1, M_r-2` 三点差商合法）。 -/
structure RadMesh where
  Rf : ℝ
  Mr : ℕ
  hRf : 0 < Rf
  hMr : 2 ≤ Mr

namespace RadMesh

/-- `Δr = R_f / M_r`。 -/
def dr (m : RadMesh) : ℝ := m.Rf / m.Mr

/-- 径向节点 `r_i = i Δr`。 -/
def r (m : RadMesh) (i : ℕ) : ℝ := (i : ℝ) * m.dr

/-- 径向半节点 `r_{i+1/2} = (i + 1/2) Δr`。 -/
def rhalf (m : RadMesh) (i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) * m.dr

theorem Mr_pos (m : RadMesh) : 0 < m.Mr :=
  lt_of_lt_of_le (by norm_num : 0 < 2) m.hMr

theorem Mr_ge_one (m : RadMesh) : 1 ≤ m.Mr :=
  le_trans (by norm_num : 1 ≤ 2) m.hMr

theorem Mr_sub_one_pos (m : RadMesh) : 0 < m.Mr - 1 :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2) m.hMr)

theorem Mr_cast_pos (m : RadMesh) : (0 : ℝ) < (m.Mr : ℝ) := by
  exact_mod_cast m.Mr_pos

theorem Mr_cast_ne_zero (m : RadMesh) : (m.Mr : ℝ) ≠ 0 := ne_of_gt m.Mr_cast_pos

theorem dr_pos (m : RadMesh) : 0 < m.dr := by
  unfold dr
  exact div_pos m.hRf m.Mr_cast_pos

theorem dr_ne_zero (m : RadMesh) : m.dr ≠ 0 := ne_of_gt m.dr_pos

theorem dr_nonneg (m : RadMesh) : 0 ≤ m.dr := m.dr_pos.le

/-- `M_r Δr = R_f`。 -/
theorem Mr_mul_dr (m : RadMesh) : (m.Mr : ℝ) * m.dr = m.Rf := by
  have hM : (m.Mr : ℝ) ≠ 0 := m.Mr_cast_ne_zero
  unfold dr
  field_simp [hM]

theorem r_zero (m : RadMesh) : m.r 0 = 0 := by simp [r]

theorem r_last (m : RadMesh) : m.r m.Mr = m.Rf := by
  simp [r, Mr_mul_dr]

theorem r_nonneg (m : RadMesh) (i : ℕ) : 0 ≤ m.r i := by
  unfold r
  exact mul_nonneg (by positivity) m.dr_nonneg

theorem r_pos (m : RadMesh) {i : ℕ} (hi : 0 < i) : 0 < m.r i := by
  unfold r
  exact mul_pos (by exact_mod_cast hi) m.dr_pos

theorem r_le_Rf (m : RadMesh) {i : ℕ} (hi : i ≤ m.Mr) : m.r i ≤ m.Rf := by
  unfold r
  rw [← m.Mr_mul_dr]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) m.dr_nonneg

theorem r_mono (m : RadMesh) {i j : ℕ} (h : i ≤ j) : m.r i ≤ m.r j := by
  unfold r
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) m.dr_nonneg

/-- `r_{1/2} = Δr / 2`（径向 `i=0` 半格的精确支点）。 -/
theorem rhalf_zero (m : RadMesh) : m.rhalf 0 = m.dr / 2 := by
  unfold rhalf
  ring

theorem rhalf_pos (m : RadMesh) (i : ℕ) : 0 < m.rhalf i := by
  unfold rhalf
  have h : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
  exact mul_pos h m.dr_pos

theorem rhalf_nonneg (m : RadMesh) (i : ℕ) : 0 ≤ m.rhalf i := (m.rhalf_pos i).le

end RadMesh

end FVM
