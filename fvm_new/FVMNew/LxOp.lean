import FVMNew.BdryStepDt

/-!
# 边界延拓扩散算子 `L_x`、加权内积与 SBP 形式（tex 739–746）

论文（`JSC261208_NEW.tex` 第 739–743 行）：

```
[L_x(a,v)]_j :=
    (2/Δx) a_{1/2} δ_x v_{1/2},           j = 0
    δ̄_x(a δ_x v)_j,                        1 ≤ j ≤ M−1
    −(2/Δx) a_{M−1/2} δ_x v_{M−1/2},       j = M
```

内积（tex 173）：`⟨f,g⟩ = Δx(½f_0g_0 + Σ_{1≤j≤M−1} f_jg_j + ½f_Mg_M) = Σ_j wMac_j f_j g_j`。

`eq:sbp_macro` 的算子形式（tex 746）：

`⟨L_x(a,v), w⟩ = −Δx Σ_{j=0}^{M−1} a_{j+1/2} (δ_x v_{j+1/2})(δ_x w_{j+1/2})`。

**`J_2` 的前三项就是 `⟨L_x(...), 测试函数⟩`**（tex 764–766）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 边界延拓扩散算子 `L_x`（tex 739–743）。 -/
def Lx (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (v : Grid) (j : ℕ) : ℝ :=
  if j = 0 then (2 / dx) * a 0 * dxDiff dx v 0
  else if j = M then -((2 / dx) * a (M - 1) * dxDiff dx v (M - 1))
  else diffDiv dx a v j

/-- 节点加权内积 `⟨f,g⟩ = Σ_j wMac_j f_j g_j`（tex 173）。 -/
def ip (M : ℕ) (dx : ℝ) (f g : Grid) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), wMac M dx j * f j * g j

/-- **`eq:sbp_macro` 的 `L_x` 形式**（tex 746）：
`⟨L_x(a,v), w⟩ = −Δx Σ_{j<M} a_j (δ_x v_j)(δ_x w_j)`。 -/
theorem sbp_Lx {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (hM : 1 ≤ M) (a : ℕ → ℝ)
    (v w : Grid) :
    ip M dx (Lx M dx a v) w
      = - ∑ j ∈ Finset.range M, a j * dxDiff dx v j * dxDiff dx w j * dx := by
  unfold ip Lx
  -- 把 `range (M+1)` 拆成 `{0} ∪ Ico 1 M ∪ {M}`
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  set f : ℕ → ℝ := fun j =>
    wMac M dx j * (if j = 0 then (2 / dx) * a 0 * dxDiff dx v 0
      else if j = M then -((2 / dx) * a (M - 1) * dxDiff dx v (M - 1))
      else diffDiv dx a v j) * w j with hf
  have hA : (∑ j ∈ Finset.range M, f j) = f 0 + ∑ j ∈ Finset.Ico 1 M, f j := by
    rw [hrange, Finset.sum_insert (by simp)]
  have hB : (∑ j ∈ Finset.range (M + 1), f j) = (∑ j ∈ Finset.range M, f j) + f M :=
    Finset.sum_range_succ f M
  rw [hB, hA]
  -- 三项的具体值
  have h0 : f 0 = a 0 * dxDiff dx v 0 * w 0 := by
    simp only [hf]
    rw [wMac_zero]
    simp only [if_true]
    field_simp
  have hM' : f M = - (a (M - 1) * dxDiff dx v (M - 1) * w M) := by
    have hMne : M ≠ 0 := by omega
    simp only [hf]
    rw [if_neg hMne, wMac_last]
    simp only [if_true]
    field_simp
  have hI : (∑ j ∈ Finset.Ico 1 M, f j)
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx a v j * w j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [hf]
    rw [if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ M)]
  rw [h0, hM', hI]
  -- 内部和：交换乘法顺序后套 `sbp_diff2`
  have hPer : (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx a v j * w j)
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * w j * diffDiv dx a v j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hPer]
  have hs := sbp_diff2 hdx hM a v w
  rw [hs]
  ring

/-- **桥接**：`FVMNew.ip = FVM.ip`（因 `dx · trapW M j = wMac M dx j`）。 -/
theorem ip_eq_FVM (M : ℕ) (dx : ℝ) (f g : Grid) :
    ip M dx f g = _root_.FVM.ip M dx f g := by
  unfold ip
  unfold _root_.FVM.ip
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold wMac _root_.FVM.trapW
  split_ifs <;> ring

/-- `ip` 的 Cauchy–Schwarz（借用 `FVM.ip_cs`）。 -/
theorem ip_abs_le {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u v : Grid) :
    |ip M dx u v| ≤ _root_.FVM.l2 M dx u * _root_.FVM.l2 M dx v := by
  have h := _root_.FVM.ip_cs (M := M) (dx := dx) hdx u v
  rw [← ip_eq_FVM (M := M) (dx := dx) (f := u) (g := v)] at h
  exact h

/-- `ip` 的 Young 不等式（借用 `FVM.ip_abs_le_young`）。 -/
theorem ip_abs_le_young {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) {ε : ℝ} (hε : 0 < ε) (u v : Grid) :
    |ip M dx u v| ≤ (ε / 2) * ip M dx u u + (1 / (2 * ε)) * ip M dx v v := by
  have h := _root_.FVM.ip_abs_le_young (M := M) (dx := dx) hdx hε u v
  rw [← ip_eq_FVM (M := M) (dx := dx) (f := u) (g := v),
      ← ip_eq_FVM (M := M) (dx := dx) (f := u) (g := u),
      ← ip_eq_FVM (M := M) (dx := dx) (f := v) (g := v)] at h
  exact h

end FVMNew