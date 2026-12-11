import FVM.Discrete.Operators

/-!
# 范数与内积（Norms）

论文 §3.1（261125 L215–224）与 Lemma 3（261125 L401–405）的内积/范数。
实现说明：`ip` 用 `trapW` 加权和写，与论文展开式逐项等价；径向权重放在 `radW`
里，`i = 0` 取 `Δr/8` 且外层再乘 `Δr`，精确等于论文的 `Δr²/8`。
`BddOn M v δ` 是 `‖v‖_∞ ≤ δ` 的点值写法，全工程不用 `max`。
-/

noncomputable section

namespace FVM

/-! ## 1. 梯形权重 -/

/-- 梯形权重：端点 `1/2`，内点 `1`。 -/
def trapW (M j : ℕ) : ℝ := if j = 0 ∨ j = M then 1 / 2 else 1

theorem trapW_nonneg (M j : ℕ) : 0 ≤ trapW M j := by
  unfold trapW
  split_ifs <;> norm_num

/-- 每个节点的梯形权重都不小于 `1/2`——Lemma 2(a) 逆不等式的唯一支点。 -/
theorem trapW_ge_half (M j : ℕ) : (1 / 2 : ℝ) ≤ trapW M j := by
  unfold trapW
  split_ifs <;> norm_num

theorem trapW_le_one (M j : ℕ) : trapW M j ≤ 1 := by
  unfold trapW
  split_ifs <;> norm_num

/-! ## 2. 节点内积与范数 -/

/-- 梯形内积 `⟨u,v⟩`。 -/
def ip (M : ℕ) (dx : ℝ) (u v : Grid) : ℝ :=
  dx * ∑ j ∈ Finset.range (M + 1), trapW M j * u j * v j

/-- 离散 `L²` 范数 `‖u‖ = √⟨u,u⟩`。 -/
def l2 (M : ℕ) (dx : ℝ) (u : Grid) : ℝ := Real.sqrt (ip M dx u u)

/-- 加权内积 `⟨u,v⟩_a`。 -/
def ipw (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (u v : Grid) : ℝ :=
  dx * ∑ j ∈ Finset.range (M + 1), trapW M j * a j * u j * v j

theorem ip_comm (M : ℕ) (dx : ℝ) (u v : Grid) : ip M dx u v = ip M dx v u := by
  unfold ip
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipw_comm (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (u v : Grid) :
    ipw M dx a u v = ipw M dx a v u := by
  unfold ipw
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipw_one (M : ℕ) (dx : ℝ) (u v : Grid) :
    ipw M dx (fun _ => 1) u v = ip M dx u v := by
  unfold ipw ip
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ip_self_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u : Grid) :
    0 ≤ ip M dx u u := by
  unfold ip
  refine mul_nonneg hdx (Finset.sum_nonneg ?_)
  intro j _
  have h1 : 0 ≤ trapW M j := trapW_nonneg M j
  have h2 : 0 ≤ u j * u j := mul_self_nonneg (u j)
  calc (0 : ℝ) ≤ trapW M j * (u j * u j) := mul_nonneg h1 h2
    _ = trapW M j * u j * u j := by ring

theorem l2_nonneg (M : ℕ) (dx : ℝ) (u : Grid) : 0 ≤ l2 M dx u :=
  Real.sqrt_nonneg _

theorem l2_sq {M : ℕ} {dx : ℝ} {u : Grid} (h : 0 ≤ ip M dx u u) :
    l2 M dx u ^ 2 = ip M dx u u := Real.sq_sqrt h

/-- `ip` 与论文展开式逐项一致（审计用：确认 `trapW` 写法没有偷换权重）。 -/
theorem ip_expand (M : ℕ) (dx : ℝ) (u v : Grid) (hM : 1 ≤ M) :
    ip M dx u v
      = dx * ((1 / 2) * u 0 * v 0
          + (∑ j ∈ Finset.Icc 1 (M - 1), u j * v j)
          + (1 / 2) * u M * v M) := by
  have hset : Finset.range (M + 1) = insert 0 (insert M (Finset.Icc 1 (M - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : trapW M 0 = 1 / 2 := by
    unfold trapW
    simp
  have hlast : trapW M M = 1 / 2 := by
    unfold trapW
    simp
  have hmid : ∀ j, j ∈ Finset.Icc 1 (M - 1) → trapW M j * u j * v j = u j * v j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjM : j ≤ M - 1 := (Finset.mem_Icc.mp hj).2
    have hne0 : j ≠ 0 := by omega
    have hneM : j ≠ M := by omega
    unfold trapW
    simp [hne0, hneM]
  unfold ip
  congr 1
  rw [hset]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [h0, hlast, Finset.sum_congr rfl hmid]
  ring

/-! ## 3. 加权内积：正性、常数、单调、coercivity -/

theorem ipw_self_nonneg {M : ℕ} {dx : ℝ} {a : ℕ → ℝ} (hdx : 0 ≤ dx)
    (ha : ∀ j, j ≤ M → 0 ≤ a j) (u : Grid) : 0 ≤ ipw M dx a u u := by
  unfold ipw
  refine mul_nonneg hdx (Finset.sum_nonneg ?_)
  intro j hj
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : 0 ≤ trapW M j := trapW_nonneg M j
  have h2 : 0 ≤ a j := ha j hjM
  have h3 : 0 ≤ u j * u j := mul_self_nonneg (u j)
  calc (0 : ℝ) ≤ (trapW M j * a j) * (u j * u j) := mul_nonneg (mul_nonneg h1 h2) h3
    _ = trapW M j * a j * u j * u j := by ring

/-- 常数权：`⟨u,u⟩_c = c‖u‖²`。 -/
theorem ipw_const (M : ℕ) (dx : ℝ) (c : ℝ) (u : Grid) :
    ipw M dx (fun _ => c) u u = c * ip M dx u u := by
  have hS : (∑ j ∈ Finset.range (M + 1), trapW M j * c * u j * u j)
      = c * ∑ j ∈ Finset.range (M + 1), trapW M j * u j * u j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold ipw ip
  rw [hS]
  ring

/-- 权函数逐点变大，加权范数变大。 -/
theorem ipw_mono {M : ℕ} {dx : ℝ} {a b : ℕ → ℝ} (hdx : 0 ≤ dx)
    (h : ∀ j, j ≤ M → a j ≤ b j) (u : Grid) :
    ipw M dx a u u ≤ ipw M dx b u u := by
  unfold ipw
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hdx
  intro j hj
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hu : 0 ≤ u j * u j := mul_self_nonneg (u j)
  have ht : 0 ≤ trapW M j := trapW_nonneg M j
  have hba : 0 ≤ b j - a j := by linarith [h j hjM]
  have hprod : 0 ≤ trapW M j * (b j - a j) * (u j * u j) :=
    mul_nonneg (mul_nonneg ht hba) hu
  nlinarith [hprod]

/-- **加权 coercivity**：若 `c ≤ a_j`，则 `c‖u‖² ≤ ⟨u,u⟩_a`。 -/
theorem ipw_ge {M : ℕ} {dx : ℝ} {c : ℝ} {a : ℕ → ℝ} (hdx : 0 ≤ dx)
    (hc : ∀ j, j ≤ M → c ≤ a j) (u : Grid) :
    c * ip M dx u u ≤ ipw M dx a u u := by
  rw [← ipw_const M dx c u]
  exact ipw_mono hdx hc u

/-! ## 4. 内点内积（截断误差用） -/

/-- 内点内积 `Δx Σ_{j=1}^{M-1} u_jv_j`。 -/
def ipIn (M : ℕ) (dx : ℝ) (u v : Grid) : ℝ :=
  dx * ∑ j ∈ Finset.Icc 1 (M - 1), u j * v j

/-- 内点范数 `‖u‖_in`。 -/
def l2In (M : ℕ) (dx : ℝ) (u : Grid) : ℝ := Real.sqrt (ipIn M dx u u)

theorem ipIn_comm (M : ℕ) (dx : ℝ) (u v : Grid) :
    ipIn M dx u v = ipIn M dx v u := by
  unfold ipIn
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipIn_self_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u : Grid) :
    0 ≤ ipIn M dx u u := by
  unfold ipIn
  refine mul_nonneg hdx (Finset.sum_nonneg ?_)
  intro j _
  exact mul_self_nonneg (u j)

theorem l2In_nonneg (M : ℕ) (dx : ℝ) (u : Grid) : 0 ≤ l2In M dx u :=
  Real.sqrt_nonneg _

theorem l2In_sq {M : ℕ} {dx : ℝ} {u : Grid} (h : 0 ≤ ipIn M dx u u) :
    l2In M dx u ^ 2 = ipIn M dx u u := Real.sq_sqrt h

/-! ## 5. 梯度内积 -/

/-- `⟨δ_xu, δ_xv⟩ = Δx Σ_{j=0}^{M-1} δ_xu_{j+1/2} δ_xv_{j+1/2}`。 -/
def ipGrad (M : ℕ) (dx : ℝ) (u v : Grid) : ℝ :=
  dx * ∑ j ∈ Finset.range M, dxDiff dx u j * dxDiff dx v j

/-- `‖δ_xu‖`。 -/
def l2Grad (M : ℕ) (dx : ℝ) (u : Grid) : ℝ := Real.sqrt (ipGrad M dx u u)

theorem ipGrad_comm (M : ℕ) (dx : ℝ) (u v : Grid) :
    ipGrad M dx u v = ipGrad M dx v u := by
  unfold ipGrad
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipGrad_self_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u : Grid) :
    0 ≤ ipGrad M dx u u := by
  unfold ipGrad
  refine mul_nonneg hdx (Finset.sum_nonneg ?_)
  intro j _
  exact mul_self_nonneg (dxDiff dx u j)

theorem l2Grad_nonneg (M : ℕ) (dx : ℝ) (u : Grid) : 0 ≤ l2Grad M dx u :=
  Real.sqrt_nonneg _

theorem l2Grad_sq {M : ℕ} {dx : ℝ} {u : Grid} (h : 0 ≤ ipGrad M dx u u) :
    l2Grad M dx u ^ 2 = ipGrad M dx u u := Real.sq_sqrt h

/-! ## 6. 径向权重与内积 -/

/-- 径向权重：`i=0` 取 `Δr/8`，`1≤i≤M_r-1` 取 `r_i`，`i=M_r` 取 `r_{M_r}/2`。 -/
def radW (Mr : ℕ) (dr : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then dr / 8 else if i = Mr then (Mr : ℝ) * dr / 2 else (i : ℝ) * dr

theorem radW_nonneg {Mr : ℕ} {dr : ℝ} (hdr : 0 ≤ dr) (i : ℕ) :
    0 ≤ radW Mr dr i := by
  unfold radW
  split_ifs with h1 h2
  · exact div_nonneg hdr (by norm_num)
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg Mr) hdr) (by norm_num)
  · exact mul_nonneg (Nat.cast_nonneg i) hdr

theorem radW_zero (Mr : ℕ) (dr : ℝ) : radW Mr dr 0 = dr / 8 := by
  unfold radW
  simp

theorem radW_last {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) :
    radW Mr dr Mr = (Mr : ℝ) * dr / 2 := by
  unfold radW
  have h0 : Mr ≠ 0 := by omega
  simp [h0]

/-- 径向内积 `⟨u,v⟩_r`。 -/
def ipR (Mr : ℕ) (dr : ℝ) (u v : Grid) : ℝ :=
  dr * ∑ i ∈ Finset.range (Mr + 1), radW Mr dr i * u i * v i

/-- 径向范数 `‖u‖_r`。 -/
def l2R (Mr : ℕ) (dr : ℝ) (u : Grid) : ℝ := Real.sqrt (ipR Mr dr u u)

theorem ipR_comm (Mr : ℕ) (dr : ℝ) (u v : Grid) :
    ipR Mr dr u v = ipR Mr dr v u := by
  unfold ipR
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem ipR_self_nonneg {Mr : ℕ} {dr : ℝ} (hdr : 0 ≤ dr) (u : Grid) :
    0 ≤ ipR Mr dr u u := by
  unfold ipR
  refine mul_nonneg hdr (Finset.sum_nonneg ?_)
  intro i _
  have h1 : 0 ≤ radW Mr dr i := radW_nonneg hdr i
  have h2 : 0 ≤ u i * u i := mul_self_nonneg (u i)
  calc (0 : ℝ) ≤ radW Mr dr i * (u i * u i) := mul_nonneg h1 h2
    _ = radW Mr dr i * u i * u i := by ring

theorem l2R_nonneg (Mr : ℕ) (dr : ℝ) (u : Grid) : 0 ≤ l2R Mr dr u :=
  Real.sqrt_nonneg _

theorem l2R_sq {Mr : ℕ} {dr : ℝ} {u : Grid} (h : 0 ≤ ipR Mr dr u u) :
    l2R Mr dr u ^ 2 = ipR Mr dr u u := Real.sq_sqrt h

/-- 径向梯度内积 `⟨δ_ru,δ_rv⟩_r`。 -/
def ipRGrad (Mr : ℕ) (dr : ℝ) (u v : Grid) : ℝ :=
  dr * ∑ i ∈ Finset.range Mr,
    (((i : ℝ) + 1 / 2) * dr) * radDiff dr u i * radDiff dr v i

/-- `‖δ_ru‖_r`。 -/
def l2RGrad (Mr : ℕ) (dr : ℝ) (u : Grid) : ℝ := Real.sqrt (ipRGrad Mr dr u u)

theorem ipRGrad_comm (Mr : ℕ) (dr : ℝ) (u v : Grid) :
    ipRGrad Mr dr u v = ipRGrad Mr dr v u := by
  unfold ipRGrad
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem ipRGrad_self_nonneg {Mr : ℕ} {dr : ℝ} (hdr : 0 ≤ dr) (u : Grid) :
    0 ≤ ipRGrad Mr dr u u := by
  unfold ipRGrad
  refine mul_nonneg hdr (Finset.sum_nonneg ?_)
  intro i _
  have h1 : 0 ≤ ((i : ℝ) + 1 / 2) * dr :=
    mul_nonneg (by positivity) hdr
  have h2 : 0 ≤ radDiff dr u i * radDiff dr u i := mul_self_nonneg _
  calc (0 : ℝ) ≤ (((i : ℝ) + 1 / 2) * dr) * (radDiff dr u i * radDiff dr u i) :=
        mul_nonneg h1 h2
    _ = (((i : ℝ) + 1 / 2) * dr) * radDiff dr u i * radDiff dr u i := by ring

theorem l2RGrad_nonneg (Mr : ℕ) (dr : ℝ) (u : Grid) : 0 ≤ l2RGrad Mr dr u :=
  Real.sqrt_nonneg _

theorem l2RGrad_sq {Mr : ℕ} {dr : ℝ} {u : Grid} (h : 0 ≤ ipRGrad Mr dr u u) :
    l2RGrad Mr dr u ^ 2 = ipRGrad Mr dr u u := Real.sq_sqrt h

/-! ## 7. `L∞` 谓词（代替 `max`） -/

/-- `BddOn M v δ` 表示 `∀ j ≤ M, |v_j| ≤ δ`，即 `‖v‖_∞ ≤ δ`。 -/
def BddOn (M : ℕ) (v : Grid) (δ : ℝ) : Prop := ∀ j, j ≤ M → |v j| ≤ δ

theorem BddOn_mono {M : ℕ} {v : Grid} {δ δ' : ℝ} (h : BddOn M v δ) (hδ : δ ≤ δ') :
    BddOn M v δ' := fun j hj => le_trans (h j hj) hδ

end FVM
