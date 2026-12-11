import FVM.Discrete.Norms

/-!
# 分部求和（SBP）：时间差、Cauchy–Schwarz、Young

论文里用到、且在这一层就要证好的三件事：

1. **加权时间差下界**（261008 L1054–1056、L594/L1059/L1063）：
   `⟨a δ_t v, v^{k+1}⟩_a ≥ (1/(2Δt))(‖v^{k+1}‖²_a − ‖v^k‖²_a)`；
2. **离散 Cauchy–Schwarz**（261008 L1095 `‖δ_xe‖‖e‖` 那一步）：
   `|⟨u,v⟩| ≤ ‖u‖ ‖v‖`，加权版本 `|⟨u,v⟩_a| ≤ ‖u‖_a ‖v‖_a`；
3. **内积的 Young 不等式**（261008 各处的 `≤ (K/2)‖δe‖² + …‖e‖²`）：
   `|⟨u,v⟩| ≤ (ε/2)‖u‖² + (1/(2ε))‖v‖²`。

第 3 条的"平方和开方"很关键：论文所有配比常数（`K_min/2`、`K_min/2`、`1/16` 等）
都是从 `ab ≤ εa²/2 + b²/(2ε)` 这一步来的，所以这里必须给出带 `ε` 的精确形式，
不能用 `≤ ½(‖u‖²+‖v‖²)` 糊过去。

本文件不涉及扩散/对流/径向的求和恒等式（那些在 `SBPFlux.lean`）。
-/

noncomputable section

namespace FVM

/-! ## 0. 求和工具（`range(M+1)` 的三段拆分） -/

/-- `Σ_{i=0}^{M} f_i = f_0 + Σ_{i=1}^{M-1} f_i + f_M`（`M ≥ 1`）。 -/
theorem sum_range_split (f : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Finset.range (M + 1), f i)
      = f 0 + (∑ i ∈ Finset.Icc 1 (M - 1), f i) + f M := by
  have hset : Finset.range (M + 1) = insert 0 (insert M (Finset.Icc 1 (M - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

/-! ## 1. `ipw` 的线性性（误差方程展开、以及第 2 节要用） -/

theorem ipw_add_right (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (u v w : Grid) :
    ipw M dx a u (v + w) = ipw M dx a u v + ipw M dx a u w := by
  unfold ipw
  simp only [Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipw_sub_right (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (u v w : Grid) :
    ipw M dx a u (v - w) = ipw M dx a u v - ipw M dx a u w := by
  unfold ipw
  simp only [Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipw_smul_right (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (c : ℝ) (u v : Grid) :
    ipw M dx a u (fun j => c * v j) = c * ipw M dx a u v := by
  have hS : (∑ j ∈ Finset.range (M + 1), trapW M j * a j * u j * (c * v j))
      = c * ∑ j ∈ Finset.range (M + 1), trapW M j * a j * u j * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold ipw
  rw [hS]
  ring

theorem ipw_add_left (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (u v w : Grid) :
    ipw M dx a (u + v) w = ipw M dx a u w + ipw M dx a v w := by
  unfold ipw
  simp only [Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipw_sub_left (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (u v w : Grid) :
    ipw M dx a (u - v) w = ipw M dx a u w - ipw M dx a v w := by
  unfold ipw
  simp only [Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem ipw_smul_left (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (c : ℝ) (u v : Grid) :
    ipw M dx a (fun j => c * u j) v = c * ipw M dx a u v := by
  rw [ipw_comm, ipw_smul_right, ipw_comm]

/-! ## 2. 加权时间差下界

核心代数恒等式（点值）：`2 w v' = v'² − v² + w²`，其中 `w = v' − v`。
-/

/-- `2⟨w, v'⟩ = ‖v'‖² − ‖v‖² + ‖w‖²`，`w = v' − v`。 -/
theorem ipw_two_mul (M : ℕ) (dx : ℝ) (a : ℕ → ℝ) (v : ℕ → Grid) (k : ℕ) :
    2 * ipw M dx a (v (k + 1) - v k) (v (k + 1))
      = ipw M dx a (v (k + 1)) (v (k + 1)) - ipw M dx a (v k) (v k)
        + ipw M dx a (v (k + 1) - v k) (v (k + 1) - v k) := by
  have hpt : ∀ j : ℕ,
      2 * (trapW M j * a j * (v (k + 1) - v k) j * v (k + 1) j)
        = trapW M j * a j * (v (k + 1) j * v (k + 1) j)
          - trapW M j * a j * (v k j * v k j)
          + trapW M j * a j * ((v (k + 1) - v k) j * (v (k + 1) - v k) j) := by
    intro j
    simp only [Pi.sub_apply]
    ring
  have hsum : 2 * (∑ j ∈ Finset.range (M + 1),
        trapW M j * a j * (v (k + 1) - v k) j * v (k + 1) j)
      = (∑ j ∈ Finset.range (M + 1),
          trapW M j * a j * (v (k + 1) j * v (k + 1) j))
        - (∑ j ∈ Finset.range (M + 1), trapW M j * a j * (v k j * v k j))
        + (∑ j ∈ Finset.range (M + 1),
            trapW M j * a j * ((v (k + 1) - v k) j * (v (k + 1) - v k) j)) := by
    rw [Finset.mul_sum]
    simp only [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold ipw
  simp only [mul_assoc] at hsum ⊢
  linear_combination dx * hsum

/-- **加权时间差下界**（论文 `eq:ErrorEquations_T_ek1_shijian` 等三式的加权版）。 -/
theorem weighted_time_diff {M : ℕ} {dx dt : ℝ} {a : ℕ → ℝ}
    (hdx : 0 ≤ dx) (hdt : 0 < dt) (ha : ∀ j, j ≤ M → 0 ≤ a j)
    (v : ℕ → Grid) (k : ℕ) :
    (1 / (2 * dt)) * (ipw M dx a (v (k + 1)) (v (k + 1)) - ipw M dx a (v k) (v k))
      ≤ ipw M dx a (fun j => dtDiff dt v k j) (v (k + 1)) := by
  have hdt0 : dt ≠ 0 := ne_of_gt hdt
  have h2dt : (0 : ℝ) < 2 * dt := by positivity
  have hfun : (fun j => (v (k + 1) j - v k j) / dt)
      = fun j => (1 / dt) * ((v (k + 1) - v k) j) := by
    funext j
    simp only [Pi.sub_apply]
    field_simp
  have hkey := ipw_two_mul M dx a v k
  simp only [dtDiff]
  rw [hfun, ipw_smul_left]
  rw [one_div, inv_mul_eq_div]
  rw [div_le_iff₀ h2dt]
  have hR : ∀ C : ℝ, (1 / dt) * C * (2 * dt) = 2 * C := by
    intro C
    field_simp
  rw [hR]
  linarith [hkey, ipw_self_nonneg (M := M) (dx := dx) (a := a) hdx ha (v (k + 1) - v k)]

/-! ## 3. 两条实数不等式 -/

theorem two_mul_le_sq_add_sq (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- `|ab| ≤ (ε/2)a² + (1/(2ε))b²`（Young，带显式 `ε`）。 -/
theorem abs_mul_le_young {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |x * y| ≤ (ε / 2) * (x * x) + (1 / (2 * ε)) * (y * y) := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have h2ε : (0 : ℝ) < 2 * ε := by positivity
  have hsq : 0 ≤ (ε * |x| - |y|) ^ 2 := sq_nonneg _
  have h1 : 2 * ε * (|x| * |y|) ≤ ε ^ 2 * (|x| * |x|) + |y| * |y| := by
    nlinarith [hsq]
  have hx2 : |x| * |x| = x * x := by simp
  have hy2 : |y| * |y| = y * y := by simp
  rw [hx2, hy2] at h1
  have hR : (ε / 2) * (x * x) + (1 / (2 * ε)) * (y * y)
      = (ε ^ 2 * (x * x) + y * y) / (2 * ε) := by
    field_simp
  rw [abs_mul, hR, le_div_iff₀ h2ε]
  nlinarith [h1]

/-! ## 4. 加权离散 Cauchy–Schwarz -/

/-- 带非负权 `w` 的离散 Cauchy–Schwarz。 -/
theorem weighted_sum_cs {s : Finset ℕ} {w f g : ℕ → ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j * f j * g j) ^ 2
      ≤ (∑ j ∈ s, w j * (f j) ^ 2) * (∑ j ∈ s, w j * (g j) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (w j) * f j) (fun j => Real.sqrt (w j) * g j)
  have h1 : (∑ j ∈ s, (Real.sqrt (w j) * f j) * (Real.sqrt (w j) * g j))
      = ∑ j ∈ s, w j * f j * g j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hwj : 0 ≤ w j := hw j hj
    have hs : Real.sqrt (w j) * Real.sqrt (w j) = w j := Real.mul_self_sqrt hwj
    calc (Real.sqrt (w j) * f j) * (Real.sqrt (w j) * g j)
        = (Real.sqrt (w j) * Real.sqrt (w j)) * (f j * g j) := by ring
      _ = w j * (f j * g j) := by rw [hs]
      _ = w j * f j * g j := by ring
  have h2 : (∑ j ∈ s, (Real.sqrt (w j) * f j) ^ 2)
      = ∑ j ∈ s, w j * (f j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hwj : 0 ≤ w j := hw j hj
    rw [mul_pow, Real.sq_sqrt hwj]
  have h3 : (∑ j ∈ s, (Real.sqrt (w j) * g j) ^ 2)
      = ∑ j ∈ s, w j * (g j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hwj : 0 ≤ w j := hw j hj
    rw [mul_pow, Real.sq_sqrt hwj]
  rw [h1, h2, h3] at h
  exact h

/-- 加权内积的 Cauchy–Schwarz：`|⟨u,v⟩_a| ≤ ‖u‖_a ‖v‖_a`。 -/
theorem ipw_cs {M : ℕ} {dx : ℝ} {a : ℕ → ℝ} (hdx : 0 ≤ dx)
    (ha : ∀ j, j ≤ M → 0 ≤ a j) (u v : Grid) :
    |ipw M dx a u v| ≤ Real.sqrt (ipw M dx a u u) * Real.sqrt (ipw M dx a v v) := by
  have hw : ∀ j ∈ Finset.range (M + 1), 0 ≤ trapW M j * a j := by
    intro j hj
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_nonneg (trapW_nonneg M j) (ha j hjM)
  have hcs := weighted_sum_cs (s := Finset.range (M + 1))
    (w := fun j => trapW M j * a j) (f := u) (g := v) hw
  have hA : 0 ≤ ipw M dx a u u := ipw_self_nonneg hdx ha u
  have hB : 0 ≤ ipw M dx a v v := ipw_self_nonneg hdx ha v
  have hsq : (ipw M dx a u v) ^ 2
      ≤ (Real.sqrt (ipw M dx a u u) * Real.sqrt (ipw M dx a v v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    unfold ipw at hcs ⊢
    simp only [pow_two, mul_assoc] at hcs ⊢
    nlinarith [hcs, mul_self_nonneg dx]
  have hnn : 0 ≤ Real.sqrt (ipw M dx a u u) * Real.sqrt (ipw M dx a v v) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hnn] at habs

/-- 内积的 Cauchy–Schwarz：`|⟨u,v⟩| ≤ ‖u‖‖v‖`。 -/
theorem ip_cs {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u v : Grid) :
    |ip M dx u v| ≤ l2 M dx u * l2 M dx v := by
  have ha : ∀ j, j ≤ M → (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have h := ipw_cs (a := fun _ => 1) hdx ha u v
  simpa only [ipw_one, l2] using h

/-- **内积的 Young 不等式**：`|⟨u,v⟩| ≤ (ε/2)‖u‖² + (1/(2ε))‖v‖²`。 -/
theorem ip_abs_le_young {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) {ε : ℝ} (hε : 0 < ε)
    (u v : Grid) :
    |ip M dx u v| ≤ (ε / 2) * ip M dx u u + (1 / (2 * ε)) * ip M dx v v := by
  have hcs := ip_cs (M := M) hdx u v
  have hA : 0 ≤ l2 M dx u := l2_nonneg M dx u
  have hB : 0 ≤ l2 M dx v := l2_nonneg M dx v
  have hy : l2 M dx u * l2 M dx v
      ≤ (ε / 2) * (l2 M dx u * l2 M dx u) + (1 / (2 * ε)) * (l2 M dx v * l2 M dx v) := by
    have h := abs_mul_le_young hε (l2 M dx u) (l2 M dx v)
    rwa [abs_of_nonneg (mul_nonneg hA hB)] at h
  have hsqU : l2 M dx u * l2 M dx u = ip M dx u u := by
    rw [← sq]
    exact l2_sq (ip_self_nonneg hdx u)
  have hsqV : l2 M dx v * l2 M dx v = ip M dx v v := by
    rw [← sq]
    exact l2_sq (ip_self_nonneg hdx v)
  rw [hsqU, hsqV] at hy
  linarith

end FVM
