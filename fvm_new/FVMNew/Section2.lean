import FVM.Discrete.SBPRadial

/-!
# §2 新格式的代数基础（Lemma 2.1–2.3，对应 `Sec2_3_Derivation_for_Lean.md`）

* **Lemma 2.1**：径向权重 `w_{r,q}` 的严格正性、内点裂项恒等式、精确求和 `Σ w = R_f²/2`；
* **Lemma 2.2**：非散度扩散算子的精确等价 `δ_x̄(aδ_xv) − δ_x̄(a)Δ_xv = (a_{j+1/2}+a_{j−1/2})/2·δ_x²v`；
* **Lemma 2.3(2)**：带**表面通量项**的径向 SBP（求和只到 `q = M_r − 1`）。

与旧格式的差别（迁移要点）：
1. `radW Mr dr Mr = ((Mr:ℝ) − 1/4)Δr/2`（旧为 `MrΔr/2`）；
2. 径向 SBP 用 `ipRint`（`0..M_r−1`）并保留 `d_f r_{M_r−1/2}δ_r y_{M_r−1} z_{M_r}` 项；
3. `η_{M_r} = 0` 不再是前提（表面值由静态凝聚/通量平衡决定）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **新格式径向权重**（Lemma B.1）：`i=0` 取 `Δr/8`；`1≤i≤M_r−1` 取 `iΔr`；
`i=M_r` 取 `(M_r−1/4)Δr/2`（即 `w_{r,M_r}=(R_f²−r_{M_r−1/2}²)/2` 除以 `Δr`）。 -/
def radW (Mr : ℕ) (dr : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then dr / 8 else if i = Mr then ((Mr : ℝ) - 1 / 4) * dr / 2 else (i : ℝ) * dr

theorem radW_zero (Mr : ℕ) (dr : ℝ) : radW Mr dr 0 = dr / 8 := by
  unfold radW
  simp

theorem radW_last {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) :
    radW Mr dr Mr = ((Mr : ℝ) - 1 / 4) * dr / 2 := by
  unfold radW
  have h0 : Mr ≠ 0 := by omega
  simp [h0]

/-- **Lemma 2.1(1)**：`w_{r,q} > 0`（`Δr > 0`）。 -/
theorem radW_pos {Mr : ℕ} {dr : ℝ} (hdr : 0 < dr) {i : ℕ} (_hi : i ≤ Mr) :
    0 < radW Mr dr i := by
  unfold radW
  split_ifs with h1 h2
  · exact div_pos hdr (by norm_num)
  · have hMi : Mr ≠ 0 := by omega
    have h1le : 1 ≤ Mr := Nat.one_le_iff_ne_zero.mpr hMi
    have hM1 : (1 : ℝ) ≤ (Mr : ℝ) := by exact_mod_cast h1le
    have hpos : (0 : ℝ) < (Mr : ℝ) - 1 / 4 := by linarith
    exact div_pos (mul_pos hpos hdr) (by norm_num)
  · have hcast : (0 : ℝ) < (i : ℝ) := by
      have : 0 < i := Nat.pos_of_ne_zero h1
      exact_mod_cast this
    exact mul_pos hcast hdr

/-- **Lemma 2.1(2)**：`w_{r,q} = (r_{q+1/2}² − r_{q−1/2}²)/2`（`1 ≤ q ≤ M_r−1`，按有效权重 `Δr·radW`）。 -/
theorem radW_telescope {Mr : ℕ} {dr : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ Mr - 1) :
    dr * radW Mr dr q
      = (((q : ℝ) + 1 / 2) * dr) ^ 2 / 2 - (((q : ℝ) - 1 / 2) * dr) ^ 2 / 2 := by
  have hq0 : q ≠ 0 := by omega
  have hqMr : q ≠ Mr := by omega
  unfold radW
  simp only [hq0, if_false, hqMr]
  ring
/-- `range M = {0} ∪ Icc 1 (M−1)` 形式的求和拆分。 -/
theorem sum_range_eq_zero_add_Icc (f : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Finset.range M, f i) = f 0 + ∑ i ∈ Finset.Icc 1 (M - 1), f i := by
  have hset : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

/-- **Lemma 2.2**：非散度扩散算子的精确等价变形（`j ≥ 1`）。
`diffDiv a v j − divX a j · DeltaX v j = avg a (j−1) · δ_x² v_j`，
其中 `δ_x²v_j = (δ_xv_{j+1/2} − δ_xv_{j−1/2})/Δx`。 -/
theorem diffDiv_sub_divX_mul_DeltaX (dx : ℝ) (a : ℕ → ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    diffDiv dx a v j - divX dx a j * DeltaX dx v j
      = avg a (j - 1) * ((dxDiff dx v j - dxDiff dx v (j - 1)) / dx) := by
  have h1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have h2 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj]
    norm_num
  simp only [diffDiv, divX, DeltaX, avg, dxDiff, h1, h2]
  field_simp
  ring

/-! ## Lemma 2.3(2)：带表面项的径向 SBP -/

/-- 内点径向内积（**只到 `M_r−1`**）：`⟨u,v⟩_{r,int} = Σ_{q=0}^{M_r−1} w_{r,q} u_q v_q`。 -/
def ipRint (Mr : ℕ) (dr : ℝ) (u v : Grid) : ℝ :=
  dr * ∑ i ∈ Finset.range Mr, radW Mr dr i * u i * v i

/-- **Lemma 2.3(2)**：径向 SBP（保留表面通量项）：
`⟨L_r y, z⟩_{r,int} = −d_f Δr Σ_{q<M_r} r_{q+1/2}δ_r y_q δ_r z_q + d_f r_{M_r−1/2}δ_r y_{M_r−1} z_{M_r}`。 -/
theorem sbp_radial_surface {Mr : ℕ} {df dr : ℝ} (hMr : 2 ≤ Mr) (hdr : dr ≠ 0)
    (y z : Grid) :
    ipRint Mr dr (radLap df dr y) z
      = - df * ipRGrad Mr dr y z
        + df * (((Mr : ℝ) - 1 / 2) * dr) * radDiff dr y (Mr - 1) * z Mr := by
  have hMr1 : 1 ≤ Mr := by omega
  set A : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) * radDiff dr y i with hA
  have hdiv : ∀ i, 1 ≤ i → radDiv dr y i = A i - A (i - 1) := by
    intro i hi
    simp only [hA, radDiv]
    rw [Nat.cast_sub hi]
    field_simp
    ring
  have h0 : radW Mr dr 0 * radLap df dr y 0 * z 0 = df * A 0 * z 0 := by
    rw [radW_zero]
    have hlap0 : radLap df dr y 0 = radOp0 df dr y := by
      unfold radLap
      simp
    rw [hlap0]
    unfold radOp0
    rw [hA]
    field_simp
    ring
  have hmid : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      radW Mr dr i * radLap df dr y i * z i = df * (A i - A (i - 1)) * z i := by
    intro i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    have hiMr : i ≠ Mr := by omega
    have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hprod : (i : ℝ) * dr ≠ 0 := mul_ne_zero hcast hdr
    have hW : radW Mr dr i = (i : ℝ) * dr := by
      unfold radW
      simp [hi0, hiMr]
    have hL : radLap df dr y i = (df / ((i : ℝ) * dr)) * radDiv dr y i := by
      unfold radLap
      simp [hi0]
    rw [hW, hL, hdiv i hi1]
    field_simp [hprod]
  have hdec : ipRint Mr dr (radLap df dr y) z
      = dr * (df * A 0 * z 0
          + (∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * z i)) := by
    unfold ipRint
    rw [sum_range_eq_zero_add_Icc (fun i => radW Mr dr i * radLap df dr y i * z i) hMr1]
    have hsum : (∑ i ∈ Finset.Icc 1 (Mr - 1), radW Mr dr i * radLap df dr y i * z i)
        = ∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * z i :=
      Finset.sum_congr rfl
        (fun i hi => hmid i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
    rw [h0, hsum]
  have hfac : (∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * z i)
      = df * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsp := sum_by_parts A z Mr hMr1
  have hsp' : A 0 * z 0 + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * z i)
      = ∑ i ∈ Finset.range Mr, A i * (z i - z (i + 1)) + A (Mr - 1) * z Mr := by
    linarith [hsp]
  have hR : (∑ i ∈ Finset.range Mr, A i * (z i - z (i + 1)))
      = - dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr z i) := by
    have hpt : ∀ i, A i * (z i - z (i + 1)) = - dr * (A i * radDiff dr z i) := by
      intro i
      have h := mul_radDiff dr hdr z i
      have h2 : z i - z (i + 1) = -(dr * radDiff dr z i) := by
        rw [h]
        ring
      rw [h2]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    rw [← Finset.mul_sum]
  have hG : ipRGrad Mr dr y z
      = dr * (dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr z i)) := by
    unfold ipRGrad
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hA]; ring)
  have hfac2 : df * A 0 * z 0
        + df * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * z i)
      = df * (A 0 * z 0
          + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * z i)) := by
    ring
  -- 表面项改写：`dr·A (Mr−1) = ((Mr:ℝ)−1/2)·dr·δ_r y_{Mr−1}`
  have hsurf : dr * A (Mr - 1)
      = ((Mr : ℝ) - 1 / 2) * dr * radDiff dr y (Mr - 1) := by
    have hcast : ((Mr - 1 : ℕ) : ℝ) = (Mr : ℝ) - 1 := by
      rw [Nat.cast_sub hMr1]
      norm_num
    simp only [hA, hcast]
    ring
  rw [hdec, hfac, hfac2, hsp', hR, hG]
  calc dr * (df * (-dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr z i)
        + A (Mr - 1) * z Mr))
      = -df * (dr * (dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr z i)))
        + df * (dr * A (Mr - 1)) * z Mr := by ring
    _ = -df * (dr * (dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr z i)))
        + df * (((Mr : ℝ) - 1 / 2) * dr * radDiff dr y (Mr - 1)) * z Mr := by
        rw [hsurf]
    _ = -df * (dr * (dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr z i)))
        + df * ((↑Mr - 1 / 2) * dr) * radDiff dr y (Mr - 1) * z Mr := by ring

/-- `Σ_{i<n} i = n(n−1)/2`（ℝ 版，供 Lemma B.2 用）。 -/
theorem sum_range_cast_id (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Lemma B.2（精确径向体积分割）**：`Σ_{i=0}^{M_r} w_{r,i} = R_f²/2`。 -/
theorem radW_sum {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) :
    dr * (∑ i ∈ Finset.range (Mr + 1), radW Mr dr i) = ((Mr : ℝ) * dr) ^ 2 / 2 := by
  have hMr1 : 1 ≤ Mr := by omega
  -- 拆出最后一项
  have hpeel : (∑ i ∈ Finset.range (Mr + 1), radW Mr dr i)
      = (∑ i ∈ Finset.range Mr, radW Mr dr i) + radW Mr dr Mr := Finset.sum_range_succ _ _
  -- 内部和：`Σ_{i<Mr} radW i = dr/8 + dr·Σ_{i<Mr−1}(i+1)`
  have hinner : (∑ i ∈ Finset.range Mr, radW Mr dr i)
      = dr / 8 + dr * (∑ i ∈ Finset.range (Mr - 1), ((i : ℝ) + 1)) := by
    have hsub : Mr - 1 + 1 = Mr := Nat.sub_add_cancel hMr1
    rw [show Mr = Mr - 1 + 1 from hsub.symm]
    rw [Finset.sum_range_succ']
    have h0 : radW (Mr - 1 + 1) dr 0 = dr / 8 := by
      unfold radW
      simp
    have hpt : ∀ i ∈ Finset.range (Mr - 1),
        radW (Mr - 1 + 1) dr (i + 1) = dr * ((i : ℝ) + 1) := by
      intro i hi
      have hi1 : i + 1 ≠ 0 := by omega
      have hiM : i + 1 ≠ Mr - 1 + 1 := by
        have : i < Mr - 1 := Finset.mem_range.mp hi
        omega
      unfold radW
      simp only [hi1, if_false, hiM]
      push_cast
      ring
    rw [h0, Finset.sum_congr rfl hpt, Finset.mul_sum]
    rw [show Mr - 1 + 1 - 1 = Mr - 1 from by omega]
    ring
  have htail : (∑ i ∈ Finset.range (Mr - 1), ((i : ℝ) + 1))
      = (∑ i ∈ Finset.range (Mr - 1), (i : ℝ)) + ((Mr - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    simp
  have hid : (∑ i ∈ Finset.range (Mr - 1), (i : ℝ))
      = ((Mr - 1 : ℕ) : ℝ) * (((Mr - 1 : ℕ) : ℝ) - 1) / 2 := sum_range_cast_id (Mr - 1)
  have hcast : ((Mr - 1 : ℕ) : ℝ) = (Mr : ℝ) - 1 := by
    rw [Nat.cast_sub hMr1]
    norm_num
  have hlast : radW Mr dr Mr = ((Mr : ℝ) - 1 / 4) * dr / 2 := radW_last hMr
  rw [hpeel, hinner, htail, hid, hcast, hlast]
  field_simp
  ring

/-- **Lemma B.2**（有效权重形式）：`Σ_{i=0}^{M_r} dr·radW i = R_f²/2`，其中 `R_f = M_r·dr`。 -/
theorem radW_sum' {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) :
    (∑ i ∈ Finset.range (Mr + 1), dr * radW Mr dr i) = ((Mr : ℝ) * dr) ^ 2 / 2 := by
  rw [← Finset.mul_sum]
  exact radW_sum hMr

/-- **Lemma C.2**（对流项矩阵模板展开）：
`−(1/2)(A₊δ_xv₊ + A₋δ_xv₋) = A₋/(2Δx)·v_{j−1} + (A₊−A₋)/(2Δx)·v_j − A₊/(2Δx)·v_{j+1}`。 -/
theorem conv_template (dx : ℝ) (A : ℕ → ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    -(1 / 2) * (A j * dxDiff dx v j + A (j - 1) * dxDiff dx v (j - 1))
      = A (j - 1) / (2 * dx) * v (j - 1) + (A j - A (j - 1)) / (2 * dx) * v j
        - A j / (2 * dx) * v (j + 1) := by
  have h1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  simp only [dxDiff, h1]
  field_simp
  ring

/-- **Lemma F.1**（吸湿/解吸耦合块的对称化与半正定）：设
`s_T = (1−ε)κ_r α_T`、`s_C = (1−ε)κ_r α_C`，则在热力学权重
`(α_T/(λ(1−ε)), α_C/(1−ε))` 下的二次型恰为完全平方：
`(α_T/(λ(1−ε)))·x·(λ s_T x − λ s_C y) + (α_C/(1−ε))·y·(−s_T x + s_C y) = κ_r(α_T x − α_C y)²`。 -/
theorem coupling_psd {lam sT sC aT aC eps kappa x y : ℝ}
    (hST : sT = (1 - eps) * kappa * aT) (hSC : sC = (1 - eps) * kappa * aC)
    (hlam : lam ≠ 0) (heps : 1 - eps ≠ 0) :
    (aT / (lam * (1 - eps))) * (x * (lam * sT * x - lam * sC * y))
      + (aC / (1 - eps)) * (y * (-sT * x + sC * y))
      = kappa * (aT * x - aC * y) ^ 2 := by
  rw [hST, hSC]
  field_simp
  ring

/-- **Lemma F.1**（对称性）：`D_j S_j` 的 `(1,2)` 与 `(2,1)` 元相等。 -/
theorem coupling_symm {lam sT sC aT aC eps kappa : ℝ}
    (hST : sT = (1 - eps) * kappa * aT) (hSC : sC = (1 - eps) * kappa * aC)
    (hlam : lam ≠ 0) (heps : 1 - eps ≠ 0) :
    (aT / (lam * (1 - eps))) * (-(lam * sC)) = (aC / (1 - eps)) * (-sT) := by
  rw [hST, hSC]
  field_simp <;> ring

end FVMNew
