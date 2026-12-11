import FVM.Discrete.SBPFlux

/-!
# 径向分部求和（SBP）

论文 Lemma 3(i) 的 `eq:ErrorEquations_Cf_etak1_kuosan`（261008 L619–627）：

`⟨(d_f/r)δ_r̄(rδ_rη), η⟩_r = −d_f‖δ_rη‖²_r`

其中 `η_{M_r} = 0`（Dirichlet），`i = 0` 半格的权重是 `Δr²/8`、主项是 `(4d_f/Δr)δ_rη_{1/2}`，
两者与 `r_{1/2} = Δr/2` 精确抵消。为看清这一点，先把 `range (M+1)` 拆成
`{0} ∪ Icc 1 (M−1) ∪ {M}`，再对 `A_i := (i+1/2)δ_rη_i` 用一般分部求和。
-/

noncomputable section

namespace FVM

/-- 径向算子：`i = 0` 用 `(4d_f/Δr)δ_r`，`i ≥ 1` 用 `(d_f/r_i)δ_r̄(rδ_r)`。 -/
def radLap (df dr : ℝ) (v : Grid) (i : ℕ) : ℝ :=
  if i = 0 then radOp0 df dr v
  else (df / ((i : ℝ) * dr)) * radDiv dr v i

/-- **径向 SBP**（论文 `eq:ErrorEquations_Cf_etak1_kuosan`）。 -/
theorem sbp_radial {Mr : ℕ} {df dr : ℝ} (hMr : 2 ≤ Mr) (hdr : dr ≠ 0)
    (η : Grid) (hη : η Mr = 0) :
    ipR Mr dr (radLap df dr η) η = - df * ipRGrad Mr dr η η := by
  have hMr1 : 1 ≤ Mr := by omega
  set A : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) * radDiff dr η i with hA
  -- `δ_r̄(rδ_rη)_i = A_i − A_{i−1}`
  have hdiv : ∀ i, 1 ≤ i → radDiv dr η i = A i - A (i - 1) := by
    intro i hi
    simp only [hA, radDiv]
    rw [Nat.cast_sub hi]
    field_simp
    ring
  -- `i = 0` 项：`(Δr/8)·(4d_f/Δr)δ_rη_0·η_0 = d_f·A_0·η_0`
  have h0 : radW Mr dr 0 * radLap df dr η 0 * η 0 = df * A 0 * η 0 := by
    rw [radW_zero]
    have hlap0 : radLap df dr η 0 = radOp0 df dr η := by
      unfold radLap
      simp
    rw [hlap0]
    unfold radOp0
    rw [hA]
    field_simp
    ring
  -- `i = M_r` 项：`η_{M_r} = 0`
  have hlast : radW Mr dr Mr * radLap df dr η Mr * η Mr = 0 := by
    rw [hη]
    ring
  -- `1 ≤ i ≤ M_r − 1` 项
  have hmid : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      radW Mr dr i * radLap df dr η i * η i = df * (A i - A (i - 1)) * η i := by
    intro i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    have hiMr : i ≠ Mr := by omega
    have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hprod : (i : ℝ) * dr ≠ 0 := mul_ne_zero hcast hdr
    have hW : radW Mr dr i = (i : ℝ) * dr := by
      unfold radW
      simp [hi0, hiMr]
    have hL : radLap df dr η i = (df / ((i : ℝ) * dr)) * radDiv dr η i := by
      unfold radLap
      simp [hi0]
    rw [hW, hL, hdiv i hi1]
    field_simp [hprod]
  -- 拆分 `ipR`
  have hdec : ipR Mr dr (radLap df dr η) η
      = dr * (df * A 0 * η 0
          + (∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * η i)) := by
    unfold ipR
    rw [sum_range_split (fun i => radW Mr dr i * radLap df dr η i * η i) hMr1]
    rw [h0, hlast]
    congr 1
    rw [Finset.sum_congr rfl
      (fun i hi => hmid i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)]
    ring
  -- 提出 `d_f`
  have hfac : (∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * η i)
      = df * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * η i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  -- 一般分部求和，去掉 `η_{M_r}=0` 的边界项
  have hsp := sum_by_parts A η Mr hMr1
  have hsp' : A 0 * η 0 + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * η i)
      = ∑ i ∈ Finset.range Mr, A i * (η i - η (i + 1)) := by
    have hzero : A (Mr - 1) * η Mr = 0 := by rw [hη, mul_zero]
    linarith [hsp]
  -- `A_i(η_i − η_{i+1}) = −Δr·A_i·δ_rη_i`
  have hR : (∑ i ∈ Finset.range Mr, A i * (η i - η (i + 1)))
      = - dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr η i) := by
    have hpt : ∀ i, A i * (η i - η (i + 1)) = - dr * (A i * radDiff dr η i) := by
      intro i
      have h := mul_radDiff dr hdr η i
      have h2 : η i - η (i + 1) = -(dr * radDiff dr η i) := by
        rw [h]
        ring
      rw [h2]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    rw [← Finset.mul_sum]
  -- `ipRGrad` 的两种写法
  have hG : ipRGrad Mr dr η η
      = dr * (dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr η i)) := by
    unfold ipRGrad
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      simp only [hA]
      ring)
  -- 收尾
  have hfac2 : df * A 0 * η 0
        + df * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * η i)
      = df * (A 0 * η 0
          + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * η i)) := by
    ring
  rw [hdec, hfac, hfac2, hsp', hR, hG]
  ring

/-- **径向 SBP（双线性版）**：`⟨radLap u, v⟩_r = −d_f⟨δ_r u, δ_r v⟩_r`（`v_{M_r}=0`）。 -/
theorem sbp_radial_bilin {Mr : ℕ} {df dr : ℝ} (hMr : 2 ≤ Mr) (hdr : dr ≠ 0)
    (u v : Grid) (hv : v Mr = 0) :
    ipR Mr dr (radLap df dr u) v = - df * ipRGrad Mr dr u v := by
  have hMr1 : 1 ≤ Mr := by omega
  set A : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) * radDiff dr u i with hA
  have hdiv : ∀ i, 1 ≤ i → radDiv dr u i = A i - A (i - 1) := by
    intro i hi
    simp only [hA, radDiv]
    rw [Nat.cast_sub hi]
    field_simp
    ring
  have h0 : radW Mr dr 0 * radLap df dr u 0 * v 0 = df * A 0 * v 0 := by
    rw [radW_zero]
    have hlap0 : radLap df dr u 0 = radOp0 df dr u := by
      unfold radLap
      simp
    rw [hlap0]
    unfold radOp0
    rw [hA]
    field_simp
    ring
  have hlast : radW Mr dr Mr * radLap df dr u Mr * v Mr = 0 := by
    rw [hv]
    ring
  have hmid : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      radW Mr dr i * radLap df dr u i * v i = df * (A i - A (i - 1)) * v i := by
    intro i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    have hiMr : i ≠ Mr := by omega
    have hcast : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hprod : (i : ℝ) * dr ≠ 0 := mul_ne_zero hcast hdr
    have hW : radW Mr dr i = (i : ℝ) * dr := by
      unfold radW
      simp [hi0, hiMr]
    have hL : radLap df dr u i = (df / ((i : ℝ) * dr)) * radDiv dr u i := by
      unfold radLap
      simp [hi0]
    rw [hW, hL, hdiv i hi1]
    field_simp [hprod]
  have hdec : ipR Mr dr (radLap df dr u) v
      = dr * (df * A 0 * v 0
          + (∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * v i)) := by
    unfold ipR
    rw [sum_range_split (fun i => radW Mr dr i * radLap df dr u i * v i) hMr1]
    rw [h0, hlast]
    congr 1
    rw [Finset.sum_congr rfl
      (fun i hi => hmid i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)]
    ring
  have hfac : (∑ i ∈ Finset.Icc 1 (Mr - 1), df * (A i - A (i - 1)) * v i)
      = df * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsp := sum_by_parts A v Mr hMr1
  have hsp' : A 0 * v 0 + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * v i)
      = ∑ i ∈ Finset.range Mr, A i * (v i - v (i + 1)) := by
    have hzero : A (Mr - 1) * v Mr = 0 := by rw [hv, mul_zero]
    linarith [hsp]
  have hR : (∑ i ∈ Finset.range Mr, A i * (v i - v (i + 1)))
      = - dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr v i) := by
    have hpt : ∀ i, A i * (v i - v (i + 1)) = - dr * (A i * radDiff dr v i) := by
      intro i
      have h := mul_radDiff dr hdr v i
      have h2 : v i - v (i + 1) = -(dr * radDiff dr v i) := by
        rw [h]
        ring
      rw [h2]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    rw [← Finset.mul_sum]
  have hG : ipRGrad Mr dr u v
      = dr * (dr * (∑ i ∈ Finset.range Mr, A i * radDiff dr v i)) := by
    unfold ipRGrad
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      simp only [hA]
      ring)
  have hfac2 : df * A 0 * v 0
        + df * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * v i)
      = df * (A 0 * v 0
          + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * v i)) := by
    ring
  rw [hdec, hfac, hfac2, hsp', hR, hG]
  ring

end FVM
