import FVM.Discrete.SBP

/-!
# 分部求和（SBP）：一般求和恒等式、非守恒项、扩散 + Robin

本文件给出三件求和事实，全部只依赖 `Discrete/SBP.lean` 的 Cauchy–Schwarz/Young。

1. `sum_by_parts`（一般形式，无边界条件）：
   `A₀u₀ + Σ_{j=1}^{M-1}(A_j − A_{j−1})u_j − A_{M−1}u_M = Σ_{j=0}^{M-1} A_j(u_j − u_{j+1})`。
2. `sum_diff_eq`（非守恒项，冻结边界 `f₀ = f_{M−1} = 0`）：
   `Σ_{j=1}^{N}(f_j − f_{j−1})b_j = f_Nb_N − f₀b₁ + Σ_{j=1}^{N-1} f_j(b_j − b_{j+1})`。
   令 `N = M−1` 且 `f₀ = f_{M−1} = 0`，即论文 `eq:ErrorEquations_Ca_xik1_xishu4`/
   `W_zetak1_xishu3` 的"下标缩到 `1…M−2`、无边界残留"。
3. `diffusion_robin_eq`：论文 `eq:ErrorEquations_T_ek1_kuosan` 的精确配平
   `⟨δ_x̄(Kδ_xe),e⟩ = −ΔxΣ K(δ_xe)² − e₀²/R_{t0} − e_M²/(R_{t1}+1/h_t)`。
-/

noncomputable section

namespace FVM

/-! ## 1. 一般分部求和

用 `Nat.le_induction` 对 `M` 归纳：每步只在两端各砍一项，不需要任何 `Icc ↔ range`
的换元引理。
-/

theorem sum_by_parts (A u : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    A 0 * u 0 + (∑ j ∈ Finset.Icc 1 (M - 1), (A j - A (j - 1)) * u j)
        - A (M - 1) * u M
      = ∑ j ∈ Finset.range M, A j * (u j - u (j + 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
    ring
  | succ n hn ih =>
    have htop : (∑ j ∈ Finset.Icc 1 n, (A j - A (j - 1)) * u j)
        = (∑ j ∈ Finset.Icc 1 (n - 1), (A j - A (j - 1)) * u j)
          + (A n - A (n - 1)) * u n := by
      have h := Finset.sum_Icc_succ_top (a := 1) (b := n - 1) (by omega)
        (f := fun j => (A j - A (j - 1)) * u j)
      simpa [Nat.sub_add_cancel hn] using h
    simp only [Nat.succ_sub_one]
    rw [htop, Finset.sum_range_succ]
    nlinarith [ih]

/-! ## 2. 非守恒项的分部求和 -/

theorem sum_diff_eq (f b : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, (f j - f (j - 1)) * b j)
      = f N * b N - f 0 * b 1
        + ∑ j ∈ Finset.Icc 1 (N - 1), f j * (b j - b (j + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
    ring
  | succ n hn ih =>
    have htop : (∑ j ∈ Finset.Icc 1 (n + 1), (f j - f (j - 1)) * b j)
        = (∑ j ∈ Finset.Icc 1 n, (f j - f (j - 1)) * b j)
          + (f (n + 1) - f n) * b (n + 1) := by
      have h := Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega)
        (f := fun j => (f j - f (j - 1)) * b j)
      simpa using h
    have htopR : (∑ j ∈ Finset.Icc 1 n, f j * (b j - b (j + 1)))
        = (∑ j ∈ Finset.Icc 1 (n - 1), f j * (b j - b (j + 1)))
          + f n * (b n - b (n + 1)) := by
      have h := Finset.sum_Icc_succ_top (a := 1) (b := n - 1) (by omega)
        (f := fun j => f j * (b j - b (j + 1)))
      simpa [Nat.sub_add_cancel hn] using h
    simp only [Nat.succ_sub_one]
    rw [htop, ih, htopR]
    nlinarith

/-! ## 3. 扩散 + Robin 边界精确配平 -/

/-- 论文 `eq:ErrorEquations_T_ek1_kuosan` 的精确配平。

`(Δx/2)·(2/Δx)(A₀ − u₀/R_{t0})·u₀ + Δx Σ_{j=1}^{M-1} δ_x̄(Kδ_xu)_j·u_j
 + (Δx/2)·(2/Δx)(−u_M/R_{tM} − A_{M-1})·u_M
 = −Δx Σ_{j=0}^{M-1} K_j(δ_xu_j)² − u₀²/R_{t0} − u_M²/R_{tM}`，
其中 `A_i = K_i δ_xu_i`。 -/
theorem diffusion_robin_eq {M : ℕ} {dx Rt0 RtM : ℝ} (hM : 2 ≤ M) (hdx : dx ≠ 0)
    (hRt0 : Rt0 ≠ 0) (hRtM : RtM ≠ 0) (K : ℕ → ℝ) (u : Grid) :
    (dx / 2) * ((2 / dx) * (K 0 * dxDiff dx u 0 - u 0 / Rt0)) * u 0
      + dx * (∑ j ∈ Finset.Icc 1 (M - 1),
          divX dx (fun i => K i * dxDiff dx u i) j * u j)
      + (dx / 2) * ((2 / dx) * (-u M / RtM - K (M - 1) * dxDiff dx u (M - 1))) * u M
    = - dx * (∑ j ∈ Finset.range M, K j * (dxDiff dx u j) ^ 2)
      - u 0 ^ 2 / Rt0 - u M ^ 2 / RtM := by
  have hM1 : 1 ≤ M := by omega
  -- 边界半格的 `Δx/2 · 2/Δx` 抵消
  have hb0 : (dx / 2) * ((2 / dx) * (K 0 * dxDiff dx u 0 - u 0 / Rt0)) * u 0
      = (K 0 * dxDiff dx u 0 - u 0 / Rt0) * u 0 := by
    field_simp
  have hbM : (dx / 2) * ((2 / dx) * (-u M / RtM - K (M - 1) * dxDiff dx u (M - 1))) * u M
      = (-u M / RtM - K (M - 1) * dxDiff dx u (M - 1)) * u M := by
    field_simp
  -- `Δx · δ_x̄(A_j) · u_j = (A_j − A_{j−1}) u_j`
  have hA : ∀ j, dx * (divX dx (fun i => K i * dxDiff dx u i) j * u j)
      = ((K j * dxDiff dx u j) - (K (j - 1) * dxDiff dx u (j - 1))) * u j := by
    intro j
    rw [divX]
    field_simp
  have hsum : dx * (∑ j ∈ Finset.Icc 1 (M - 1),
        divX dx (fun i => K i * dxDiff dx u i) j * u j)
      = ∑ j ∈ Finset.Icc 1 (M - 1),
          ((K j * dxDiff dx u j) - (K (j - 1) * dxDiff dx u (j - 1))) * u j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hA j)
  -- 一般分部求和
  have hsp := sum_by_parts (fun i => K i * dxDiff dx u i) u M hM1
  -- `A_j(u_j − u_{j+1}) = −Δx K_j(δ_xu_j)²`
  have hconv : ∀ j, (K j * dxDiff dx u j) * (u j - u (j + 1))
      = - dx * (K j * (dxDiff dx u j) ^ 2) := by
    intro j
    have h := mul_dxDiff dx hdx u j
    have h2 : u j - u (j + 1) = -(dx * dxDiff dx u j) := by
      rw [h]
      ring
    rw [h2]
    ring
  have hR : (∑ j ∈ Finset.range M, (K j * dxDiff dx u j) * (u j - u (j + 1)))
      = - dx * (∑ j ∈ Finset.range M, K j * (dxDiff dx u j) ^ 2) := by
    rw [Finset.sum_congr rfl (fun j _ => hconv j)]
    rw [← Finset.mul_sum]
  -- 把边界项整理成 `A₀u₀ − u₀²/R_{t0}` 的形状
  have hL : (K 0 * dxDiff dx u 0 - u 0 / Rt0) * u 0
        + (∑ j ∈ Finset.Icc 1 (M - 1),
            (K j * dxDiff dx u j - K (j - 1) * dxDiff dx u (j - 1)) * u j)
        + (-u M / RtM - K (M - 1) * dxDiff dx u (M - 1)) * u M
      = (K 0 * dxDiff dx u 0 * u 0
          + (∑ j ∈ Finset.Icc 1 (M - 1),
              (K j * dxDiff dx u j - K (j - 1) * dxDiff dx u (j - 1)) * u j)
          - K (M - 1) * dxDiff dx u (M - 1) * u M)
        - u 0 ^ 2 / Rt0 - u M ^ 2 / RtM := by
    field_simp
    ring
  rw [hb0, hbM, hsum, hL]
  nlinarith [hsp, hR]

end FVM
