import FVMNew.SourceSplit
import FVMNew.MuCoeff

/-!
# Stage D2e′：论文 master tested inequality 的部件（`δ_t` 测试）

论文（`JSC261208_NEW.tex` 第 748–757 行）用 `μ_T^k δ_t e^{k+1/2}`、`μ_C^k δ_t ξ^{k+1/2}`、
`δ_t ζ^{k+1/2}`、`δ_t η^{k+1/2}` 测试误差方程，得 master tested inequality。
这里先做两个必要部件：

1. **双线性 SBP** `sbp_diff2`：测试函数 `v` 与扩散算子作用的 `u` 不同；
2. **`W_int` 行的 `δ_t` 测试方程** `tested_W_int_dt`。

（此前 `DiffSBP.lean` 的 `sbp_diff` 是 `u = v` 的特殊情形。）
-/

noncomputable section

open FVM

namespace FVMNew

/-- **双线性 SBP（守恒扩散）**：
`Σ_{j∈Ico 1 M} w_j v_j diffDiv dx K u j
   = −Σ_{j<M} K_j (δ_x u)(δ_x v) Δx − K₀ δ_x u₀ v₀ + K_{M−1} δ_x u_{M−1} v_M`。 -/
theorem sbp_diff2 {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (hM : 1 ≤ M) (K : ℕ → ℝ)
    (u v : Grid) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * v j * diffDiv dx K u j)
      = - (∑ j ∈ Finset.range M, K j * dxDiff dx u j * dxDiff dx v j * dx)
        - K 0 * dxDiff dx u 0 * v 0
        + K (M - 1) * dxDiff dx u (M - 1) * v M := by
  have h := sbp_macro (v := fun j => K j * dxDiff dx u j) (z := v) hM
  have hw : ∀ j ∈ Finset.Ico 1 M, wMac M dx j = dx := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact wMac_eq (M := M) (dx := dx) hj.1 (by omega)
  have h1 : (∑ j ∈ Finset.Ico 1 M, wMac M dx j * v j * diffDiv dx K u j)
      = dx * (∑ j ∈ Finset.Ico 1 M, v j * diffDiv dx K u j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hw j hj]
    ring
  have hmid : (∑ j ∈ Finset.range (M - 1),
        (K (j + 1) * dxDiff dx u (j + 1) - K j * dxDiff dx u j) * v (j + 1))
      = dx * (∑ j ∈ Finset.range (M - 1), v (j + 1) * diffDiv dx K u (j + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold diffDiv divX
    have h1' : j + 1 - 1 = j := by omega
    field_simp
    rw [h1']
    ring
  have hR : (∑ j ∈ Finset.range M, K j * dxDiff dx u j * (v (j + 1) - v j))
      = (∑ j ∈ Finset.range M, K j * dxDiff dx u j * dxDiff dx v j * dx) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold dxDiff
    field_simp
  rw [hmid, hR] at h
  rw [h1, sum_Ico_eq_range_succ hM (fun j => v j * diffDiv dx K u j)]
  linarith [h]

/-- **`W_int` 行的 `δ_t` 测试方程**：乘 `w_j δ_t ζ_j`（而非 `w_j ζ^{k+1}_j`）并求和。 -/
theorem tested_W_int_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
        * dtDiff dt (sub2 Wex W) k j)
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            + gamCEerr co k j Tex T Caex Ca + RT j)
          * dtDiff dt (sub2 Wex W) k j := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 (by omega)]

/-- **`T_int` 行的 `δ_t` 测试方程**（测试函数 `μ_T δ_t e`）。 -/
theorem tested_T_int_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      co.Cv k j * dtDiff dt (sub2 Tex T) k j
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
          + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
          + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
          + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
              + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
          + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
              - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
              + (1 - co.eps k j) * nc.kappa k j
                  * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j))
          + RT j) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (co.Cv k j * dtDiff dt (sub2 Tex T) k j)
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
            + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
            + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
            + co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
                + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
            + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
                - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
                + (1 - co.eps k j) * nc.kappa k j
                    * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j))
            + RT j)
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 (by omega)]

/-- **`Ca_int` 行的 `δ_t` 测试方程**（测试函数 `μ_C δ_t ξ`）。 -/
theorem tested_Ca_int_dt {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      co.eps k j * dtDiff dt (sub2 Caex Ca) k j
        = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
          + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
          - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          - gamCEerr co k j Tex T Caex Ca
          - gamSerr p nc co k j Tex T Caex Ca
          + RT j) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (co.eps k j * dtDiff dt (sub2 Caex Ca) k j)
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
            + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
            + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
            - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            - gamCEerr co k j Tex T Caex Ca
            - gamSerr p nc co k j Tex T Caex Ca
            + RT j)
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 (by omega)]
end FVMNew
