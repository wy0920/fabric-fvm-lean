import FVMNew.TestedEqDtBdry

/-!
# Stage D2e′ 步 2：梯度能的时间步恒等式

用 `sbp_diff2`（取 `u = z^{k+1}`、`v = δ_t z`）后，出现

`Σ_{j<M} K_j (δ_x z^{k+1}_j)(δ_x δ_t z_j) Δx`。

由 `δ_x δ_t = δ_t δ_x`（`dxDiff_dtDiff`）与逐点恒等式

`a(a−b)/Δt = (a²−b²)/(2Δt) + (Δt/2)((a−b)/Δt)²`，

得**梯度能的时间步恒等式**：

`Σ_{j<M} K_j (δ_x z^{k+1}_j)(δ_x δ_t z_j) Δx
   = ((S_{k+1} − S_k)/(2Δt)) + (Δt/2)Σ_{j<M} K_j (δ_x δ_t z_j)² Δx`，

其中 `S_m := Σ_{j<M} K_j (δ_x z^m_j)² Δx`。

含 `−(1/Δt)(𝓗^{k+1}−𝓗^k)` 型的项即由此而来（`𝓗` 的梯度部分），第二项为非负"好项"。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `δ_x` 对时间差商的线性：`δ_x(δ_t z)(j) = (δ_x z^{k+1}(j) − δ_x z^k(j))/Δt`。 -/
theorem dxDiff_dtDiff {dx dt : ℝ} (hdt : dt ≠ 0) (z : ℕ → Grid) (k j : ℕ) :
    dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j
      = (dxDiff dx (z (k + 1)) j - dxDiff dx (z k) j) / dt := by
  unfold dxDiff
  field_simp
  ring

/-- 逐点恒等式 `a(a−b)/Δt = (a²−b²)/(2Δt) + (Δt/2)((a−b)/Δt)²`。 -/
theorem prod_dt_step {a b dt : ℝ} (hdt : dt ≠ 0) :
    a * ((a - b) / dt) = (a ^ 2 - b ^ 2) / (2 * dt) + dt / 2 * ((a - b) / dt) ^ 2 := by
  field_simp
  ring

/-- **梯度能的时间步恒等式**（`S_m := Σ_{j<M} K_j (δ_x z^m_j)² Δx`）。 -/
theorem grad_time_step {M : ℕ} {dx dt : ℝ} (hdt : dt ≠ 0) (K : ℕ → ℝ) (z : ℕ → Grid) (k : ℕ) :
    (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j * dx)
      = ((∑ j ∈ Finset.range M, K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
          - (∑ j ∈ Finset.range M, K j * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M,
            K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx) := by
  have hterm : ∀ j ∈ Finset.range M,
      K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j * dx
      = (K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx
            - K j * (dxDiff dx (z k) j) ^ 2 * dx) / (2 * dt)
        + dt / 2 * (K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx) := by
    intro j _
    rw [dxDiff_dtDiff hdt z k j]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
  · rw [← Finset.mul_sum]

/-- **扩散项的时间步 SBP 恒等式**：把 `sbp_diff2`（`u = z^{k+1}`、`v = δ_t z`）
与 `grad_time_step` 合并：

`Σ_{j∈Ico 1 M} w_j diffDiv dx K (z^{k+1})_j δ_t z_j
   = −((S_{k+1}−S_k)/(2Δt) + (Δt/2)Σ_{j<M} K_j (δ_x δ_t z_j)²Δx)
     − K_0 δ_x z^{k+1}_0 δ_t z_0 + K_{M−1} δ_x z^{k+1}_{M−1} δ_t z_M`。 -/
theorem diffDiv_sum_time_step {M : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (hM : 1 ≤ M) (K : ℕ → ℝ) (z : ℕ → Grid) (k : ℕ) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx K (z (k + 1)) j
        * dtDiff dt z k j)
      = - (((∑ j ∈ Finset.range M, K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, K j * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M,
                K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx))
        - K 0 * dxDiff dx (z (k + 1)) 0 * dtDiff dt z k 0
        + K (M - 1) * dxDiff dx (z (k + 1)) (M - 1) * dtDiff dt z k M := by
  have hs := sbp_diff2 hdx hM K (z (k + 1)) (dtDiff dt z k)
  have hg := grad_time_step (M := M) (dx := dx) hdt K z k
  rw [show (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx K (z (k + 1)) j
        * dtDiff dt z k j)
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * dtDiff dt z k j
          * diffDiv dx K (z (k + 1)) j) by
    apply Finset.sum_congr rfl
    intro j _
    ring]
  have hg' : (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (dtDiff dt z k) j * dx)
      = ((∑ j ∈ Finset.range M, K j * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
            - (∑ j ∈ Finset.range M, K j * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M,
            K j * (dxDiff dx (fun i => (z (k + 1) i - z k i) / dt) j) ^ 2 * dx) := hg
  rw [hs, hg']
/-- **`W_int` 行的主能量步**：`tested_W_int_dt` 的右端用 `diffDiv_sum_time_step` 化开：
扩散项 → `−(1/(2Δt))(S_{k+1}−S_k) − (Δt/2)Σ D_w(δ_x δ_t ζ)² − 两个边界项`；
另外三块（`−divX·Δ`、`gamCEerr`、`RT`）保留为来源和。 -/
theorem tested_W_int_dt_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j)
        * dtDiff dt (sub2 Wex W) k j)
      = - (((∑ j ∈ Finset.range M, co.Dw k j
                * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.Dw k j
                * (dxDiff dx (sub2 Wex W k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M,
                co.Dw k j * (dxDiff dx (fun i => (sub2 Wex W (k + 1) i - sub2 Wex W k i) / dt) j) ^ 2 * dx))
        - co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0 * dtDiff dt (sub2 Wex W) k 0
        + co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1) * dtDiff dt (sub2 Wex W) k M
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
            * dtDiff dt (sub2 Wex W) k j)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
            * dtDiff dt (sub2 Wex W) k j)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j * dtDiff dt (sub2 Wex W) k j) := by
  have htest := tested_W_int_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  rw [htest]
  have hsplit : (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j)
        * dtDiff dt (sub2 Wex W) k j)
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j)
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
            * dtDiff dt (sub2 Wex W) k j)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
            * dtDiff dt (sub2 Wex W) k j)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j * dtDiff dt (sub2 Wex W) k j) := by
    have hterm : ∀ j ∈ Finset.Ico 1 M,
        wMac M dx j
          * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            + gamCEerr co k j Tex T Caex Ca + RT j)
          * dtDiff dt (sub2 Wex W) k j
        = wMac M dx j * diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j
          - wMac M dx j
            * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
            * dtDiff dt (sub2 Wex W) k j
          + wMac M dx j * gamCEerr co k j Tex T Caex Ca * dtDiff dt (sub2 Wex W) k j
          + wMac M dx j * RT j * dtDiff dt (sub2 Wex W) k j := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  rw [diffDiv_sum_time_step hdx.ne' hdt.ne' hM (fun i => co.Dw k i) (sub2 Wex W) k]
/-- **`T_int` 行的主能量步（到 `sbp_diff2` 为止）**：
`tested_T_int_dt` 的右端拆成扩散（用 `sbp_diff2`、测试函数 `μ_T δ_t e`）、对流、
相变与 `RT` 四块。扩散项 = `−Σ_{j<M} K_e,j (δ_x e^{k+1}_j)(δ_x(μ_T δ_t e)_j)Δx − 两个边界项`。 -/
theorem tested_T_int_dt_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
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
      = - (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
            * dxDiff dx (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j * dx)
        - co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        + co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
              + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j)
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
                + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
              + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
                  - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
                  + (1 - co.eps k j) * nc.kappa k j
                      * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j)))
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)) := by
  have htest := tested_T_int_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  rw [htest]
  -- 拆和：扩散 / 对流 / 相变 / RT
  have hsplit : ∀ j ∈ Finset.Ico 1 M,
      wMac M dx j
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
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      = wMac M dx j * diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        + wMac M dx j
          * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
            + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j)
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        + wMac M dx j
          * (co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
              + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
            + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
                - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
                + (1 - co.eps k j) * nc.kappa k j
                    * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j)))
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        + wMac M dx j * RT j * (muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
    intro j _
    ring
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib]
  -- 扩散项用 `sbp_diff2`（先把 `w * diffDiv * (μδt)` 交换为 `w * (μδt) * diffDiv`）
  have hs := sbp_diff2 hdx.ne' hM (fun i => co.Ke k i) (sub2 Tex T (k + 1))
    (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i)
  rw [show (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
        * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)
          * diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j) by
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [hs]
/-- **`Ca_int` 行的主能量步（到 `sbp_diff2` 为止）**：扩散项
`−Σ_{j<M} D_half,j (δ_x ξ^{k+1}_j)(δ_x(μ_C δ_t ξ)_j)Δx − 两个边界项`，其余拆成来源和。 -/
theorem tested_Ca_int_dt_step {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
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
      = - (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * dxDiff dx (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j * dx)
        - co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        + co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
              + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamSerr p nc co k j Tex T Caex Ca
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)) := by
  have htest := tested_Ca_int_dt (M := M) (dx := dx) (dt := dt) (k := k) (nc := nc) h
  rw [htest]
  have hsplit : ∀ j ∈ Finset.Ico 1 M,
      wMac M dx j
        * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
          + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
          + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
          - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
          - gamCEerr co k j Tex T Caex Ca
          - gamSerr p nc co k j Tex T Caex Ca
          + RT j)
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      = wMac M dx j * diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + wMac M dx j
          * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
            + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j)
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        - wMac M dx j
          * (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j)
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        - wMac M dx j * gamCEerr co k j Tex T Caex Ca
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        - wMac M dx j * gamSerr p nc co k j Tex T Caex Ca
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + wMac M dx j * RT j * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
    intro j _
    ring
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs := sbp_diff2 hdx.ne' hM (fun i => co.D_half k i) (sub2 Caex Ca (k + 1))
    (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i)
  rw [show (∑ j ∈ Finset.Ico 1 M, wMac M dx j
        * diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
        * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
          * diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j) by
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [hs]
/-! ## 离散 Leibniz 公式（乘积求导） -/

/-- 离散 Leibniz（左端点形式）：`δ_x(μz)_{j+1/2} = μ_{j+1}δ_x z_{j+1/2} + z_j δ_x μ_{j+1/2}`。 -/
theorem dxDiff_mul_left {dx : ℝ} (hdx : dx ≠ 0) (μ z : Grid) (j : ℕ) :
    dxDiff dx (fun i => μ i * z i) j
      = μ (j + 1) * dxDiff dx z j + z j * dxDiff dx μ j := by
  unfold dxDiff
  field_simp
  ring

/-- 离散 Leibniz（右端点形式）：`δ_x(μz)_{j+1/2} = μ_j δ_x z_{j+1/2} + z_{j+1} δ_x μ_{j+1/2}`。 -/
theorem dxDiff_mul_right {dx : ℝ} (hdx : dx ≠ 0) (μ z : Grid) (j : ℕ) :
    dxDiff dx (fun i => μ i * z i) j
      = μ j * dxDiff dx z j + z (j + 1) * dxDiff dx μ j := by
  unfold dxDiff
  field_simp
  ring

/-- 离散 Leibniz（中点形式）：
`δ_x(μz)_{j+1/2} = μ̄_{j+1/2} δ_x z_{j+1/2} + z̄_{j+1/2} δ_x μ_{j+1/2}`，
其中 `μ̄ = (μ_j+μ_{j+1})/2`、`z̄ = (z_j+z_{j+1})/2`
（对应 tex 第 349 行 `μ_{T,j+1/2}^k = (μ_{T,j}^k+μ_{T,j+1}^k)/2`）。 -/
theorem dxDiff_mul_mid {dx : ℝ} (hdx : dx ≠ 0) (μ z : Grid) (j : ℕ) :
    dxDiff dx (fun i => μ i * z i) j
      = ((μ j + μ (j + 1)) / 2) * dxDiff dx z j
        + ((z j + z (j + 1)) / 2) * dxDiff dx μ j := by
  unfold dxDiff
  field_simp
  ring

/-- **`T/Ca` 型扩散和的 Leibniz 展开**：把 `dxDiff_mul_mid`（中点形式）代入
`Σ_{j<M} K_j (δ_x z^{k+1})(δ_x(μ δ_t z)) Δx`
`  = Σ_{j<M} K_j μ̄_j (δ_x z^{k+1})(δ_x δ_t z) Δx
    + Σ_{j<M} K_j (δ_x z^{k+1}) ((δ_t z)_j+(δ_t z)_{j+1})/2 (δ_x μ) Δx`，
`μ̄_j := (μ_j + μ_{j+1})/2`。第二项即"权变余项"。 -/
theorem diffDiv_leibniz {M : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0)
    (K : ℕ → ℝ) (μ : Grid) (z : ℕ → Grid) (k : ℕ) :
    (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => μ i * dtDiff dt z k i) j * dx)
      = (∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2) * dxDiff dx (z (k + 1)) j
            * dxDiff dx (dtDiff dt z k) j * dx)
        + (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
            * ((dtDiff dt z k j + dtDiff dt z k (j + 1)) / 2) * dxDiff dx μ j * dx) := by
  have hterm : ∀ j ∈ Finset.range M,
      K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => μ i * dtDiff dt z k i) j * dx
      = K j * ((μ j + μ (j + 1)) / 2) * dxDiff dx (z (k + 1)) j
          * dxDiff dx (dtDiff dt z k) j * dx
        + K j * dxDiff dx (z (k + 1)) j
          * ((dtDiff dt z k j + dtDiff dt z k (j + 1)) / 2) * dxDiff dx μ j * dx := by
    intro j _
    rw [dxDiff_mul_mid hdx μ (dtDiff dt z k) j]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib]

/-- **`T/Ca` 型扩散和的完整展开**（Leibniz + 时间步恒等式）：
`Σ_{j<M} K_j (δ_x z^{k+1})(δ_x(μ δ_t z)) Δx`
`  = ((S_{k+1} − S_k)/(2Δt)) + (Δt/2) Σ_{j<M} K_j μ̄_j (δ_x δ_t z_j)² Δx + 权变余项`，
`S_m := Σ_{j<M} K_j μ̄_j (δ_x z^m_j)²Δx`。 -/
theorem diffDiv_time_leibniz {M : ℕ} {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (K : ℕ → ℝ) (μ : Grid) (z : ℕ → Grid) (k : ℕ) :
    (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
        * dxDiff dx (fun i => μ i * dtDiff dt z k i) j * dx)
      = ((∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
              * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
          - (∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
              * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
              * (dxDiff dx (dtDiff dt z k) j) ^ 2 * dx)
        + (∑ j ∈ Finset.range M, K j * dxDiff dx (z (k + 1)) j
            * ((dtDiff dt z k j + dtDiff dt z k (j + 1)) / 2) * dxDiff dx μ j * dx) := by
  rw [diffDiv_leibniz hdx K μ z k]
  have hg := grad_time_step (M := M) (dx := dx) hdt
    (fun j => K j * ((μ j + μ (j + 1)) / 2)) z k
  have hg' : (∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
        * dxDiff dx (z (k + 1)) j * dxDiff dx (dtDiff dt z k) j * dx)
      = ((∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
              * (dxDiff dx (z (k + 1)) j) ^ 2 * dx)
          - (∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
              * (dxDiff dx (z k) j) ^ 2 * dx)) / (2 * dt)
        + dt / 2 * (∑ j ∈ Finset.range M, K j * ((μ j + μ (j + 1)) / 2)
              * (dxDiff dx (dtDiff dt z k) j) ^ 2 * dx) := hg
  rw [hg']

/-- **`T_int` 行的能量步（含 Leibniz + 时间步恒等式）**：
把 `diffDiv_time_leibniz` 代入 `tested_T_int_dt_step` 的扩散项，得
`扩散 = −((S_{k+1}−S_k)/(2Δt)) − (Δt/2)Σ K_e μ̄_T (δ_x δ_t e)² − 权变余项 − 两个边界项`，
`S_m := Σ_{j<M} K_e,j μ̄_{T,j+1/2} (δ_x e^m_j)² Δx`。 -/
theorem tested_T_int_dt_step2 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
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
      = - (((∑ j ∈ Finset.range M, co.Ke k j
                * ((muT co nc k j + muT co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.Ke k j
                * ((muT co nc k j + muT co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Tex T k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M, co.Ke k j
                * ((muT co nc k j + muT co nc k (j + 1)) / 2)
                * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
            + (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
                * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
                * dxDiff dx (muT co nc k) j * dx))
        - co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            * (muT co nc k 0 * dtDiff dt (sub2 Tex T) k 0)
        + co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
            * (muT co nc k M * dtDiff dt (sub2 Tex T) k M)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (sub2 Tex T (k + 1)) j
              + sub2 Tex T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j)
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (co.lam k j * (co.dTGam k j * (sub2 Tex T (k + 1) j - sub2 Tex T k j)
                + co.H k j * (sub2 Caex Ca (k + 1) j - sub2 Caex Ca k j))
              + co.lam k j * (sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * sub2 Caex Ca (k + 1) j
                  - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * sub2 Tex T (k + 1) j
                  + (1 - co.eps k j) * nc.kappa k j
                      * (-(nc.aCa k j) * sub2 Caex Ca k j + nc.aT k j * sub2 Tex T k j)))
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
            * (muT co nc k j * dtDiff dt (sub2 Tex T) k j)) := by
  have hstep := tested_T_int_dt_step (M := M) (dx := dx) (dt := dt) (k := k) hdx hdt hM h
  rw [hstep]
  rw [diffDiv_time_leibniz hdx.ne' hdt.ne' (fun j => co.Ke k j) (muT co nc k) (sub2 Tex T) k]

/-- **`Ca_int` 行的能量步（含 Leibniz + 时间步恒等式）**。 -/
theorem tested_Ca_int_dt_step2 {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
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
      = - (((∑ j ∈ Finset.range M, co.D_half k j
                * ((muC co nc k j + muC co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2 * dx)
              - (∑ j ∈ Finset.range M, co.D_half k j
                * ((muC co nc k j + muC co nc k (j + 1)) / 2)
                * (dxDiff dx (sub2 Caex Ca k) j) ^ 2 * dx)) / (2 * dt)
            + dt / 2 * (∑ j ∈ Finset.range M, co.D_half k j
                * ((muC co nc k j + muC co nc k (j + 1)) / 2)
                * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
            + (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
                * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
                * dxDiff dx (muC co nc k) j * dx))
        - co.D_half k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * (muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0)
        + co.D_half k (M - 1) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * (muC co nc k M * dtDiff dt (sub2 Caex Ca) k M)
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
              + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j
            * (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j)
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamCEerr co k j Tex T Caex Ca
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        - (∑ j ∈ Finset.Ico 1 M, wMac M dx j * gamSerr p nc co k j Tex T Caex Ca
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * RT j
            * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)) := by
  have hstep := tested_Ca_int_dt_step (M := M) (dx := dx) (dt := dt) (k := k) hdx hdt hM h
  rw [hstep]
  rw [diffDiv_time_leibniz hdx.ne' hdt.ne' (fun j => co.D_half k j) (muC co nc k)
    (sub2 Caex Ca) k]

end FVMNew