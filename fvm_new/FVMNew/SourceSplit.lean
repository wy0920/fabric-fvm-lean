import FVMNew.LedgerCombine

/-!
# Stage D2e-7：能量步右端的来源项命名（模板：`W_int` 行）

把 `energy_step_W_int` 的右端按来源拆成四项：

* `Jdiff`：守恒扩散项 `Σ w_j z_j diffDiv_j`；
* `Jconv`：非散度对流项 `Σ w_j z_j divX_j Δ_x z_j`；
* `Jphase`：相变/吸湿切线项 `Σ w_j z_j gamCEerr_j`；
* `Jtrunc`：截断余项 `Σ w_j z_j RT_j`。

右端 `= Jdiff − Jconv + Jphase + Jtrunc`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 守恒扩散来源项 `Σ_{j∈Ico 1 M} w_j z_j diffDiv dx K z j`。 -/
def Jdiff (M : ℕ) (dx : ℝ) (K : ℕ → ℝ) (z : Grid) : ℝ :=
  ∑ j ∈ Finset.Ico 1 M, wMac M dx j * z j * diffDiv dx K z j

/-- 非散度对流来源项 `Σ_{j∈Ico 1 M} w_j z_j divX_j Δ_x z_j`（在能量步右端带负号）。 -/
def Jconv (M : ℕ) (dx : ℝ) (K : ℕ → ℝ) (z : Grid) : ℝ :=
  ∑ j ∈ Finset.Ico 1 M, wMac M dx j * z j * (divX dx K j * DeltaX dx z j)

/-- 任意节点项 `g_j` 的来源和 `Σ_{j∈Ico 1 M} w_j z_j g_j`（用于 `Jphase`、`Jtrunc`）。 -/
def Jsum (M : ℕ) (dx : ℝ) (g : ℕ → ℝ) (z : Grid) : ℝ :=
  ∑ j ∈ Finset.Ico 1 M, wMac M dx j * z j * g j

/-- **`W_int` 能量步右端的四项分解**。 -/
theorem rhs_W_int_split {M N : ℕ} {dx : ℝ} {co : DiscCoeffs M N}
    {T Ca Tex Caex Wex W : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ} :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
        * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca
          + RT j))
      = Jdiff M dx (fun i => co.Dw k i) (sub2 Wex W (k + 1))
        - Jconv M dx (fun i => co.Dw k i) (sub2 Wex W (k + 1))
        + Jsum M dx (fun j => gamCEerr co k j Tex T Caex Ca) (sub2 Wex W (k + 1))
        + Jsum M dx RT (sub2 Wex W (k + 1)) := by
  unfold Jdiff Jconv Jsum
  have hterm : ∀ j ∈ Finset.Ico 1 M,
      wMac M dx j * sub2 Wex W (k + 1) j
        * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca
          + RT j)
      = wMac M dx j * sub2 Wex W (k + 1) j
          * diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
        - wMac M dx j * sub2 Wex W (k + 1) j
          * (divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j)
        + wMac M dx j * sub2 Wex W (k + 1) j * gamCEerr co k j Tex T Caex Ca
        + wMac M dx j * sub2 Wex W (k + 1) j * RT j := by
    intro j _
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- `Jdiff` 的 SBP 形式（`diffDiv_Ico_sum` 改写）。 -/
theorem Jdiff_eq {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (hM : 1 ≤ M) (K : ℕ → ℝ) (z : Grid) :
    Jdiff M dx K z
      = - (∑ j ∈ Finset.range M, K j * (dxDiff dx z j) ^ 2 * dx)
        - K 0 * dxDiff dx z 0 * z 0
        + K (M - 1) * dxDiff dx z (M - 1) * z M :=
  diffDiv_Ico_sum hdx hM K z

/-- **`W_int` 能量步的综合形式**：时间能量增量 ≤ −梯度能 − 边界项 − `Jconv` + `Jphase` + `Jtrunc`。 -/
theorem energy_step_W_int_rhs {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ} {e0 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hrho : 0 < p.rho) (he0 : e0 < 1) (hM : 1 ≤ M)
    (hε : ∀ j, 1 ≤ j → j ≤ M - 1 → co.eps k j = e0)
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j) :
    p.rho * (1 - e0)
        * ((WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / (2 * dt))
      ≤ - (∑ j ∈ Finset.range M, co.Dw k j * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 * dx)
        - co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0 * sub2 Wex W (k + 1) 0
        + co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1) * sub2 Wex W (k + 1) M
        - Jconv M dx (fun i => co.Dw k i) (sub2 Wex W (k + 1))
        + Jsum M dx (fun j => gamCEerr co k j Tex T Caex Ca) (sub2 Wex W (k + 1))
        + Jsum M dx RT (sub2 Wex W (k + 1)) := by
  have hstep := energy_step_W_int (M := M) (dt := dt) (k := k) (e0 := e0) (nc := nc)
    hdx hdt hrho he0 hε h
  rw [rhs_W_int_split, Jdiff_eq hdx.ne' hM (fun i => co.Dw k i) (sub2 Wex W (k + 1))] at hstep
  exact hstep
end FVMNew
