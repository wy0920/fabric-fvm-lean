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
theorem rhs_W_int_split {M N : ℕ} {dx : ℝ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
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

end FVMNew
