import FVMNew.ErrorEq3

/-!
# Stage C4：径向误差方程（`Cf`）

径向格式（`FVM.Model.RadialScheme`）：

* 内部：`(C^{k+1}_i − C^k_i)/Δt = radLap d_f Δr C^{k+1} i`；
* 中心（`i = 0`）：`(C^{k+1}_0 − C^k_0)/Δt = radOp0 d_f Δr C^{k+1}`；
* 表面（`i = M_r`）：`C^{k+1}_{M_r} = 1`；
* 初值：`C^0_i = 0`。

本文件：`radLap`/`radOp0` 的线性性；内部、中心、表面三条误差方程；零初值。
-/

noncomputable section

open FVM

namespace FVMNew

/-! ## 线性性 -/

theorem radLap_sub (df dr : ℝ) (v w : Grid) (i : ℕ) :
    radLap df dr (fun j => v j - w j) i = radLap df dr v i - radLap df dr w i := by
  unfold radLap radOp0 radDiv radDiff
  split_ifs <;> ring

theorem radOp0_sub (df dr : ℝ) (v w : Grid) :
    radOp0 df dr (fun j => v j - w j) = radOp0 df dr v - radOp0 df dr w := by
  unfold radOp0 radDiff
  ring

/-! ## 误差方程 -/

/-- **Stage C4：径向内部误差方程**（`1 ≤ i ≤ M_r−1`）。 -/
theorem error_eq_radial_interior {p : Params} {Mr : ℕ} {dr dt : ℝ}
    {C Cex : ℕ → ℕ → ℝ} {k i : ℕ} {RT : ℝ}
    (hsch : (C (k + 1) i - C k i) / dt = radLap p.df dr (C (k + 1)) i)
    (hres : (Cex (k + 1) i - Cex k i) / dt = radLap p.df dr (Cex (k + 1)) i + RT) :
    (sub2 Cex C (k + 1) i - sub2 Cex C k i) / dt
      = radLap p.df dr (sub2 Cex C (k + 1)) i + RT := by
  have h1 : (Cex (k + 1) i - Cex k i) / dt - (C (k + 1) i - C k i) / dt
      = radLap p.df dr (Cex (k + 1)) i - radLap p.df dr (C (k + 1)) i + RT := by
    linarith [hsch, hres]
  have h2 : (sub2 Cex C (k + 1) i - sub2 Cex C k i) / dt
      = (Cex (k + 1) i - Cex k i) / dt - (C (k + 1) i - C k i) / dt := by
    unfold sub2
    ring
  rw [h2, h1]
  rw [← radLap_sub]
  rfl

/-- **Stage C4：径向中心误差方程**（`i = 0`）。 -/
theorem error_eq_radial_center {p : Params} {Mr : ℕ} {dr dt : ℝ}
    {C Cex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℝ}
    (hsch : (C (k + 1) 0 - C k 0) / dt = radOp0 p.df dr (C (k + 1)))
    (hres : (Cex (k + 1) 0 - Cex k 0) / dt = radOp0 p.df dr (Cex (k + 1)) + RT) :
    (sub2 Cex C (k + 1) 0 - sub2 Cex C k 0) / dt
      = radOp0 p.df dr (sub2 Cex C (k + 1)) + RT := by
  have h1 : (Cex (k + 1) 0 - Cex k 0) / dt - (C (k + 1) 0 - C k 0) / dt
      = radOp0 p.df dr (Cex (k + 1)) - radOp0 p.df dr (C (k + 1)) + RT := by
    linarith [hsch, hres]
  have h2 : (sub2 Cex C (k + 1) 0 - sub2 Cex C k 0) / dt
      = (Cex (k + 1) 0 - Cex k 0) / dt - (C (k + 1) 0 - C k 0) / dt := by
    unfold sub2
    ring
  rw [h2, h1]
  rw [← radOp0_sub]
  rfl

/-- **Stage C4：径向表面条件**：两边都取 `C_{M_r} = 1` ⟹ 误差为 `0`。 -/
theorem error_eq_radial_surface {C Cex : ℕ → ℕ → ℝ} {k Mr : ℕ}
    (hsch : C (k + 1) Mr = 1) (hres : Cex (k + 1) Mr = 1) :
    sub2 Cex C (k + 1) Mr = 0 := by
  unfold sub2
  rw [hsch, hres]
  ring

/-- **Stage C4：零初值** ⟹ 误差初值为 `0`。 -/
theorem error_eq_radial_init {C Cex : ℕ → ℕ → ℝ} {i : ℕ}
    (hsch : C 0 i = 0) (hres : Cex 0 i = 0) :
    sub2 Cex C 0 i = 0 := by
  unfold sub2
  rw [hsch, hres]
  ring

end FVMNew
