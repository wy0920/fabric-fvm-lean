import FVM.Model.Params
import FVM.Discrete.SBPRadial

/-!
# 纤维内径向格式（`eq:FVM_1d_Cf`）

未知量是归一化结合水 `C_f^{*'}`，径向节点 `r_i = iΔr`，`0 ≤ i ≤ M_r`：

* 内部（`1 ≤ i ≤ M_r−1`）：`δ_t C^{k+1/2}_i = (d_f/r_i)δ_r̄(rδ_rC^{k+1})_i = radLap d_f Δr C^{k+1} i`；
* 中心（`i=0`，对称）：`δ_t C^{k+1/2}_0 = (4d_f/Δr)δ_rC^{k+1}_0 = radOp0 d_f Δr C^{k+1}`；
* 表面（`i=M_r`，Dirichlet 归一化）：`C^{k+1}_{M_r} = 1`；
* 初值：`C^0_i = 0`。

`C_f^* = (2/R_f²)∫_0^{R_f} C^{*'} r dr`，离散用梯形权重 `radAvgW`。
-/

noncomputable section

namespace FVM

/-- 梯形权重（`∫_0^{R_f} f dr`：两端 `Δr/2`，内部 `Δr`）。 -/
def radAvgW (Mr : ℕ) (dr : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then dr / 2 else if i = Mr then dr / 2 else dr

theorem radAvgW_nonneg {Mr : ℕ} {dr : ℝ} (hdr : 0 ≤ dr) (i : ℕ) : 0 ≤ radAvgW Mr dr i := by
  unfold radAvgW
  split
  · linarith
  · split
    · linarith
    · exact hdr

theorem radAvgW_eq {Mr : ℕ} {dr : ℝ} {i : ℕ} (hi0 : i ≠ 0) (hiM : i ≠ Mr) :
    radAvgW Mr dr i = dr := by
  unfold radAvgW
  simp [hi0, hiM]

theorem radAvgW_zero {Mr : ℕ} {dr : ℝ} : radAvgW Mr dr 0 = dr / 2 := by
  unfold radAvgW
  simp

theorem radAvgW_last {Mr : ℕ} {dr : ℝ} : radAvgW Mr dr Mr = dr / 2 := by
  unfold radAvgW
  by_cases h : Mr = 0
  · subst h
    simp
  · simp [h]

/-- 离散径向平均 `C_f^* = (2/R_f²)Σ w_i r_i C_i`。 -/
def radialAverage (Mr : ℕ) (Rf dr : ℝ) (v : Grid) : ℝ :=
  (2 / Rf ^ 2) * ∑ i ∈ Finset.range (Mr + 1), radAvgW Mr dr i * ((i : ℝ) * dr) * v i

/-- **径向格式**（`eq:FVM_1d_Cf` + `eq:FVM_1d_Cf_0_Mr` + `eq:IC_Cf`）。 -/
structure RadialScheme (p : Params) (Mr : ℕ) (dr dt : ℝ) (C : ℕ → ℕ → ℝ) : Prop where
  interior : ∀ k i, 1 ≤ i → i ≤ Mr - 1 →
    (C (k + 1) i - C k i) / dt = radLap p.df dr (C (k + 1)) i
  center : ∀ k, (C (k + 1) 0 - C k 0) / dt = radOp0 p.df dr (C (k + 1))
  surface : ∀ k, C (k + 1) Mr = 1
  initial : ∀ i, i ≤ Mr → C 0 i = 0

/-- `C_f^{*,k} = 径向平均 C^{*,k}`。 -/
def CfStar (p : Params) (Mr : ℕ) (dr : ℝ) (C : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  radialAverage Mr p.Rf dr (C k)

/-- 零场的径向平均为零。 -/
theorem radialAverage_zero (Mr : ℕ) (Rf dr : ℝ) :
    radialAverage Mr Rf dr (fun _ => 0) = 0 := by
  unfold radialAverage
  simp

end FVM
