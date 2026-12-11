import FVMNew.Model

/-!
# Module E.2：`2×2` 块三对角系数表的逐元恒等式（内部节点）

**符号约定说明**：本工程的 `CoupledSchemeNew` 写的是 `+ diffDiv(K)`（即 `+δ_x̄(Kδ_xT)`），
而 `section_2_3_lean.md` 的 E.2 系数表对应 `−δ_x̄(Kδ_xT)`（其 `P_j` 中 `K` 项带负号）。
两者只差一个整体符号；此处按**本工程的约定**给出，已在 `AUDIT_NEW.md` 记录该差异。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 非保守对流组合的展开：`fluxDiv(a) − v·divX(a) = −A₋/(2Δx)v_{j−1} + (A₋−A₊)/(2Δx)v_j + A₊/(2Δx)v_{j+1}`。 -/
theorem conv_div_expand (dx : ℝ) (hdx : dx ≠ 0) (A' : ℕ → ℝ) (v : Grid) {j : ℕ}
    (hj : 1 ≤ j) :
    fluxDiv dx A' v j - v j * divX dx A' j
      = - A' (j - 1) / (2 * dx) * v (j - 1)
        + (A' (j - 1) - A' j) / (2 * dx) * v j
        + A' j / (2 * dx) * v (j + 1) := by
  have h1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  unfold fluxDiv divX avg
  simp only [h1]
  field_simp
  ring

/-- 扩散算子的展开：`diffDiv(K)v_j = (K_j(v_{j+1}−v_j) − K_{j−1}(v_j−v_{j−1}))/Δx²`。 -/
theorem diffDiv_expand (dx : ℝ) (K : ℕ → ℝ) (v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    diffDiv dx K v j
      = (K j * (v (j + 1) - v j) - K (j - 1) * (v j - v (j - 1))) / dx ^ 2 := by
  have h1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  simp only [diffDiv, divX, dxDiff, h1]
  ring

/-- **E.2（T 行）**：非保守对流 + 扩散的三对角系数（**按 `+diffDiv` 约定**）。 -/
theorem T_row_assembly (dx : ℝ) (hdx : dx ≠ 0) (A' K : ℕ → ℝ) (v : Grid) {j : ℕ}
    (hj : 1 ≤ j) :
    fluxDiv dx A' v j - v j * divX dx A' j + diffDiv dx K v j
      = (- A' (j - 1) / (2 * dx) + K (j - 1) / dx ^ 2) * v (j - 1)
        + ((A' (j - 1) - A' j) / (2 * dx) - (K j + K (j - 1)) / dx ^ 2) * v j
        + (A' j / (2 * dx) + K j / dx ^ 2) * v (j + 1) := by
  rw [conv_div_expand dx hdx A' v hj, diffDiv_expand dx K v hj]
  field_simp
  ring

/-- **E.2（Ca 行）**：非保守对流 + 扩散 + `−divX(D)Δ_x`。
其 D 部分恰为 `D̄_j(v_{j−1}−2v_j+v_{j+1})/Δx²`（`D̄_j=(D_j+D_{j−1})/2`），
即"非散度形式" `D̄_j δ_x²v`。 -/
theorem Ca_row_assembly (dx : ℝ) (hdx : dx ≠ 0) (A' D : ℕ → ℝ) (v : Grid) {j : ℕ}
    (hj : 1 ≤ j) :
    fluxDiv dx A' v j - v j * divX dx A' j + diffDiv dx D v j
        - divX dx D j * DeltaX dx v j
      = (- A' (j - 1) / (2 * dx) + ((D j + D (j - 1)) / 2) / dx ^ 2) * v (j - 1)
        + ((A' (j - 1) - A' j) / (2 * dx) - 2 * (((D j + D (j - 1)) / 2) / dx ^ 2)) * v j
        + (A' j / (2 * dx) + ((D j + D (j - 1)) / 2) / dx ^ 2) * v (j + 1) := by
  rw [conv_div_expand dx hdx A' v hj, diffDiv_expand dx D v hj]
  unfold divX DeltaX
  field_simp
  ring

/-- **E.2（左边界 T 行）**：`−a₊δ_xT + (2/Δx)(K₊δ_xT − (T_0−T_in)/R)` 的三项系数。 -/
theorem T_b0_assembly (dx : ℝ) (hdx : dx ≠ 0) (a K Tin R v0 v1 : ℝ) (hR : R ≠ 0) :
    -a * ((v1 - v0) / dx) + (2 / dx) * (K * ((v1 - v0) / dx) - (v0 - Tin) / R)
      = (-a / dx + 2 * K / dx ^ 2) * v1
        + (a / dx - 2 * K / dx ^ 2 - 2 / (dx * R)) * v0
        + 2 * Tin / (dx * R) := by
  field_simp
  ring

/-- **E.2（右边界 T 行）**：`−a₋δ_xT + (2/Δx)((T_env−T_M)/R̃ − K₋δ_xT)` 的三项系数。 -/
theorem T_bM_assembly (dx : ℝ) (hdx : dx ≠ 0) (a K Tenv R vM vMm : ℝ) (hR : R ≠ 0) :
    -a * ((vM - vMm) / dx) + (2 / dx) * ((Tenv - vM) / R - K * ((vM - vMm) / dx))
      = (a / dx + 2 * K / dx ^ 2) * vMm
        + (-a / dx - 2 * K / dx ^ 2 - 2 / (dx * R)) * vM
        + 2 * Tenv / (dx * R) := by
  field_simp
  ring

/-- **E.2（左边界 W 行）**：`(2/Δx)D_w δ_xW` 的系数。 -/
theorem W_b0_assembly (dx : ℝ) (hdx : dx ≠ 0) (Dw v0 v1 : ℝ) :
    (2 / dx) * Dw * ((v1 - v0) / dx)
      = (-2 * Dw / dx ^ 2) * v0 + (2 * Dw / dx ^ 2) * v1 := by
  field_simp
  ring

/-- **E.2（左边界 Ca 行）**：`−a₊δ_xC_a + (2D₊/Δx)(δ_xC_a − (C_a−C_in)/(D_0R_{d0})) − (Γ_0 + HC_a)` 的系数。 -/
theorem Ca_b0_assembly (dx : ℝ) (hdx : dx ≠ 0) (a Db D Cin Gam0 H R v0 v1 : ℝ) :
    -a * ((v1 - v0) / dx)
        + (2 * Db / dx) * ((v1 - v0) / dx - (1 / D) * ((v0 - Cin) / R))
        - (Gam0 + H * v0)
      = (-a / dx + 2 * Db / dx ^ 2) * v1
        + (a / dx - 2 * Db / dx ^ 2 - 2 * Db / (dx * D * R) - H) * v0
        + (2 * Db * Cin / (dx * D * R) - Gam0) := by
  field_simp
  ring

/-- **E.2（右边界 Ca 行）**：
`−a₋δ_xC_a + (2D₋/Δx)((C_env−C_M)/(D_M R̃) − δ_xC_a) − (Γ_0 + HC_M)` 的系数。 -/
theorem Ca_bM_assembly (dx : ℝ) (hdx : dx ≠ 0) (a Db D Cenv Gam0 H R vM vMm : ℝ) :
    -a * ((vM - vMm) / dx)
        + (2 * Db / dx) * ((1 / D) * ((Cenv - vM) / R) - (vM - vMm) / dx)
        - (Gam0 + H * vM)
      = (-a / dx - 2 * Db / dx ^ 2 - 2 * Db / (dx * D * R) - H) * vM
        + (a / dx + 2 * Db / dx ^ 2) * vMm
        + (2 * Db * Cenv / (dx * D * R) - Gam0) := by
  field_simp
  ring

end FVMNew
