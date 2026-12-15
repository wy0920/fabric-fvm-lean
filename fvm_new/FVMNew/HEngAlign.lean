import FVMNew.MainTheorem

/-!
# Stage D2e-8b（对齐）：论文 `eq:H_eng_def` 的宏观部分 ↔ `Henergy`

论文（`JSC261208_NEW.tex` 第 729–735 行）：

`𝓗^{k+1} := (Δx/2) Σ_{j<M} (μ_T K_e (δ_x e)² + μ_C D (δ_x ξ)² + D_w (δ_x ζ)²)
   + μ_{T,0}/(2R_{t0}) (e_0)² + μ_{T,M}/(2R_{t,out}) (e_M)²
   + μ_{C,0}/(2R_{d0}) (ξ_0)² + μ_{C,M}/(2R_{d,out}) (ξ_M)²
   + (d_f/R_f²)‖δ_rη‖²_{x,r}`。

Stage A 的 `Henergy M dx e xi ze aT aC aW bT0 bTM bC0 bCM` 是

`aT·slopeSq e + aC·slopeSq ξ + aW·slopeSq ζ + bT0(e_0)² + bTM(e_M)² + bC0(ξ_0)² + bCM(ξ_M)²`

其中 `slopeSq v = Σ_{j<M} (v_{j+1}−v_j)²/Δx`。因

`(Δx/2)·Σ c (δ_x v_{j+1/2})² = (c/2)·Σ (v_{j+1}−v_j)²/Δx = (c/2)·slopeSq v`，

故 **`Henergy` = `𝓗` 的宏观部分**，对应 `aT := μ_T K_e/2`、`aC := μ_C D/2`、`aW := D_w/2`、
`bT0 := μ_{T,0}/(2R_{t0})` 等（常数系数情形）。径向项 `(d_f/R_f²)‖δ_rη‖²` 不在 `Henergy` 中
（`Henergy` 即论文的 `𝓗_mac`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 论文 `eq:H_eng_def` 的**宏观部分**（常数系数情形）。 -/
def HeqDefMac (M : ℕ) (dx : ℝ) (e xi ze : Grid)
    (cT cC cW bT0 bTM bC0 bCM : ℝ) : ℝ :=
  (dx / 2) * ((∑ j ∈ Finset.range M, cT * ((e (j + 1) - e j) / dx) ^ 2)
      + (∑ j ∈ Finset.range M, cC * ((xi (j + 1) - xi j) / dx) ^ 2)
      + (∑ j ∈ Finset.range M, cW * ((ze (j + 1) - ze j) / dx) ^ 2))
    + bT0 * (e 0) ^ 2 + bTM * (e M) ^ 2 + bC0 * (xi 0) ^ 2 + bCM * (xi M) ^ 2

/-- **对齐**：`HeqDefMac = Henergy`（`aT := cT/2`、`aC := cC/2`、`aW := cW/2`）。 -/
theorem HeqDefMac_eq_Henergy {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (e xi ze : Grid)
    (cT cC cW bT0 bTM bC0 bCM : ℝ) :
    HeqDefMac M dx e xi ze cT cC cW bT0 bTM bC0 bCM
      = Henergy M dx e xi ze (cT / 2) (cC / 2) (cW / 2) bT0 bTM bC0 bCM := by
  unfold HeqDefMac Henergy slopeSq
  have h1 : ∀ (c : ℝ) (v : Grid),
      (dx / 2) * (∑ j ∈ Finset.range M, c * ((v (j + 1) - v j) / dx) ^ 2)
        = (c / 2) * (∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 / dx) := by
    intro c v
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have hT := h1 cT e
  have hC := h1 cC xi
  have hW := h1 cW ze
  rw [mul_add, mul_add, hT, hC, hW]

end FVMNew
