import FVM.Model.CoupledScheme
import FVM.Model.RadialScheme
import FVM.Discrete.Norms

/-!
# 截断误差（`R̂₁–R̂₄`）与 `c₁–c₄` 界

论文（261008 `eq:wucha_R1`–`eq:wucha_R4`）：

* 内部：`|R̂_{m,j}^k| ≤ c_m(Δx²+Δt)`，`m=1,2,3`，`1≤j≤M−1`；
* 边界：`|R̂_{m,j}^k| ≤ c_m(Δx+Δt)`，`j=0,M`（半格只有一阶）；
* 径向：`|R̂_{4,i}^k| ≤ c_4(Δr²+Δt)`，`0≤i≤M_r`。

**这些界在论文中没有证明**（没有给 Taylor 展开），是显式缺口 **G4**。
本文件把它们作为**假设**收进 `Truncation` 结构，并给出由逐点界推出
`l2In` 界的引理（Phase 6 的汇总估计用）。
-/

noncomputable section

namespace FVM

/-- 截断误差及其界（论文假设，缺口 G4）。 -/
structure Truncation (p : Params) (M N Mr : ℕ) (dx dt dr : ℝ) where
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c1_nonneg : 0 ≤ c1
  c2_nonneg : 0 ≤ c2
  c3_nonneg : 0 ≤ c3
  c4_nonneg : 0 ≤ c4
  /-- 温度方程的截断误差。 -/
  R1 : ℕ → ℕ → ℝ
  /-- 水蒸气方程的截断误差。 -/
  R2 : ℕ → ℕ → ℝ
  /-- 自由液态水方程的截断误差。 -/
  R3 : ℕ → ℕ → ℝ
  /-- 径向方程的截断误差。 -/
  R4 : ℕ → ℕ → ℝ
  R1_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 → |R1 k j| ≤ c1 * (dx ^ 2 + dt)
  R1_b0 : ∀ k, k < N → |R1 k 0| ≤ c1 * (dx + dt)
  R1_bM : ∀ k, k < N → |R1 k M| ≤ c1 * (dx + dt)
  R2_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 → |R2 k j| ≤ c2 * (dx ^ 2 + dt)
  R2_b0 : ∀ k, k < N → |R2 k 0| ≤ c2 * (dx + dt)
  R2_bM : ∀ k, k < N → |R2 k M| ≤ c2 * (dx + dt)
  R3_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 → |R3 k j| ≤ c3 * (dx ^ 2 + dt)
  R3_b0 : ∀ k, k < N → |R3 k 0| ≤ c3 * (dx + dt)
  R3_bM : ∀ k, k < N → |R3 k M| ≤ c3 * (dx + dt)
  R4_all : ∀ k i, k < N → i ≤ Mr → |R4 k i| ≤ c4 * (dr ^ 2 + dt)

/-- 内部逐点界 ⇒ `l2In` 界：`‖v‖_in ≤ √(MΔx)·C`。 -/
theorem l2In_le_of_pointwise {M : ℕ} {dx C : ℝ} (hdx : 0 ≤ dx) (hM : 1 ≤ M)
    {v : Grid} (hv : ∀ j, 1 ≤ j → j ≤ M - 1 → |v j| ≤ C) (hC : 0 ≤ C) :
    l2In M dx v ≤ Real.sqrt ((M : ℝ) * dx) * C := by
  have hterm : ∀ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2 ≤ C ^ 2 := by
    intro j hj
    have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h2 : j ≤ M - 1 := (Finset.mem_Icc.mp hj).2
    have habs : |v j| ≤ C := hv j h1 h2
    have hsq : (v j) ^ 2 = |v j| ^ 2 := (sq_abs (v j)).symm
    rw [hsq]
    exact pow_le_pow_left₀ (abs_nonneg (v j)) habs 2
  have hsum : (∑ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2) ≤ ((M - 1 : ℕ) : ℝ) * C ^ 2 := by
    calc (∑ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2)
        ≤ ∑ _j ∈ Finset.Icc 1 (M - 1), C ^ 2 := Finset.sum_le_sum hterm
      _ = ((M - 1 : ℕ) : ℝ) * C ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp
  have hcard : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
    have : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM]
      norm_num
    linarith
  have hXX : dx * (∑ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2) ≤ ((M : ℝ) * dx) * C ^ 2 := by
    calc dx * (∑ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2)
        ≤ dx * (((M - 1 : ℕ) : ℝ) * C ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hdx
      _ ≤ dx * ((M : ℝ) * C ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hdx
          nlinarith [hcard, sq_nonneg C]
      _ = ((M : ℝ) * dx) * C ^ 2 := by ring
  have hip : ipIn M dx v v = dx * ∑ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2 := by
    unfold ipIn
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold l2In
  rw [hip]
  calc Real.sqrt (dx * ∑ j ∈ Finset.Icc 1 (M - 1), (v j) ^ 2)
      ≤ Real.sqrt (((M : ℝ) * dx) * C ^ 2) := Real.sqrt_le_sqrt hXX
    _ = Real.sqrt ((M : ℝ) * dx) * C := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC]

end FVM
