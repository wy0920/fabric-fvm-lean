import FVMNew.BV2

/-!
# 方案 2 的 B2 补齐：`J_5` 的统一相变误差分解

论文（`JSC261208_NEW.tex` 866–874 行）：

`|ΔΓ_ce| ≤ L_{Γ,lag}(|e|+|ξ|+|ζ|) + M_ΓΔt(|δ_te|+|δ_tξ|)`，
滞后部分 `A := W_Γ L_{Γ,lag}(|e|+|ξ|+|ζ|)` 满足

* `A² ≤ 9W_Γ²L_{Γ,lag}²(e²+ξ²+ζ²)`（**`lag_A_sq`**）；
* `A(a+b+c) ≤ (ε/2)(a²+b²+c²) + (3/(2ε))A²`（**`lag_young`**，由 `three_sq_le` + `young_sqrt_real`）。

时间增量部分用 `five_halves`（已在 `J5V2` 证明）。
-/

noncomputable section

namespace FVMNew

/-- **B2(`A²` 界)**：`A = W L(|e|+|ξ|+|ζ|)` ⟹ `A² ≤ 9W²L²(e²+ξ²+ζ²)`。 -/
theorem lag_A_sq {W L e xi ze : ℝ} :
    (W * L * (|e| + |xi| + |ze|)) ^ 2 ≤ 3 * W ^ 2 * L ^ 2 * (e ^ 2 + xi ^ 2 + ze ^ 2) := by
  have hs : (|e| + |xi| + |ze|) ^ 2 ≤ 3 * (e ^ 2 + xi ^ 2 + ze ^ 2) := by
    have h3 := three_sq_le (x := |e|) (y := |xi|) (z := |ze|)
    rw [sq_abs, sq_abs, sq_abs] at h3
    exact h3
  have hexp : (W * L * (|e| + |xi| + |ze|)) ^ 2
      = (W * L) ^ 2 * (|e| + |xi| + |ze|) ^ 2 := by ring
  rw [hexp]
  calc (W * L) ^ 2 * (|e| + |xi| + |ze|) ^ 2
      ≤ (W * L) ^ 2 * (3 * (e ^ 2 + xi ^ 2 + ze ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = 3 * W ^ 2 * L ^ 2 * (e ^ 2 + xi ^ 2 + ze ^ 2) := by ring

/-- **B2(滞后 Young 步)**：`A(a+b+c) ≤ (ε/2)(a²+b²+c²) + (3/(2ε))A²`（`A ≥ 0`、`ε > 0`）。 -/
theorem lag_young {A a b c eps : ℝ} (heps : 0 < eps) (hA : 0 ≤ A) :
    A * (a + b + c) ≤ eps / 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 3 / (2 * eps) * A ^ 2 := by
  have h3 : 0 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by positivity
  have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := three_sq_le
  -- `A(a+b+c) ≤ A|a+b+c| = A√((a+b+c)²) ≤ A√(3S)`
  have habs : |a + b + c| = Real.sqrt ((a + b + c) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  have h1 : A * (a + b + c) ≤ A * Real.sqrt (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
    have hle : a + b + c ≤ |a + b + c| := le_abs_self _
    have h2 : A * (a + b + c) ≤ A * |a + b + c| := by
      exact mul_le_mul_of_nonneg_left hle hA
    have h3' : A * |a + b + c| ≤ A * Real.sqrt (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
      have h4 : |a + b + c| ≤ Real.sqrt (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
        rw [habs]
        exact Real.sqrt_le_sqrt hsq
      exact mul_le_mul_of_nonneg_left h4 hA
    linarith [h2, h3']
  -- `A√(3S) ≤ (ε/2)S + (3/(2ε))A²`（`young_sqrt_real` 取 `ε' = 2ε/3`）
  have hy := young_sqrt_real (a := A) (eps := 2 * eps / 3) (H := 3 * (a ^ 2 + b ^ 2 + c ^ 2))
    (by positivity) h3
  have heq1 : 2 * eps / 3 / 4 * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) = eps / 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    field_simp
    ring
  have heq2 : A ^ 2 / (2 * eps / 3) = 3 / (2 * eps) * A ^ 2 := by
    field_simp
  linarith [h1, hy, heq1.le, heq1.ge, heq2.le, heq2.ge]

/-- **B2（滞后部分合并）**：`A(a+b+c) ≤ (ε/2)𝓣 + C_{Γ,lag}(ε)𝓔₀` 的抽象形式。 -/
theorem lag_part {W L e xi ze a b c eps : ℝ} (heps : 0 < eps) (hA : 0 ≤ W * L * (|e| + |xi| + |ze|)) :
    (W * L * (|e| + |xi| + |ze|)) * (a + b + c)
      ≤ eps / 2 * (a ^ 2 + b ^ 2 + c ^ 2)
        + 3 / (2 * eps) * (3 * W ^ 2 * L ^ 2 * (e ^ 2 + xi ^ 2 + ze ^ 2)) := by
  have h1 := lag_young (A := W * L * (|e| + |xi| + |ze|)) (a := a) (b := b) (c := c) heps hA
  have h2 := lag_A_sq (W := W) (L := L) (e := e) (xi := xi) (ze := ze)
  have hpos : 0 ≤ 3 / (2 * eps) := by positivity
  have h3 : 3 / (2 * eps) * (W * L * (|e| + |xi| + |ze|)) ^ 2
      ≤ 3 / (2 * eps) * (3 * W ^ 2 * L ^ 2 * (e ^ 2 + xi ^ 2 + ze ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 hpos
  linarith [h1, h3]

end FVMNew
