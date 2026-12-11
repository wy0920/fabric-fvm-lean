import FVMNew.J2Merge

/-!
# `section_4_lean_4_v2.md` · Module 4.1 / `J_5`（方案 2：统一全切线相变误差）

v2 的 `J_5` 与 v1 不同：相变率统一为全切线
`Γ_ce^{k+1} = Γ_ce^k + ∂_TΓ_ce(T^{k+1}−T^k) + H(C_a^{k+1}−C_a^k)`，
误差 `ΔΓ_ce^{k+1}` 满足
`|ΔΓ_ce| ≤ L_{Γ,lag}(|e|+|ξ|+|ζ|) + M_ΓΔt(|δ_te|+|δ_tξ|)`。

其测试内积的**时间增量部分**依赖初等不等式
`(a+b)(a+b+c) ≤ (5/2)(a²+b²+c²)`，本文件形式化该条。
-/

noncomputable section

namespace FVMNew

/-- **v2 §4.1(5) 的初等不等式**：`(a+b)(a+b+c) ≤ (5/2)(a²+b²+c²)`。

等价形式：`2(a+b)(a+b+c) ≤ 5(a²+b²+c²)`。 -/
theorem five_halves {a b c : ℝ} :
    (a + b) * (a + b + c) ≤ 5 / 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c), sq_nonneg (a + b - c)]

/-- **`(x+y+z)² ≤ 3(x²+y²+z²)`**（`J_5` 滞后部分 `A²` 界的基础）。 -/
theorem three_sq_le {x y z : ℝ} : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

end FVMNew
