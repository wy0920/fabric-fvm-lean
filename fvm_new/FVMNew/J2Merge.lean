import FVMNew.J1Merge

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_2`：三大扩散项的预算合并

md 第 69–78 行（`eq:diff_dt_bound`）：三个加权扩散内积各分配 `ε/3` 的耗散预算，
合计 `ε(𝓣^{k+1/2}+𝓣^{k−1/2})`，再并上 `C(𝓗^{k+1}+𝓗^k)`。

本文件给出这条预算合并（与 `j6_combine` 同构，项数为 3）。
-/

noncomputable section

namespace FVMNew

/-- **`J_2` 预算合并**：三项各 `≤ (ε/3)(T₁+T₂) + C(H₁+H₂)` ⟹ 合计 `≤ ε(T₁+T₂) + 3C(H₁+H₂)`。 -/
theorem j2_combine {H1 H2 T1 T2 C eps S1 S2 S3 : ℝ}
    (h1 : S1 ≤ eps / 3 * (T1 + T2) + C * (H1 + H2))
    (h2 : S2 ≤ eps / 3 * (T1 + T2) + C * (H1 + H2))
    (h3 : S3 ≤ eps / 3 * (T1 + T2) + C * (H1 + H2)) :
    S1 + S2 + S3 ≤ eps * (T1 + T2) + 3 * C * (H1 + H2) := by
  have h : (eps / 3 + eps / 3 + eps / 3) = eps := by ring
  linarith [h1, h2, h3, h.le, h.ge]

/-- **`J_2` 的望远镜形式**：把 `−(1/Δt)(𝓗^{k+1}−𝓗^k)` 与预算项相加。 -/
theorem j2_telescope {H1 H2 T1 T2 C eps S dt : ℝ}
    (hdt : 0 < dt)
    (hS : S ≤ -(1 / dt) * (H1 - H2) + eps * (T1 + T2) + C * (H1 + H2)) :
    S + 1 / dt * (H1 - H2) ≤ eps * (T1 + T2) + C * (H1 + H2) := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have h1 : (1 : ℝ) / dt * (H1 - H2) = -( -(1 / dt) * (H1 - H2)) := by ring
  linarith [hS, h1.le, h1.ge]

end FVMNew
