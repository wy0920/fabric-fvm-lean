import FVMNew.ZeroInitAbsorb

/-!
# `section_4_lean_4.md` · Module 2.2（内部辅助引理 H1）：`C²` 差商分解

md 第 77–86 行：对 `Ψ ∈ C²(K)`、`M₁ := sup‖∇Ψ‖`、`M₂ := sup‖D²Ψ‖`、`‖a₁−b₁‖ ≤ δ₀`，

`|Δ_h(Ψ(a)−Ψ(b))| ≤ (M₁ + M₂δ₀)‖Δ_h(a−b)‖ + M₂‖Δ_h a‖‖a₁−b₁‖`。

* **本文件（可证）**：给定分解 `(Ψ(a₂)−Ψ(b₂)) − (Ψ(a₁)−Ψ(b₁)) = Φ₂·Δ(a−b) + (Φ₂−Φ₁)·(a₁−b₁)`
  与导数界 `|Φ₂| ≤ M₁`、`|Φ₂−Φ₁| ≤ M₂(‖a₂−a₁‖+‖Δ(a−b)‖)`，该不等式纯代数成立；
* **假设层**：分解与导数界来自 `Φ(u,v) := ∫₀¹∇Ψ(v+θ(u−v))dθ` 的中值定理（已在 `AUDIT_NEW.md` 登记）。
-/

noncomputable section

namespace FVMNew

/-- **辅助引理 H1（代数内核）**。 -/
theorem c2_diff_quotient {h M1 M2 d0 A1 A2 B1 B2 P2 DP Y2 Y1 : ℝ} (hh : 0 < h)
    (hM2 : 0 ≤ M2)
    (hP2 : |P2| ≤ M1)
    (hDP : |DP| ≤ M2 * (|A2 - A1| + |(A2 - B2) - (A1 - B1)|))
    (hd0 : |A1 - B1| ≤ d0)
    (hdec : Y2 - Y1 = P2 * ((A2 - B2) - (A1 - B1)) + DP * (A1 - B1)) :
    |(Y2 - Y1) / h|
      ≤ (M1 + M2 * d0) * |((A2 - B2) - (A1 - B1)) / h| + M2 * |(A2 - A1) / h| * d0 := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  set dd : ℝ := (A2 - B2) - (A1 - B1) with hdd
  set e : ℝ := A1 - B1 with he
  set da : ℝ := A2 - A1 with hda
  have hdd' : dd = (A2 - B2) - (A1 - B1) := hdd
  have he' : e = A1 - B1 := he
  have hda' : da = A2 - A1 := hda
  have hdec' : Y2 - Y1 = P2 * dd + DP * e := by rw [hdec, hdd', he']
  -- 导数界（用 `dd, e, da` 表达）
  have hDP' : |DP| ≤ M2 * (|da| + |dd|) := by
    rw [hda', hdd']
    exact hDP
  -- 分子界
  have hnum : |Y2 - Y1| ≤ M1 * |dd| + M2 * (|da| + |dd|) * |e| := by
    rw [hdec']
    have h1 : |P2 * dd + DP * e| ≤ |P2| * |dd| + |DP| * |e| := by
      calc |P2 * dd + DP * e| ≤ |P2 * dd| + |DP * e| := abs_add_le _ _
        _ = |P2| * |dd| + |DP| * |e| := by rw [abs_mul, abs_mul]
    have h2 : |DP| * |e| ≤ M2 * (|da| + |dd|) * |e| :=
      mul_le_mul_of_nonneg_right hDP' (abs_nonneg e)
    have h3 : |P2| * |dd| ≤ M1 * |dd| :=
      mul_le_mul_of_nonneg_right hP2 (abs_nonneg dd)
    nlinarith [h1, h2, h3]
  -- 用 `|e| ≤ d0` 放宽
  have hbound : |Y2 - Y1| ≤ M1 * |dd| + M2 * (|da| + |dd|) * d0 := by
    have hnn : 0 ≤ M2 * (|da| + |dd|) := by positivity
    nlinarith [hnum, hd0, hnn, hM2, abs_nonneg da, abs_nonneg dd, abs_nonneg e]
  -- 除法与整理
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have hkey : ((M1 + M2 * d0) * |dd / h| + M2 * |da / h| * d0) * h
      = (M1 + M2 * d0) * |dd| + M2 * |da| * d0 := by
    rw [abs_div, abs_div, abs_of_pos hh]
    field_simp <;> ring
  rw [hkey]
  have hexp : M1 * |dd| + M2 * (|da| + |dd|) * d0
      = (M1 + M2 * d0) * |dd| + M2 * |da| * d0 := by ring
  linarith [hbound, hexp.le, hexp.ge]

end FVMNew
