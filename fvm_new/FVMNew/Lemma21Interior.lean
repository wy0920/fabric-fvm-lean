import FVMNew.Lemma21

/-!
# Section 4 · Module 2：Lemma 2.1 内点块

核心恒等式（精确）：
`(d_f/r_i)δ_r̄(rδ_rψ)_i = d_f[(ψ_{i+1}−2ψ_i+ψ_{i−1})/Δr² + (1/(2r_i))(ψ_{i+1}−ψ_{i−1})/Δr]`。

其两块余项（二阶中心差分 `≤ (d_f/12)M_r4Δr²`、一阶中心差分 `≤ (d_f/6)M_r4Δr²`）
合并为 `(d_f/4)M_r4Δr²`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **内点算子的显式形式**（精确恒等式）。 -/
theorem radLap_explicit (df dr : ℝ) (ψ : Grid) {i : ℕ} (hi : 1 ≤ i) (hdr : dr ≠ 0) :
    radLap df dr ψ i
      = df * ((ψ (i + 1) - 2 * ψ i + ψ (i - 1)) / dr ^ 2
              + (1 / (2 * ((i : ℝ) * dr))) * ((ψ (i + 1) - ψ (i - 1)) / dr)) := by
  have hi0 : i ≠ 0 := by omega
  have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hiR : ((i : ℝ)) ≠ 0 := by exact_mod_cast hi0
  unfold radLap radDiv radDiff
  simp only [hi0, if_false, hi1]
  field_simp
  ring

/-- **内点块合并**：`(d_f/12 + d_f/6)M_r4Δr² = (d_f/4)M_r4Δr²`。 -/
theorem interior_part_combine {df dr Mr4 R2 R1 : ℝ} (hdf : 0 ≤ df) (hM4 : 0 ≤ Mr4)
    (h2 : |R2| ≤ df / 12 * Mr4 * dr ^ 2) (h1 : |R1| ≤ df / 6 * Mr4 * dr ^ 2) :
    |R2 + R1| ≤ df / 4 * Mr4 * dr ^ 2 := by
  have hsum := abs_add_le R2 R1
  have hX : 0 ≤ df * Mr4 * dr ^ 2 := by positivity
  nlinarith [hsum, h2, h1, hX]

end FVMNew
