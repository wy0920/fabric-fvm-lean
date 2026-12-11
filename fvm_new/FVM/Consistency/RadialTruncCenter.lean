import FVM.Consistency.RadialTrunc
import FVM.Radial.RowSum

/-!
# 径向截断误差（中心点 `i=0`）

`radLap C 0 = (4d_f/Δr²)(C(Δr) − C(0))`。用 `φ(Δr)` 的 Taylor 展开：
若 `φ'(0)=φ'''(0)=0`（径向函数的偶性），则
`radLap C 0 = 2d_fφ''(0) + O(Δr²)`；否则会出现 `O(Δr)` 项
`(2/3)d_fΔrφ'''(0)` 甚至 `4d_fφ'(0)/Δr`——这正是 G8 记录的条件。
-/

noncomputable section

namespace FVM

/-- **中心点的截断界**：`|radLap φ 0 − 2d_fφ''(0)| ≤ |d_f|Δr²(|φ⁗|/6 + C₄Δr/30)`。

用掉了偶性 `φ'(0)=φ'''(0)=0`（否则界里会出现 `1/Δr` 项）。 -/
theorem radLap_center_taylor {df dr : ℝ} (hdr : 0 < dr) {φ : ℝ → ℝ}
    {φ2 φ4 C4 R : ℝ}
    (hR : |R| ≤ C4 * dr ^ 5 / 120)
    (h : φ dr = φ 0 + dr ^ 2 / 2 * φ2 + dr ^ 4 / 24 * φ4 + R) :
    |(4 * df / dr ^ 2) * (φ dr - φ 0) - 2 * df * φ2|
      ≤ |df| * dr ^ 2 * (|φ4| / 6 + C4 * dr / 30) := by
  have hdrne : dr ≠ 0 := ne_of_gt hdr
  have hdr2 : (0 : ℝ) < dr ^ 2 := by positivity
  have hval : φ dr - φ 0 = dr ^ 2 / 2 * φ2 + dr ^ 4 / 24 * φ4 + R := by linarith [h]
  rw [hval]
  have hident : (4 * df / dr ^ 2) * (dr ^ 2 / 2 * φ2 + dr ^ 4 / 24 * φ4 + R) - 2 * df * φ2
      = (1 / 6) * df * dr ^ 2 * φ4 + 4 * df * R / dr ^ 2 := by
    field_simp [hdrne]
    ring
  rw [hident]
  have h1 : |(1 / 6) * df * dr ^ 2 * φ4| = (1 / 6) * |df| * dr ^ 2 * |φ4| := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_of_pos hdr2]
  have h2 : |4 * df * R / dr ^ 2| ≤ (4 * |df| / dr ^ 2) * (C4 * dr ^ 5 / 120) := by
    have hRHS : (4 * |df| / dr ^ 2) * (C4 * dr ^ 5 / 120) = 4 * |df| * (C4 * dr ^ 3 / 120) := by
      field_simp [hdrne]
    rw [hRHS, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hdr2]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < dr ^ 2)]
    nlinarith [hR, abs_nonneg df, abs_nonneg R, pow_pos hdr 3]
  have h3 : (4 * |df| / dr ^ 2) * (C4 * dr ^ 5 / 120) = |df| * dr ^ 2 * (C4 * dr / 30) := by
    field_simp [hdrne]
    ring
  calc |(1 / 6) * df * dr ^ 2 * φ4 + 4 * df * R / dr ^ 2|
      ≤ |(1 / 6) * df * dr ^ 2 * φ4| + |4 * df * R / dr ^ 2| := abs_add_le _ _
    _ = (1 / 6) * |df| * dr ^ 2 * |φ4| + |4 * df * R / dr ^ 2| := by rw [h1]
    _ ≤ (1 / 6) * |df| * dr ^ 2 * |φ4| + (4 * |df| / dr ^ 2) * (C4 * dr ^ 5 / 120) := by
        linarith [h2]
    _ = |df| * dr ^ 2 * (|φ4| / 6 + C4 * dr / 30) := by
        rw [h3]
        ring

end FVM
