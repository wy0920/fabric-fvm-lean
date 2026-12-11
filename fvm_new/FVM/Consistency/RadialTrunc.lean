import FVM.Consistency.Taylor1D
import FVM.Model.Truncation

/-!
# 径向截断误差 `R̂₄` 的展开（内点）

`R̂₄ = δ_t C − radLap C`。本文件证明两半：

* 时间：`|δ_tC − ∂_tC| ≤ M₂Δt/2`（Taylor 一阶）；
* 空间（内点，`1≤i≤M_r−1`）：
  `radLap C i = d_f(∂_r²C + ∂_rC/r_i) + Δr²·d_f[∂_r³C/(6r_i)] + O(Δr²)`，
  即 `|radLap C i − d_f(∂_r²C + ∂_rC/r_i)| ≤ Δr²|d_f|(|∂_r³C|/(6r_i) + M₄/12)`。

中心点（`i=0`）与边界另见 `RadialTruncCenter`；`c₄` 的显式形式在
`Consistency/RadialC4.lean` 汇总（属 G4 的收口）。
-/

noncomputable section

namespace FVM

/-- 时间差分的 Taylor 界：`|(ψ(t+Δt)−ψ(t))/Δt − ψ'(t)| ≤ M₂Δt/2`。 -/
theorem time_diff_taylor {dt : ℝ} (hdt : 0 < dt) {ψ : ℝ → ℝ} {t ψ' M2 R : ℝ}
    (hR : |R| ≤ M2 * dt ^ 2 / 2)
    (h : ψ (t + dt) = ψ t + dt * ψ' + R) :
    |(ψ (t + dt) - ψ t) / dt - ψ'| ≤ M2 * dt / 2 := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have hident : (ψ (t + dt) - ψ t) / dt - ψ' = R / dt := by
    rw [h]
    field_simp [hdtne]
    ring
  rw [hident, abs_div, abs_of_pos hdt]
  rw [div_le_iff₀ hdt]
  nlinarith [hR]

/-- `radLap` 的因式形式（把 `radDiv` 的 `1/Δr` 与 `radLap` 的 `1/(iΔr)` 合并）。 -/
theorem radLap_eq_factored {df dr : ℝ} (hdr : dr ≠ 0) {φ : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i) :
    radLap df dr (fun j => φ ((j : ℝ) * dr)) i
      = df / ((i : ℝ) * dr ^ 2)
          * (((i : ℝ) + 1 / 2) * (φ (((i : ℝ) + 1) * dr) - φ ((i : ℝ) * dr))
            - ((i : ℝ) - 1 / 2) * (φ ((i : ℝ) * dr) - φ (((i : ℝ) - 1) * dr))) := by
  have hi0 : i ≠ 0 := by omega
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi]
    norm_num
  have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hi0r : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
  simp only [radLap, hi0, ite_false, radDiv, radDiff]
  rw [hsub, hcast]
  field_simp [hdr, hi0r]
  push_cast
  ring

/-- **`radLap` 内点的三阶 Taylor 展开**（核心代数），展开形式。 -/
theorem radLap_taylor_expanded {df dr : ℝ} (hdr : 0 < dr) {φ : ℝ → ℝ}
    {φ1 φ2 φ3 Rp Rm C4 : ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hRp : |Rp| ≤ C4 * dr ^ 4 / 24) (hRm : |Rm| ≤ C4 * dr ^ 4 / 24)
    (hplus : φ (((i : ℝ) + 1) * dr)
      = φ ((i : ℝ) * dr) + dr * φ1 + dr ^ 2 / 2 * φ2 + dr ^ 3 / 6 * φ3 + Rp)
    (hminus : φ (((i : ℝ) - 1) * dr)
      = φ ((i : ℝ) * dr) - dr * φ1 + dr ^ 2 / 2 * φ2 - dr ^ 3 / 6 * φ3 + Rm) :
    |df / ((i : ℝ) * dr ^ 2)
        * (((i : ℝ) + 1 / 2) * (φ (((i : ℝ) + 1) * dr) - φ ((i : ℝ) * dr))
          - ((i : ℝ) - 1 / 2) * (φ ((i : ℝ) * dr) - φ (((i : ℝ) - 1) * dr)))
      - df * (φ2 + φ1 / ((i : ℝ) * dr))|
      ≤ dr ^ 2 * (|df| * (|φ3| / (6 * ((i : ℝ) * dr)) + C4 / 12)) := by
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hdrne : dr ≠ 0 := ne_of_gt hdr
  have hpos : (0 : ℝ) < (i : ℝ) * dr ^ 2 := by positivity
  have hval : φ (((i : ℝ) + 1) * dr) - φ ((i : ℝ) * dr)
      = dr * φ1 + dr ^ 2 / 2 * φ2 + dr ^ 3 / 6 * φ3 + Rp := by linarith [hplus]
  have hval2 : φ ((i : ℝ) * dr) - φ (((i : ℝ) - 1) * dr)
      = dr * φ1 - dr ^ 2 / 2 * φ2 + dr ^ 3 / 6 * φ3 - Rm := by linarith [hminus]
  rw [hval, hval2]
  -- 化为 `dr²·df·φ₃/(6iΔr) + df((i+½)Rp+(i−½)Rm)/(iΔr²)`
  have hident : df / ((i : ℝ) * dr ^ 2)
        * ((((i : ℝ) + 1 / 2) * (dr * φ1 + dr ^ 2 / 2 * φ2 + dr ^ 3 / 6 * φ3 + Rp)
          - ((i : ℝ) - 1 / 2) * (dr * φ1 - dr ^ 2 / 2 * φ2 + dr ^ 3 / 6 * φ3 - Rm)))
      - df * (φ2 + φ1 / ((i : ℝ) * dr))
      = dr ^ 2 * (df * φ3 / (6 * ((i : ℝ) * dr)))
        + df * (((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm) / ((i : ℝ) * dr ^ 2) := by
    field_simp [hi0, hdrne]
    ring
  rw [hident]
  -- 三角不等式
  have hterm1 : |dr ^ 2 * (df * φ3 / (6 * ((i : ℝ) * dr)))|
      = dr ^ 2 * (|df| * (|φ3| / (6 * ((i : ℝ) * dr)))) := by
    rw [abs_mul, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < dr ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < 6 * ((i : ℝ) * dr))]
    ring
  have hterm2 : |df * (((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm) / ((i : ℝ) * dr ^ 2)|
      ≤ dr ^ 2 * (|df| * (C4 / 12)) := by
    rw [abs_div, abs_mul, abs_of_pos hpos]
    have hsum : |((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm|
        ≤ (2 * (i : ℝ)) * (C4 * dr ^ 4 / 24) := by
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      have h1 : |((i : ℝ) + 1 / 2) * Rp| ≤ ((i : ℝ) + 1 / 2) * (C4 * dr ^ 4 / 24) := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1/2)]
        exact mul_le_mul_of_nonneg_left hRp (by positivity)
      have h2 : |((i : ℝ) - 1 / 2) * Rm| ≤ ((i : ℝ) - 1 / 2) * (C4 * dr ^ 4 / 24) := by
        rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < (i:ℝ) - 1/2)]
        exact mul_le_mul_of_nonneg_left hRm (by linarith)
      calc |((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm|
          ≤ |((i : ℝ) + 1 / 2) * Rp| + |((i : ℝ) - 1 / 2) * Rm| := abs_add_le _ _
        _ ≤ ((i : ℝ) + 1 / 2) * (C4 * dr ^ 4 / 24) + ((i : ℝ) - 1 / 2) * (C4 * dr ^ 4 / 24) :=
            add_le_add h1 h2
        _ = (2 * (i : ℝ)) * (C4 * dr ^ 4 / 24) := by ring
    calc |df| * |((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm| / ((i : ℝ) * dr ^ 2)
        ≤ |df| * ((2 * (i : ℝ)) * (C4 * dr ^ 4 / 24)) / ((i : ℝ) * dr ^ 2) := by
          gcongr
      _ = dr ^ 2 * (|df| * (C4 / 12)) := by
          field_simp [hi0, hdrne]
          ring
  calc |dr ^ 2 * (df * φ3 / (6 * ((i : ℝ) * dr)))
        + df * (((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm) / ((i : ℝ) * dr ^ 2)|
      ≤ |dr ^ 2 * (df * φ3 / (6 * ((i : ℝ) * dr)))|
        + |df * (((i : ℝ) + 1 / 2) * Rp + ((i : ℝ) - 1 / 2) * Rm) / ((i : ℝ) * dr ^ 2)| :=
        abs_add_le _ _
    _ ≤ dr ^ 2 * (|df| * (|φ3| / (6 * ((i : ℝ) * dr)))) + dr ^ 2 * (|df| * (C4 / 12)) := by
        linarith [hterm1, hterm2]
    _ = dr ^ 2 * (|df| * (|φ3| / (6 * ((i : ℝ) * dr)) + C4 / 12)) := by ring

/-- **`radLap` 内点的三阶 Taylor 展开**（以 `radLap` 陈述）。 -/
theorem radLap_taylor_core {df dr : ℝ} (hdr : 0 < dr) {φ : ℝ → ℝ}
    {φ1 φ2 φ3 Rp Rm C4 : ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hRp : |Rp| ≤ C4 * dr ^ 4 / 24) (hRm : |Rm| ≤ C4 * dr ^ 4 / 24)
    (hplus : φ (((i : ℝ) + 1) * dr)
      = φ ((i : ℝ) * dr) + dr * φ1 + dr ^ 2 / 2 * φ2 + dr ^ 3 / 6 * φ3 + Rp)
    (hminus : φ (((i : ℝ) - 1) * dr)
      = φ ((i : ℝ) * dr) - dr * φ1 + dr ^ 2 / 2 * φ2 - dr ^ 3 / 6 * φ3 + Rm) :
    |radLap df dr (fun j => φ ((j : ℝ) * dr)) i - df * (φ2 + φ1 / ((i : ℝ) * dr))|
      ≤ dr ^ 2 * (|df| * (|φ3| / (6 * ((i : ℝ) * dr)) + C4 / 12)) := by
  rw [radLap_eq_factored (ne_of_gt hdr) hi]
  exact radLap_taylor_expanded hdr hi hRp hRm hplus hminus

end FVM
