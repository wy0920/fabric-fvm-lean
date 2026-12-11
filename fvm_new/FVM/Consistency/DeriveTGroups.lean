import FVM.Consistency.DeriveTBound

/-!
# `R̂₁` 五组界的实例化（时间 / Γ / 界面–平均）

* `group_time_bound`：`|C_vδ_tT − C_v∂_tT| ≤ C_v,max·M₂Δt/2`；
* `group_gamma_bound`：`|λ(Γ^{k+1} − Γ^k − ∂_TΓΔT + (Γ_s^{k+1}−Γ_s^k))| ≤ λ_max(M₂Δt²/2 + M_sΔt)`；
* `trapezoid_error`：`|(φ(x)+φ(x+h))/2 − φ(x+h/2)| ≤ M₂h²/8 + 余项`
  （界面精确值 vs 节点平均，G12 的定量版）。
-/

noncomputable section

namespace FVM

/-- **时间组**：`|C_v·δ_tT − C_v·∂_tT| ≤ |C_v|·|δ_tT − ∂_tT|`。 -/
theorem group_time_bound {Cv DT PT dt M2 Cvmax : ℝ} (hCv : |Cv| ≤ Cvmax)
    (hDT : |DT - PT| ≤ M2 * dt / 2) :
    |Cv * DT - Cv * PT| ≤ Cvmax * (M2 * dt / 2) := by
  rw [show Cv * DT - Cv * PT = Cv * (DT - PT) by ring, abs_mul]
  exact mul_le_mul hCv hDT (abs_nonneg _) (le_trans (abs_nonneg _) hCv)

/-- **`Γ` 组**：`|λ(e₁+e₂)| ≤ λ_max(|e₁|+|e₂|)`。 -/
theorem group_gamma_bound {lam e1 e2 M1 M2 dt lammax : ℝ} (hlam : |lam| ≤ lammax)
    (h1 : |e1| ≤ M1 * dt ^ 2 / 2) (h2 : |e2| ≤ M2 * dt) :
    |lam * (e1 + e2)| ≤ lammax * (M1 * dt ^ 2 / 2 + M2 * dt) := by
  rw [abs_mul]
  have h : |e1 + e2| ≤ M1 * dt ^ 2 / 2 + M2 * dt := by
    calc |e1 + e2| ≤ |e1| + |e2| := abs_add_le _ _
      _ ≤ M1 * dt ^ 2 / 2 + M2 * dt := add_le_add h1 h2
  exact mul_le_mul hlam h (abs_nonneg _) (le_trans (abs_nonneg _) hlam)

/-- **界面–平均（梯形）误差**：
`(φ(x)+φ(x+h))/2 − φ(x+h/2) = (h²/8)φ''(m) + (R₊+R₋)/2`，`m = x+h/2`。 -/
theorem trapezoid_error {φ : ℝ → ℝ} {x h φ0 φ1 φ2 R1 R2 M2 _C3 M3 : ℝ} (hh : 0 < h)
    (hRp : |R1| ≤ M3 * (h / 2) ^ 3 / 6) (hRm : |R2| ≤ M3 * (h / 2) ^ 3 / 6)
    (hplus : φ (x + h) = φ0 + (h / 2) * φ1 + (h / 2) ^ 2 / 2 * φ2 + R1)
    (hminus : φ x = φ0 - (h / 2) * φ1 + (h / 2) ^ 2 / 2 * φ2 + R2)
    (hphi2 : |φ2| ≤ M2) :
    |(φ x + φ (x + h)) / 2 - φ0| ≤ M2 * h ^ 2 / 8 + M3 * h ^ 3 / 48 := by
  have hval : (φ x + φ (x + h)) / 2 - φ0
      = (h / 2) ^ 2 / 2 * φ2 + (R1 + R2) / 2 := by
    rw [hplus, hminus]
    ring
  rw [hval]
  have hA : |(h / 2) ^ 2 / 2 * φ2| ≤ ((h / 2) ^ 2 / 2) * M2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (h / 2) ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left hphi2 (by positivity)
  have hB : |(R1 + R2) / 2| ≤ M3 * (h / 2) ^ 3 / 6 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |R1 + R2| ≤ |R1| + |R2| := abs_add_le _ _
    have h2 : |R1| + |R2| ≤ M3 * (h / 2) ^ 3 / 6 + M3 * (h / 2) ^ 3 / 6 := add_le_add hRp hRm
    linarith
  calc |(h / 2) ^ 2 / 2 * φ2 + (R1 + R2) / 2|
      ≤ |(h / 2) ^ 2 / 2 * φ2| + |(R1 + R2) / 2| := abs_add_le _ _
    _ ≤ ((h / 2) ^ 2 / 2) * M2 + M3 * (h / 2) ^ 3 / 6 := add_le_add hA hB
    _ = M2 * h ^ 2 / 8 + M3 * h ^ 3 / 48 := by ring

end FVM
