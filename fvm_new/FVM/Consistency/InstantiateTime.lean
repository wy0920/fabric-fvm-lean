import FVM.Consistency.DeriveTGroups
import FVM.Consistency.TaylorOrder1

/-!
# 时间组的完整实例化（`ContDiff` ⇒ Taylor 数据 ⇒ 组界）

这是"Taylor 数据代入"的示范：对 `T : ℝ → ℝ → ℝ`，
* `time_taylor_data`：由 `ContDiffAt ℝ 1` + `C²` + `|∂_t²T| ≤ M₂` 推出
  `|δ_tT − ∂_tT| ≤ M₂Δt/2`（用 `taylor1_bound`）；
* `h1_from_smooth`：再乘 `|C_v| ≤ C_{v,max}` 得时间组界 `h1`。

其余各组可照此模板（把 `taylor1_bound` 换成 `taylorN_bound` 的 `n=3`）。
-/

noncomputable section

open Set

namespace FVM

/-- **时间 Taylor 数据**：`|(T(t+Δt) − T(t))/Δt − ∂_tT(t)| ≤ M₂Δt/2`。 -/
theorem time_taylor_data {T : ℝ → ℝ → ℝ} {x t dt M2 : ℝ}
    (hdt : 0 < dt)
    (hsmooth : ∀ s, ContDiffAt ℝ 1 (fun u => T x u) s)
    (hcont : ContDiffOn ℝ 2 (fun u => T x u) (uIcc t (t + dt)))
    (hM : ∀ s ∈ uIoo t (t + dt), |iteratedDeriv 2 (fun u => T x u) s| ≤ M2) :
    |(T x (t + dt) - T x t) / dt - deriv (fun u => T x u) t| ≤ M2 * dt / 2 := by
  have hxne : t + dt ≠ t := by linarith
  have h := taylor1_bound (f := fun u => T x u) (x₀ := t) (x := t + dt) (M := M2)
    hxne hsmooth hcont hM
  have hsub : t + dt - t = dt := by ring
  rw [hsub] at h
  have hsq : |dt| ^ 2 = dt ^ 2 := by rw [sq_abs]
  rw [hsq] at h
  have hval : (T x (t + dt) - T x t) / dt - deriv (fun u => T x u) t
      = (T x (t + dt) - (T x t + dt * deriv (fun u => T x u) t)) / dt := by
    field_simp
    ring
  rw [hval, abs_div, abs_of_pos hdt]
  rw [div_le_iff₀ hdt]
  have hdt2 : (M2 * dt / 2) * dt = M2 * dt ^ 2 / 2 := by ring
  rw [hdt2]
  exact h

/-- **时间组界 `h1`**：`|C_v·δ_tT − C_v·∂_tT| ≤ C_{v,max}·M₂Δt/2`。 -/
theorem h1_from_smooth {T : ℝ → ℝ → ℝ} {x t dt Cv Cvmax M2 : ℝ} (hdt : 0 < dt)
    (hCv : |Cv| ≤ Cvmax)
    (hsmooth : ∀ s, ContDiffAt ℝ 1 (fun u => T x u) s)
    (hcont : ContDiffOn ℝ 2 (fun u => T x u) (uIcc t (t + dt)))
    (hM : ∀ s ∈ uIoo t (t + dt), |iteratedDeriv 2 (fun u => T x u) s| ≤ M2) :
    |Cv * ((T x (t + dt) - T x t) / dt) - Cv * deriv (fun u => T x u) t|
      ≤ Cvmax * (M2 * dt / 2) :=
  group_time_bound hCv (time_taylor_data hdt hsmooth hcont hM)

end FVM
