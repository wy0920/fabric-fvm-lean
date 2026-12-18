import FVM.Model.CoupledScheme
import FVM.Model.RadialScheme

/-!
# 数值解的存在唯一性（缺口 G1）

论文（261125 L532 起）直接假设三个格式的解存在，然后做误差估计；**存在唯一性未证**。
本文件把它显式化为：

* `tDiag` / `caDiag` / `wDiag`：三个格式移到左端后的**对角系数**；
* 充分条件（论文**未列**）：
  - T 方程：`λ·∂_TΓ_ce ≤ 0` ⇒ 对角被增强 `C_v/Δt − λ∂_TΓ_ce ≥ C_v/Δt > 0`；
  - Ca 方程：`H ≥ 0` ⇒ 对角 `ε/Δt + H ≥ ε/Δt > 0`；
  - W 方程：`ρ(1−ε) > 0` ⇒ 对角 `ρ(1−ε)/Δt + 扩散正项 > 0`；
* `NumericalSolution`：把"解存在且满足格式"作为**显式假设**（G1），供 Phase 6 使用。

注意：`λ·∂_TΓ_ce ≤ 0` 不在 (H1)–(H3) 中；若 `∂_TΓ_ce > 0`，T 系统可能失去 M-矩阵结构，
论文的存在性论证需要补这一条（或换成 `Δt` 足够小的条件）。
-/

noncomputable section

namespace FVM

/-- T 方程左端的对角系数：`C_v/Δt − λ∂_TΓ_ce`。 -/
def tDiag (Cv lam dTGam dt : ℝ) : ℝ := Cv / dt - lam * dTGam

/-- Ca 方程左端的对角系数：`ε/Δt + H`（来自 `−Γ_ce^{k+1} = −Γ_0 − H·C_a^{k+1}`）。 -/
def caDiag (eps H dt : ℝ) : ℝ := eps / dt + H

/-- W 方程左端的对角系数（只算时间项与 `+扩散正项` 的下界）：`ρ(1−ε)/Δt`。 -/
def wDiag (rho eps dt : ℝ) : ℝ := rho * (1 - eps) / dt

/-- 若 `λ∂_TΓ_ce ≤ 0`，T 方程的对角被增强。 -/
theorem tDiag_ge {Cv lam dTGam dt : ℝ} (_hdt : 0 < dt) (_hCv : 0 < Cv)
    (hsign : lam * dTGam ≤ 0) : Cv / dt ≤ tDiag Cv lam dTGam dt := by
  unfold tDiag
  linarith

/-- Under the sign condition, the T diagonal is strictly positive. -/
theorem tDiag_pos {Cv lam dTGam dt : ℝ} (hdt : 0 < dt) (hCv : 0 < Cv)
    (hsign : lam * dTGam ≤ 0) : 0 < tDiag Cv lam dTGam dt :=
  lt_of_lt_of_le (div_pos hCv hdt) (tDiag_ge hdt hCv hsign)

/-- 若 `H ≥ 0`，Ca 方程的对角被增强。 -/
theorem caDiag_ge {eps H dt : ℝ} (_hdt : 0 < dt) (_heps : 0 < eps) (hH : 0 ≤ H) :
    eps / dt ≤ caDiag eps H dt := by
  unfold caDiag
  linarith

/-- Under `H ≥ 0`, the Ca diagonal is strictly positive. -/
theorem caDiag_pos {eps H dt : ℝ} (hdt : 0 < dt) (heps : 0 < eps) (hH : 0 ≤ H) :
    0 < caDiag eps H dt :=
  lt_of_lt_of_le (div_pos heps hdt) (caDiag_ge hdt heps hH)

/-- 若 `ρ>0`、`ε<1`，W 方程的时间项对角为正。 -/
theorem wDiag_pos {rho eps dt : ℝ} (hdt : 0 < dt) (hrho : 0 < rho) (heps : eps < 1) :
    0 < wDiag rho eps dt := by
  unfold wDiag
  apply div_pos _ hdt
  exact mul_pos hrho (by linarith)

/-- **G1（显式假设）**：数值解存在且满足径向与宏观格式及初值。 -/
structure NumericalSolution (p : Params) (M N Mr : ℕ) (dx dt dr : ℝ)
    (co : DiscCoeffs M N) (T0 Ca0 W0 : ℕ → ℝ) where
  T : ℕ → ℕ → ℝ
  Ca : ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  C : ℕ → ℕ → ℝ
  radial : RadialScheme p Mr dr dt C
  coupled : CoupledScheme p M N dx dt co T Ca W
  initial : CoupledInitial M T Ca W T0 Ca0 W0

end FVM
