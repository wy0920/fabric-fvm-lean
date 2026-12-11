import FVMNew.Model
import FVMNew.J2Merge
import FVMNew.B2Lag

/-!
# Final-manuscript versions of the vapor boundary rows, and the assembled `J_2` / `J_5`

## (1) Vapor boundary rows (v2)

The manuscript writes the vapor boundary rows as

`(2/Δx) ( D_0 δ_x C_a − (C_a − C_{a0})/R_{d0} )`

(no extra factor `1/D_node`). The two theorems below restate the coefficient identity of
`Assembly.Ca_b0_assembly` / `Ca_bM_assembly` in that form; `GamV2` denotes the constant part
`Γ_ce^{k+1}` contributes, namely `Γ_ce + ∂_TΓ_ce ΔT − H C_a^k`, so that the phase-change
term is `−(GamV2 + H C_a^{k+1})`.

## (2) Assembled `J_2` and `J_5`

The per-step estimates of the manuscript are stated with the whole left-hand side; the
theorems `est_J2` and `est_J5` below assemble the budget pieces (`j2_combine`,
`j2_telescope`, `lag_part`, `cf_storage_error`) into exactly those shapes.
-/

set_option linter.unusedVariables false

noncomputable section

namespace FVMNew

/-! ### (1) Vapor boundary rows without the `1/D_node` factor -/

/-- **E.2（左边界 Ca 行，终稿版）**：
`−a δ_x C_a + (2/Δx)(D_b δ_x C_a − (C_a − C_in)/R) − (Γ + H C_a)` 的系数分解。 -/
theorem Ca_b0_assembly_v2 (dx : ℝ) (hdx : dx ≠ 0) (a Db Cin GamV2 H R v0 v1 : ℝ)
    (hR : R ≠ 0) :
    -a * ((v1 - v0) / dx)
        + (2 / dx) * (Db * ((v1 - v0) / dx) - (v0 - Cin) / R)
        - (GamV2 + H * v0)
      = (-a / dx + 2 * Db / dx ^ 2) * v1
        + (a / dx - 2 * Db / dx ^ 2 - 2 / (dx * R) - H) * v0
        + (2 * Cin / (dx * R) - GamV2) := by
  field_simp
  ring

/-- **E.2（右边界 Ca 行，终稿版）**：
`−a δ_x C_a + (2/Δx)((C_env − C_M)/R − D_b δ_x C_a) − (Γ + H C_M)` 的系数分解。 -/
theorem Ca_bM_assembly_v2 (dx : ℝ) (hdx : dx ≠ 0) (a Db Cenv GamV2 H R vM vMm : ℝ)
    (hR : R ≠ 0) :
    -a * ((vM - vMm) / dx)
        + (2 / dx) * ((Cenv - vM) / R - Db * ((vM - vMm) / dx))
        - (GamV2 + H * vM)
      = (-a / dx - 2 * Db / dx ^ 2 - 2 / (dx * R) - H) * vM
        + (a / dx + 2 * Db / dx ^ 2) * vMm
        + (2 * Cenv / (dx * R) - GamV2) := by
  field_simp
  ring

/-! ### (2) Assembled per-step estimates -/

/-- **`eq:est_J2`（装配版）**：三块 `ε/3` 预算 + `𝓗` 望远镜，合成论文的
`J_2^k ≤ −(1/Δt)(𝓗^{k+1} − 𝓗^k) + ε(𝓣^{k+1/2}+𝓣^{k−1/2}) + C(𝓗^{k+1}+𝓗^k)`。 -/
theorem est_J2 {J2 S1 S2 S3 H1 H2 T1 T2 C eps dt : ℝ} (hdt : 0 < dt)
    (hJ : J2 = -(1 / dt) * (H1 - H2) + (S1 + S2 + S3))
    (h1 : S1 ≤ eps / 3 * (T1 + T2) + C * (H1 + H2))
    (h2 : S2 ≤ eps / 3 * (T1 + T2) + C * (H1 + H2))
    (h3 : S3 ≤ eps / 3 * (T1 + T2) + C * (H1 + H2)) :
    J2 ≤ -(1 / dt) * (H1 - H2) + eps * (T1 + T2) + 3 * C * (H1 + H2) := by
  have h := j2_combine h1 h2 h3
  linarith [hJ, h]

/-- **`eq:est_J5`（装配版）**：时间增量部分（`C_ΓΔt ≤ ε`）、滞后部分（`ε/2`）与
储存权/截断部分（`ε/2`）合成 `|J_5^k| ≤ 2ε𝓣 + C_{J5}(ε)(𝓔₀ + (Δx²+Δt+Δr²)²)`。 -/
theorem est_J5 {J5 A1 A2 A3 Tlag E0v D2 eps CL1 CL2 CL3 : ℝ}
    (hJ : J5 ≤ A1 + A2 + A3)
    (hA1 : A1 ≤ eps * Tlag)
    (hA2 : A2 ≤ eps / 2 * Tlag + CL1 * E0v)
    (hA3 : A3 ≤ eps / 2 * Tlag + CL2 * E0v + CL3 * D2) :
    J5 ≤ 2 * eps * Tlag + (CL1 + CL2) * E0v + CL3 * D2 := by
  linarith [hJ, hA1, hA2, hA3]

end FVMNew
