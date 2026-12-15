import FVMNew.MainTheorem

/-!
# Theorem 1：网格层实例化（Stage B）

把 `MainTheorem.lean` 的抽象序列 `𝓨`、`𝓣` 实例化为**网格层**的误差量：

* `errTseq`、`errCaseq`、`errWseq`：`e^k_j = T(x_j,t_k) − T_j^k` 等；
* `Yseq k := Yenergy M dx (e^k) (ξ^k) (ζ^k) (η^k项) …`（`𝓨^k`）；
* `Tseq k := Tdiss M dx (δ_t e)^{k+1/2} … R_f`（`𝓣^{k+1/2}`）。

由此得到：

1. `theorem1_scheme`：网格层形式的 Theorem 1（**条件**于逐层能量不等式 `PerStep`）；
2. `theorem1_estar`：再把闭合界代入 `E_*`（`main_energy_bound`）。

**仍未形式化的唯一分析输入**是 `PerStep` 对 `Yseq`、`Tseq` 的证明（Stage D）。
-/

noncomputable section

open FVM

namespace FVMNew

/-! ## 网格层误差序列 -/

/-- 温度误差序列 `e^k_j = T(x_j,t_k) − T_j^k`。 -/
def errTseq (Tex : ℕ → Grid) (T : ℕ → ℕ → ℝ) (k : ℕ) : Grid := fun j => Tex k j - T k j

/-- 水蒸气误差序列 `ξ^k_j = C_a(x_j,t_k) − C_{a,j}^k`。 -/
def errCaseq (Caex : ℕ → Grid) (Ca : ℕ → ℕ → ℝ) (k : ℕ) : Grid := fun j => Caex k j - Ca k j

/-- 自由液态水误差序列 `ζ^k_j = W(x_j,t_k) − W_j^k`。 -/
def errWseq (Wex : ℕ → Grid) (W : ℕ → ℕ → ℝ) (k : ℕ) : Grid := fun j => Wex k j - W k j

/-- `𝓨^k := 𝓗^k + 𝓔₀^k` 的网格层序列。 -/
def Yseq (M : ℕ) (dx : ℝ) (Tex Caex Wex : ℕ → Grid) (T Ca W : ℕ → ℕ → ℝ)
    (etaSq : ℕ → ℝ) (aT aC aW bT0 bTM bC0 bCM : ℝ) (k : ℕ) : ℝ :=
  Yenergy M dx (errTseq Tex T k) (errCaseq Caex Ca k) (errWseq Wex W k) (etaSq k)
    aT aC aW bT0 bTM bC0 bCM

/-- `𝓣^{k+1/2}` 的网格层序列。 -/
def Tseq (M : ℕ) (dx Rf : ℝ) (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) (k : ℕ) : ℝ :=
  Tdiss M dx (dte k) (dtxi k) (dtze k) (dtEtaSq k) Rf

/-! ## Theorem 1（网格层形态，条件于 `PerStep`） -/

/-- **Theorem 1（网格层形态）**。

给定离散解 `(T, Ca, W)` 与采样精确解 `(Tex, Caex, Wex)`，若

* 误差能量 `𝓨^k = Yseq k` 与耗散 `𝓣^{k+1/2} = Tseq k` 非负、且 `𝓨^0 = 0`；
* 步长条件 `l Δt ≤ T_e`；
* **逐层能量不等式** `PerStep (Yseq) (Tseq) M0 M2 D2 c0 dt l` 成立；

则 `𝓨^{l+1} + c₀Δt Σ_{k≤l} 𝓣^{k+1/2} ≤ 4M₂ e^{8M₀T_e} D²`。 -/
theorem theorem1_scheme {M : ℕ} {dx dt Te : ℝ} {l : ℕ}
    {Tex Caex Wex : ℕ → Grid} {T Ca W : ℕ → ℕ → ℝ}
    {etaSq : ℕ → ℝ} {aT aC aW bT0 bTM bC0 bCM : ℝ}
    {dte dtxi dtze : ℕ → Grid} {dtEtaSq : ℕ → ℝ} {Rf M0 M2 D2 c0 : ℝ}
    (hM0 : 0 < M0) (hc0 : 0 < c0) (hdt : 0 < dt) (hM2 : 0 ≤ M2) (hD2 : 0 ≤ D2)
    (hTd : ∀ k, 0 ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k)
    (hY : ∀ k, 0 ≤ Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM k)
    (hY0 : Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM 0 = 0)
    (hTe : (l : ℝ) * dt ≤ Te)
    (hstep : PerStep (Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM)
      (Tseq M dx Rf dte dtxi dtze dtEtaSq) M0 M2 D2 c0 dt l) :
    Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM (l + 1)
      + c0 * dt * (∑ k ∈ Finset.range (l + 1), Tseq M dx Rf dte dtxi dtze dtEtaSq k)
      ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2 :=
  theorem1_of_perStep (Y := Yseq M dx Tex Caex Wex T Ca W etaSq aT aC aW bT0 bTM bC0 bCM)
    (Td := Tseq M dx Rf dte dtxi dtze dtEtaSq)
    hM0 hc0 hdt hM2 hD2 hTd hY hY0 hTe hstep

/-! ## 代入 `E_*`：最终常数形式 -/

/-- **Theorem 1（最终常数形式）**。

由闭合界 `𝓨^{l+1} + c₀Δt Σ𝓣 ≤ 4M₂e^{8M₀T_e}D²`，若 `E_s ≤ 𝓨^{l+1}/c_𝓎` 且
`D_t` 满足 `main_energy_bound` 的假设，则 `E_s + D_t ≤ E_*D²`。 -/
theorem theorem1_estar {Yv Tsum D2 c0 cYv M2 M0 Te Rf c4 L Es Dt dt : ℝ}
    (hc0 : 0 < c0) (hcY : 0 < cYv) (hD2 : 0 ≤ D2) (hdt : 0 ≤ dt) (hTsum : 0 ≤ Tsum)
    (hbound : Yv + c0 * dt * Tsum ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2)
    (hEs : Es ≤ Yv / cYv)
    (hDt : Dt ≤ (3 + Rf ^ 2 / 2) / c0 * (4 * M2 * Real.exp (8 * M0 * Te)) * D2
      + 2 * c4 ^ 2 * L * Te * D2) :
    Es + Dt ≤ Estar cYv M2 M0 Te c0 Rf c4 L * D2 := by
  have hY : Yv ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2 := by
    have h : 0 ≤ c0 * dt * Tsum := mul_nonneg (mul_nonneg (le_of_lt hc0) hdt) hTsum
    linarith [hbound, h]
  have hEs' : Es ≤ 1 / cYv * (4 * M2 * Real.exp (8 * M0 * Te)) * D2 := by
    have h1 : Yv / cYv ≤ (4 * M2 * Real.exp (8 * M0 * Te) * D2) / cYv :=
      div_le_div_of_nonneg_right hY (le_of_lt hcY)
    have h2 : (4 * M2 * Real.exp (8 * M0 * Te) * D2) / cYv
        = 1 / cYv * (4 * M2 * Real.exp (8 * M0 * Te)) * D2 := by ring
    linarith [hEs, h1, h2.le, h2.ge]
  exact main_energy_bound hcY hc0 hD2 hEs' hDt

end FVMNew