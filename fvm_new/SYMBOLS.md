# 符号对齐：论文 `JSC261208_NEW (1).tex` ↔ Lean 工程 `fvm_new`

本文档记录论文与 Lean 形式化之间的符号对应、**已知的缩放差异**，以及 Lean 侧为对齐而新增的定义。

---

## 1. 核心差异：径向权重的 `Δr` 归属（已修）

| 论文（行号） | 论文符号 | 本工程原符号 | 关系 |
|---|---|---|---|
| 279 | `w_{r,0} = Δr²/8` | `radW 0 = Δr/8` | `w_{r,0} = Δr·radW 0` |
| 280 | `w_{r,i} = r_iΔr = iΔr²` | `radW i = iΔr` | `w_{r,i} = Δr·radW i` |
| 281 | `w_{r,M_r} = (R_f²−r_{M_r−1/2}²)/2` | `radW M_r = (M_r−1/4)Δr/2` | 同左 |
| 283 | `Σ_{i=0}^{M_r} w_{r,i} = R_f²/2` | `dr·Σ radW = R_f²/2` | 同左 |

**结论**：工程早期为兼容旧 `fvm` 工程，把 `Δr` 提了出来（`radW = w_r/Δr`）。
第 39 轮起新增 `FVMNew.Notation`，把论文符号原样引入：

```lean
def wR (Mr : ℕ) (dr : ℝ) (i : ℕ) : ℝ := dr * radW Mr dr i
theorem wR_zero  : wR Mr dr 0 = dr ^ 2 / 8
theorem wR_mid   (hi : 1 ≤ i) (hiM : i ≤ Mr - 1) : wR Mr dr i = (i : ℝ) * dr ^ 2
theorem wR_last  (hMr : 2 ≤ Mr) : wR Mr dr Mr = ((R_f)^2 - r^2)/2
theorem wR_sum   (hMr : 2 ≤ Mr) : ∑_{i≤Mr} wR Mr dr i = (Mr·dr)^2 / 2   -- = R_f²/2
def Cbar (Mr dr) (C' : Grid) := (2/(Mr·dr)^2) * ∑_{i≤Mr} wR Mr dr i * C' i
```

**今后所有新定理请用 `wR`（论文原样）；`radW` 保留但视为内部量。**

---

## 2. 逐符号对应表

| 论文 | 位置 | Lean 名称 | 状态 |
|---|---|---|---|
| `RH = R_v C_a T/P_sat` | 133 | `RH` | ✅ |
| `α_{C_a} = ρW_eq'(RH) R_vT/P_sat` | 147 | `alphaCa`、`alphaCa_pos` | ✅ |
| `α_T = ρW_eq'(RH) RH(P_sat'/P_sat − 1/T)` | 148 | `alphaT`、`alphaT_pos`（Clausius–Clapeyron） | ✅ |
| `μ_T = α_T/(λ(1−ε))` | 376 | `coupling_psd` 的 `aT/(lam*(1-eps))` | ✅ |
| `μ_C = α_{C_a}/(1−ε)` | 376 | `coupling_psd` 的 `aC/(1−ε)` | ✅ |
| `C_{f,j}^k = (2/R_f²)Σ w_{r,i}C'` | 285 | `Cbar`（现用 `wR`） | ✅ |
| `C'_{M_r} = g + α_{C_a}(C_a−C_a^k) − α_T(T−T^k)` | 300 | `qhat_affine` | ✅ |
| `q̂ = (2/R_f²)(d_f r δ_r C' + w_{r,M_r}δ_tC')` | 305 | `qhat` | ✅ |
| `Γ_s = (1−ε)q̂` | 307 | `gamS`、`gammas_affine` | ✅ |
| `q̂ = κ_rα_{C_a}C_a − κ_rα_T T + q_0` | 322 | `qhat_affine` | ✅ |
| `κ_r` | 328 | `kappaR`、`kappaR_eq`、`kappaR_bounds` | ✅ |
| `β_{r,j}^k` | 330 | `betaRJ` | ✅ |
| `q_{0,j}^k` | 332 | `s0`（乘 `(1−ε)` 后） | ✅ |
| `s_{C_a}, s_T, s_0` | 326 | `sC`、`sT`、`s0` | ✅ |
| `Γ_ce` 精确抵消 | 129/131 | `phase_change_cancel` | ✅ |
| `R̂_{q,j}^k` | 414–418 | `lemma22_combine` | ✅ |
| `R̂_{avg,j}^k` | 101（lean_4） | `lemma23_combine` | ✅ |
| `R̂_{4,j,i}^k` | 435 | `time_part_bound`/`center_part_bound`/`interior_part_combine` | ✅ |
| `r_tan`（切线余项） | 123（lean_4） | `tan_remainder_bound`、`tan_remainder_time_diff` | ✅ |
| `r̃ = (Δx/2)R̂` | 167–174（lean_4） | `weighted_remainder_bound`、`boundary_expansion`、`boundary_remainder_bound` | ✅ |
| `c_4`（`‖R̂_4‖² ≤ (R_f²/2)c_4²(Δr²+Δt)²`） | 435 | **未定义**（属 Section 5 收敛性，不在 lean_4 范围） | ⬜ |
| `c_6, δ_1, δ_f, c_avg, Δt_0, κ`（收敛常数） | 477–483 | **未定义**（Section 5） | ⬜ |
| `φ_{M_r−1}`（静态凝聚解） | 328 | `phi` | ✅ |
| `\varphi`（接触角） | 125 | — （物性常数，未形式化） | n/a |

---

## 3. 符号读音上的两个坑（避免混淆）

1. **`φ` 双关**：论文 `\phi_{M_r-1}`（静态凝聚递推解）与 `\varphi`（毛细接触角）在排版上接近，但是两回事。Lean 里只有前者（`phi`）。
2. **`Δr` 在 `radW` 里的位置**：见第 1 节。所有涉及"求和 vs 通量"的等式若用 `radW` 写，两边会差一个 `Δr`（已在 `radial_mass_conservation` 里体现：`Σ radW δ_t = d_f(M_r−½)δ_rC' + radW_Mr δ_t`，无 `Δr`）。

---

## 4. 待对齐项（下一步）

1. 用 `wR` 重述 `radial_mass_conservation`（论文第 44 行的原样形式：`Σ w_{r,i}δ_tC' = d_f r_{M_r−1/2}δ_rC' + w_{r,M_r}δ_tC'`）——Lean 侧已备好 `wR_sum`，但该重述本轮未编译通过（`dr` 乘积的化形问题），留待下一轮。
2. 若论文 Section 5（收敛性）也要形式化，需要先定义 `μ_T, μ_C, c_4, c_6, δ_1` 等常数并核对 `(H1)–(H3)` 假设的 Lean 表达。
