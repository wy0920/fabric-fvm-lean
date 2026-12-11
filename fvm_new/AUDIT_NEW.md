# 新格式形式化审计（`fvm_new`）

对应 `section_2_3_lean.md`（Module A–F）。基础层复用旧 `fvm` 包（`import FVM.Discrete.SBPRadial`），
新格式全部新内容在 `FVMNew` 命名空间。

## 状态总表

| 模块 | 内容 | 状态 |
|---|---|---|
| **B.1** | `radW` 新权重、`radW_zero/last`、`radW_pos`、`radW_telescope` | ✅ |
| **B.2** | `radW_sum`、`radW_sum'`：`Σw = R_f²/2` | ✅ |
| **C.1** | `diffDiv_sub_divX_mul_DeltaX` | ✅ |
| **C.2** | `conv_template` | ✅ |
| **Lemma 2.3(2)** | `ipRint`、`sbp_radial_surface`（带表面通量项） | ✅ |
| **F.1** | `coupling_psd`、`coupling_symm` | ✅ |
| **D.1** | `Ar`、`alphaR/betaR/lamR`、行方程、`Ar_injective`（M-矩阵可逆） | ✅ |
| **D.2** | `Fflux`、`flux_step_zero`、`flux_step_mid`、`flux_recursion_of_steps` | ✅ |
| **D.2 末行** | `FluxLastStep`（末行通量恒等式） | ⬜ **显式假设** |
| **D.3** | `cR`/`cR_pos`、`phi_recursion`、`phi_nonpos_of_nonpos`、`phi_0_pos` | ✅ |
| **D.3** | `phi_mono`（`0<φ_m ∧ φ_m<φ_{m+1}`）、`phi_lt_one`（`φ_m<1`） | ✅ |
| **D.4** | `kappaR`、`flux_step_all`、**`kappaR_eq`**、**`kappaR_bounds`**（`2w_{M_r}/(R_f²Δt) < κ_r < 1/Δt`）、`sum_radW_phi_pos/lt`、`sum_radW_all` | ✅ |
| **E** | `Condensation`：`qhat`、`betaRJ`、**`qhat_eq`**（`q̂=κ_rC'_{M_r}−β_r`）、**`qhat_affine`**（切线 BC 代入）、**`gammas_eq`**（`Γ_s=s_{C_a}C_a−s_TT+s_0`） | ✅ |
| **E.2** | `Assembly`：内点 `T_row_assembly`/`Ca_row_assembly`（含 `D̄_jδ_x²v`）；边界 `T_b0`/`T_bM`/`W_b0`/`Ca_b0`/`Ca_bM` | ✅ 全部 |
| 符号约定 | E.2 表对应 `−δ_x̄(Kδ_xT)`，本工程 `CoupledSchemeNew` 用 `+diffDiv`；仅差整体符号，已记录 | 📝 |
| **A** | `Thermo`：`RH`、`alphaCa`、`alphaT`、**`alphaCa_pos`**、**`alphaT_pos`**（Clausius–Clapeyron）、`hasDerivAt_RH_Ca`、`hasDerivAt_RH_T` | ✅ |
| 模型层 | `Model`：`sC/sT/s0`、**`gammas_affine`**、**`gammas_affine_old`**、`NewCoeffs`、`gamS`、**`CoupledSchemeNew`（内部 3 + 边界 6 共 9 条方程）**、**`coupling_psd_model`** | ✅ |
| `FluxLastStep` | D.2 末行代数：**已证**（`flux_last_step`：末行方程乘 `(M_r−1)Δr²`，`field_simp` 清分母 + `ring_nf` + `linear_combination h`）；`kappaR_eq'`/`kappaR_bounds` 可无需该假设调用 | ✅ |

## 显式假设清单（不隐藏，均登记于此）

### A1. `FluxLastStep`（D.2 末行）
`FVMNew.FluxLastStep Mr df dt dr phi` 断言
`dr·radW(M_r−1)·φ_{M_r−1} = F_{M_r−1/2} − F_{M_r−3/2}`（`φ_{M_r}=1`）。

数学上它等价于：末行方程 `(1+α+β)φ = αφ' + β` 两边乘 `(M_r−1)Δr²` 并代入
`α = d_fΔt(M_r−3/2)/((M_r−1)Δr²)`、`β = d_fΔt(M_r−1/2)/((M_r−1)Δr²)`。
Lean 上只差一次 `field_simp/nlinarith`（分母 `(M_r−1)Δr²` 的约分与 `Nat` 下标 `M_r−1−1 = M_r−2`
的统一）；证明草稿在 `Flux.lean` 的历史版本中（`flux_step_last`），目前以 `Prop` 显式假设形式保留，
以便 D.3/D.4 可以先行。

## Section 4（`lean_4.md`）迁移状态

| 条目 | 内容 | 状态 |
|---|---|---|
| Lemma 1.1 | 权重划分（B.1/B.2 已覆盖） | ✅ |
| **Lemma 1.2(1)** | `radial_mass_conservation`：`Σ_{i≤M_r} radW_i δ_tC'_i = d_f(M_r−½)δ_rC'_{M_r−1} + radW_{M_r}δ_tC'_{M_r}`，配 `ipRGrad_one` | ✅ |
| **Lemma 1.2(2)** | `phase_change_cancel`：`(x−Γ)+(y+Γ)=x+y` | ✅ |
| **Lemma 2.1** | `Lemma21`：`time_part_bound`、`center_part_bound`、`lemma21_combine`；`Lemma21Interior`：**`radLap_explicit`**（内点算子精确恒等式）、**`interior_part_combine`**（`1/12+1/6 → 1/4`） | ✅（分块全） |
| Lemma 2.2 | `q̂` 截断 | ⬜ |
| Lemma 2.3 | 求积误差 | ⬜ |
| Lemma 3.1 | 切线余项 `r_tan` + 时间差商 | ⬜ |
| Lemma 4.1 | 宏观截断（内点/边界/加权差商） | ⬜ |



1. `radW` 末位：`M_rΔr/2` → `(M_r−1/4)Δr/2`（精确 `Σw=R_f²/2`）；
2. 径向 SBP：旧版要求 `η_{M_r}=0`；新版保留表面通量项 `d_f r_{M_r−1/2}δ_r y_{M_r−1} z_{M_r}`；
3. `Γ_s`：旧版三点单侧差商（`surfaceDiff`）→ 新版**精确离散质量守恒** `Γ_s=(1−ε)q̂`；
   这消除了旧版 Lemma 3(iii)（`c₅`，G5）的截断分析需求；
4. 耦合块：`S_j` 经热力学权重对角化后化为完全平方（F.1）。

---

## `section_4_lean_4.md`（Section 4 收敛性）形式化状态

| md 位置 | 内容 | Lean | 状态 |
|---|---|---|---|
| §1.1 | (H1)–(H3) | `HypothesisH1/H2/H3` | ✅ |
| §1.2 | 误差、范数、`q̂_η` | `errT/errCa/errW/errCf`、`wMac`、`l2sq`、`slopeSq` | ✅ |
| §1.3 | 主定理陈述、`E_0 := E_*` | `Estar`、`preS0` | ✅ |
| §2.1 | `eq:sbp_macro` | `sbp_macro` | ✅ |
| §2.2 | Lemma 1(a) Gronwall | `discrete_gronwall` | ✅ |
| §2.2 | Lemma 1(b) Sobolev (a)(b) | `sobolev_linf`、`sobolev_slope` | ✅ |
| §2.2 | Sobolev (c) 插值 | — | ⬜（影响 `sqrt(1+L^{-1})` 常数） |
| §2.2 | 内部辅助 H1（`C²` 差商） | `c2_diff_quotient`（代数内核） | ✅ |
| §2.2 | 内部辅助 H2（零初值吸收） | `zero_init_L2_absorb`、`young_diff` | ✅ |
| §2.3 | Lemma 2（先验界） | `lemma2_linf`、`lemma2_slope`、`lemma2_slope_le_one` | ✅（(a)(b) 常数版） |
| §2.4 | Lemma 3(i) 通量界 | `lemma3_qeta`、`weighted_cs`、`weighted_sum_bound` | ✅ |
| §2.4 | Lemma 3(i) 径向能量 | `lemma3_radial_energy`、`sum_two_mul_sub` | ✅ |
| §2.4 | Lemma 3(ii) 切线边界 | `lemma3_tan_bound` | ✅（合并层） |
| §3 | 唯一可解性 | `unique_core`、`unique_core_W`、`dtSol`、`CW` | ✅ |
| §4.1 | `J_1` | `j1_cross_young`、`qeta_sq_le`、`abs_mul_le_young` | 🔶 零件级 |
| §4.1 | `J_2` | `Hsq`、`Hsq_step`、`Hsq_step_div`、`weight_variation` | 🔶 零件级 |
| §4.1 | `J_3` | `j3_point`、`j3_convection`、`slope_young` | ✅ |
| §4.1 | `J_4` | `j4_coeff`、`j4_coeff_sum`、`sqrt_sum_sq_le` | ✅ |
| §4.1 | `J_5` | `abs_mul_sq_le`、`j5_gamma_T`、`cf_mean_error`、`cf_storage_error` | ✅ |
| §4.2 | `J_7` | `j7_time_sum`、`weighted_remainder_bound` | ✅ |
| §4.2 | H3 恒等式 | `time_sbp`、`time_sbp_wb`、`time_sbp_dt` | ✅ |
| §4.2 | H3(1) 端点项 | `h3_endpoint` | ✅ |
| §4.2 | H3(1) `δ_tb` 项 | `h3_bterm_point`、`h3_bterm_sum` | ✅ |
| §4.2 | H3(1) `δ_tw` 项 | — | ⬜ |
| §4.2 | H3(2) Neumann | — | ⬜ |
| §4.2 | `J_6` | — | ⬜ |
| §4.3 | ε 账本 | `eps_ledger`、`eps_ledger_min`、`epsLedger` | ✅ |
| §4.3 | 零初值吸收 | `zero_init_L2_absorb` | ✅ |
| §4.3 | Gronwall 闭合 | `gronwall_closure`、`gronwall_bound_form`、`gronwall_final` | ✅ |
| §4.3 | `E_*`、`c_𝓎`、`κ`、`Δt_sol` | `Estar`、`cY`、`kappaConst`、`dtSol` | ✅ |
| §4.4 | 能量汇总 | `main_energy_bound` | ✅ |

**统计**：150 条定理，0 `sorry`，`lake build` 18397 jobs 通过。
**说明**：`J_1`/`J_2` 的"零件"已齐（各自的关键不等式），但尚未合并成 md 的 `eq:est_J1`/`eq:est_J2` 最终形式；
H3 的 `δ_tw` 项与 Neumann 情形、`J_6` 三项未做。
---

## 更新（第 55 轮）：Section 4 全部条目完成

原表中的 🔶/⬜ 项现已全部定理化：

| 原状态 | 条目 | 新定理 | 现状态 |
|---|---|---|---|
| 🔶 | `J_1` | `est_J1`（交叉项 + Young 合并） | ✅ |
| 🔶 | `J_2` | `j2_combine`、`j2_telescope` | ✅ |
| ⬜ | Sobolev (c) | `interp_average`、`two_point_bound`、`sum_abs_sq_le`、`sobolev_interp` | ✅ |
| ⬜ | H3(1) `δ_tw` | `h3_dtw` | ✅ |
| ⬜ | H3(2) Neumann | `h3_neumann_endpoint` | ✅ |
| ⬜ | H3 时间求和 | `h3_sum_budget`、`h3_sum_budget_le` | ✅ |
| ⬜ | `J_6` 端点预算 | `j6_combine`、`j6_combine_uniform` | ✅ |

**最终统计**：167 条定理、0 `sorry`、0 `axiom`、`lake build` 18419 jobs 通过。

### 陈述层面的三点说明（供核对论文）

1. **`J_i` 的形式**：Lean 里写成"吸收后的两项之和"（如 `est_J1` 的 RHS 是
   `(1/(4R_f²))(n₁²+n₂²) + 4C_b(S²+D²) + n₁² + n₂²/R_f⁴`），
   而 md 写成 `(ε/…)𝓣 + E_c(ε)(…)`。两者是同一不等式的不同记法
   （`E_c(ε)` 就是这些系数的合并记号）。
2. **Taylor 数据层**：`lean_4.md` 的 Lemma 2.1–2.3、3.1、4.1 的余项界以 Taylor 数据为假设，
   与旧 `fvm` 工程的处理一致。
3. **`ℝ` 值模型**：全部定理在标量 / `Grid → ℝ` 层面，未引入测度论或 Sobolev 空间。