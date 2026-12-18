# Theorem 1 形式化进度盘点（round 332 / 887 FVMNew theorems / 全 Lean 1109 定理）

> **计数更正（round 28）**：此前 binder 计数使用了 ASCII-only 正则，漏掉
> 8 条 Unicode 命名假设 `hΔt, hδT1, hδC1, hδW1, hδbT01, hδbTM1, hδbC01, hδbCM1`。
> 此前报告数均少计 8；当前实际 binders 为 **96**。

## 已闭合的主链

1. **精确关系 → 九条误差方程**（`ExactInterior.lean`）
   - `ExactInteriorData`：九条精确单元关系（T/Ca/W 内点 + 六条边界）及显式 RT 定义；
   - `masterErrorEqsFull_of_exactInterior`：`ExactInteriorData` + `CoupledSchemeNew` ⇒ `MasterErrorEqsFull`。
2. **显式 RT → J 分量**（`ExactBudget.lean`, `ExactBudgetCW.lean`）
   - T 行：`TrtComp_exactRT_T_eq_budget`；
   - Ca 行：`CartComp_exactRT_C_eq_budget`；
   - W 行：`WrtComp_exactRT_W_eq_budget`；
   - 三行合并：`budget_eq_of_exactInterior`，以及 `hbudget_of_exactInterior`。
3. **跨层桥接与 Theorem 1 wrapper**（`ExactFamily.lean`, `Theorem1FromExactFamily.lean`）
   - `masterErrorEqsFull_all_of_exactFamily`：精确数据族 + `CoupledSchemeNew` ⇒ 所有层 `MasterErrorEqsFull`；
   - `hbudget_all_of_exactFamily`：所有层 `hbudget` 不等式；
   - `theorem1_of_exactFamily`：直接调用 `theorem1_of_budget_Full`，`hE/hbudget` 由精确族自动给出。

## 已归约的论文估计前提

| 前提 | 归约到 | Lean 定理/定义 |
|---|---|---|
| `hTseq` | 全局系数下界 + `radLHS = (2/Rf²)dtEtaSq` | `hTseq_of_coeff_bounds_rad`, `hTseq_of_coeff_bounds` |
| `hvar` | 系数时间变化界 + 正下界 | `hvar_of_coeff_time_bounds` |
| `hH2` | 逐层 H2 估计 | `hH2_of_perLayer`, `hH2_of_perLayer_Tseq`, `hH2_Tseq_of_perLayer` |
| `hT2le` | 逐层 `T2 ≤ Tseq` | `hT2le_of_pointwise_le` |
| `h1` | `J1_le_pieces`（`GamS=0`） | `h1_of_J1_le_pieces` |
| `h2` / `hJ2` | `J2_le_j2form`，取 `J2RHS=J2RHSOf` | `J2RHSOf`, `hJ2_of_J2RHSOf`, `h2_of_J2_le_j2form` |
| `h3`, `h4` | `J3_le_ledger` / `J4_le_ledger`（`epsScale` 缩放） | `h3_of_J3_le_ledger`, `h4_of_J4_le_ledger` |
| `h5` | `J5_le_est_assembled`（`epsScale5=eps/3`） | `h5_of_J5_le_est_assembled` |
| `h6` | 逐层 `J6_le_ledger` + 时间求和（`epsScale6`） | `h6_of_J6_le_ledger` |
| `h7` | 逐层 `|J7| ≤ c(dx²+dt)` + `J7_time_sum_bound` | `h7_of_J7_time_sum_bound` |

## 仍未从实际模型推出的输入

* **`hC`**：`C1..C7` 的 E_c 吸收到 `CE',Csum',M2'` 的账本不等式；已有
  `hC_of_telescoping_bounds`（逐层能量差 + H/E 预算 + D² 界 ⇒ `hC`）、
  `hC_of_constant_bounds`（常数界吸收到 `M2'·D2`）与零账本特例
  `hC_of_zeroC`，以及混合型 `hC_of_mixed_bounds`；尚需把显式 `C_i` 的界整理成该逐层/常数形式。
  另有分项版 `hC_of_component_bounds`，可直接接收 `h1–h7` 各自的 `C_i` 界。
* **系数界 / 系数时间变化界**（供 `hTseq/hvar/hH2` 使用）与具体模型参数（如
  `cmac, cmin, eps0, Kmax, ...`）的实例化；
* `h1` 的径向参数 `tq=q·Rb`, `tR≤2/Rf²·n2n1`, `q²≤4/Rf²(n1²+n2²)`,
  `Rb²≤Cb(S²+D²)` 已证对任意 `tq,tR` 与 `Rf>0` 可满足
  （`exists_J1_radial_params`），只需在应用 `h1_of_J1_le_pieces` 时取该存在性参数；
  具体可取 `radialN Rf tq tR`，并有自动选参版 `h1_of_J1_le_pieces_auto`。
* 各 `J` 估计的显式小参数条件（`epsScale` 缩放后的 `ε≤3`、`CG·Δt≤ε/3`、
  系数/斜率界、`hcap` 等）；
* 截断余项 `R1,R2,R3` 的 Taylor 正则性估计（仍按论文作为数据/假设）；
* 初值 `Hglob 0 =0`、`Hglob≥0`、`E≥0`、`Tseq≥0` 等最终非负性条件。

## 构建状态

`lake build` 成功；`FVMNew` 共 **698** 条 `theorem`，0 `sorry`，0 自定义 `axiom`。
同次审计：`FVM`（23 个 lean 文件）0 `sorry` / 0 `axiom` / 0 `admit`；
`FVMNew`（132 个 lean 文件）0 `sorry` / 0 `axiom` / 0 `admit`。
`#print axioms` 检查：`theorem1_of_exactFamily`、`hC_of_component_bounds`、
`hC_of_named_component_bounds_hvar_C2expr_named` 仅依赖标准公理
`[propext, Classical.choice, Quot.sound]`（无自定义 axiom）。

## `hC` 组件槽位映射（汇入 `hC_of_component_bounds`）

| 槽位 | 组件界来源 | 界形式（逐层） | 系数 |
|---|---|---|---|
| `C₁` | `h1_of_J1_le_est`, `C1_mixed_absorption_const`, `C1_slot_bound` | `C1const+C1coef·(E0^k+E0^{k+1})` → 混合型 | `a=C1coef, b=2C1coef/Δt, K=C1const` |
| `C₂` | `C2_variable_absorption`（`hvar` 驱动，`hC2eq` + 非负假设；`C2expr`/`C2expr_eq` 为余项定义） | `dt·C₂ ≤ (C+1/Δt+C·Δt·Cvar)dt(H^{k+1}+H^k+E0^k)` | `a=0, b=C+1/Δt+C·Δt·Cvar` |
| `C₃` | `C3_le_Hglob_absorption`, `Hglob_bound_to_slot`, `C3_slot_bound` | `C₃ ≤ K3·Hglob^{k+1} ≤ K3(H^{k+1}+H^k+E0^k)` | `a=0, b=K3/Δt` |
| `C₄` | `C4_le_const_absorption`, `C4_slot_bound` | 纯常数 `K4` | `a=b=0, K=K4` |
| `C₅` | `C5_mixed_absorption`, `C5_slot_bound` | `C5coef·(E0^k+E0^{k+1})+CD·D2` → 混合型 | `a=C5coef, b=2C5coef/Δt, K=CD·D2` |
| `C₆` | `C6_weighted_const_absorption` | `dt·ΣC₆^k ≤ Te·K6`（常数） | `a=b=0, K=Te·K6` |
| `C₇` | `h7_of_J7_time_sum_bound`, `C7const` | 纯常数 `C7const=Te·c·(dx²+Δt)` | `a=b=0, K=C7const` |

将各行代入 `hC_of_component_bounds`，取 `E=E0`，即可得到
`CE'`、`Csum'`、`M2'` 显式的 `hC`（`hC_of_component_bounds` 的输出形式）。
该代入已固化为 `HLedgerReduction.hC_of_named_component_bounds`。
把 `C₂` 行换成 `hvar` 驱动的系数后，另有
`HLedgerReduction.hC_of_named_component_bounds_hvar`（其中 `Csum'` 增 `C·Δt·Cvar` 项）。
取 `C2 := C2expr` 的特化版为
`HLedgerReduction.hC_of_named_component_bounds_hvar_C2expr`（无需再传 `C2` 与 `hC2eq`）。
最终吸收常数 `CE'`、`Csum'`、`M2'` 已分别命名为 `hCCE`、`hCCsum`、`hCM2`。

### 最后组装配方（待执行的实例化）

1. 取 `C2 := fun k => C2expr ... k C`，`hC2eq := C2expr_hC2eq`；
2. 取 `C1 := fun k => C1const + C1coef·(E0^k+E0^{k+1})`，`hC1 := C1_slot_bound`；
3. 取 `C3` 为 `C3_le_Hglob_absorption` 左端表达式，`hC3 := C3_slot_bound`；
4. 取 `C4` 为 `C4_le_const_absorption` 左端表达式，`hC4 := C4_slot_bound`；
5. 取 `C5 := fun k => C5coef·(E0^k+E0^{k+1})+CD·D2`，`hC5 := C5_slot_bound`；
6. 取 `C6 m := dt·Σ_{k≤m} C6layer(k)`，`hC6` 由 `C6_weighted_const_absorption` 给出
   （`K6 = Te·C6const`）；
7. 取 `C7 := fun _ => C7const c Te dx dt`，`hC7` 为 `le_rfl`（`K7=C7const`）。

把上述七项连同 `hHg1nn/hBnd1nn/hBnd0nn/hvar` 传进
`hC_of_named_component_bounds_hvar`，即可得 `hC`。

### 全槽位汇聚定理（已证）

`FVMNew/HCFullSlots.lean` 的 `hC_of_all_slots` 已把上述配方全部落地：
取 `C1expr..C5expr`、`C6seq`、`C7seq`，用 `C1_slot_bound`、`C3_slot_bound`、
`C4_slot_bound`、`C5_slot_bound`、`C6_slot_bound_l`、`C7_slot_bound` 以及
`C2_variable_absorption`（经 `C2expr_eq` 与 `hvar`），得到 `hCCE/hCCsum/hCM2`
形式的 `hC` 结论，常数分别为
`C1const`、`C3K`、`C4K`、`C5K`、`C6K`、`C7const`。

## 与 `theorem1_of_exactFamily` 对接（下一步）

`hC_of_all_slots` 的结论直接对应 `theorem1_of_exactFamily` 的 `hC` 参数：取
`E := fun k => E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)`，
`C1 := C1expr ...`，`C2 := C2expr ...`，`C3 := C3expr ...`，
`C4 := C4expr ...`，`C5 := C5expr ...`，`C6 := C6seq ...`，`C7 := C7seq ...`，
以及 `CE' := hCCE ...`、`Csum' := hCCsum ...`、`M2' := hCM2 ...`。
其余 `hH2/hTseq/hvar/hT2le` 等参数保持不变。尚未写出把 `hC_of_all_slots`
注入 `theorem1_of_exactFamily` 的最终包装定理。

### Theorem 1 全槽位包装定理（已证，round 114）

`FVMNew/Theorem1AllSlots.lean` 的 `theorem1_of_exactFamily_allSlots`
已把上述方案落地：在 `theorem1_of_exactFamily` 的输入（外加 `hEdef`、
`hC1def..hC7def`、`hCEdef`、`hCSdef`、`hM2def` 与槽位原始假设）下，
由 `hC_of_all_slots` 直接得到 Theorem 1 的完整结论。

### 公理依赖审计（round 115）

`#print axioms FVMNew.hC_of_all_slots` 与
`#print axioms FVMNew.theorem1_of_exactFamily_allSlots` 均只依赖
`[propext, Classical.choice, Quot.sound]`（无自定义 axiom）。

Wrapper 强化（round 120）：`theorem1_of_exactFamily_allSlots` 已把
`hM2' : 0 ≤ M2'` 与 `hCsum' : 0 ≤ Csum'` 两个非负假设删除，改为在证明中用
`hM2def`/`hCSdef` 与 `hCM2_nonneg`/`hCCsum_nonneg` 自动推出。

Wrapper 再强化（round 121）：`hD2 : 0 ≤ D2` 也已从
`theorem1_of_exactFamily_allSlots` 的签名中删除，改由更强的 `hD2pos : 0 < D2` 推出。

Wrapper 去 `h7`（round 124）：`FVMNew/Theorem1AllSlotsNoH7.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7` 用 `h7_of_J7_le_const_l_te` 替换了 `h7` 假设；
新增 `hJ7b : ∀k≤l, |J7 k| ≤ c7(Δx²+Δt)`、`hT2nn : ∀m≤l, 0≤ΔtΣ T2 k`、
`hTe_succ : (l+1)Δt≤Te`，证明中用 `hJ7` 等式把 `J7` 序列改写为 `FVMNew.J7` 函数。

Wrapper 去 `h6`（round 125）：`FVMNew/Theorem1AllSlotsNoH7H6.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7_h6` 进一步用 `h6_of_J6_le_ledger_C6seq`
替换 `h6` 假设；新增 `hEta6 : ∀k, 0≤2/Rf²·dtEtaSq k` 与
`dKeT/dDCa/dDwW/dDnCa` 的逐层平方界（`hdKe6, hdD6, hdDw6, hdD06, hdDM6`）。

`hT2le` 点态化（round 126）：`FVMNew/Theorem1AllSlotsNoH7H6T2.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7_h6_t2` 用点态界
`hT2pw : ∀k, T2 k ≤ Tseq ... k` 经 `hT2le_of_pointwise_le` 推出 `hT2le`，
从而去掉汇总假设 `hT2le`。

再消去 `h4`（round 127）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4` 用 `h4_of_J4_le_ledger`
从 `dAT/dBCa/dDCa/dDwW` 的平方界（`hdA4, hdB4, hdD4, hdDw4`）推出 `h4`；
`hEta6` 复用自 `h6` 消去时的假设。

再消去 `h3`（round 128）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3` 用 `h3_of_J3_le_ledger`
从 `hAT3/hAC3/hDivD3/hDivW3` 推出 `h3`；`hEta6` 再次复用。

再消去 `h5`（round 129）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5` 用
`h5_of_J5_le_est_assembled` 从 `J5` 各项逐层界（`hG5/hlam5/hCv5/heps2b/hrho5/hR1b/hR2b/hR3b/hD2b`
及 `hΔt,hA0,hB0,hAC,hBC,hCG1,hCGt,heps1,hc1,hc2,hc3,hEtaSqN`）推出 `h5`。

再消去 `h1`（round 130）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1.lean` 的
`theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1` 用
`h1_of_J1_le_est`，新增 `q,Rb` 径向参数与 `hqeq1/htR1/hq21/hRb21`、`hGerr1`、
`hT2k_nn` 后推出 `h1`；`C1const/C1coef` 展开匹配 `C1expr`。

再消去 `h2` 与 `hJ2`（round 131）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2.lean`
的 `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2` 新增
`hJ2eq : J2RHS = J2RHSOf` 及 `hAT2/hAC2/hAW2/hcap2`，用 `h2_of_J2_le_j2form`
推出 `h2`，用 `hJ2eq` 推出 `hJ2`。

再消去 `hTseq`（round 132）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2Tseq.lean`
的 `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq` 用
`hTseq_of_coeff_bounds_rad` 从系数正下界、`c0≤cmac`、`radLHS=(2/Rf²)dtEtaSq`
等输入推出 `hTseq`。

再消去 `hH2`（round 133）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2.lean`
的 `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2` 新增
`Kmax` 及 `hKmax0, hKeq, h2layer`，并由 `hCEdef`/`hCCE_nonneg` 推出 `Cend`，
调用 `hH2_of_perLayer` 得到 `hH2'`。

再消去 `hvar`（round 134）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2Var.lean`
的 `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var` 新增
`vT..vbCM, cTv..cBCM` 与系数时间变化界、正下界及 `hCvareq`，用
`hvar_of_coeff_time_bounds` 得到 `hvar'`，在先前的 `hC'` 证明与最终调用中均使用 `hvar'`。

消去冗余假设（round 136）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed.lean`
的 `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red`
不再假设 `hTe`, `hCvar`, `hH0`：分别由 `hTe_succ` 推出 `l·Δt≤Te`、由
`hCvareq` 与 7 个非负分数推出 `0≤Cvar`、由 `hY0+hHnn+hEnn` 与
`add_eq_zero_iff_of_nonneg` 推出 `Hglob 0=0`。文件设 `maxHeartbeats 1000000`。

再消去 `hCG`/`hK`（round 137）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed2.lean`
的 `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red2`
不再假设 `hCG`（由 `hCG1 : 1≤CG` 推出）与 `hK`（由 `hKeq,hKmax0,hc0` 推出）。

再消去七个非负性假设（round 138）：`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed3.lean`
的 `..._var_red3` 不再假设 `hST,hSC,hSW,hSB0,hSBM,hSa_nn,hSw_nn`；
它们在 `k=0≤l` 处由 `hslopeT/hslopeC/hslopeW/hb0/hbM/hSa/hSw` 与
平方（或 `slopeSq`）非负性推出。

再消去 12 个非负性假设（round 139）：`FVMNew/...VarRed4.lean` 的 `..._var_red4`
不再假设 `hAmaxT,hAmaxC,hKA,hKB,hcTm,hcC,hcT,hK1s..hK5s`；它们由
`hAT3/hAC3/hdA4/hdB4/hmuT/hmu/hlam5/hdKe6/hdD6/hdDw6/hdD06/hdDM6` 在 0 点取值推出。

再消去 `hc7`（round 140）：`FVMNew/...VarRed5.lean` 的 `..._var_red5` 由
`hJ7b 0` 与 `dx²+dt>0` 推出 `0≤c7`。

再消去 `hCD`（round 141）：`FVMNew/...VarRed6.lean` 的 `..._var_red6` 由
`hD2b 0` 的左端非负（`l2sq_nonneg`、派生 `hK1s0..hK3s0`、`epsScale5≥0`）与
`D2>0` 推出 `0≤CD`。

再消去 `hT1nn`（round 142）：`FVMNew/...VarRed7.lean` 的 `..._var_red7` 由
`Tseq_nonneg` 与 `hEta6` 推出 `∀k,0≤Tseq ... k`。

最终 endpoint 短名（round 143）：`FVMNew/Theorem1Endpoint.lean` 用
`alias theorem1_endpoint := theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red8`
提供稳定的最终定理入口名。`hT2k_nn` 不能由 `hT2nn` 推出（部分和为正不推出单项为正），
因此保留为输入；round 146 进一步用等式 `hT2eq : T2 = Tseq`（取 `T2 := Tseq`）替代
`hT2nn/hT2pw/hT2k_nn` 三个输入，三个界改由 `hT2eq` 与 `hT1nn0` 推出。新 wrapper
`..._var_red8` 的显式 hypothesis binders 由 159 降到 157。

继续消去可推导假设（round 147，新 goal round 2）：
`..._var_red9` 用 `hwT/hwC/hwW` 与 `hdx` 推出 `hAT2,hAC2,hAW2`；
`..._var_red10` 展开 `gradT/gradC/gradW` 并用同一组槽位权界推出
`hgradT,hgradC,hgradW`；`..._var_red11` 由 `heps6` 推出 `heps1`。
最终 `theorem1_endpoint` 改指向 `..._var_red11`，显式 binders 降到 **150**。

用 `FVM.Params` 自带正性字段代替输入（round 148，新 goal round 3）：
`..._var_red12` 将 `Rf` 替换为 `p.Rf`、`eps0T` 替换为 `p.eps0`，并分别由
`p.hRf`、`p.heps0_lt_one`、`p.hrho.le` 推出 `hRf, heps0T, hrhoT`。
最终 `theorem1_endpoint` 指向 `..._var_red12`，显式 binders 降到 **147**。

用槽位权界推出 `cTv/cCv/cWv` 相关项（round 149，新 goal round 4）：
`..._var_red13` 取 `cTv = cCv = cWv = 1`，将 `hcTv0/hcCv0/hcWv0` 变为平凡，
并由 `hwT/hwC/hwW` 展开 `coeffT/coeffC/coeffW` 推出 `hlT1/hlC1/hlW1`。
最终 `theorem1_endpoint` 指向 `..._var_red13`，显式 binders 降到 **141**。

由 `hKeq` 与 `hCsum_nn` 推出 `hM0pos`（round 150，新 goal round 6）：
`..._var_red14` 由 `hCEdef/hCCE_nonneg` 得 `CE'≥0`，从而 `(1/2+CE')^2>0`，
结合 `hKmax0,hc0` 得 `K>0`，再由 `hCsum_nn` 得 `0 < (max Cvar 0 + Csum')+K`；
`hM0pos` 从输入端删除，显式 binders 降到 **140**。

由 μT/μC 下界推出边界项非负（round 151，新 goal round 7）：
`..._var_red15` 展开 `Bnd`，由 `hmuTminT,hmuTlowT,hmuCminT,hmuClowT` 与
`p.hRt0,RtM_pos p,p.hRd0,RdM_pos p` 推出 `hbnd,hbnd0`；两者从输入端删除，
显式 binders 降到 **138**。

由 `E0` 定义推出 `hEnn`（round 152，新 goal round 8）：
`..._var_red16` 展开 `hEdef`/`E0`，由 `l2sq_nonneg` 与 `hEtaSqN` 得 `∀k,0≤E k`；
`hEnn` 从输入端删除，显式 binders 降到 **137**。

由梯度与边界项推出 `hHnn`（round 153，新 goal round 9）：
`..._var_red17` 对任意 `k,m` 推出 `0≤gradT/gradC/gradW` 从而 `0≤Hgrad`，
配合 `hbnd_any` 与 `Hbdy = Hgrad + Bnd`（`Hglob_zero/Hglob_succ`）得到
`∀k,0≤Hglob … k`；`hHnn` 从输入端删除，显式 binders 降到 **136**。

由 `h2layer 0` 推出 `hY0`（round 154，新 goal round 10）：
`..._var_red18` 中 `h2layer 0` 的空和给出 `E 0 ≤ 0`，结合 `E 0 ≥ 0` 得 `E 0 = 0`；
于是三个 `sub2` 在 `k=0` 处逐点为 0，从而 `Hgrad 0 0 = Bnd 0 0 = 0`、`Hglob 0 = 0`，
最终 `Hglob 0 + E 0 = 0`。`hY0` 删除，显式 binders 降到 **135**。

代入 `K` 的显式公式消去 `hKeq`（round 155，新 goal round 11）：
`..._var_red19` 将 `K` 全局替换为 `Kmax * 16 * (1 / 2 + CE') ^ 2 / c0`，
`hKeq` 变为自反等式并从签名删除；`hK0/hKpos` 的证明改为直接对显式公式证非负/正；
显式 binders 降到 **134**。

代入 `Cvar` 的显式公式消去 `hCvareq`（round 156，新 goal round 12）：
`..._var_red20` 将 `Cvar` 全局替换为
`vT/1 + vC/1 + vW/1 + vbT0/cBT0 + vbTM/cBTM + vbC0/cBC0 + vbCM/cBCM`，
`hCvareq` 变为自反等式并删除；`hCvar0` 改为直接证明该和为非负；
显式 binders 降到 **133**。

内联能量序列 `E`（round 157，新 goal round 13）：
`..._var_red21` 定义 `Eseq M dx Tex T Caex Ca Wex W etaSq`（即 `E0` 的 lambda 形式），
全局替换 `E` 并删除 `hEdef`；相关证明改为 `unfold Eseq E0` 或直接引用局部 `hEnn`；
显式 binders 降到 **132**。

内联 `C1..C7` 的定义（round 158，新 goal round 14）：
`..._var_red22` 用 `hC1def..hC7def` 的右端 lambda 全局替换 `C1..C7`，
删除七个定义等式并相应调整 `hC'` 与 `h1'..h7'` 的 `simpa`；
显式 binders 降到 **125**。

内联 `CE', Csum', M2'` 的定义（round 159，新 goal round 15）：
`..._var_red23` 用 `hCCE`, `hCCsum`, `hCM2` 表达式替换 `CE',Csum',M2'`，
删除 `hCEdef,hCSdef,hM2def` 并调整 `hCsum_nn/hM0pos/hM2_nn/hCE0/hC'` 证明；
同时本文件重新命名能量缩写为 `Eseq23` 以避免重复定义；
显式 binders 降到 **122**。

内联 `T2` 的 `Tseq` 表达式（round 160，新 goal round 16）：
`..._var_red24` 用
`Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) ... dtEtaSq`
替换 `T2`，删除 `hT2eq`，并把局部 `hT2k_nn/hT2pw/hT2nn` 的证明改为直接由
`hT1nn0`/`le_refl` 得到；本文件能量缩写重命名为 `Eseq24`；
显式 binders 降到 **121**。

内联 `radLHS` 并删除 `hradT`（round 161，新 goal round 17）：
`..._var_red25` 用 `fun k => 2 / p.Rf ^ 2 * dtEtaSq k` 替换 `radLHS`，
`hTseq'` 调用处用局部 `hradT := fun _ => rfl`；
本文件能量缩写重命名为 `Eseq25`；显式 binders 降到 **120**。

用 `hfam` 字段表达式替换四个兼容变量（round 162，新 goal round 18）：
`..._var_red26` 将 `GamEx,dTGamEx,HEx,GamSExact` 分别替换为
`fun k => (hfam k).GamE` 等，删除 `hGam,hdTGam,hHE,hGS` 四个等式；
最终调用处用局部 `rfl` 等式满足接口；本文件能量缩写重命名为 `Eseq26`；
显式 binders 降到 **116**。

用 `hfam` 字段表达式替换 `R1,R2,R3`（round 163，新 goal round 19）：
`..._var_red27` 将 `R1,R2,R3` 替换为 `fun k => (hfam k).R1` 等，删除
`hR1,hR2,hR3`，并在 `h5_of_J5_le_est_assembled` 调用的命名参数处保持参数名
正确（同时保护了 `.R1/.R2/.R3` 字段访问）；本文件能量缩写重命名为 `Eseq27`；
显式 binders 降到 **113**。

用 `hfam` 字段与 `dtDiff` 表达式替换六个兼容变量（round 164，新 goal round 20）：
`..._var_red28` 将 `CvEx,epsEx,rhosEx,dTEx,dCaEx,dWEx` 分别替换为
`fun k => (hfam k).CvE`、`fun k => (hfam k).epsE`、
`fun k j => p.rho * (1 - (hfam k).epsE j)`、`fun k => dtDiff dt (hfam k).Tex k`、
`fun k => dtDiff dt (hfam k).Caex k`、`fun k => dtDiff dt (hfam k).Wex k`；
删除 `hCvE,hepsE,hrhosEx,hdTEx,hdCaEx,hdWEx` 六条等式；
本文件能量缩写重命名为 `Eseq28`；显式 binders 降到 **107**。

内联 `J2RHS` 的 `J2RHSOf` 表达式并删除 `hJ2eq`（round 165，新 goal round 21）：
`..._var_red29` 用 `fun k => J2RHSOf ... k` 替换 `J2RHS`，`h1'` 直接由
`le_rfl` 得，`h2'` 由 `h2_of_J2_le_j2form` 与 `C2expr` 化简直接得；
本文件能量缩写重命名为 `Eseq29`；显式 binders 降到 **106**。

内联 `J4,J6,J7` 并删除 `hJ4,hJ6,hJ7`（round 166，新 goal round 22）：
`..._var_red30` 用 `fun k => FVMNew.J4/J6/J7 … (hfam k) …` 替换这三个序列变量，
局部 `hJ4eq/hJ6eq/hJ7eq` 由 `simp [hTex k,hCaex k,hWex k]` 直接证明，
最终调用处用局部 `rfl` 等式提供 `hJ4/hJ6/hJ7`；
本文件能量缩写重命名为 `Eseq30`；显式 binders 降到 **103**。

由 `heps32` 与 `hc01` 推出 `heps6`（round 167，新 goal round 23）：
`..._var_red31` 中 `eps ≤ c0/32 ≤ 1/32 ≤ 1/6`，删去 binder `heps6`，
并改为局部 `have heps6`；本文件能量缩写重命名为 `Eseq31`；
显式 binders 降到 **102**。

由 `hδ*1` 在 `(k,i)=(0,0)` 的取值推出七个变化常数非负（round 168，新 goal round 24）：
`..._var_red32` 中由 `0 ≤ |差| ≤ dt * vT` 与 `dt>0` 得 `0≤vT`，同理得
`hvC,hvW,hvbT0,hvbTM,hvbC0,hvbCM`；这七个 binder 删除并改为局部 `have`；
本文件能量缩写重命名为 `Eseq32`；显式 binders 降到 **95**。

由绝对值界在 `(0,0)` 推出 `hc1,hc2,hc3`（round 169，新 goal round 25）：
`..._var_red33` 中 `0 ≤ |…| ≤ c1`（及 `c2,c3`）⇒ `0≤c1,c2,c3`；
三个 binder 删除改为局部 `have`；本文件能量缩写重命名为 `Eseq33`；
显式 binders 降到 **92**。

用正部 `max A 0, max B 0` 推出 `hA0,hB0`（round 170，新 goal round 26）：
`..._var_red34` 中在 `h5` 调用处把 `A,B` 截断为 `max A 0,max B 0`；
由原 `hG5` 得截断后的 `hG'`，由原 `hAC,hBC` 与 `hCG0` 得截断后的
`hAC',hBC'`；因结论不依赖 `A,B`，最终定理不受影响；
两个 binder 删除；本文件能量缩写重命名为 `Eseq34`；显式 binders 降到 **90**。

由 `heps : 0<eps` 与 `heps32 : eps ≤ c0/32` 推出 `hc0 : 0<c0`（round 171，新 goal round 27）：
`..._var_red35` 删除 `hc0` binder，改为局部 `have hc0 := by nlinarith [heps, heps32]`；
本文件能量缩写重命名为 `Eseq35`；显式 binders 降到 **89**。

在 `S²+D²=0` 分支用 `Cb:=0`、非零分支由 `hRb21 0` 推出 `hCb`（round 172，新 goal round 28）：
`..._var_red36` 删除 `hCb` binder；由 `hRb21 0` 与平方非负得 `0≤Cb`（当 `S²+D²>0`），
退化分支中 `C1const` 与 `Cb` 无关，直接以 `Cb:=0` 调用 `red35`；
本文件复用 `Eseq35`；实际 binders 从 **97** 降到 **96**（修正计数口径）。

条件性 `M≥2` 端点消去 `hKCa,hKW,hKD`（round 173，新 goal round 31）：
新增 `Theorem1TwoLe.lean` / `theorem1_endpoint_of_two_le`：在 `hM2 : 2 ≤ M`
下由 `hDivD3 0 1`、`hDivW3 0 1`、`hdD4 0 1`（`1 ∈ Ico 1 M`）与平方非负
推出 `0≤KCa,0≤KW,0≤KD`，再调用 `red36`。该条件端点实际 binders **93**；
主端点 `theorem1_endpoint` 仍为 `red36`（96 binders），因为 `M=1` 分支未证。

条件 `D2≠0` 端点推广 `M≥2` 端点（round 174，新 goal round 32）：
新增 `Theorem1TwoLeD2ne.lean` / `theorem1_endpoint_of_two_le_D2_ne_zero`：
在 `2≤M` 基础上把 `hD2pos : 0<D2` 换成 `hD2ne : D2≠0`（binder 数仍 93）；
`D2>0` 直接调 `red36_of_two_le`；`D2<0` 时令 `CD'=-CD,D2'=-D2`，
此时 `hD2b` 保持（乘积不变），翻转后的结论经 `hCM2,C5K` 与
`field_simp [hD2ne]` 化回原结论。

主端点版本同样用 `D2≠0` 替代 `hD2pos`（round 175，新 goal round 33）：
新增 `Theorem1Red36D2ne.lean` / `theorem1_endpoint_D2_ne_zero`，
在 `red36` 上做同样的 `D2>0 / D2<0` 分支，96 binders（binder 数不变，
但把 `0<D2` 弱化为 `D2≠0`）。

启动 H1–H3 桥接的采样接口（round 176，新 goal round 34）：
新增 `FVMNew/BridgeSampling.lean`，定义
`sample2 u dx dt k j = u (j*dx) (k*dt)`，并证明
`sub2_sample2`、`dtDiff_sample2` 以及
`FVM.H1.sample_T_mem / sample_Ca_mem / sample_Wtilde_mem`（把 H1 的点态界
转移到采样数组）。该文件尚未接入 `Theorem1Endpoint` 的 96 个输入。

桥接采样接口加入 H2 系数下界（round 177，新 goal round 35）：
`BridgeSampling.lean` 新增 `sample1`（一维采样）以及
`H2.sample_Cv_ge / sample_Ke_ge / sample_Dw_ge`：在 `Wtot` 采样值位于
`[0,WtotTop]`（或 `Wtilde` 采样值属于 `Ω_W`）时，把 H2 的系数下界转移到
`p.Cv(Wtot)`, `p.Ke(Wtot)`, `p.Dw(Wtilde)` 的采样数组上。

采样 Lipschitz 界（round 178，新 goal round 36）：
`BridgeSampling.lean` 新增 `H2.sample_Cv_lip`, `H2.sample_Ke_lip`,
`H2.sample_Dw_lip`, `H3.sample_Weq_lip`, `H3.sample_Gamma_lip`，把 H2/H3
的 Lipschitz 常数转移到采样值上（带相应的 `Wtot` 范围 / `Ω_W` / `Ω_TCa` 假设）。

H3 采样界补充（round 179，新 goal round 37）：
`BridgeSampling.lean` 新增 `H3.sample_Weq_bound`, `H3.sample_H_ge`,
`H3.sample_Gamma_affine`, `H3.sample_dT_lip`。

采样系数数组定义 + ε 下界（round 180，新 goal round 38）：
`BridgeSampling.lean` 新增 `sampledCv`, `sampledKe`, `sampledDw`, `sampledEps`
以及 `H2.sample_eps_ge`（由 `Wtilde` 采样值 ≤ `W_max+δ` 得 `epsMin ≤ ε`）。

H2 采样 `u`/`λ` 界（round 181，新 goal round 39）：
`BridgeSampling.lean` 新增 `H2.sample_u_bound` 与 `H2.sample_lam_bound`。

采样系数数组补充（round 182，新 goal round 40）：
`BridgeSampling.lean` 新增 `sampledU`, `sampledLam`, `sampledGamma`,
`sampledDTGamma`, `sampledH`, `sampledWeq` 六个定义（沿用 round 181 的 750 theorems）。

H2 时间 Lipschitz 采样（round 183，新 goal round 41）：
`BridgeSampling.lean` 新增 `H2.sample_Cv_time_lip`, `H2.sample_Wtilde_time_lip`
以及由 `FVM.eps_sub` 推出的 `H2.sample_eps_time_lip`。

单步时间变差界（round 184，新 goal round 42）：
`BridgeSampling.lean` 新增 `H2.sample_Cv_step_lip`, `H2.sample_Wtilde_step_lip`,
`H2.sample_eps_step_lip`：由时间 Lipschitz 界与 `hdt` 得
`|f(k+1)-f(k)| ≤ L*dt`。注意这仍是对**精确采样系数**的界；论文缺口的离散
系数时间差（G2）需要 `co.Cv` 等与采样值的额外联系，尚未桥接。

首批 E 假设的条件性桥接（round 185，新 goal round 43）：
新增 `BridgeDischarge.lean`：
* `H2.hWepsT_of_sampled_eps`：若 `co.eps = sampledEps p Wtilde dx dt` 且
  采样 `Wtilde ≥ 0`，则得主端点的 `hWepsT : ∀k j, co.eps k j ≤ p.eps0`；
* `H2.hδW1_of_sampled_Dw`：若 `co.Dw = sampledDw p Wtilde dx dt`、
  采样值 ∈ `Ω_W`、全局时间界 `(k+1)dt≤Te`、空间界成立，则得
  `hδW1`（取 `vW := h2.LDw * h2.LW`）。
这两条仍以 `co` 与采样值对齐（G2）为前提，尚未从主端点 binder 删除。

更多条件性 E 桥接（round 186，新 goal round 44）：
`BridgeDischarge.lean` 新增 `H2.hCvT_of_sampled_Cv`（`co.Cv=sampledCv`,
`CminT=h2.Cmin`, `Wtot` 采样在 `[0,WtotTop]` ⇒ `hCvT`）与
`H2.hepslowT_of_sampled_eps`（`co.eps=sampledEps`,
`epsMinT=FVM.epsMin p R`, 采样 `Wtilde≤W_max+δ` ⇒ `hepslowT`）。

`hwW` 条件性桥接（round 187，新 goal round 45）：
`BridgeDischarge.lean` 新增 `H2.hwW_of_sampled_Dw`（`co.Dw=sampledDw`,
`1≤h2.Dwmin`, 采样 `Wtilde∈Ω_W` ⇒ `1≤co.Dw`）。

条件性 sampled-G2 端点（round 188，新 goal round 46）：
新增 `BridgeG2.lean`（结构 `SampledG2`，打包 `co.Cv/eps/Dw` 与采样系数
识别以及所需的 `H2` 范围/时间/空间条件）和
`Theorem1SampledG2.lean` 的 `theorem1_endpoint_of_sampledG2`：
从 `red36` 的 96 个显式 binders 中删去 `hCvT, hepslowT, hWepsT, hδW1, hwW`
（共 5 条），换成一个 `SampledG2` 结构前提，实际显式 binders **92**。
注意：`SampledG2` 自身含 16 个字段；这是结构化条件端点，未把这些字段
展开计入 binder 数，不是无条件假设总数下降。

sampled-G2 端点进一步降至 90 binders（round 189，新 goal round 47）：
由 `hG2.hCminT : CminT=h2.Cmin` 与 `h2.Cmin_pos` 推出 `hCminT : 0≤CminT`，
由 `hG2.hepsMinT : epsMinT=epsMin p R` 与 `h2.epsmin_pos` 推出
`hepsMinT : 0≤epsMinT`；从 `Theorem1SampledG2.lean` 中删除这两个 binder。

sampled-G2 端点继续降至 88 binders（round 190，新 goal round 48）：
`SampledG2` 新增字段 `hcoEpsH : co.epsH=sampledEps`、`hcoU : co.u=sampledU`、
以及 `AmaxT/AmaxC` 的常数对齐；新增 `SampledG2.AT3` 与 `SampledG2.AC3`，
由 H2 的 `eps≤eps0`、`|u|≤u_max` 推出 `hAT3,hAC3`。`SampledG2` 现为
**20 字段**；从 sampled-G2 端点删除 `hAT3,hAC3`，显式 binders 90→88。

sampled-G2 端点降至 86 binders（round 191，新 goal round 49）：
`SampledG2` 增 `hdx : 0<dx`, `hdt : 0<dt` 字段（现 22 字段）；
从端点删除 `hdx,hdt` binder，证明中由 `hG2.hdx`, `hG2.hdt` 提供。
（`hTe_succ : (l+1)dt≤Te` 中的 `Te` 是独立参数而非 `p.Te`，不能由 `hG2.hTe` 推出，
故仍保留该 binder。）

sampled-G2 端点降至 85 binders（round 192，新 goal round 50）：
`SampledG2` 增 `hM : 1≤M` 字段（现 23 字段）；从端点删除 `hM` binder，
证明中由 `hG2.hM` 提供。

`SampledG2.hx0` 去字段化（round 193，新 goal round 51）：
删除 `SampledG2` 的 `hx0` 字段（由 `hdx` 直接推出引理 `SampledG2.hx0`），
结构收紧为 22 字段；显式 binders 仍 85。另记录：`H1` 只给出网格范围内
`Wtilde` 的界，无法替换 `hW0/hWle` 这两个对全部 `k,j` 量化的字段。

端点审计脚本与 sampled-G2 binder 清单（round 194，新 goal round 52）：
新增 `scripts/verify_endpoints.ps1`（核对 5 个 wrapper 的实际 binder 数
96/93/93/96/85、定理数、sorry/axiom），并生成
`SAMPLEDG2_BINDERS.txt`（85 条实际 binder 清单）。运行通过。

sampled-G2 family 端点（round 195，新 goal round 53）：
新增 `BridgeG2Family.lean` 结构 `SampledG2Family`（保留 `hfam` 为参数；
字段包括 `toG2`、`hTex/hCaex/hWex`、`hfam.CvE/epsE` 的采样识别、
`hc1/hc2/hc3 : 0≤c1,c2,c3`），以及 `Theorem1SampledG2Family.lean` 的
`theorem1_endpoint_of_sampledG2Family`（79 binders）：从 85-binder 端点
删去 `hTex,hCaex,hWex,hCv5,heps2b,hrho5` 6 条；`hCv5/heps2b/hrho5`
由 `co.Cv=sampledCv`、`hfam.CvE=sampledCv`（类似 eps）直接推出。

`hfam` 去 binder 化（round 196，新 goal round 54）：
`SampledG2Family` 现把 `hfam` 作为字段（10 字段），wrapper 在签名最前使用
`hG2F`，把后续 binder 类型中的 `(hfam k)` 写成 `(hG2F.hfam k)`，证明中
`let hfam := hG2F.hfam`；family 端点从 79 降到 **78 显式 binders**。

family 端点加入 `M≥2` 分支（round 197，新 goal round 55）：
`SampledG2Family` 增 `hM2 : 2≤M` 字段；由 `1∈Finset.Ico 1 M` 与
`hDivD3,hDivW3,hdD4` 推出 `0≤KCa,0≤KW,0≤KD`，从 family 端点删除这三个
binder，78→**75 binders**。

family 端点的 `D2≠0` 版本（round 198，新 goal round 56）：
新增 `Theorem1SampledG2FamilyD2ne.lean` /
`theorem1_endpoint_of_sampledG2Family_D2_ne_zero`：在 75-binder family
端点上把 `hD2pos : 0<D2` 换成 `hD2ne : D2≠0`（binder 数仍 75）；
证明用 `D2>0 / D2<0` 分支，负分支 `(CD,D2)→(-CD,-D2)` 后由
`hCM2,C5K` 与 `field_simp [hD2ne]` 化回原结论。

`hD2nz` 去 binder 化（round 199，新 goal round 57）：
`SampledG2Family` 增 `D2` 参数与 `hD2nz : D2≠0` 字段（现 12 字段）；
D2ne family 端点删除 `hD2ne` binder，负分支以 `{hG2F with hD2nz := …}`
翻转到 `-D2`，75→**74 binders**。

端点矩阵汇总（round 200，新 goal round 58）：
新增 `ENDPOINT_MATRIX.md`，列出 7 个 endpoint 的文件、别名、显式 binder
数（96/93/93/96/85/75/74）以及 `SampledG2`/`SampledG2Family` 的结构化
字段与已条件性消去的 E 假设；明确声明这些是 conditional-interface
口径，不是展开后假设总数的净减少。端点审计脚本 7 项全部通过。

端到端缺口清单（round 201，新 goal round 59）：
新增 `BRIDGE_TODO.md`：列出 family 端点剩余 74 条 binders 的分类、
`SampledG2`/`SampledG2Family` 已提供字段、以及仍缺的连续解 structure、
`hfam` 的 `ExactInteriorData` 构造、`DiscCoeffs` 的完整构造、G1/G4、
最终范数装配和 `M=1`/`D2=0` 分支。结论：结构化接口前沿已饱和，
下一步需要真实桥接构造而非继续打包假设。

端点审计脚本扩展（round 202，新 goal round 60）：
`scripts/verify_endpoints.ps1` 新增自动 `#print axioms` 检查（7 个 alias），
确认全部仅依赖 `[propext, Classical.choice, Quot.sound]`；运行通过。

SampledG2Family 放电引理命名化（round 203，新 goal round 61）：
`BridgeG2Family.lean` 新增 `SampledG2Family.hCv5`, `.heps2b`, `.hrho5`
三条可复用引理（由 family 的采样识别与 `hc1/hc2/hc3` 推出零差界）；
定理总数 772→775。

MILESTONE 同步现状（round 204，新 goal round 62）：
更新 `MILESTONE.md` 的顶栏与当前前沿：775 theorems / 18682 jobs，
96/85/75/74 endpoints、`ENDPOINT_MATRIX.md`、`BRIDGE_TODO.md`、桥接模块清单；
删除过时的“剩余工作”条目并指向当前缺口清单。

D2=0 分支必要条件（round 205，新 goal round 63）：
新增 `D2ZeroBranch.lean`，证明
`Ksum_eq_zero_of_hD2b_D2_zero`：若 `2≤M`, `D2=0`, `hD2b` 且
`K1s,K2s,K3s,A≥0`，则 `Ico 1 M` 的和严格正并推出
`K1s=K2s=K3s=0`。给出 D2=0 退化分支的一个必要条件（尚未证明该分支）。

D2=0 系数差推论（round 206，新 goal round 64）：
`D2ZeroBranch.lean` 新增 `coeff_diff_eq_zero_of_hD2b_D2_zero`：在
`D2=0`、`2≤M` 与 `hD2b` 下，由已证的 `K1s=K2s=K3s=0` 及
`hdKe6,hdD6,hdDw6` 得 `dKeT=dDCa=dDwW=0`（所有 `j∈range M`），
即精确系数与离散系数在网格点一致。

D2=0 时间差 `l2sq` 消失（round 207，新 goal round 65）：
`D2ZeroBranch.lean` 新增 `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero`：
在 `D2=0`,`2≤M`,`hD2b`,`hdKe6,hdD6,hdDw6` 且 `c1,c2,c3 ≠ 0` 时，
`hD2b` 在 `k=0` 的三个时间差 `l2sq` 项
（`Tex,Caex,Wex`）均为 0。

`l2sq=0` 的逐点化（round 208，新 goal round 66）：
`D2ZeroBranch.lean` 新增 `eq_zero_of_l2sq_eq_zero`（权重严格正，
`l2sq=0` ⇒ 对 `j≤M` 逐点为 0）以及
`dtDiff_eq_zero_of_hD2b_D2_zero`（D2=0 且 `c1,c2,c3≠0` 时，
`dtDiff dt (hfam 0).Tex/Caex/Wex 0 j = 0` 对所有 `j≤M`）。

全时间层 D2=0 时间差消失（round 209，新 goal round 67）：
新增参数化 `l2sq_dtDiff_eq_zero_at_of_hD2b_D2_zero`（对任意 k）与
`dtDiff_eq_zero_all_of_hD2b_D2_zero`：若对**所有 k** 都有 `hD2b k`、
`D2=0`、`2≤M`、`c1,c2,c3≠0` 且 `hdKe6/hdD6/hdDw6`，则
`dtDiff dt (hfam k).Tex k j = 0`（及 Caex/Wex）对所有 `k`、`j≤M` 成立。
即 D2=0 会迫使精确解在全部时间层的时间差为零（精确解时间常数）。

全量验证记录（round 210，新 goal round 68）：
`scripts/verify_endpoints.ps1` 完整运行（含 `lake build`、7 端点 binder 数、
定理数、sorry/axiom、7 个 alias 的 `#print axioms`）通过并输出 `OK`；
新增 `VERIFICATION.md` 记录命令、结果与审计边界。

M=1 分支基本事实（round 211，新 goal round 69）：
新增 `M1Branch.lean`：`Ico_one_one_eq_empty`, `sum_Ico_one_one`,
`range_one_eq_singleton`，以及 `M1_hD2b_reduce`（M=1 时 `hD2b` 的
`Ico 1 M` 项消失，不等式等价于 `A ≤ CD*D2`）。说明 M=1 分支中
`hDivD3/hDivW3/hdD4/hdDw4` 的约束为空、`hD2b` 不提供 Ksum 约束。

当前审计刷新（round 212，新 goal round 70）：
在 M=1 分支文件后重新完整运行 `verify_endpoints.ps1`（build + 7 端点 +
axioms），结果 `OK`；`VERIFICATION.md` 更新为 786 theorems / 18686 jobs。

D2=0 必要条件汇总定理（round 213，新 goal round 71）：
新增 `D2_zero_necessary_conditions`：把 `coeff_diff_eq_zero` 与
`dtDiff_eq_zero_all` 合并为一条定理（∀k,j∈range M 三个系数差为0，
且 ∀k,j≤M 三个时间差为0）。

中文进度总报告（round 214，新 goal round 72）：
新增 `PROGRESS_CN.md`，汇总当前 787 定理 / 96-85-75-74 endpoints、
已验证内容、D2=0 与 M=1 分支进展、真实桥接缺口与不建议继续结构化打包的结论。

审计/矩阵刷新（round 215，新 goal round 73）：
在 D2=0 汇总定理之后重新完整运行 `verify_endpoints.ps1`（787 theorems,
18686 jobs, 7 endpoints, 7 alias axioms）输出 `OK`；`VERIFICATION.md` 与
`ENDPOINT_MATRIX.md` 更新至 round 73，并加入 D2=0/M=1 分支最新结论。

`ExactInteriorData` 存在性构造（round 216，新 goal round 74）：
新增 `ExactExistence.lean` 的 `exists_exactInteriorData`：对任意
`2≤M`、任意选择 `Tex,Caex,Wex,CvE,epsE,KeE,DHalfE,DwE,…` 等精确数组，
通过把余项吸收进 `R1,R2,R3` 的逐点分段定义，可构造
`ExactInteriorData p M N dx dt co k`，并保持八个指定字段相等。
这说明 `hfam` 不是精确数组存在性的额外假设；真正内容是余项界
（`hR1b,..,hD2b`）与采样识别。

ExactExistence 加强（round 217，新 goal round 75）：
`exists_exactInteriorData` 现在断言全部 15 个精确数组字段
（`Tex,Caex,Wex,CvE,epsE,epsHE,uE,KeE,DHalfE,DwE,GamE,dTGamE,HE,GamSExact,DnodeE`）
均与给定参数相等（此前只断言 8 个）。

`SampledG2Family` 存在性（round 218，新 goal round 76）：
新增 `SampledG2Family.exists_of_sampledG2`：给定任意 `SampledG2`、
`2≤M`、`D2≠0`、`c1,c2,c3≥0` 和公共数组 `Tex,Caex,Wex`，可用
`exists_exactInteriorData`（取 `CvE=sampledCv`, `epsE=sampledEps`，
其余精确数组取 0）构造一个 `SampledG2Family`，其 `toG2` 等于原 `G2`。
这说明 sampledG2Family 接口在任意采样基座上可满足。

SampledG2Core 端点（round 219，新 goal round 77）：
新增 `SampledG2Core` 结构（6 个字段：`toG2,hM2,hD2nz,hc1,hc2,hc3`），
并用 `Classical.choose` 定义 `SampledG2Core.family`（由
`exists_of_sampledG2` 构造 family，含 `hfam`）。
由 family 75/74 端点派生出：
- `theorem1_endpoint_of_sampledG2Core`（75 binders，6 字段结构）；
- `theorem1_endpoint_of_sampledG2Core_D2_ne_zero`（74 binders，6 字段结构）。
显式 binder 数不变，但结构假设从 12 字段降为 6 字段，`hfam/hTex/hCaex/
hWex/hfamCv/hfamEps` 不再作为字段假设（`hfam` 由构造给出）。
注意：`SampledG2Core.family` 选的是 canonical family（其余精确系数数组取 0，
残差由 ExactExistence 定义）；核心端点中的 binder 类型随之变化，因此它是
一个不同（更小接口）的条件命题，不是原任意 `hfam` 端点的直接逻辑弱化。

Core 端点诚实性说明（round 220，新 goal round 78）：
在 `ENDPOINT_MATRIX.md`, `BRIDGE_TODO.md`, `PAPER_ASSUMPTION_AUDIT.md`,
`PROGRESS_CN.md` 中补充 caveat：`SampledG2Core.family` 的 canonical `hfam`
（除 `CvE/epsE` 外精确系数取 0，残差由 ExactExistence 定义）使核心端点
的 binder 类型改变；它不是 family 端点的直接弱化。

DiscCoeffs 非空性说明（round 221，新 goal round 79）：
新增 `DiscCoeffsExistence.lean` 的 `nonempty_discCoeffs`：`DiscCoeffs M N`
只是 18 个自由函数的记录、无内部方程，对任意 M,N 非空（取全 0）。
因此真正的缺口不是 `DiscCoeffs` 的存在性，而是其连续公式与采样识别。

ExactExistence 边界放宽（round 222，新 goal round 80）：
`exists_exactInteriorData` 的 `2 ≤ M` 改为 `1 ≤ M`（证明未用 M≥2，
边界 j=0,M 仍分开；现在也覆盖 M=1）；`SampledG2Family.exists_of_sampledG2`
仍按 family 字段要求 `2≤M`。

NewCoeffs 非空性（round 223，新 goal round 81）：
`DiscCoeffsExistence.lean` 新增 `nonempty_newCoeffs`：`NewCoeffs M N`
是 5 个自由函数（`kappa,aT,aCa,g,beta`）的记录，对任意 M,N 非空（全 0）。

审计刷新（round 224，新 goal round 82）：
`verify_endpoints.ps1 -SkipBuild` 运行通过：9 端点 binder 数、axioms 与
794 定理 / 0 sorry / 0 axiom 全部 `OK`；`VERIFICATION.md` 更新为 round 82。

Family→Core 投影（round 225，新 goal round 83）：
`SampledG2Core.lean` 新增 `SampledG2Family.toCore` 与
`SampledG2Family.toCore_toG2`：任意 `SampledG2Family` 可遗忘精确家族字段
得到 6 字段 `SampledG2Core`；与 `SampledG2Core.family` 的构造方向相对。

Section 性质与 exists 加强（round 226，新 goal round 84）：
- `SampledG2Family.exists_of_sampledG2` 结论加强为同时给出
  `F.toG2=G2` 及 `F.hM2/hD2nz/hc1/hc2/hc3` 分别等于输入；
- 新增 `SampledG2Core.toCore_family`：`(C.family Tex Caex Wex).toCore = C`，
  即 `family` 是投影 `toCore` 的一个 section。

Core 外延性（round 227，新 goal round 85）：
`SampledG2Core.lean` 新增 `@[ext] SampledG2Core.ext`：仅需
`C.toG2 = D.toG2` 即得 `C = D`（其余 5 个字段都是命题，证明不可区分）。

审计刷新（round 228，新 goal round 86）：
`verify_endpoints.ps1 -SkipBuild` 再次通过（9 端点、9 alias axioms、
797 theorems / 0 sorry / 0 axiom）；`VERIFICATION.md` 更新为 round 86。

G4 现状澄清（round 229，新 goal round 87）：
核对 `FVM.Consistency` 后确认已有 Taylor 一致性机器
（`Taylor1D`,`TaylorOrder1`,`InstantiateTime`,`RadialTrunc*`,`CoupledTrunc`，
如 `time_taylor_data`）；真正缺口是尚未把这些余项界实例化到 `FVMNew`
的残差假设 `hR1b..hD2b` 并连接完整连续解，而非 Taylor 机器完全不存在。

Core 非空性（round 230，新 goal round 88）：
`SampledG2Core.nonempty_of_sampledG2`：任意 `SampledG2` 加
`2≤M,D2≠0,c1,c2,c3≥0` 即给出 `Nonempty SampledG2Core`（直接打包）。

Taylor→dtDiff 桥接（round 231，新 goal round 89）：
新增 `BridgeTaylor.lean` 的 `abs_dtDiff_sub_deriv_le`：把
`time_part_bound`（来自 `FVM.Consistency.InstantiateTime.time_taylor_data`）
改写为 FVMNew 的 `dtDiff` 形式：对采样时间表
`(k,j) ↦ ψ (t + k*dt)`，有
`|dtDiff dt ... 0 0 - deriv ψ t| ≤ Mtt*dt/2`（在 `ContDiffAt`/`ContDiffOn`
与二阶导数界假设下）。这是 G4 Taylor 界进入 FVMNew 算子的第一步。

空间 Taylor→dxDiff 桥接（round 232，新 goal round 90）：
`BridgeTaylor.lean` 新增 `abs_dxDiff_sub_deriv_le`：在 `0<dx`、
一阶展开 `ψ(x+dx)=ψ x+dx ψ'(x)+R`、`|R|≤M2 dx²/2` 下，对采样网格
`i ↦ ψ(i*dx)` 有
`|dxDiff dx ... j - deriv ψ (j*dx)| ≤ M2*dx/2`。与 `abs_dtDiff_sub_deriv_le`
构成时间/空间一阶 Taylor 余项的 FVMNew 算子形式。

常系数 diffDiv 恒等式（round 233，新 goal round 91）：
`BridgeTaylor.lean` 新增 `diffDiv_const`：对 `j≥1`，
`diffDiv dx (fun _=>K) v j = K*(v(j+1)-2v j+v(j-1))/dx²`。
这给出 `diffDiv` 与三点中心二阶差分的精确恒等式，为下一步二阶 Taylor 界铺路。

二阶空间 Taylor 界（round 234，新 goal round 92）：
新增 `BridgeTaylor2.lean`：
- `abs_centralSecondDiff_sub_iteratedDeriv_two_le`：若 `0<dx`、
  `φ` 为 `ContDiff ℝ 3`、`∀y, |φ'''(y)|≤M3`，则
  `|(φ(x+dx)-2φ x+φ(x-dx))/dx² - φ''(x)| ≤ M3*dx/3`；
  证明用两次 `taylorN_bound (n:=2)` 给出左右 Taylor 余项，再相加除 `dx²`。
- `abs_diffDiv_one_sample_second_deriv_le`：把它与 `diffDiv_const` 组合为
  `diffDiv dx (fun _=>1) (fun i => φ(i*dx)) j` 的 FVMNew 形式（j≥1）。

基础算子恒等式（round 235，新 goal round 93）：
新增 `BridgeOperators.lean`：
- `divX_const`：常系数散度 `divX dx (fun _=>a) j=0`；
- `DeltaX_eq_dxDiff_add`：`DeltaX dx v j=(dxDiff v j+dxDiff v(j-1))/2`（j≥1）；
- `fluxDiv_const`：常系数 `fluxDiv dx (fun _=>a) v j=a*DeltaX dx v j`（j≥1）。

采样算子展开（round 236，新 goal round 94）：
`BridgeOperators.lean` 新增 `dxDiff_sample` 与 `DeltaX_sample`：
采样网格 `i ↦ ψ(i*dx)` 上的 `dxDiff`/`DeltaX` 展开为 ψ 在相邻节点的差商。

中心差商的一阶导数 Taylor 界（round 237，新 goal round 95）：
`BridgeTaylor2.lean` 新增：
- `abs_centralDiff_sub_deriv_le`：在 `0<dx`、`ContDiff ℝ 3 φ`、
  `∀y,|φ'''(y)|≤M3` 下，
  `|(φ(x+dx)-φ(x-dx))/(2dx) - deriv φ x| ≤ M3*dx²/6`；
- `abs_DeltaX_sample_sub_deriv_le`：采样网格上的 `DeltaX` 版本（j≥1）。
并把 `dxDiff_sample/DeltaX_sample` 移到 `BridgeTaylor.lean` 以便两处复用。

常系数 fluxDiv 相容性界（round 238，新 goal round 96）：
`BridgeOperators.lean` 新增 `abs_fluxDiv_const_sample_sub_deriv_le`：
对 `j≥1`、`φ` 为 C³ 且 `|φ'''|≤M3`，
`|fluxDiv dx (fun _=>a) (fun i=>φ(i*dx)) j - a*deriv φ(j*dx)| ≤ |a|*(M3*dx²/6)`。
由 `fluxDiv_const`、`abs_DeltaX_sample_sub_deriv_le` 与 `abs_mul` 得到。

审计刷新（round 239，新 goal round 97）：
在 Taylor/算子桥接新增后重跑 `verify_endpoints.ps1 -SkipBuild` 输出 `OK`；
9 端点、9 alias axioms、811 theorems / 0 sorry / 0 axiom 全部通过；
`VERIFICATION.md` 更新到 round 97。

变系数 diffDiv 分解（round 240，新 goal round 98）：
`BridgeOperators.lean` 新增 `diffDiv_variable_eq`：对 `j≥1`，
`diffDiv dx K v j = K j*(v(j+1)-2v j+v(j-1))/dx² + (K j-K(j-1))*(v j-v(j-1))/dx²`。
把变系数扩散写成常系数中心二阶差 + 系数变差修正项。

变系数 diffDiv 的 Taylor 分解界（round 241，新 goal round 99）：
`BridgeOperators.lean` 新增 `abs_diffDiv_variable_sub_const_second_le`：
对 `j≥1`、φ∈C³、|φ'''|≤M3，
`|diffDiv dx K (i↦φ(i*dx)) j - K j * φ''(j*dx)|`
≤ `|K j|*(M3*dx/3) + |(K j-K(j-1))*(φ(j*dx)-φ((j-1)*dx))|/dx²`。
第一项用常系数中心二阶 Taylor 界，第二项为系数变差修正。

变系数 diffDiv 的定量界（round 242，新 goal round 100）：
新增 `abs_diffDiv_variable_sub_const_second_le_of_bounds`：在
`|K j-K(j-1)|≤LK·dx`、`|φ(jdx)-φ((j-1)dx)|≤G·dx` 下，
`|diffDiv dx K (i↦φ(i*dx)) j - K j φ''(jdx)| ≤ |K j|·(M3 dx/3) + LK·G`。

平滑化变系数 diffDiv 界（round 243，新 goal round 101）：
新增 `abs_sampled_shift_diff_le`（由 taylor1_bound：
`|φ(x+dx)-φ x| ≤ dx|φ'(x)| + M2 dx²/2`）与
`abs_diffDiv_variable_sub_const_second_le_of_smooth`：
`|diffDiv ... - K j φ''| ≤ |K j|*(M3 dx/3) + LK*(|φ'((j-1)dx)| + M2 dx/2)`。

变系数 fluxDiv 分解（round 244，新 goal round 102）：
新增 `fluxDiv_variable_eq`：对 `j≥1`，
`fluxDiv dx K v j = K j * DeltaX dx v j + (K j-K(j-1))*avg v(j-1)/dx`，
即常系数中心对流项 + 左界面系数变差修正。

变系数 fluxDiv 的 Taylor 界（round 245，新 goal round 103）：
新增 `abs_fluxDiv_variable_sub_const_deriv_le`：
`|fluxDiv dx K (i↦φ(i*dx)) j - K j*φ'(jdx)|`
≤ `|K j|*(M3 dx²/6) + LK*|avg (i↦φ(i*dx)) (j-1)|`；
第一项用 `abs_DeltaX_sample_sub_deriv_le`，第二项用 `|ΔK|≤LK dx`。

审计刷新（round 246，新 goal round 104）：
在变系数扩散/对流 Taylor 桥接后重跑 `verify_endpoints.ps1 -SkipBuild`，
输出 `OK`（9 端点、9 alias axioms、818 theorems、0 sorry、0 custom axiom）；
`VERIFICATION.md` 更新到 round 104。

平均项三角界与逐点 flux 界（round 247，新 goal round 105）：
新增 `abs_avg_le`：`|avg v j| ≤ (|v j|+|v(j+1)|)/2`；
及 `abs_fluxDiv_variable_sub_const_deriv_le_pointwise`：
把 `LK*|avg v(j-1)|` 显式展开为
`LK*(|φ((j-1)dx)|+|φ(jdx)|)/2`。

空间变系数算子联合残差界（round 248，新 goal round 106）：
新增 `abs_spatial_variable_operator_sub_le`：把变系数对流 `fluxDiv` 与
变系数扩散 `diffDiv` 的逐点上界合并，
`|fluxDiv+diffDiv - (K_j φ' + D_j φ'')|` ≤ 四项之和
（K 对流的 Taylor 误差、系数变差项、D 扩散的 M3 dx/3 项、扩散系数变差项）。

采样平均项的中心估计（round 249，新 goal round 108）：
新增 `abs_avg_sample_sub_point_le`：
`|avg (i↦φ(i*dx)) (j-1) - φ(j*dx)| ≤ (dx|φ'((j-1)dx)| + M2 dx²/2)/2`；
用 `abs_sampled_shift_diff_le` 给出平均项相对节点值的二阶 Taylor 界。

中心化变系数 flux 界（round 250，新 goal round 109）：
新增 `abs_fluxDiv_variable_sub_const_deriv_le_centered`：
把 `LK*|avg v(j-1)|` 改写为关于 φ(jdx) 的
`LK*(|φ(jdx)| + (dx|φ'((j-1)dx)|+M2 dx²/2)/2)`。

节点中心化空间联合残差界（round 251，新 goal round 110）：
新增 `abs_spatial_variable_operator_sub_le_centered`：把上一轮中心化
flux 界与扩散界合并，得到只含节点值 φ(jdx) 与 φ'((j-1)dx) 的联合界。

时间-空间半离散残差原型（round 252，新 goal round 111）：
新增 `abs_time_plus_spatial_residual_le`：把时间 Taylor 界
（`abs_dtDiff_sub_deriv_le`，t=0）与节点中心化空间联合界相加，得到
`|dtDiff + fluxDiv + diffDiv - (ψ' + K_j φ' + D_j φ'')|` 的显式四项上界。

审计刷新（round 253，新 goal round 112）：
在时间-空间半离散残差原型加入后重跑 `verify_endpoints.ps1 -SkipBuild`，
结果 `OK`（9 端点、9 alias axioms、825 theorems、0 sorry、0 custom axiom）；
`VERIFICATION.md` 更新到 round 112。

离散 divX 乘积法则（round 254，新 goal round 113）：
新增 `divX_mul_eq`：对 j≥1，
`divX dx (fun i=>a i*v i) j = a j * divX dx v j + v (j-1) * divX dx a j`。

fluxDiv 的 divX-avg 改写与乘积形式（round 255，新 goal round 114）：
新增 `fluxDiv_eq_divX_avg`（定义等价改写）与
`fluxDiv_divX_mul_eq`：对 j≥1，
`fluxDiv dx K v j = K j * divX dx (avg v) j + avg v (j-1) * divX dx K j`。

divX(avg)=DeltaX（round 256，新 goal round 115）：
新增 `divX_avg_eq_DeltaX`：对 j≥1，`divX dx (avg v) j = DeltaX dx v j`；
与 `fluxDiv_divX_mul_eq` 结合得到常系数中心通量的另一分解路径。

乘积法则型 flux 估计（round 257，新 goal round 116）：
新增 `abs_fluxDiv_variable_sub_const_deriv_le_divX`：不需系数 Lipschitz 假设，
`|fluxDiv - K_j φ'| ≤ |K_j|*(M3 dx²/6) + |avg v(j-1)|*|divX dx K j|`。

无 Lipschitz 空间联合残差界（round 258，新 goal round 117）：
新增 `abs_spatial_variable_operator_sub_le_noLip`：把无 Lipschitz 的乘积型
flux 界与无 Lipschitz 的 diffDiv 分解界合并，系数变差项保持显式。

常系数扩散界（round 259，新 goal round 118）：
新增 `abs_diffDiv_const_sub_second_le`：
`|diffDiv dx (fun _=>d) (i↦φ(i*dx)) j - d φ''(jdx)| ≤ |d|*(M3 dx/3)`。

常系数空间联合残差界（round 260，新 goal round 119）：
新增 `abs_spatial_const_operator_sub_le`：
`|fluxDiv(const a)+diffDiv(const d) - (a φ'+d φ'')| ≤ |a|M3dx²/6 + |d|M3dx/3`。

常系数时间-空间联合残差（round 261，新 goal round 120）：
新增 `abs_time_plus_spatial_const_residual_le`：把常系数空间界与时间
Taylor 界合并，`≤ Mtt dt/2 + |a| M3 dx²/6 + |d| M3 dx/3`。

系数导数的 divX Taylor 界（round 262，新 goal round 121）：
新增 `divX_eq_dxDiff_pred`（j≥1：`divX dx v j = dxDiff dx v (j-1)`）与
`abs_divX_sample_sub_deriv_le`：若 κ 为 C² 且 |κ''|≤M2，则
`|divX dx (i↦κ(i*dx)) j - deriv κ ((j-1)dx)| ≤ M2*dx/2`。

采样系数导数形式的 flux 界（round 263，新 goal round 122）：
新增 `abs_divX_sample_le`（`|divX|≤|κ'|+M2 dx/2`）与
`abs_fluxDiv_variable_sample_sub_const_deriv_le`：把无 Lip 的乘积型 flux 界
中的 `|divX K|` 替换为 `|κ'((j-1)dx)|+M2κ dx/2`。

采样系数导数形式的扩散界（round 264，新 goal round 123）：
新增 `abs_dxDiff_sample_pred_sub_deriv_le` / `abs_dxDiff_sample_pred_le`
（dxDiff(j-1) 的导数 Taylor 界）与
`abs_diffDiv_variable_sample_sub_const_second_le`：若 `D i=δ(i*dx)`，
误差界为 `|δ(jdx)|*M3dx/3 + (|δ'|+M2δ dx/2)*(|φ'|+M2φ dx/2)`。

连续系数形式的空间联合残差界（round 265，新 goal round 124）：
新增 `abs_spatial_variable_sample_operator_sub_le`：把采样系数导数形式的
flux 与 diffusion 界合并为只含 `κ,κ',δ,δ',φ',φ'',φ'''` 的联合界。

连续系数时间-空间残差原型（round 266，新 goal round 125）：
新增 `abs_time_plus_spatial_variable_sample_residual_le`：把时间 Taylor 界
与连续系数空间联合界组合为完整半离散残差原型，上界为
`Mtt dt/2` 加连续系数空间四项。

审计刷新（round 267，新 goal round 126）：
在连续系数时间-空间残差原型加入后重跑 `verify_endpoints.ps1 -SkipBuild`，
输出 `OK`（9 端点、9 alias axioms、843 theorems、0 sorry、0 custom axiom）；
`VERIFICATION.md` 更新到 round 126。

任意时间层 k 的 dtDiff Taylor 界（round 268，新 goal round 127）：
`BridgeTaylor.lean` 新增 `abs_dtDiff_at_sub_deriv_le`：对采样表
`m ↦ ψ(m*dt)`，在层 k 处（`t=k*dt` 附近的 C²/二阶导界假设下）
`|dtDiff dt ... k 0 - deriv ψ (k*dt)| ≤ Mtt*dt/2`。

任意层时间-空间残差原型（round 269，新 goal round 128）：
新增 `abs_time_plus_spatial_variable_sample_residual_at_le`：把
`abs_dtDiff_at_sub_deriv_le` 与连续系数空间联合界合并，得到对任意
时间层 k 与空间层 j 的完整半离散残差上界。

Taylor 桥接索引与审计（round 270，新 goal round 129）：
新增 `BRIDGE_TAYLOR.md` 汇总 rounds 89–128 的 Taylor 一致性结果
（时间差、一/二阶空间差商、变系数分解、采样光滑系数导数形式、
时间-空间残差原型）及其与 FVMNew 残差假设的边界。
重跑 `verify_endpoints.ps1 -SkipBuild` 输出 `OK`，`VERIFICATION.md` 更新。

文档指针对齐（round 271，新 goal round 130）：
`BRIDGE_TODO.md` 顶部更新到 round 129，并加入 Taylor 桥接小节指向
`BRIDGE_TAYLOR.md`；`PROGRESS_CN.md` 加入 Taylor 桥接摘要。

边界单侧差商 Taylor 界（round 272，新 goal round 131）：
新增 `abs_dxDiff_sample_zero_sub_deriv_le` 与 `abs_dxDiff_sample_zero_le`：
`|dxDiff dx (sample φ) 0 - φ'(0)| ≤ M2 dx/2` 及其绝对界；
对应 `ExactInteriorData` 边界方程（`hTb0,hCab0,hWb0,hTbM,...`）中的
`dxDiff ... 0` / `dxDiff ... (M-1)` 项。

边界扩散通量 Taylor 原型（round 273，新 goal round 132）：
新增 `abs_boundary_diffusion_flux_zero_sub_deriv_le` 与
`abs_boundary_diffusion_flux_pred_sub_deriv_le`：
`(2/dx)*D0*dxDiff 0` 逼近 `(2/dx)*D0*φ'(0)`，误差 `≤ |D0|*M2`；
右侧 `(j-1)` 版本同。

边界对流-扩散联合残差原型（round 274，新 goal round 133）：
新增 `abs_boundary_convection_diffusion_zero_sub_deriv_le`：
`a*dxDiff 0 + (2/dx)*D0*dxDiff 0` 对其连续对应项的误差为
`|a|*(M2 dx/2)+|D0|*M2`，对应 T/C 边界方程中的对流+扩散首项组合。

右边界对流-扩散组合（round 275，新 goal round 134）：
新增 `abs_boundary_convection_diffusion_pred_sub_deriv_le`：`dxDiff (j-1)`
版本，目标导数为 `φ'((j-1)dx)`，误差同为
`|a|*(M2 dx/2)+|D0|*M2`。

边界 Robin 组合原型（round 276，新 goal round 135）：
新增 `abs_boundary_robin_zero_sub_deriv_le` 与
`abs_boundary_robin_pred_sub_deriv_le`：把 `hTb0/hTbM` 与
`hCab0/hCabM` 中的 Robin 代数项
`(2/dx)*(D0*dxDiff − (φ0−B)/Rt)`（左）和
`(2/dx)*((B−φ_M)/Rt − D0*dxDiff)`（右）并入边界对流-扩散原型；
Taylor 误差仍为 `|a|*(M2 dx/2)+|D0|*M2`。

右边界 W 负号扩散通量（round 277，新 goal round 136）：
新增 `abs_boundary_diffusion_flux_pred_neg_sub_deriv_le`：对应 `hWbM`
中的 `-(2/dx)*DwE(M−1)*dxDiff ... (M−1)`，与
`-(2/dx)*DwE(M−1)*W'((M−1)dx)` 的误差仍为 `|D0|*M2`。

审计刷新（round 278，新 goal round 137）：
在边界 Taylor 原型各条加入后重跑 `verify_endpoints.ps1 -SkipBuild`，
输出 `OK`（9 端点、9 alias axioms、854 theorems、0 sorry、0 custom axiom）；
`VERIFICATION.md` 更新到 round 137。

边界 T 方程时间-空间残差原型（round 279，新 goal round 138）：
新增 `abs_boundary_T_zero_residual_le`：把任意层 dtDiff 的 Taylor 界与
左边界对流-扩散+Robin 界组合，给出 `hTb0` 形式（不含 γ 代数项）
的边界时间-空间残差上界
`|C0|*(Mtt dt/2)+|a|*(M2 dx/2)+|D0|*M2`。

W 方程边界时间-空间原型（round 281，新 goal round 140）：
新增 `abs_boundary_W_zero_residual_le` 与
`abs_boundary_W_pred_residual_le`：由 T/C 原型取 a=0、B=φ 边界值消去
Robin 项，得到 `hWb0`/`hWbM` 的时间差 + 边界扩散通量原型，
上界 `|C0|*(Mtt dt/2)+|D0|*M2`（右边界含负扩散号）。

审计刷新（round 282，新 goal round 141）：
在 W 边界时间-空间原型加入后重跑 `verify_endpoints.ps1 -SkipBuild`，
输出 `OK`（9 端点、9 alias axioms、858 theorems、0 sorry、0 custom axiom）；
`VERIFICATION.md` 更新到 round 141。

G1 现状注记（round 283，新 goal round 142）：
在 `BRIDGE_TODO.md` 的 G1 缺口说明中记录：
`FVM/Model/Solvability.lean` 的对角充分条件（T 需 `λ∂_TΓ_ce≤0`，
Ca 需 `H≥0`，W 需 `ρ(1−ε)/Δt>0`）；其中 T 的符号条件不在 (H1)–(H3) 中，
是基础 M 矩阵存在性论证所需的附加假设（原文件已记录，非 Lean 失败）。

G1 对角正性（round 284，新 goal round 143）：
在基础层 `FVM/Model/Solvability.lean` 新增 `tDiag_pos`（`λ∂_TΓ_ce≤0`、
`C_v>0`、`Δt>0` ⇒ T 对角严格正）与 `caDiag_pos`（`ε>0`、`H≥0`、
`Δt>0` ⇒ Ca 对角严格正）。这两个定理不在 `FVMNew` 目录，故 FVMNew
计数仍为 858；全 Lean（FVM+FVMNew）`^theorem` 总计 1017。

径向离散最大值原理局部引理（round 285，新 goal round 144）：
在 `FVM/Model/Solvability.lean` 新增
`radLap_interior_nonpos`（径向内点局部极大处 `radLap ≤ 0`）与
`radLap_zero_nonpos`（中心 i=0 局部极大处 `radLap ≤ 0`）。
全 Lean `^theorem` 计数升至 1019，FVMNew 仍 858。

径向单步最大值原理与齐次步归零（round 286，新 goal round 145）：
在 `FVM/Model/Solvability.lean` 新增
`radial_step_nonpos`（齐次隐式径向步零表面值 ⇒ 所有节点非正）、
`radLap_neg`（radLap 奇性）与 `radial_step_zero`
（齐次径向步零表面值 ⇒ 所有节点为 0，给定 df,dr,dt>0）。
全 Lean `^theorem` 计数升至 1022，FVMNew 仍 858。

径向格式唯一性（round 287，新 goal round 146）：
在 `FVM/Model/Solvability.lean` 新增 `radLap_sub`、`radOp0_sub` 与
`radialScheme_unique_on`：若 `Mr≥1`、`p.df>0`、`dr>0`、`dt>0`，
两个 `RadialScheme p Mr dr dt` 解在 `0..Mr` 节点上一致。
证明对两个解作差、按时间层归纳并应用 `radial_step_zero`。
全 Lean `^theorem` 计数升至 1025，FVMNew 仍 858。

审计刷新（round 288，新 goal round 147）：
在 G1 径向最大值原理/唯一性引理加入后重跑
`verify_endpoints.ps1 -SkipBuild`，输出 `OK`（FVMNew 858 定理、9 端点、
9 alias axioms）；全 Lean 计数 1025；`VERIFICATION.md` 更新到 round 147，
build jobs 更正为 18702。

径向格式 Mr=1 特例存在性（round 289，新 goal round 148）：
在 `FVM/Model/Solvability.lean` 新增 `radialScheme_exists_one`：
若 `p.df>0`、`dr>0`、`dt>0`，则存在 `C` 满足
`RadialScheme p 1 dr dt C`。显式构造 `C k 0 = 1 - r^k`
（`r = dr²/(dr²+4df dt)`），`k≥1` 时 `C k 1=1`、`C 0 i=0`。
仅 `Mr=1` 特例；一般 Mr 的径向存在性仍未证。全 Lean 计数 1026。

审计刷新（round 290，新 goal round 149）：
在 `radialScheme_exists_one` 加入后重跑 `verify_endpoints.ps1 -SkipBuild`，
输出 `OK`（FVMNew 858 定理、9 端点、9 alias axioms）；全 Lean 计数 1026；
`VERIFICATION.md` 更新到 round 149。

一般 Mr 径向存在性与唯一性（round 291，新 goal round 150）：
新增文件 `FVM/Model/RadialExistence.lean`：
`radialExtend` 与有限维线性映射 `radialStepLin`，线性性引理
`radialExtend_add/smul`、`radOp0_add/smul`、`radLap_add/smul`、
`radialStepFun_add/smul`；由最大值原理得到 `radialStepLin_injective`，
再用有限维 `LinearMap.injective_iff_surjective` 得到递推解，
证明 `radialScheme_exists`（一般 Mr）与合取定理
`radialScheme_exists_and_unique`。这与既有 `radialScheme_unique_on`
一起给出一般 Mr 径向格式的存在性与唯一性。
`FVMNew.lean` 已导入该模块；全 Lean `^theorem` 计数 1037，
完整构建 18704 jobs；FVMNew 计数仍 858。

G1 径向分量放电（round 292，新 goal round 151）：
在 `FVM/Model/RadialExistence.lean` 新增
`nonempty_numericalSolution_of_coupled`：在 `Mr≥1`、`p.df>0`、`dr>0`、
`dt>0` 下，只要给定 `CoupledScheme` 与 `CoupledInitial`，即可由
`radialScheme_exists` 选出的径向解 `C` 构造 `NumericalSolution`。
因此 G1 的径向分量已放电，剩余为耦合 T/Ca/W 格式解的存在性。
全 Lean `^theorem` 计数 1038；FVMNew 计数仍 858。

G1 等价归约（round 293，新 goal round 152）：
在 `RadialExistence.lean` 新增 `nonempty_numericalSolution_iff_coupled`：
在 `Mr≥1`、`p.df>0`、`dr>0`、`dt>0` 下，
`Nonempty NumericalSolution` 当且仅当存在 `T,Ca,W` 满足
`CoupledScheme` 与 `CoupledInitial`。从而 G1 被精确归约为
耦合 T/Ca/W 格式解的存在性；全 Lean 计数 1039，FVMNew 仍 858。

G1 状态文档（round 294，新 goal round 153）：
新增 `G1_STATUS.md`，系统汇总径向格式一般 Mr 存在唯一性、
`NumericalSolution` 径向分量放电、G1 等价归约到耦合 T/Ca/W 存在性，
以及仍需补齐的 Δt_sol 阈值与对角符号条件；README 加入链接。
无 Lean 代码变化。

带旧层与源项的仿射 W 单步可解（round 306，新 goal round 173）：
`WExistence.lean` 新增 `WStep_affine_existsUnique`：给定旧层 `old` 与
源项 `g`，`WStepLin … x = (i ↦ a i * old i / dt + g i)` 存在唯一解。
这把 W 单步结果与 `CoupledScheme` 的 W 方程右端形式对齐。
全 Lean `^theorem` 计数 1057，FVMNew 仍 858。

W 扩散算子的对称形式与局部最大值原理（round 295，新 goal round 154）：
在 `FVM/Model/Solvability.lean` 新增
`diffDiv_sub_divX_mul_DeltaX`：对 j≥1、dx≠0，
`diffDiv dx K v j - divX dx K j * DeltaX dx v j
  = ((K j + K (j-1))/2) * (v(j+1)-2v j+v(j-1))/dx²`；
以及 `WOp_nonpos_of_local_max`（局部最大处该算子 ≤0，只需
`K j + K (j-1) ≥0`）。这是耦合 W 方程 G1 的第一步。
全 Lean `^theorem` 计数 1041，FVMNew 仍 858。

审计刷新（round 296，新 goal round 155）：
在 W 扩散算子两条新引理后重跑 `verify_endpoints.ps1 -SkipBuild`，
输出 `OK`（FVMNew 858 定理、9 端点、9 alias axioms）；全 Lean 计数 1041；
`VERIFICATION.md` 更新到 round 155。

W 边界通量局部最大值符号（round 297，新 goal round 156）：
在 `FVM/Model/Solvability.lean` 新增 `W_boundary_left_nonpos`
（`K0≥0`、局部最大 `v1≤v0` ⇒ `(2/dx)*K0*dxDiff v 0 ≤0`）与
`W_boundary_right_nonpos`（`Kl≥0`、`v(M−1)≤vM`、`M≥1` ⇒
`-((2/dx)*Kl*dxDiff v (M−1))≤0`）。这是 W 单步最大值原理的边界部分。
全 Lean `^theorem` 计数 1043，FVMNew 仍 858。

W 单步齐次归零（round 298，新 goal round 157）：
在 `FVM/Model/Solvability.lean` 新增 `W_step_nonpos`（一般最大值原理：
`a>0`、`K≥0`、齐次 W 内点/边界方程 ⇒ 全节点非正）、`WOp_neg`
（W 扩散算子奇性）与 `W_step_zero`（齐次 W 单步零旧层/边界通量 ⇒
全节点为 0）。这是 W 单步可逆性论证的核心一步。
全 Lean `^theorem` 计数 1046，FVMNew 仍 858。

W 算子线性性（round 299，新 goal round 158）：
在 `FVM/Model/Solvability.lean` 新增 `WOp_add` 与 `WOp_smul`：
`diffDiv dx K v j - divX dx K j * DeltaX dx v j` 对 v 可加、可数乘。
这是把 W 单步方程组装为有限维线性算子、由 `W_step_zero` 推核为零的
直接准备。全 Lean `^theorem` 计数 1048，FVMNew 仍 858。

W 单步有限维线性算子（round 300，新 goal round 159）：
新增 `FVM/Model/WExistence.lean`：`dxDiff_add'`/`dxDiff_smul'`、
`WStepFun`（中心/内点/右边界三行）、`WStepFun_add`、`WStepFun_smul`
与 `WStepLin`（有限维实线性自同态）。`FVMNew.lean` 导入该模块。
下一步用 `W_step_zero` 证明 `WStepLin` 核为零并由有限维对偶性得满射。
全 Lean `^theorem` 计数 1052，完整构建 18706 jobs，FVMNew 仍 858。

W 单步算子核为零、满射与存在性（round 301，新 goal round 160）：
`WExistence.lean` 新增 `WStepLin_injective`（由 `W_step_zero` 得
`WStepLin` 单射/核为零）与 `WStepLin_surjective`（有限维
`LinearMap.injective_iff_surjective`）。因此在 `M≥1`、`a j>0`、`K j≥0`、
`dx>0`、`dt>0` 下，W 单步任意右端可解，W 隐式子问题的存在唯一性完成。
全 Lean `^theorem` 计数 1054，FVMNew 仍 858；端点审计输出 `OK`。

W 单步右端可解命名推论（round 302，新 goal round 161）：
`WExistence.lean` 新增 `WStep_exists_solution`：在
`M≥1`、`a j>0`、`K j≥0`、`dx>0`、`dt>0` 下，对任意
`b : Fin(M+1)→ℝ`，存在 `x` 使 `WStepLin … x = b`。
全 Lean `^theorem` 计数 1055；端点审计 `OK`。

W 单步唯一可解形式（round 303，新 goal round 162）：
`WExistence.lean` 新增 `WStep_existsUnique_solution`：
`∃! x, WStepLin … x = b`（由 `WStep_exists_solution` 与
`WStepLin_injective` 组合）。全 Lean `^theorem` 计数 1056，FVMNew 仍 858。

审计刷新（round 304，新 goal round 163）：
重跑 `verify_endpoints.ps1 -SkipBuild` 输出 `OK`（FVMNew 858 定理、9 端点、
9 alias axioms）；全 Lean 计数 1056；`VERIFICATION.md` 更新到 round 163。

中文总报告 G1 状态刷新（round 305，新 goal round 164）：
`PROGRESS_CN.md` 更新全 Lean 计数 1056，并把 G1 第 4 条改为：
径向格式一般 Mr 存在唯一性已证、`NumericalSolution` 等价归约到耦合
T/Ca/W 解存在性、W 单步线性算子唯一可解已证；T/Ca、阈值与耦合递推仍缺。
无 Lean 代码变化。

右边界 T/C 时间-空间残差原型（round 280，新 goal round 139）：
新增 `abs_boundary_T_pred_residual_le`：把任意层 dtDiff 界与右边界
对流-扩散+Robin（`dxDiff (j-1)`）组合，对应 `hTbM`/`hCabM`
（不含 γ 代数项），上界同为
`|C0|*(Mtt dt/2)+|a|*(M2 dx/2)+|D0|*M2`。

温度与水汽单步线性算子可解性（round 307，新 goal round 1）：
新增 `FVM/Model/TCaExistence.lean`，把 W 的有限维单步方案推广到 T 与 Ca。
`TStepFun`/`TStepLin` 在 `M≥1`、`dx>0`、`d j>0`、
`|b i|*dx/2 ≤ K i`（所有界面 `i<M`）与 `r0,rM≥0` 下证明
`T_step_nonpos`、`T_step_zero`，并由有限维对偶得到
`TStepLin_injective/surjective`、`TStep_exists_solution` 和
`TStep_affine_existsUnique`。
`CaStepFun`/`CaStepLin` 使用对称平均系数二阶差分，在 `d j>0`、
`|c i|*dx ≤ D i` 与 `r0,rM≥0` 下得到同套
`Ca_step_nonpos/zero`、`CaStepLin_injective/surjective`、
`CaStep_exists_solution`、`CaStep_affine_existsUnique`。
这些是显式充分系数条件：`d` 分别对应 `tDiag`/`caDiag`，`b,c` 为对流系数，
`K,D` 为扩散系数；网格 Peclet 条件及对角正性尚未从 (H1)–(H3) 推出，
算子也尚未逐行识别为 `CoupledScheme` 中的实际 `co` 系数。未发现 Lean
证明失败，也未建立与论文的数学矛盾。
全 Lean `^theorem` 计数由 1057 升至 1073（+16），FVMNew 仍 858；
完整构建 18708 jobs；`verify_endpoints.ps1 -SkipBuild` 输出 `OK`，
九端点 axioms 仍只有 `[propext, Classical.choice, Quot.sound]`。

耦合格式存在唯一性与 G1 条件闭合（round 308，新 goal round 2）：
新增 `FVM/Model/CoupledExistence.lean`（约 1300 行，4 条 `theorem` 与
49 条辅助 `lemma`），把上一轮的泛型 `TStepLin`/`CaStepLin`/`WStepLin`
逐行识别为实际 `CoupledScheme` 方程，并构造 `tNext/caNext/wNext`、
`tSeq/caSeq/wSeq` 完成所有层递推。`CoupledStepConditions` 明列充分条件：
`tDiag>0`、`caDiag>0`、T 的网格 Peclet 条件 `|ε_H u C_va|Δx/2≤K_e`、
Ca 的 `|ε_H u|Δx≤D_half`、`D_node k0>0`、`D_node kM>0`、
`ρ(1−ε)>0` 及 `D_w≥0`。
`coupledScheme_exists_of_conditions` 证明耦合解存在；
`coupledScheme_unique_on_of_conditions` 证明 `0≤k≤N,0≤j≤M` 上逐节点唯一；
`coupledScheme_exists_and_unique_of_conditions` 合并两者；
`nonempty_numericalSolution_of_conditions` 结合径向存在性得到
`Nonempty NumericalSolution`。这使 G1 在显式充分系数条件下闭合，
但这些条件尚未由 (H1)–(H3)/`Δt_sol` 推出，仍不是无条件端到端证明。
全 Lean `^theorem` 1073→1077，FVMNew 仍 858；完整构建 18710 jobs；
端点审计 `OK`；四条新主定理 axioms 仅
`[propext, Classical.choice, Quot.sound]`。

G1 一致系数上界归约（round 309，新 goal round 3）：
新增 `FVM/Model/G1Uniform.lean`，定义 `CoupledUniformBounds`：层无关的
`C_v≥c_min>0`、`λ∂_TΓ_ce≤0`、`ε≥ε_min>0`、`ε<1`、`H≥0`、`K_e≥K_min>0`、
`|ε_H u C_va|≤B_T` 且 `B_T dx/2≤K_min`、`D_half≥D_min>0` 且
`|ε_H u|≤B_C` 且 `B_C dx≤D_min`，以及端点 `D_node>0`、`D_w≥0`。
`CoupledUniformBounds.toStepConditions` 用 `tDiag_pos`/`caDiag_pos` 与网格
不等式推出上一轮的 `CoupledStepConditions`；两个包装定理
`coupledScheme_exists_and_unique_of_uniform_bounds`、
`nonempty_numericalSolution_of_uniform_bounds` 直接给出条件存在唯一性与
`NumericalSolution` 非空。新增 3 条 theorem；全 Lean ^theorem 1077→1080，
FVMNew 仍 858；完整构建 18712 jobs；端点审计 `OK`；三条新定理 axioms 仅
`[propext, Classical.choice, Quot.sound]`。这些一致上界仍未从 (H1)–(H3)
推出，网格 Peclet 条件与 `D_node>0` 仍是显式充分假设。

温度对角正性的显式时间步阈值（round 310，新 goal round 4）：
把 `CoupledUniformBounds` 中论文外的符号假设 `λ∂_TΓ_ce≤0` 删除，改为
`σ := λ∂_TΓ_ce ≤ σ_max` 且 `dt * σ_max < c_min`。由
`C_v/dt - σ ≥ c_min/dt - σ_max > 0` 直接得到 `tDiag>0`；原符号条件只是
`σ_max=0` 的特例。字段 `hTsign` 改为 `sigmaMax`、`hSigma_le`、`hdtSigma`，
三个包装定理的陈述不变。定理总数仍 1080，FVMNew 仍 858；完整构建
18712 jobs；端点审计 `OK`；新定理 axioms 仍仅标准三公理。

`CoupledSchemeNew` 范围核对与退化桥接（round 311，新 goal round 5）：
核实主端点 `theorem1_endpoint` 假设的是 `hs : CoupledSchemeNew`（新层
`Γ_ce`/`Γ_s` 线性化），而 round 307–310 的 G1 全部针对旧 `CoupledScheme`
（源项冻结）；前者一般存在唯一性仍未证。新增 `FVMNew/G1NewBridge.lean`：
在退化条件 `nc.kappa=0`、`co.dTGam=0`、`co.H=0`、`co.Gam=co.Gam0`、
`co.GamS=-(1-eps)β`，以及端点扩散系数匹配 `D_half k0=D_node k0`、
`D_half k(M-1)=D_node kM`（且非零）下，证明
`coupledSchemeNew_iff_coupledScheme_of_kappa_zero` 与
`coupledSchemeNew_exists_and_unique_of_kappa_zero`，把 G1 存在唯一性转移
到这一冻结线性化特例。FVMNew 定理数 858→860，全 Lean 1080→1082；
完整构建 18714 jobs；端点审计 `OK`；两条新定理 axioms 仅
`[propext, Classical.choice, Quot.sound]`。这只是特例桥接，不是一般
`CoupledSchemeNew` G1。

G1 条件非空见证（round 312，新 goal round 6）：
新增 `FVMNew/G1Nonvacuous.lean`，在 `M=N=1,dx=dt=1` 构造
`goodDiscCoeffs`、`zeroNewCoeffs`，并证明对任意 `p : Params` 有
`goodDiscCoeffs_uniformBounds : Nonempty (CoupledUniformBounds p 1 1 (goodDiscCoeffs 1 1))`；
继而 `coupled_schemeNew_exists_trivial` 给出一个显式模型，使
`CoupledSchemeNew` 对任意初值网格有解。该见证说明条件 G1 假设一致且
非空，但不是一般 `CoupledSchemeNew` 的存在唯一性证明。
FVMNew 定理 860→862，全 Lean 1082→1084；完整构建 18716 jobs；
端点审计 `OK`；新定理 axioms 仅 `[propext, Classical.choice, Quot.sound]`。

冻结桥接强化（round 313，新 goal round 7）：
在 `G1NewBridge.lean` 新增 `frozenOldCoeffs co nc`（复制 `co`，把
`Gam0` 设为 `co.Gam`，`GamS` 设为 `-(1-eps)*nc.beta`），并证明
`coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs`：只需
`nc.kappa=0`、`co.dTGam=0`、`co.H=0` 及边界 `D_half=D_node≠0`，即可
`CoupledSchemeNew … co nc ↔ CoupledScheme … (frozenOldCoeffs co nc)`，
不再要求原 `co` 满足 `Gam=Gam0` 或预先匹配 `GamS`。对应存在唯一性包装
`coupledSchemeNew_exists_and_unique_frozenOldCoeffs` 已证明，
`G1Nonvacuous.lean` 改用它。FVMNew 定理 862→864，全 Lean1084→1086；
完整构建 18716 jobs；端点审计 `OK`；新定理 axioms 仅标准三公理。

`SampledG2` 接口上的 G1 归约（round 314，新 goal round 8）：
新增 `FVMNew/G1Sampled.lean`，定义 `SampledG2G1Bounds G` 收集剩余显式
上界：`lam*dTGam≤sigmaMax` 且 `dt*sigmaMax<h2.Cmin`、`H≥0`、`Ke≥Kmin>0`、
`AmaxT dx/2≤Kmin`、`D_half≥Dmin>0`、`AmaxC dx≤Dmin`、边界 `D_node>0`。
`SampledG2G1Bounds.toUniformBounds`（def）用 `G.CvT/epsLowT/epsUpperT/
AT3/AC3/WW` 构造 `CoupledUniformBounds`；两个新 theorem
`coupledScheme_exists_and_unique_of_sampledG2G1`、
`nonempty_numericalSolution_of_sampledG2G1` 直接给出旧格式存在唯一性与
`NumericalSolution` 非空。FVMNew 定理 864→866，全 Lean 1086→1088；
完整构建 18718 jobs；端点审计 `OK`；两条新定理 axioms 仅标准三公理。
`SampledG2G1Bounds` 的剩余字段仍是显式解析输入，并非已从 (H1)–(H3) 推出。

`SampledG2` 上的冻结 `CoupledSchemeNew` 包装（round 315，新 goal round 9）：
在 `G1Sampled.lean` 新增
`coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen`，把
`SampledG2` + `SampledG2G1Bounds` 与 `frozenOldCoeffs` 桥接组合，在
`dTGam=H=0`、`nc.kappa=0`、边界 `D_half=D_node≠0` 下直接得到
`CoupledSchemeNew` 的条件存在与逐节点唯一性。FVMNew 定理 866→867，
全 Lean 1088→1089；完整构建 18718 jobs；端点审计 `OK`；新定理 axioms
仅标准三公理。该结果仍是冻结线性化特例。

`M=1` 端点分支（round 316，新 goal round 10）：
新增 `FVMNew/Theorem1OneLe.lean`，把 `M=1` 时 `Finset.Ico 1 M=∅`
用于消去四条空量化假设 `hdD4/hdDw4/hDivD3/hDivW3`，并在 `red36` 中取
`KCa=KW=KD=0`，无需 `hKCa/hKW/hKD`。新定理
`theorem1_of_exactFamily_red36_of_eq_one` 与别名
`theorem1_endpoint_of_eq_one` 为 **89 binders**（TwoLe 93 减 4）；端点审计
新增该分支并检查其 axioms。FVMNew 定理 867→868，全 Lean 1089→1090；
完整构建 18720 jobs；十端点审计 `OK`。这关闭的是主端点的 `M=1` 分支，
不是一般 H1–H3 无条件和 G4/G1New 缺口。

`M=1, D2≠0` 端点分支（round 317，新 goal round 11）：
新增 `FVMNew/Theorem1OneLeD2ne.lean`，将 `hD2pos : 0<D2` 换为
`hD2ne : D2≠0`，并调用 `theorem1_of_exactFamily_red36_D2_ne_zero`
（同样取 `KCa=KW=KD=0`、消去四条空量化假设）。新定理
`theorem1_of_exactFamily_red36_of_eq_one_D2_ne_zero` 与别名
`theorem1_endpoint_of_eq_one_D2_ne_zero` 为 **89 binders**。端点审计
扩为 **11 个端点**，全部 axioms 标准。FVMNew 定理 868→869，全 Lean
1090→1091；完整构建 18722 jobs；`D2=0` 分支仍开放。

`M=1, D2=0` 必要条件（round 318，新 goal round 12）：
新增 `FVMNew/D2ZeroM1.lean`。在 `M=1` 时 `hD2b` 的 `Ico 1 M` 和为空，
且 `D2=0`，因此仅剩误差平方项 ≤0，结合非负性可得三个时间差 `l2sq`
均为零。三条新定理：
`l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1`（固定层 `k`）、
`dtDiff_eq_zero_all_of_hD2b_D2_zero_M1`（所有层、所有 `j≤M`）与
`dtDiff_eq_zero_of_hD2b_D2_zero_M1`（单层逐点版本）。
该结果不需要 `2≤M` 的 `Ksum` 分析，也不使用 `hdKe6/hdD6/hdDw6`。
FVMNew 定理 869→872，全 Lean 1091→1094；完整构建 18724 jobs；
端点审计仍 `OK`（11 端点）；新定理 axioms 仅标准三公理。`D2=0`
端点本身仍未闭合。

`D2=0` 的时间独立推论（round 319，新 goal round 13）：
新增 `FVMNew/D2ZeroTimeIndependent.lean`。若 `dt>0` 且某网格序列在
`j≤M` 上所有 `dtDiff` 为零，则所有层等于第 0 层
（`grid_time_independent_of_dtDiff_eq_zero`）。结合上一轮（`M=1`）与
已有的 `2≤M` 必要条件、EXACT 网格共享 `Tex/Caex/Wex`（假设
`hTex,hCaex,hWex`），得到三条精确数组都真正时间独立的两条定理：
`exact_time_independent_of_hD2b_D2_zero_M1` 与
`exact_time_independent_of_hD2b_D2_zero`。FVMNew 定理 872→875，
全 Lean 1094→1097；完整构建 18726 jobs；端点审计仍 `OK`（11 端点）；
新定理 axioms 仅标准三公理。这仍是必要条件，不是 `D2=0` 端点证明。

`M=1` 的 `SampledG2` 端点（round 320，新 goal round 14）：
新增 `FVMNew/Theorem1OneSampledG2.lean` 与别名
`theorem1_endpoint_of_eq_one_sampledG2`。它把 `M=1` 版本与 `SampledG2`
接口组合：继续消去四条空量化界与 `hKCa/hKW/hKD`，并用 `hG2` 的
`CvT/epsLowT/epsUpperT/WW/AT3/AC3` 替换对应显式界。新定理
`theorem1_of_exactFamily_red36_sampledG2_of_eq_one` 为 **79 binders**
（原 SampledG2 85 减 7 加 1 个 `hM1`）。端点审计扩为 **12 个端点**。
FVMNew 定理 875→876，全 Lean 1097→1098；完整构建 18728 jobs；
端点审计 `OK`；新别名 axioms 仅标准三公理。

`SampledG2, D2≠0` 端点（round 321，新 goal round 15）：
新增 `FVMNew/Theorem1SampledG2D2ne.lean` 与别名
`theorem1_endpoint_of_sampledG2_D2_ne_zero`。把 `SampledG2` 包装中的
`hD2pos : 0<D2` 换为 `hD2ne : D2≠0`，调用
`theorem1_of_exactFamily_red36_D2_ne_zero`，仍为 **85 binders**。
端点审计扩为 **13 个端点**；FVMNew 定理 876→877，全 Lean 1098→1099；
完整构建 18730 jobs；新别名 axioms 仅标准三公理。

`M=1, SampledG2, D2≠0` 端点（round 322，新 goal round 16）：
新增 `FVMNew/Theorem1OneSampledG2D2ne.lean` 与别名
`theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero`。在 `M=1` 的
`SampledG2` 端点中把 `hD2pos` 换成 `hD2ne : D2≠0`，并调用上一轮的
`theorem1_of_exactFamily_red36_sampledG2_D2_ne_zero`。仍为 **79 binders**；
端点审计扩为 **14 个端点**；FVMNew 定理 877→878，全 Lean 1099→1100；
完整构建 18732 jobs；新别名 axioms 仅标准三公理。

`CoupledSchemeNew` 的三角存在性推广（round 323，新 goal round 17）：
新增 `FVMNew/G1NewTriangular.lean`，证明
`coupledSchemeNew_exists_of_kappa_zero_H_zero`：在
`hb : CoupledUniformBounds p dx dt (frozenOldCoeffs co nc)`、
`nc.kappa=0`、`co.H=0` 以及边界 `D_half=D_node`（在 0、M）下，
**允许任意 `co.dTGam`** 并构造出 `CoupledSchemeNew` 的一个解。做法：
先用 `tSeq` 解温度行；再以该已知温度序列定义含
`dTGam*(T(k+1)-T(k))` 的合成系数，分别用 `caSeq`、`wSeq` 解新格式的
Ca、W 行。这严格超出 round 311 的 `dTGam=0` 冻结桥，且不依赖已有旧解；
仅证存在性，未证唯一性，也未覆盖 `H≠0` 或 `kappa≠0`。
FVMNew 定理 878→879，全 Lean 1100→1101；完整构建 18734 jobs；
端点审计仍 `OK`（14 端点）；新定理 axioms 仅标准三公理。

非零 `dTGam` 的三角存在性非空见证（round 324，新 goal round 18）：
新增 `FVMNew/G1NewTriangularWitness.lean`，定义
`triDiscCoeffs`（`dTGam=lam=1`、`dx=1`、`dt=1/2`、`sigmaMax=1`），
证明 `triDiscCoeffs_uniformBounds`，并应用上一轮定理得到
`coupledSchemeNew_exists_triangular_witness`：对所有初值网格存在
一个 `CoupledSchemeNew` 解。该见证确实使用非零 `dTGam`，说明
round 323 的推广不是仅覆盖旧的 `dTGam=0` 情形。
FVMNew 定理 879→881，全 Lean 1101→1103；完整构建 18736 jobs；
端点审计 `OK`（14 端点）；新定理 axioms 仅标准三公理。

显式 `dTGam ≢ 0` 存在性推论（round 325，新 goal round 19）：
在 `G1NewTriangularWitness.lean` 增补两条定理：
`exists_uniformBounds_with_nonzero_dTGam` 与
`exists_coupledSchemeNew_with_nonzero_dTGam`，显式存在一个
`dTGam` 不恒为零的系数记录同时满足统一上界并有一个新格式解。
FVMNew 定理 881→883，全 Lean 1103→1105；完整构建 18736 jobs；
端点审计 `OK`（14 端点）；新定理 axioms 仅标准三公理。
（本轮曾尝试三角情形的唯一性草稿，但未通过 Lean；草稿已删除，未导入，
未计入定理数。）

（round 326，新 goal round 20）补一条具体求值
`triDiscCoeffs_dTGam_zero_zero : (triDiscCoeffs 1 1).dTGam 0 0 = 1`。
FVMNew 定理 883→884，全 Lean 1105→1106；完整构建 18736 jobs。
本轮没有新增唯一性结论。

（round 327，新 goal round 21）新增
`triDiscCoeffs_satisfies_triangular_hypotheses`，在同一具体见证上
逐项验证 `dTGam=1`、`H=0`、`kappa=0` 以及边界扩散系数匹配。
FVMNew 定理 884→885，全 Lean 1106→1107；完整构建 18736 jobs。

（round 328，新 goal round 22）新增 `triDiscCoeffs_stepConditions`：
从同一见证的统一上界推出非空 `CoupledStepConditions p 1 (1/2) (triDiscCoeffs 1 1)`。
FVMNew 定理 885→886，全 Lean 1107→1108；完整构建 18736 jobs。

（round 329，新 goal round 24）在 `G1NewBridge.lean` 导出
`gamCE_eq_of_H_zero`：`H=0` 时 `gamCE` 退化为
`Gam + dTGam*(T(k+1)-T(k))`。FVMNew 定理 886→887，全 Lean 1108→1109；
完整构建 18736 jobs。它是三角证明所用的显式代数恒等式，不新增唯一性结论。

Rounds 330–332（goal rounds 25–27）没有新增 Lean 定理；状态与 round 329
相同。三角情形唯一性等缺口仍开放。

`#print axioms FVMNew.theorem1_endpoint`（round 145）：仅依赖
`[propext, Classical.choice, Quot.sound]`，无自定义 axiom。
