# JSC261208_NEW Theorem 1 严格 E2E 形式化状态

**条件 Theorem 1 总装验收。** `12_Theorem1.theorem1_e2e` 在 `H1H2H3`、采样精确解的 `ExactInRanges` / `ExactRegularity` / `ExactCfQuad` / `ExactRadialPDEData`、显式宏观 `TruncationHyp` 和原论文 `PaperMesh` 三组网格限制下，直接构造真实四场离散解：满足 `InitialMatch` 与全部 `FourVarSchemeEqs`，对每个 `l<N` 从该前缀唯一求解真实十二行 `SchemeAt`，并同时给出所有 `n≤N` 的 `MainH1Bound`、无权径向耗散版 `PaperMainH1Bound` 和三项离散 `L^∞` 界。显式常数是 `theorem1E := max 1 (mainH1EStar ... actualGronwallC (c0E2E h))`、`theorem1Kappa := paperKappa h theorem1E (epsE2E h)`、`theorem1Dt0 := paperDt0 h (epsE2E h) (actualM0 ...) (stepDtSol ...)`，均正。证明只从已构造前缀推进（`LocalTestedPrefix.actualGronwall`、`mainH1Bounds_of_gronwall`、`trajectory_exists_of_step`），没有未来层假设、待求层预先误差界或 `C*dx` 项。全库 `lake build FVMNew` 成功（18874 jobs），审计 53 条正声明仅依赖 `propext`、`Classical.choice`、`Quot.sound`，3 条预期负检查保留；全 E2E 源码占位/自定义公理扫描为零。**边界**：本结论条件于上述采样/正则/截断接口，尚未从连续偏微分方程与光滑性假设推出 `TruncationHyp` 等接口；也未证明跨任意网格细化族的统一常数元定理。因此它是已闭合的条件总装，不是无条件连续 Theorem 1 的完整形式化。

**齐次核与真实单步可解性验收（Theorem 1 仍未宣称完成）。** `07b_StepSolvability.step_existsUnique` 从真实十二行非齐次格式出发，对冻结的已构造层证明存在唯一物理节点解；它不使用未来层、不把待求步方程作为输入。证明先用真实能量测试与吸附抵消得到 `cmac`、`j3KappaT/C` 和径向梯度下界，以 `homEta h = min(j3KappaT h, j3KappaC h)/3` 吸收宏观七项余项，再按 `homDtCap (cmac h) (homMacroCoeff h reg (homEta h))` 限制时间步；核非零时由温度与汽相节点为零推出水含量为零，最后回到 `stepOp` 的核。原有七项总前缀界、条件截断接口及其它审计目标保持。全库 `lake build FVMNew` 通过（18850 jobs），44 条正审计仅三条标准公理，3 条预期负检查保留；全 E2E 源码无 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`。尚未完成局部轨道归纳、最终 H¹/L∞ 合并与论文三网格条件到全部阈值的总装。

**七项总账本验收。** `TestedPrefix.masterSummed` 已直接调用 J6 的已证前缀界，对每个 `i≤r` 给出实际 `MasterSummed`，不再把任一 J 项的估计作为参数。`masterCE`、`masterCsum`、`masterM2` 是显式定义；终端支付 `3ε`，耗散实际支付 `10ε`，用非负性放宽到总账本的 `11ε`。它仍是给定格式解、截断与旧层归纳条件下的不等式，不提供下一步解。全库 18830 jobs 成功，36 项标准公理审计、3 项负检查通过。

**J6/J7 验收：两个实际时间前缀均已闭合；这还不是 Theorem 1。** `abs_sum_J6_closed` 对 `J6Master` 做时间分部求和；三路通量增量只取 `k<r`，其中 Ke 用闭矩形上的四点差，端点修正保持原符号。右侧是 `ε HmacroNext r + C_T E0(r) + 2ε dt Σ Tdiss + C_H dt Σ(旧宏观能量+E0)`。`abs_sum_J7_closed` 从四路 Robin、两路 Neumann 的真实残差推出前缀界；四条 Robin 权重的时间差由数值解推导，不在 `TruncationHyp` 中假设。水分端点留下可识别的末端水分 L² 项，截断余项系数乘 `(dx²+dt)²`。只用至 `r` 的归纳假设，无独立 `C dx`。本次另核验局部四项 `5ε` 预算、零初值双端 L² 吸收。全库 18826 jobs，35 条正审计仅三条标准公理，3 条预期负检查；部分 Lake 依赖树与 Lean linter 提示不影响结果。宏观截断仍条件于 `TruncationHyp`。尚需真实单步可解性与全时段归纳，不能以此宣称论文定理已证。

**最新验收：J4、J5 的真实单步能量估计已闭合；Theorem 1 未证。** `abs_J4Master_closed` 用 `ε*Tdiss(k)` 与显式系数乘 `j2Lag HmacroNext k + E0(k)` 控制实际主项。没有独立的网格余项，`k=0` 用初值匹配，最后一次更新只用到 `IndHyp k`。`abs_J5_closed` 在 `j5TanCGamma*dt ≤ ε` 下得到 `2ε*Tdiss(k) + j5ClosedCoeff*(E0(k)+(dx²+dt+dr²)²)`。系数滞后中的径向均值误差来自实际 `errEta`；精确均值求积只用于入域，不收取独立 `dr⁴`。内点源项估计**条件于** `TruncationHyp` 的三个内点率。该接口的另外六条边界幅值和六条增量率均针对**未乘数值权重**的半单元残差，不是 `06l` 已证的六路加权估计。全库 `lake build FVMNew` 18780 jobs；24 条正审计仅三条标准公理，三个旧名称的负检查保留。下一验收为 J6/J7 时间累和，再接可解性与 Theorem 1。

**最新验收：J2 的显式变权单步和累和均已证明；尚未证明 Theorem 1。** `09b_EstJ2_Closed` 中，`J2_closed_step` 与 `sum_J2_closed` 对任意 `r < N` 仅用 `IndHyp ... r`、精确值域/正则性/径向均值求积、初值匹配与既有网格条件。固定权估计在 `k=r` 不换权；真实换权 `HmacroPrevCur(k+1)−HmacroNext(k)` 只在 `k<r` 估计。首步无滞后耗散，四个 Robin 端点不留下 `C*dx`。两个显式非负系数为 `J2StepCH`、`J2ShiftCH`；累和左端保留终端 `HmacroNext r`。`lake build FVMNew`（18762 jobs）及 `Stage0Audit.lean` 通过，17 条正审计仅依赖三条标准公理，3 条负检查保留。下一步是 J4/J5，并非直接套用 Grönwall。以下各段按当时的验收状态阅读。

**当前验收：已证明采样离散模型的七项主不等式，尚未证明 Theorem 1。** `08b_MasterAssembly.lean` 的 `storage_raw_eq_master_terms` 无需方程或截断率假设，逐项重排三条内点及六条半单元方程的右端；`master_tested_ineq` 从该等式、格式方程与径向能量不等式推出 `masterLHS ≤ Jsum7`，不假定 `J1gam` 非负或未来层有界。`J1gam` 的精确侧为采样吸湿率，并非将连续率与采样率直接等同。全量构建通过（18756 jobs）；审计中的两条新声明仅依赖 `propext, Classical.choice, Quot.sound`。`06b`–`06l` 冻结；下一项是 J2 的显式单步及累和估计。以下是分阶段的历史日志。

当前分支 `e2e-blueprint`。本轮按二次审计执行第 0 步：撤下不合格的 J2/J4/J7 汇总分支及两个旧估计文件，提取实际需要的 SBP、能量和系数引理到 `08a_SBPAndEnergy.lean`。保留干净的 J3 单步、J2 的局部与体积成分、J7 的时间 SBP 内核及 `DwC2Local` 解析构造。**尚未完成 Theorem 1**。以 [当前审计清单](E2E_AUDIT_MANIFEST.md) 为准；下方是第 0 步之前的历史日志，旧名称、导入状态和“已闭合”判断不代表当前主线。

第 0 步验收：清理后 `FVMNew/E2E` 为 32 个 Lean 文件；`lake build FVMNew` 成功（18732 jobs）；8 个代表定理的 `#print axioms` 仅为 `[propext, Classical.choice, Quot.sound]`；`Stage0Audit.lean` 的 `#check_failure` 确认被撤下的 `boundarySBPDataOf`、`J2_clean_step_final`、`sum_J2_J3_J7_J4diff_clean_single_of_c_bound` 已从活动图消失。E2E 源文件无 `sorry`/`admit`/自定义 `axiom`/`unsafe`/`implemented_by`/`native_decide`。

第 1 步起始（Round 60）：新增 `08b_MasterAssembly.lean`，补上此前完全缺失的 E2E `J1` 和 `J5` 定义，并把二者分别拆为 `J1flux/J1rad/J1gam` 与 `J5tan/J5lag/J5res`。同时定义 `Jsum7` 和精确的待证命题 `MasterInequalityTarget`。**目前只完成候选接口定义，尚未证明 `masterLHS ≤ Jsum7`，也未证明 J1/J5 的定量估计。** `J1gam` 的精确侧暂用采样 `gamS m pm ex.Wex ex.Cfex`，它与论文连续 `Γ_s(t)` 的识别仍需在解析桥中核对。全量构建通过（18734 jobs）。

第 1 步语义校正（Round 61）：按论文 `eq:Gce_err_def` 将 `gamResidual` 改为真正的精确样本–离散切线线性化残差（原版本误写成两个离散切线值之差）；`J5tan` 随之使用修正后的 `gamResidual m pm ex S k j`。另按论文 `Δf=f(exact)-f(numerical)` 恢复 `J4`、`J6` 的符号：保留原 `DeltaAcoef` 等数值–精确约定以不破坏 `09c` 已证局部引理，但新增 `J4Master = -J4`、`J6Master = -J6`，并令 `Jsum7` 使用 `J4Master/J6Master`。这些仍是定义级修正；主恒等式和定量估计仍未证明。

第 1 步加权内点恒等式（Round 62）：在 `08b_MasterAssembly.lean` 中从 `04_ErrorEquations` 的三条内点误差方程推出 `weighted_energy_interior_eq`、`weighted_vapor_interior_eq`、`weighted_water_interior_eq`。三条等式分别把 `dx∑trapW·cvN·muT·(dtErrT)^2`、`dx∑trapW·epsN·muC·(dtErrCa)^2`、`dx∑trapW·rhoSN·(dtErrW)^2` 严格改写成对应右端通量差、系数差与 `R1ex/R2ex/R3ex` 的加权和。**仍仅是内点部分的恒等式**，尚未加总边界方程、尚未完成 SBP 重排和 `masterLHS ≤ Jsum7` 的证明。

第 1 步加权边界恒等式（Round 63）：新增并编译通过六个边界加权恒等式 `weighted_energy_left_eq/right_eq`、`weighted_vapor_left_eq/right_eq`、`weighted_water_left_eq/right_eq`，逐端从 04 的边界误差方程推出 `dx/2` 加权存储项与右端通量差、系数差及 `R1Lex/R1Rex/R2Lex/R2Rex/R3Lex/R3Rex` 的严格等式。至此已覆盖 3 条内点 + 6 条宏边界误差方程；径向方程和汇总/SBP 仍未完成。

第 1 步存储分解（Round 64）：新增 `storageInterior`、`storageBoundary` 与已证定理 `storageLhs_eq_interior_add_boundary`，证明梯形存储 `storageLhs` 恰等于内点 `Icc 1 (M-1)` 的和加上两端 `dx/2` 的半单元项（端点 `trapW=1/2`，内点 `trapW=1` 已在拆分中核对）。这是把 3 内点 + 6 边界加权恒等式代入主恒等式的纯代数拼接步骤；尚未完成该拼接和 SBP 重排。

第 1 步九方程汇总（Round 65）：新增 `storageInteriorRaw`、`storageBoundaryRaw`，并证明 `storage_raw_eq` 与 `storageLhs_eq_raw`：`storageLhs` 严格等于三条内点误差方程与六条边界误差方程的原始加权右端之和。至此加权误差方程已全部合并为单一恒等式；下一步仍是把 raw 右端通过 SBP/离散乘积重排为 `J1`–`J7` 并得到 `MasterInequalityTarget`。

第 1 步端点 Young 修复（Round 66）：在 `08b_MasterAssembly.lean` 中新增并证明 `endpoint_weight_retain`。给定 `|e| ≤ deltaA√dx` 和 `|v_i| ≤ √(2/dx)√N_i`，只把 `e²` 的一个因子替换为端点小量，得到
`(A0+aT|vT|+aC|vC|+aW|vW|)e²/den ≤ η(NT+NC+NW)+(A0/den+deltaA²(aT²+aC²+aW²)/(2ηden²))e²`，
不再产生与误差无关的 `C*dx` 死项。**仍需**把该引理代入真实的四个 `bndWeightDiffBound` 项并核对其与 `HmacroNext`/Robin 边界能的关系；目前不是完整的 J2 估计。

第 1 步实际端点实例化（Round 68）：新增 `muTTimeA0/muTTimeAT/muTTimeAW` 以及已证 `bndWeight_T0_rate_le`，把 `muTTimeBound` 的仿射展开与 `endpoint_weight_retain` 实际接到温度左端点项
`muTTimeBound ... k 0 * errT(k+1,0)² / (2 Rt0 dt)` 上；结论只保留 `η*Tdiss + C*errT²`，无 `C*dx` 死项。该定理显式假设 `|errT(k+1,0)|≤deltaA√dx`（尚未从无未来层归纳假设推出），且尚未处理另外三个端点或把 `C*errT²` 吸收到 Robin 能量。

第 1 步右温度端点（Round 69）：新增并证明 `bndWeight_TM_rate_le`，对实际温度右端点项
`muTTimeBound ... k m.M * errT(k+1,m.M)² / (2(Rt1+1/ht)dt)` 得到同样的 `η*Tdiss + C*errT²` 形式，系数使用右端 `den=2(Rt1+1/ht)`。仍显式假设右端 `|errT(k+1,m.M)|≤deltaA√dx`，且尚未处理 C 两端点或 Robin 吸收。

第 1 步左蒸气端点（Round 70）：新增 `muCTimeA0/muCTimeACT/muCTimeACW` 与已证 `bndWeight_C0_rate_le`，把 `muCTimeBound` 的仿射展开和修正后的端点 Young 引理实际接到蒸气左端点项
`muCTimeBound ... k 0 * errCa(k+1,0)² / (2 Rd0 dt)`，结论为 `η*Tdiss + C*errCa²`，无 `C*dx` 死项。仍显式假设左端 `|errCa(k+1,0)|≤deltaA√dx`；右蒸气端点、无未来层小量推导和 Robin 吸收尚未完成。

第 1 步四端点汇总（Round 71）：新增 `bndWeightDiffBound`、`bndWeightCoeffT0/TM/C0/CM`，并证明 `bndWeightDiffBound_div_dt_le`。在四个端点都满足 `|err|≤deltaA√dx` 的显式假设下，把四个实际端点项相加为四个 `η*Tdiss + C_i*err_i²` 分块之和（等价于 `4η*Tdiss + 总系数·四个端点平方和`），无 `C*dx` 死项。仍缺：将四个显式端点小量假设从无未来层的 induction data 推出，以及把端点平方项吸收到 `HmacroNext`/Robin 能量；这还不是完整 J2 估计。

第 1 步 Robin 能量下界（Round 72）：新增并证明 `HmacroNext_volume_nonneg` 与 `HmacroNext_ge_robin_all`。在 `LayerInExpanded S k` 及空间/时间范围下，体积梯度项非负（使用 `avg_muT_ge/avg_muC_ge`、`keFace_ge_KeMin`、`Dface_ge_Da_epsMin_tau`、`dwFace_ge_DwMin`），从而 `HmacroNext k` 至少控制四个 Robin 边界项之和。尚未逐个得到四个端点项 `≤ HmacroNext`，也尚未把 `bndWeightDiffBound_div_dt_le` 的四个 `C_i*err_i²` 乘入并写成单个 `C_H*HmacroNext` 系数。

第 1 步逐端点 Robin 支配（Round 73）：新增 `muT_nonneg_of_expanded`、`muC_nonneg_of_expanded` 以及 `HmacroNext_ge_robin_T0/TM/C0/CM`，用其余三个 Robin 项的非负性和 `HmacroNext_ge_robin_all` 分离出每个端点项均单独 `≤ HmacroNext`。下一步可将四个系数 `C_i` 乘入并定义显式总系数 `C_H`，把 `bndWeightDiffBound_div_dt_le` 的四个平方块合并为 `C_H*HmacroNext`；无未来层端点小量推导仍未做。

第 1 步 Robin 吸收完成（Round 74）：新增 `endpoint_coeff_absorb`、`bndWeightEnergyCoeff` 和已证 `bndWeightDiffBound_div_dt_le_energy`。利用四个单端点 Robin 支配关系及权重下界，将四个 `C_i*err_i²` 合并成单个 `bndWeightEnergyCoeff*HmacroNext`，最终得到
`bndWeightDiffBound / dt ≤ 4η*Tdiss + bndWeightEnergyCoeff*HmacroNext`，无 `C*dx` 死项、无裸端点平方项。**仍显式假设**四个端点 `|err|≤deltaA√dx`，尚未从无未来层归纳数据推出；因此还不能称完整的无未来层 J2 估计。

第 1 步小量前提接口（Round 75）：新增 `bndWeightDiffBound_div_dt_le_energy_of_hmain`，用 `apriori_Linf_all` 从 `MainH1Bound ... (k+1)` 与 `AprioriStepCond` 提供四个端点小量前提，从而删去四个单独假设。**但该推论仍依赖未来层 `MainH1Bound ... (k+1)`**，明确不能算解决无未来层问题；无未来层推导下一轮继续。

第 1 步系数非负性（Round 76）：新增并证明 `bndWeightEnergyCoeff_nonneg`（四个 `max C_i 0` 系数块除以正下界，显式非负）与 `bndWeightDiffBound_nonneg`（由 `muTTimeBound_nonneg/muCTimeBound_nonneg`）。无未来层端点小量推导仍未解决。

第 1 步 J4 符号校正（Round 77）：新增论文符号的 `DeltaAcoefPaper/DeltaBcoefPaper/DeltaDfacePaper/DeltaDwFacePaper` 与 `J4MasterDirect`，并证明 `J4Master_eq_direct : J4Master = J4MasterDirect`。因此 `J4Master = -J4` 不只是改名，而是确实等于按 `Δf=f(exact)-f(numerical)` 写出的 J4；证明使用 `divX_neg_fun` 与两条显式 sum-negation 恒等式。

第 1 步 J6 符号校正（Round 78）：新增 `DeltaKeFacePaper`、`LxDiff_neg_fun`、`J6MasterDirect`，并证明 `J6Master_eq_direct : J6Master = J6MasterDirect`。直接版本用论文的 `Δ=exact−numerical` 写 `ΔKe/ΔD/ΔDw` 与四个 Robin 端点差分项。此时 `J4Master`、`J6Master` 都与论文符号约定一致；raw→J 的 SBP 重排仍未完成。

第 1 步论文符号主接口（Round 79）：新增 `Jsum7Paper`（全部用 `J4MasterDirect/J6MasterDirect` 写）并证明 `Jsum7_eq_paper : Jsum7 = Jsum7Paper`。本轮曾尝试直接把径向 `lemma3_radial_dt_eng` 汇总到 `J1`，但机械求和改写未通过编译，已完整回退，不留错误定义。无未来层 J2 端点问题和 raw→J 重排仍开放。

第 1 步径向求和准备（Round 80）：新增已证通用恒等式 `range_weighted_combination`，把加权和中的 `w i * (α*A i + β*(B i-C i))` 线性拆成 `α*∑wA + β*(∑wB-∑wC)`。这是径向 `lemma3_radial_dt_eng` 汇总为 `J1flux+J1rad` 所需的机械步骤；尝试直接接入径向主项时，因 `normXRSq` 展开、`range (m.M+1)` 与指标顺序及嵌套乘法的规范化仍未通过编译，已回退该接线，故径向主项汇总仍未证。

第 1 步径向主项汇总（Round 81）：将 `J1rad` 改成 `range m.Mr` 的径向残差和（与 `radial_error_test_sum` 使用的形式一致），并用 `range_weighted_combination` 的结构化写法证明 `radial_master_terms_le_J1`：
`(2/Rf²)*normXRSq(dtErrEta) + df/(Rf²dt)*(normDrXRSq(err(k+1))-normDrXRSq(err(k))) ≤ J1flux + J1rad`。
这是对 `lemma3_radial_dt_eng` 按 `dx*trapW` 加权求和的结果。径向主项到 `J1` 的接线已证；其余 raw→J 项（时间、扩散、边界等）仍未重排。

第 1 步主左端化简（Round 82）：新增 `masterLHS_le_storage_raw_add_J1flux_rad`。由 `masterLHS_eq`、`storageLhs_eq_raw` 和 `radial_master_terms_le_J1` 得
`masterLHS ≤ storageInteriorRaw + storageBoundaryRaw + (J1flux + J1rad)`。
这把主左端完整归约到三个已显式定义的原始残差块；尚未证明这些块到 `J1`–`J7`（尤其 `J1gam,J5,J6,J7`）的 SBP 重排。

第 1 步 J1rad 形式核对（Round 83）：新增并证明 `R4exInt_zero`（`R4exInt ... 0 = R4exCenter ...`）与 `J1rad_eq_center_form`，证明新的 `range m.Mr` 残差和与原“中心项 + `Icc 1 (m.Mr-1)` 内点和”定义逐项相等。这样 Round 81 的改写没有丢失中心残差项。

第 1 步 J1gam 分离接口（Round 84）：新增已证 `masterLHS_add_J1gam_le_storage_raw_add_J1`：
`masterLHS + J1gam ≤ storageInteriorRaw + storageBoundaryRaw + J1`。
等价于上一轮主左端归约中把 `J1flux+J1rad` 写成 `J1−J1gam`，为后续单独定量估计相变表面项提供接口。

第 1 步主左端精确展开（Round 85）：新增 `masterLHS_eq_storage_raw_add_radial`，给出无信息损失恒等式
`masterLHS = storageInteriorRaw + storageBoundaryRaw + (两个径向项)`。
这是后续把三个原始残差块逐项转成 `J1`–`J7` 的干净出发点；尚未给出该 SBP 重排。

第 1 步 J1 形式推论（Round 86）：新增 `masterLHS_le_storage_raw_add_J1_sub_J1gam` 和 `masterLHS_le_storage_raw_add_J1_of_J1gam_nonneg`。前者把 `J1gam` 移到右端，后者在 `0≤J1gam` 时直接得到 `masterLHS ≤ storageInteriorRaw + storageBoundaryRaw + J1`。注意这仍依赖 `J1` 本身尚未定量估计，且 `J1gam` 非负性尚未证明。

第 1 步 J1 表面项抵消（Round 92）：`gamSErr_decomp` 将样本吸湿误差分为数值固相体积分数乘 `qEta` 与孔隙率差乘精确样本 `qHat`。`J1_surface_cancel` 和 `J1_eq_radial_add_surface_remainders` 合并 `J1flux+J1gam`，使 `qEta` 所乘的温度、蒸气切线项精确抵消，只留下 `qEta*Rtan` 和孔隙率缺陷乘宏观时间差。径向内部残差项 `J1rad` 保持不变。抵消不需要未来层先验界，也不需要对径向表面时间差作逆估计。

`abs_sorptionPorosityDefect_le` 在当前层取值域和显式样本通量界 `|qHat(ex.Cfex)|≤Q` 下，将孔隙率缺陷界为 `epsLip*Q/(1−eps0) * |errW^k|`。`abs_qHat_exact_le` 用径向守恒式将 `Q` 取为 `ECradt` 加上实际径向残差加权和的绝对值。该残差仍需一致截断界；这里没有证明完整的 `J1` 吸收估计、样本吸湿项与论文连续通量的解析对应或主不等式。

第 1 步 J1 径向及切线项吸收（Round 93）：`abs_J1rad_add_tangent_le` 对 `J1rad + dx·Σ trapW·qEta·Rtan` 作加权 Young 估计。右端为 `2ε` 乘当前径向耗散、`(ε+1/(4ε))` 乘实际径向截断残差平方，以及 `1/(2ε)` 乘 `‖Rtan‖²`。`normL2Sq_Rtan_zero_le` 在初值匹配时给出 `O(dt²)`；`normL2Sq_Rtan_pos_le` 给出 `O(dt²)`、当前层温湿误差平方和 `O(dx)` 乘前一步宏观时间差平方。后者只用第 `k`、`k−1` 层先验，无未来层先验或 `dx` 负幂次。

第 1 步样本 J1 合成（Round 94）：`abs_J1porosity_le` 将孔隙率缺陷项吸收到当前宏观耗散及水分误差平方；`abs_J1_le_tdiss` 对整个样本 `J1` 给出 `2ε·Tdiss` 加径向截断平方、切线平方及水分误差平方。若显式提供包含中心点的 `|R4exInt| ≤ c4·(dr²+dt)`，`abs_J1_le_of_radial_consistency` 给出同阶平方余项，并可用不含网格步长的 `ECradt+c4·(Rf²+Te)` 控制精确样本通量。该结果不依赖未来层数值先验或 `dx` 负幂；上一轮的初值/正步切线范数界可分别代入。

第 1 步径向一致性（Round 95）：`ExactRadialPDEData` 将实际精确样本与连续径向切片相连，显式要求光滑延拓、物理区间内的时间二阶/径向四阶导数界、径向 PDE（含轴心方程）及轴心一阶和三阶径向导数为零。由三阶 Taylor 展开与 `|∂ᵣ³Cf(r)| ≤ Mr4·r`，`abs_R4exInt_le_of_radialPDE` 对中心及所有内部节点证明 `|R4exInt| ≤ (Mt2/2+|df|·Mr4/4)·(dr²+dt)`。`abs_J1_le_of_radialPDE` 已代入该结论，无需再把离散残差界作为前提。

复验：`lake build FVMNew` 成功；新径向一致性、J1 代入与 `abs_J3_clean_eps` 的 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。

第 1 步表面通量（Round 96）：在 `ExactRadialSurfaceData` 的表面 PDE 与连续导数界下，`abs_qHat_sub_surfaceFlux_le` 证明实际保守 `qHat` 与第 `k+1` 层连续表面通量之差为 `O(dr²+dt)`。外半单元储存项抵消面通量展开的一阶空间项；`abs_gamS_sub_surfaceSorption_le` 再将第 `k` 层冻结孔隙率改为第 `k+1` 层的额外代价界为 `O(dt)`，不需要数值解先验。这里没有对自由字段 `qsex` 作识别，也没有把表面吸湿截断界代入宏观截断方程；从论文连续假设构造数据、主不等式及 Theorem 1 仍未闭合。

复验：全量 `lake build FVMNew` 通过；三条表面通量及吸湿定理和 `abs_J3_clean_eps` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

第 1 步宏观截断源项（Round 97）：`R1exNode`/`R2exNode` 汇集温度、蒸气的实际内部与左右边界残差；`R1exNode_sub_withSorption`/`R2exNode_sub_withSorption` 精确拆出吸湿源替换误差，温度项带负号和旧层潜热，蒸气项带正号。`abs_macroDefect_sub_surfaceSorption_le` 对三种节点都给出 `O(dr²+dt)` 扰动界，无 `1/dx`；`abs_macroDefect_le_of_surfaceSorption` 可把它加到使用连续吸湿源的截断界上。尚未从连续 PDE 导出剩余宏观算子的截断界，也未证明边界残差的时间差分界或 Theorem 1。

对照会话工作目录的 `JSC261208_NEW.tex`：`eq:wucha_R1` 使用连续精确界面系数；仅替换吸湿源后的 Lean 残差仍使用格式从精确网格样本算出的系数，不等同于论文的 `\hat R_m`。论文 `eq:Gs_err_split` 已把这项误差放在显式吸湿项中，若使用原始 Lean 残差，不得重复计入。全量 `lake build FVMNew` 通过，四条新恒等式和估计及 `abs_J3_clean_eps` 的公理检查仅列出 `propext`、`Classical.choice`、`Quot.sound`。

第 1 步径向连续数据（Round 98）：`ContinuousRadialProfile.equation_closed` 把论文的正时间、内部半径 PDE 延拓到初始时刻、轴心和表面；轴心值从 Neumann 条件和导数差商的连续性推出，不作为额外 PDE 前提。`toPDEData`/`toSurfaceData` 在固定物理域上用紧致性取导数界，再对同一剖面进行网格采样。`surfaceFlux_toPDEData` 识别论文归一化表面导数。这个接口仍要求 Taylor 定理使用的光滑切片延拓和有关导数的联合连续性，未构造整个四变量连续解、未识别自由 `qsex`，也未证明宏观算子截断、J7 边界残差时间差分界或 Theorem 1。

复验：全量 `lake build FVMNew` 通过（18738 jobs）。将两种构造数据代入实际 `R4exInt` 与 `qHat` 一致性定理的类型检查通过；五条新增声明及 `abs_J3_clean_eps` 只依赖 Lean 的三条标准公理。

第 1 步半单元截断（Round 99）：`abs_sub_halfCellFluxDefect_le` 在显式混合导数条件下给出向内斜率 Taylor 余项的 `O(dx²·dt)` 时间增量；`abs_weighted_halfCellFluxDefect_increment_le` 允许有界的旧层面权重以 `O(dt)` 变化。`abs_sub_oldTimeDefect_le` 用三阶时间导数控制储存项 Taylor 余项的 `O(dt²)` 相邻步增量。`scaled_R3Lex_eq_halfCellFluxDefect` / `scaled_R3Rex_eq_halfCellFluxDefect` 从两端实际自由水残差剥出上述空间余项，使用齐次 Neumann 条件。其中尚未用自由水 PDE 消去主项并估计剩余系数与源项；这不是整个 `eq:wucha_bdry_dt` 或 J7 的闭合。

复验：全量 `lake build FVMNew` 通过（18740 jobs）；八条新定理及 `abs_J3_clean_eps` 均只依赖 `propext`、`Classical.choice`、`Quot.sound`。

第 1 步自由水边界（Round 100）：`scaled_waterBoundaryResidual_eq` 用旧层端点 PDE 同时消去左右两端的储存、扩散和源项主项。`scaled_waterBoundaryResidual_rate` 给出实际 `(dx/2)*R3Lex/R3Rex` 的条件性 `C*(dx²+dt)` 点态界和 `C*dt*(dx²+dt)` 增量界；`C` 为输入常数的显式代数式，与时间步数无关。两个 Taylor 输入已接到连续导数界；面差精确等于端点减邻点扩散系数的一半，源项偏移拆成旧层灵敏度乘精确温湿增量。还需从 H1 和物理模型构造采样 PDE/Neumann 接口与剩余系数、邻点差、精确增量的统一率。温湿四个边界通道、数值测试权重及 J7 总装未闭合。`lake build FVMNew` 通过（18742 jobs），实测左右通道能投影到原残差，八条关键新定理及 `abs_J3_clean_eps` 仅依赖标准三公理。

第 1 步自由水边界（Round 101）：`06f_WaterBoundaryRates` 从固定物理区间的一、二阶时间导数界推出样本增量 `O(dt)` 与相邻步二阶差 `O(dt²)`。从 `Dw(W(t,x))` 及其时间、空间和混合导数得到实际算术平均面系数的率，以及节点与面的 `O(dx)` 偏差及 `O(dx·dt)` 增量；常数由固定物理盒紧性取得，不对网格样本取极值。两类扩散输入和 `W_xx` 的两项时间率已接入实际左右自由水边界残差，精确样本至多用到 `r+1≤N`。尚需从 H1 和物理关系给出这些连续导数接口，并连接储存系数、源项、整组六通道和 J7。全量 `lake build FVMNew` 通过（18744 jobs）；八条新定理及 `abs_J3_clean_eps` 只依赖标准三公理。

第 1 步自由水边界（Round 102）：`06g_WaterBoundaryContinuous` 将连续储存系数、旧层两种相变灵敏度、精确温湿时间增量和两种 Taylor 余项接入同一证明。`scaled_waterBoundaryResidual_rate_of_continuous` 从固定物理域连续导数界及旧层采样 PDE/Neumann 条件，得到实际 `(dx/2)*R3Lex/R3Rex` 的 `C*(dx²+dt)` 点态率和 `C*dt*(dx²+dt)` 相邻步率；不再把任何离散分项率作为输入。常数显式依赖连续界，且样本只用到 `r+1≤N`。尚未从原稿 H1 和具体本构关系构造这些连续接口，温湿四通道及数值权重也未处理。全量 `lake build FVMNew` 通过（18746 jobs）；四条关键新定理及无循环 J3 只依赖标准三公理。

第 1 步自由水边界（Round 103）：`06h_WaterBoundaryPDE` 从原稿自由水非散度式的开域 PDE 和各项在固定物理盒上的连续性证明闭域 PDE，包括 `t=0` 两个角点。连续扩散项的系数按原稿明确绑定为 `Dw(W)=ρ(1-ε(W))d_l(W)`，与数值算术平均面系数不混用。由统一宏观节点采样和正时 Neumann 条件，构造两端的 `WaterBoundaryExact` 和温湿端点采样接口，不再单独假设第 0 层或空间端点 PDE。全量 `lake build FVMNew` 通过（18748 jobs）；左右实例及新定理公理检查通过。仍需用具体物理本构、H1 正则性和连续解构造相应数据；温湿残差与数值权重尚未关闭。

第 1 步自由水边界（Round 104）：`06i_WaterConstitutive` 形式化仿射孔隙率和湿区毛细律 `K·W^(1/3)`，证明组合扩散系数在正含水率域为 `C²`。在开湿区内给定 `PhysModel` 与原稿本构的局部一致性，以及 `W` 的一阶和混合偏导及其联合连续性时，链式法则、乘积法则和紧性直接构造 `Dw∘W` 的 `RectangularRate` 与储存系数的端点一致界；实际面系数、节点面差及 `rhoSN` 的左右共同率已在临时 Lean 实例通过检查。全量 `lake build FVMNew` 通过（18750 jobs）；四条新定理及无循环 J3 公理检查通过。尚未实例化整个物理模型，也未从 H1 构造较高阶导数与切片延拓、相变源项正则性。

第 1 步自由水边界（Round 105）：`06j_WaterProfileBounds` 从固定物理矩形上的切片光滑性、联合连续性和混合偏导恒等式取紧性界，构造自由水两种 Taylor 缺陷、曲率以及精确温湿一步差的连续资料。`scaled_waterBoundaryResidual_rate_of_wet_profiles` 接上湿区本构、连续 PDE 和统一采样，用同一常数控制左右实际缩放水残差及任意合法时间前缀，不需假设离散缺陷率或给定导数幅值。仍需从 H1 证明切片延拓与混合偏导恒等式，并补全相变灵敏度的统一连续界、模型绑定和另外四个边界通道及数值权重。全量 `lake build FVMNew` 通过（18752 jobs）。

第 1 步自由水边界（Round 106）：`06k_PhaseSensitivity` 利用 H2 的正扩展余量，把连续精确三场值域纳入相变本构的开光滑域。`GamCE_smooth` 与两个偏导绑定给出实际 `dTGamCE`／`HGamCE` 的一阶光滑性；链式法则加固定矩形紧性直接导出两条连续灵敏度及时间导数的统一界。新的双端残差入口已不再需要单独传入相变灵敏度界。连续值域、切片延拓、混合偏导恒等式、湿区本构绑定仍是显式前提。全量 `lake build FVMNew` 通过（18754 jobs）；完整 `BoundarySBPData`、J7 和 Theorem 1 仍未闭合。

第 1 步温湿边界（Round 107）：`06l_RobinHalfCell` 统一对齐实际左右 `R1Lex/R1Rex/R2Lex/R2Rex`，由新层 Robin 条件精确消去单边斜率的一阶项。温度旧面平均与新结点系数之差须减去带方向的半步导热率导数，与散度 PDE 中 `Kₑₓ Tₓ` 配对；蒸气用旧结点系数，不做这项修正。条件性总装把两种残差率归约为修正体项的 `O(dx+dt)` 率、修正通量系数的 `O(dx²+dt)` 率、系数与梯度的有界率和半单元 Taylor 率。这些率仍须从实际连续 PDE、输运/吸湿离散式及本构推导，且未引入数值权重。全量 `lake build FVMNew` 通过（18756 jobs）。

## 第 0 步之前的历史日志

> **审计警告（2026-12-20，最新）**：虽全量编译通过且无 tactic 占位符/自定义公理，**不能**把下述“已编译”条目视为有效的论文定理证明或 Theorem 1 闭合。六类原始问题已有不同程度的清洁替代：J3 的 `abs_J3_clean`/`sum_J3_clean_eps` 无未来层且无网格负幂；J2 的 `J2_clean_step_final`/`sum_J2_clean_steps_exists` 已清洁；J4diff 经 `09c`/`09t`/`09w`/`09x` 吸收，且 `09af`/`09ag` 已从 `Dw_smooth` 与 apriori 构造 `DwC2Local` 并将它从联合账本参数中删去；J7 的 `sum_J7_sbp_le` 已作时间 SBP–Young，但 `09ai` 仅用有限和构造了“某个”`BoundarySBPData`，其系数 `c=SA/ρ+SD/(dt·ρ)` 的**统一 O(1) 界仍未证明**（等价于真正的边界残差时间差分解析估计）。**J4conv 仍未闭合**：`abs_J4conv_le_err_correlation` 只给未加权相关和，直接 Cauchy 会回到 `sqrt(E0*Tdiss)/dx` 量级；`09ab`/`09ac` 的清洁 `J4conv` 闭合仍是条件接口。此外 E2E 仍缺 `J1/J5/J6` 的清洁定量估计、E2E 模块 07 存在唯一性、主恒等式总装、Gronwall 归纳和 `12_Theorem1E2E.lean`。`09aj` 的联合账本形式上已去掉两个数据包参数，但边界项仍是未证统一有界的有限比值 `c`。**未完成，不得标 goal complete。**
>
> **已在源文件实际修复并验证**：
> - `bd83b49`：`01_ModelData.lean` 的 `eps_affine` 符号改为 `pm.eps W1 - pm.eps W2 = -epsSlope * (W1-W2)`；
> - `d91ebd2`：`06a_TanRemainder.lean` 的 `lemma3_tan_dt_bound_zero` 改用 `g_tan2 + InitialMatch`，恢复 `O(Δt)`：`|Rtan 0 j| ≤ Cg2 * dt * (ETt + ECat)^2`。
> - `09a_CleanJ3.lean`：新增并编译通过无循环版 `abs_J3_clean` / `abs_J3_clean_eps`。它只使用第 `k` 层的 `MainH1Bound ... k` 与斜率界，**没有**任何 `MainH1Bound (k+1)` / `(k+2)` 前提；吸收项只用 `HmacroNext`、三个时间差 `normL2Sq`、`Tdiss` 与 `slopeEc`，右端没有 `1/dx`、`1/dx^2`、`1/dt`、`sqrt(2/dx)` 或裸露 `O(1)` 常数项。`#print axioms` 仅为 `[propext, Classical.choice, Quot.sound]`。旧文件 `09_EstimateJ1_J5.lean` 中带未来层前提的 `abs_J3_le_absorb_param` 等仍保留为失效历史结果，**不可用于 Theorem 1 闭合**。
> - `09b_CleanJ2weight.lean`：新增并编译通过无循环版 `abs_J2weight_clean` / `abs_J2weight_clean_eps`。它只使用 `MainH1Bound ... k`，保留 `dxDiff (errT/errCa (k+1))` 的梯度因子并吸收到 `HmacroNext`，右端仅有 `HmacroNext`、`Tdiss`、三个时间差范数和固定模型常数，**没有** `sqrt(2/dx)`、`1/dx`、`1/dt` 或未来层归纳假设。`j2WeightCT` 中的 `KeMax^2/KeMin`、`Dmax^2/Dmin` 来自把权重乘入 Young 之后的固定系数，与网格尺寸无关。
> - `09c_CleanJ4.lean`：新增精确有限差分恒等式 `divX_DeltaDface_eq_DeltaX_errW`、`divX_DeltaDwFace_eq_DeltaX`，并用现有 `c2_diff_quotient` 从 `DwC2Local` 证明 `DwC2Local.dxDiffY_bound`。`abs_J4diff_le_clean_raw` 先在通量层面作差再取绝对值，右端只有 `DeltaX errW^k`、`dxDiff errW^k` 与固定系数，**没有** `1/dx` 或 `1/dx²`，也只依赖第 `k` 层 `MainH1Bound`。`abs_J4diff_le_clean_energy` 进一步将其 Young 吸收为：`dx` 加权的 `errW^k` 梯度平方、`dtErrCa/dtErrW` 的 `L²` 范数、以及含 `d0²` 的常数项，仍无 `1/dx`/`1/dt`。`09t` 已把 `d0` 代入为 `deltaA*sqrt(dx)`。注意：`DwC2Local` 的解析来源（由 `Dw_smooth` 构造局部 `M1,M2,P2,DP`）尚未完成；不能把该界当作已经无条件闭合的 J4 项。
> - `09d_CleanJ7.lean`：新增单通道 `sbp_channel_le` 与六通道聚合 `sum_J7_sbp_le`。在 `|a^k|≤cρ`、`|a^{k+1}-a^k|≤c·dt·ρ`（`ρ=dx²+dt`）的 `BoundarySBPData` 下，对实际 `J7` 使用 `time_sbp_dt` 后吸收为六个边界误差端点平方、其时间平方和与显式 `O(ρ²/α)` 余项，`v^0=0` 由 `InitialMatch` 给出；全式无 `sqrt(2/dx)`、无 `1/dx` 或 `1/dt`。注意：`BoundarySBPData` 中六个系数序列的 `O(ρ)` 及其时间差分 `O(dt·ρ)` 仍须由半单元边界残差假设推出，解析桥尚未完成。
> - `09e_CleanJ2corr.lean`：用仿射孔隙率精确改写节点—面扩散系数差 `Dnode-Dface`，证明 `abs_J2corr_le_grad_raw`（只依赖 `MainH1Bound ... k`，保留 `dxDiff errCa_{k+1}` 因子）与吸收形式 `abs_J2corr_clean_energy`：
>   `|J2corr| ≤ (4δ/j3KappaC)*HmacroNext + (C0²/(4δ))*‖dtErrCa‖²`。无未来层前提、无 `sqrt(2/dx)`、无 `1/dx`。
>   进一步的 `abs_J2corr_clean_tdiss` 给出最终账本形式 `ε*Tdiss + E(ε)*HmacroNext`，其中 `E(ε)=(C0²+1)/(j3KappaC*ε)`。
> - `09f_CleanJ2BndWeight.lean`：`endpoint_weight_clean` 保留 Lemma 2 端点误差界中的 `sqrt(dx)` 因子并与端点时间差的 `sqrt(2/dx)` 精确相消；`bndWeightDiffBound_le_clean` 给出
>   `∃ C≥0, bndWeightDiffBound / dt ≤ η*Tdiss + C*dx`，消除了原 `bndWeightCoarse` 的 `4*mainRHS/dx²` 尺度爆炸。**注意**：目前仍用 `MainH1Bound ... (k+1)` 得到层 `k+1` 的端点误差小量，前向依赖尚未移除，故不能视为彻底无循环的 J2 边界估计。
> - `09g_CleanJ2Step.lean`：`J2_clean_step` 组装 `J2_full_decomposition`、`J2main_robin_le_energy_of_expanded`、`abs_J2weight_clean_eps`、`abs_J2corr_clean_tdiss`，给出
>   `J2^k ≤ -(HmacroNext k - HmacroPrevCur k)/dt + η*Tdiss^k + (j2StepC/η)*HmacroNext k`，其中 `j2StepC` 是与时间层无关的显式常数，并已证 `j2StepC_nonneg`。该定理**只使用**第 `k` 层 `MainH1Bound ... k`，没有 `MainH1Bound (k+1)`/`(k+2)`；尚未消除的是当前权重能量 `HmacroPrevCur k` 的时间望远镜权重差。
>   另有两个望远镜接口：`J2_clean_step_telescoped` 允许代入任意权重差上界 `W`，得到标准 `-(HmacroNext(k+1)-HmacroNext k)/dt + W/dt + ...`；`J2_clean_step_macroWeight` 用 `macroWeightDiffBound k` 消去 `W`，并且只使用第 `k+1` 层（正被估计层）的 `MainH1Bound ... (k+1)`，不再需要旧的 `(k+2)` 前提。
> - `09h_CleanJ2WeightStep.lean`：`J2_clean_step_volWeight` 将 `09f` 的干净边界权重差吸收进望远镜 `J2` 单步，消去 `bndWeightDiffBound` 的退化尺度，得到
>   `J2^(k+1) ≤ -ΔHmacroNext/dt + volWeightDiffBound k/dt + ηb*Tdiss^k + Cb*dx + η*Tdiss^(k+1) + (j2StepC/η)*HmacroNext^(k+1)`。尚未处理的是显式保留的体积权重项 `volWeightDiffBound k/dt`。
> - `09i_CleanJ2VolRate.lean`：把 `muTTimeBound`、`muCTimeBound`、`keTimeBound`、`dFaceTimeBound`、`dwFaceTimeBound` 的公共 `dt` 因子显式提成 `*Rate` 定义，证明 `weightCoeffTimeBound = dt * j2WeightCoeffRate`、`volWeightDiffBound k / dt = volWeightRate k`。`J2_clean_step_volRate` 因此把 `J2` 望远镜单步写成仅含 `volWeightRate`、`Tdiss`、`HmacroNext`、`dx` 与 `dt` 分母项的形式，**不再有显式 `1/dt` 或 `1/dx` 的体积权重项**；`-(ΔH)/dt` 项属于能量望远镜本身。体积 rate 的进一步吸收仍待完成。
> - `09j_CleanJ2VolGrad.lean`：此前 `abs_HmacroVol_diff_le_weightCoeff` 先把三个 `dxDiff err(k+1)` 用 `≤1` 抹掉。新定理 `abs_HmacroVolVol_diff_le_gradCoeff` 保留梯度平方因子，给出 `|HmacroVolPrevCur(k+1)-HmacroVolNext k| ≤ volWeightGradBound k`，不使用未来层 `MainH1Bound`；并证明 `volWeightGradBound k / dt = volWeightGradRate k`。`J2_clean_step_volGradRate` 于是得到保留 `errT/errCa/errW` 第 `k+1` 层梯度平方的清洁望远镜单步，显式项只剩 `volWeightGradRate`、`Tdiss`、`HmacroNext` 及 `Cb*dx`。
> - `09k_CleanJ2VolAbsorb.lean`：给定标量系数速率的点态上界 `∀j, j2WeightCoeffRate k j ≤ R`，`volWeightGradRate_le_of_coeff_bound` 用 `HmacroNext` 三个权重的共同正下界 `j2VolCmin` 吸收 `volWeightGradRate` 的梯度平方；`J2_clean_step_volCoeffBound` 进一步给出只含 `HmacroNext k`、`HmacroNext(k+1)`、`Tdiss` 与 `Cb*dx` 的 `J2` 望远镜单步。**尚未完成**的是从显式 `j2WeightCoeffRate` 定义推出该标量界 `R`（含时间差与径向时间差项）。
> - `09l_CleanJ2VolScalar.lean`：定义了显式标量主控量 `j2VolScalarMajorant`（含常数项、`dtErrT/dtErrCa/dtErrW` 相邻节点绝对值和以及加权径向绝对差 `j2VolRad`）；证明所有系数常数、各 `j2*Rate` 分量及主控量的非负性，并已证明核心逐项不等式 `j2WeightCoeffRate ≤ j2VolScalarMajorant`。`J2_clean_step_explicitScalar` 用显式有限和 `R := ∑_j j2VolScalarMajorant k j` 替代 `09k` 中的抽象假设 `R`。**尚待完成**的是把该主控量用 Young 吸收到 `Tdiss`/`HmacroNext`。
> - `09m_CleanJ2VolYoung.lean`：为 Young 吸收准备有限和引理：`j2VolGradSum_le_Hmacro`（无权重梯度平方和由 `HmacroNext/j2VolCmin` 控制）、`grad_sq_sum_le_three`（每个相邻梯度平方和 `≤3`）、`dx_sum_sq_le_two_normL2Sq` 与 `dx_sum_normRadSq_le_two_normXRSq`（无权重梯形和由 `2*normL2Sq` / `2*normXRSq` 控制）。尚未把这些引理组合成对 `j2VolScalarMajorant` 的最终 Young 吸收界。
> - `09n_CleanJ2VolYoungFinal.lean`：新增 `abs_mul_young_three`、`adjacent_sq_sum_le_two`、`adjacent_sum_le_two`，以及把标量主控量的时间差项和径向项分别吸收的求和引理 `time_majorant_young`、`rad_majorant_young`（后者用 `radAvgGrid_abs_le` 得到 `j2VolRad ≤ j2VolRadK * sqrt(normRadSq)`）。尚未把五个主控分量（常数、T/C/W 时间差、径向差）合并成 `volWeightGradRate ≤ η*Tdiss + C*HmacroNext` 的最终定理。
> - `09o_CleanJ2VolYoungCombine.lean`：`volWeightGradRate_young` 把常数项、T/Ca/W 时间差项、径向项及径向加权项全部合并，证明对任意 `η>0` 存在显式非负 `C(η)`（由 `c0,cT,cW,cR,j2VolCmin,j2VolRadK` 与 `αT,αW,αR` 构造）使
>   `volWeightGradRate k ≤ η*Tdiss k + C*HmacroNext k`。这完成了 `09j` 保留梯度因子的体积权重速率到 `Tdiss`/`HmacroNext` 的 Young 吸收；下一步将其接回 `J2_clean_step_volGradRate` 得到完全显式的清洁 `J2` 单步。
> - `09p_CleanJ2FinalStep.lean`：`J2_clean_step_final` 将 `J2_clean_step_volGradRate` 与 `volWeightGradRate_young` 接合，得到完整清洁单步
>   `J2^(k+1) ≤ -ΔHmacroNext/dt + η*Tdiss^k + η*Tdiss^(k+1) + C*dx + C*HmacroNext^k + (j2StepC/η)*HmacroNext^(k+1)`。
>   该结论只依赖当前层 `MainH1Bound ... (k+1)`，无未来层前提，无 `sqrt(2/dx)`、`1/dx`、`1/dt` 或残留体积权重速率。这是 `J2` 估计审计失效项在单步层面的形式化闭合。
> - `09q_CleanJ2Sum.lean`：`sum_J2_clean_steps` 对统一步长系数 `C` 的 `J2_clean_step_final` 界在 `k = 0..r-1` 上求和，利用 `Finset.sum_range_sub` 得到 `HmacroNext r - HmacroNext 0` 的标准望远镜及 `Tdiss^k/Tdiss^(k+1)`、`HmacroNext^k/HmacroNext^(k+1)` 的逐层和、`r*C*dx` 余项。
> - `09r_CleanJ2SumExists.lean`：`sum_J2_clean_steps_exists` 对每层存在量词取 `Classical.choose`，定义 `Ck k` 及其非负性和逐层单步界，再取 `C := ∑_{k<r} Ck k`。利用 `Ck k ≤ C` 及 `HmacroNext k ≥ 0`、`dx ≥ 0` 得到统一常数，从而**无条件**得到对 `J2^(k+1), k<r` 求和后的完整望远镜界；`09q` 中的 `hstep` 条件已消除。
> - `09s_CleanJ3Sum.lean`：`sum_J3_clean_eps` 用统一 Young 参数 `ε` 对清洁 `J3` 估计作时间求和；`sum_J2_J3_clean` 再把 `sum_J2_clean_steps_exists`（取 `η/4`）与 `J3`（取 `ε=η/(4(slopeEc+1))`）合并，证明存在 `C≥0` 使
>   `∑_{k<r}(J2^(k+1)+J3^(k+1)) ≤ -(HmacroNext r-HmacroNext 0)/dt + η*(∑Tdiss^k+∑Tdiss^(k+1)) + C*dx + C*(∑HmacroNext^k+∑HmacroNext^(k+1))`。该 `J2+J3` 联合界无未来层、无 `dx` 负幂、无网格步长倒数的残留项。
> - `09t_CleanJ4SmallD0.lean`：`DwC2Local.withSmallD0` 用 `apriori_Linf_all` 重建同一 `DwC2Local` 的 `d0 := deltaA*sqrt(dx)`（保留原 `M1,M2,P2,DP` 分析字段）；`abs_J4diff_le_clean_energy_smallD0` 因此给出不含自由 `d0` 的清洁 `J4diff` Young 吸收界。局部 `C²` 数据 `M1,M2,P2,DP` 的存在性仍为显式未证解析桥。
> - `09u_CleanJ7Small.lean`：`boundaryErrSq_le_small` 用 `apriori_Linf_all` 证明每层 `boundaryErrSq t ≤ 6*(deltaA*sqrt(dx))²`；`sum_J7_sbp_le_small` 在 `BoundarySBPData` 下进一步把 `sum_J7_sbp_le` 中的边界误差平方全部替换成显式 `O(alpha*dx)`：
>   `dt*∑_{k≤r} J7^k ≤ alpha*6*(deltaA*sqrt(dx))²*(1+r*dt) + 6*(c*rho)²*(1+Te)/(4*alpha)`。`BoundarySBPData` 的残差解析桥仍未完成，但最终右端已无边界误差变量。
> - `09v_CleanJ237Sum.lean`：`sum_J2_J3_J7_clean` 将 `sum_J2_J3_clean`（取 `r+1` 并乘 `dt`）与 `sum_J7_sbp_le_small` 相加，给出 `dt*∑(J2+J3)+dt*∑J7` 的统一账本：右端为 `-(HmacroNext(r+1)-HmacroNext 0) + dt*η*(∑Tdiss^k+∑Tdiss^(k+1)) + dt*C*dx + dt*C*(∑HmacroNext^k+∑HmacroNext^(k+1)) + alpha*6*(deltaA*sqrt dx)²*(1+r dt) + 6*(c rho)²*(1+Te)/(4alpha)`。这是在显式 `BoundarySBPData` 数据包下，将三个已清洁 `J2,J3,J7` 项真正合并的首个时间账本。
> - `09w_CleanJ4Absorb.lean`：`normDxSq_eq_dx_sum_dxDiff_sq` 与 `normDxSq_le_two_Hmacro` 把 `errW^k` 的无权 `H¹` 半范数控制到 `2*HmacroNext(k-1)/DwMin`；`abs_J4diff_le_clean_absorbed` 把 `09t` 的小 `d0` 界重写为 `∃ CT CH CD≥0, |J4diff^k| ≤ CT*Tdiss^k + CH*HmacroNext(k-1) + CD`，另有 `δ=1` 的 `abs_J4diff_le_clean_absorbed_const`。`J4diff` 的单步界现在与 `Tdiss`/`HmacroNext` 同型（`k≥1`，需上一层 box）；`sum_J4diff_le` 进一步对 `k=1..r` 求和并化为 `CT*∑_{j<r}Tdiss^{j+1} + CH*∑_{j<r}H^j + r*CD`。`J4conv` 和 `DwC2Local` 的局部 `C²` 构造仍待完成。
> - `09x_CleanJ4SumExists.lean`：`sum_J4diff_exists` 对每一层 `k∈Icc 1 r` 的 `abs_J4diff_le_clean_absorbed_const` 取 `Classical.choose` 得到三元组 `(CTk,CHk,CDk)`，按坐标求和得统一 `CT,CH,CD`，再利用 `sum_J4diff_le` 得到**不再假设统一系数**的 `J4diff` 时间求和界；仍显式假设每层 `DwC2Local` 数据与上一层 box。
> - `09y_CleanJ237J4Sum.lean`：`sum_J2_J3_J7_J4diff_clean` 将 `sum_J2_J3_J7_clean` 与乘过 `dt` 的 `sum_J4diff_exists` 相加，给出联合时间账本
>   `dt*∑(J2+J3) + dt*∑J7 + dt*∑|J4diff|`，右端为 `09v` 的原账本加上显式 `dt*CT*∑Tdiss(j+1) + dt*CH*∑HmacroNext j + dt*(r*CD)`。这首次把 `J4diff` 接入主 `J2+J3+J7` 时间账本；仍显式条件于 `BoundarySBPData`、各层 `DwC2Local` 数据包和逐层归纳假设。`sum_J2_J3_J7_J4diff_clean_single` 进一步把子集 `Tdiss`/`HmacroNext` 项吸收到主系数中，仅保留额外的 `dt*(r*CD)` 余项，右端只剩两个非负系数 `C,E` 及 `CD`。
> - `09z_CleanJ4conv.lean`：定义 `j4convErrMajorant`（`avg|errW|` 加相邻 `|errCa|,|errT|`）和显式常数 `j4convErrK`，证明 `dx_mul_J4CoeffBound_le`：`m.dx * J4CoeffBound ≤ j4convErrK * j4convErrMajorant`；同时证明 `dx_mul_J4BCoeffBound_le`（用 `j4convBK`），覆盖 `J4conv` 中不带 `|Cva|` 的第二系数。这先在外层 `dx` 与 `J4CoeffBound` 的 `1/dx` 间精确约分，使旧 `J4conv` 系数界不再含网格负幂。
> - `09aa_CleanJ4convAbsorb.lean`：`avg_abs_sq_sum_le`、`j4convErrMajorant_sq_sum_le`、`dx_mul_j4convErrMajorant_sq_sum_le` 证明 `dx * ∑_j (j4convErrMajorant k j)² ≤ 24 * E0^k`。`abs_J4conv_le_err_correlation` 进一步给出**无网格负幂**的
>   `|J4conv| ≤ fT*K*∑_j E_j*avg|dtErrT_j| + fC*KB*∑_j E_j*avg|dtErrCa_j|`。
>   **重要未决尺度**：这里的相关和是无 `dx` 权的，而 `Tdiss`/`E0` 是 `dx` 加权平方范数；若直接 Cauchy，只会得到 `sqrt(E0*Tdiss)/dx` 的负幂。因此尚未得到 `η*Tdiss+C*E0` 的干净闭合；需要利用 J4 的进一步离散结构/小量抵消，不能声称 J4conv 的审计问题已完全修复。
> - `09ab_CleanSumInterface.lean`：`sum_abs_J4conv_le` 为未来的清洁 `J4conv` 单步界提供求和接口：若每层 `|J4conv^k| ≤ η*Tdiss^k + C*E0^k`，则有限和具有相同形式的 `η*∑Tdiss + C*∑E0`。**仍以未证的逐层界为假设**。
> - `09ac_CleanJ4FullSum.lean`：`sum_J2_J3_J7_J4_full_clean_conditional` 在 `09y` 单系数账本上额外假设未证的逐层 `J4conv` 清洁界，把 `dt*∑|J4conv|` 并入总账，右端新增 `dt*C4*∑E0^k` 并把 `Tdiss` 子集和吸收进主系数。**这是条件接口，不能当作 `J4conv` 已证**。
> - `09ad_DwC2Deriv.lean`：`exists_dw_derivWithin_lipschitz` 从 `hyp.Dw_smooth : ContDiffOn ℝ 2 pm.Dw s` 与紧凸区间出发，用 `ContDiffOn.fderivWithin` / `exists_lipschitzOnWith` 证明 `D_w'` 在该区间上全局 Lipschitz。另用 `Classical.choose` 定义统一常数 `dwDerivLip` 并给出 `dwDerivLip_nonneg`、`dwDerivLip_lipschitz`。在扩展区间内部，`dw_deriv_eq_derivWithin` 把 `derivWithin` 换成普通 `deriv`，`dw_deriv_lipschitz_on_Ioo` 给出开区间上的普通导数 Lipschitz 界。这只是 `DwC2Local` 解析来源的第一块；均值积分分解与 `M1,M2,P2,DP` 构造仍未完成。
> - `09ae_DwMeanSlope.lean`：定义单元平均导数 `dwMean pm a b = ∫_{0}^{1} Dw'(b+t(a-b)) dt`，用仿射变量替换与 `integral_deriv_of_contDiffOn_uIcc` 证明 `dwMean_mul_sub`：
>   `(a-b)*dwMean pm a b = pm.Dw a - pm.Dw b`（`a,b` 在扩展区间内）。另证 `convex_combo_mem_Ioo` 与 `dwMean_lipschitz_Ioo`：
>   `|dwMean a b - dwMean c d| ≤ dwDerivLip * (|a-c|+|b-d|)`（四个端点均在扩展开区间内），证明用区间积分的差、连续性复合和 `dw_deriv_lipschitz_on_Ioo`。这是 `DwC2Local` 均值分解的原料；尚未把 `P2,DP` 字段构造出来。
> - `09af_DwC2LocalConstruction.lean`：`dwMeanUpper`、`dwMeanUpper_nonneg`、`abs_dwMean_le` 给出平均导数在扩展区间的显式上界；**`dwC2Local_of_smooth` 构造出 `DwC2Local`**：给定 `hrange`、`hE0`、`hmain k`、`hcond`、`m.dx < 1`、`k+1 < m.N`，取 `P2 i = dwMean (S.W k (i+1)) (ex.Wex k (i+1))`、`DP i = P2 i - dwMean (S.W k i) (ex.Wex k i)`，并证 `P2` 与 `DP` 的界。因而先前的 `DwC2Local` **显式数据包假设可由 `Dw_smooth` + apriori 在 `dx<1` 时推出**；注意这仍依赖 `hmain k`/`hcond` 等逐层归纳假设，且尚未在旧 `sum_J2_J3_J7_J4diff_clean` 主定理中广义替换掉 `data` 参数。
> - `09ag_CleanJ4NoData.lean`：`sum_J2_J3_J7_J4diff_clean_single_of_smooth` 在 `09y` 单系数联合账本中**删去 `data : ∀k∈Icc 1 r, DwC2Local ... k` 假设**，改用 `hrange`、`m.dx < 1` 与 `dwC2Local_of_smooth` 逐层构造数据。该定理仍显式条件于 `BoundarySBPData`、逐层 `MainH1Bound`/box/时间界及 `hcond`，但 `DwC2Local` 已不再作为外部数据包出现。
> - `09ah_BoundaryResidualBoundsExists.lean`：`boundaryResidualBoundsOf` 用六个有限和 `∑_{j<N}|R_i^j|` 显式构造 `BoundaryResidualBounds`，故 `BoundaryResidualBounds.exists` 无须假设。注意这只处理旧 J7 的**一致幅度界**，不含 `BoundarySBPData` 所需的时间差分界，不能当作 J7 残差解析桥完成。
> - `09ai_BoundarySBPDataExists.lean`：`finite_sequence_sbp_constants` 与 `boundarySBPDataOf` 说明任意有限前缀的六个边界系数序列都满足某个 `BoundarySBPData`；`boundarySBPData_exists` 给出无条件 `Nonempty (BoundarySBPData ... r)`。**关键警告**：构造的 `c = SA/ρ + SD/(dt·ρ)` 是随网格/前缀变化的有限比值，尚未证明 `c=O(1)`（即论文所需的统一解析界）；因此这只把“存在性数据包”变成“有界性未证”，不能当作 J7 解析桥或 Theorem1 闭合。
> - `09aj_CleanJ237J4NoPackages.lean`：`sum_J2_J3_J7_J4diff_clean_single_no_packages` 将 `09ai` 构造的 `boundarySBPDataOf` 代入 `09ag` 的无 `DwC2Local` 账本，从而**同时删去 `DwC2Local` 与 `BoundarySBPData` 两个显式数据包参数**；右端边界项含显式 `(boundarySBPDataOf ...).c`，其统一 `O(1)` 界仍完全未证。故形式上的包依赖减少了，但闭合所需的解析估计并未因此完成。
> - `09ak_BoundaryConstantInterface.lean`：`sum_J2_J3_J7_J4diff_clean_single_of_c_bound` 把边界项唯一剩余假设隔离为一个标量不等式 `(boundarySBPDataOf ...).c ≤ C0`，并将右端边界项写成 `6*((C0*(dx²+dt))²*(1+Te)/(4α))`。**该 `C0` 界仍未证**；这只是将剩余解析缺口浓缩为单一显式假设。
>
> 审计中的其他问题（HmacroPrevCur 跨层权重望远镜、J4 的解析来源与后续代入、J7 系数增长假设的解析桥、主恒等式与归纳闭合）尚未修复；下面历史条目仅表示曾编译通过。

## 已编译但部分经审计判定不可用于最终闭合的部分

- E2E 数据、四变量离散格式、误差范数、误差方程（模块 01–06）。
- 主存储恒等式、`LayerInExpanded` 的若干场估计、J7 的残差定义及逐层/时间求和估计。
- `09a_CleanJ3.lean`：无未来层、无网格负幂的 `abs_J3_clean`（带显式 Young 参数 `δ`）及
  `abs_J3_clean_eps`（`ε*Tdiss + E(ε)*HmacroNext` 吸收形式）；以及其权重下界、加权梯度能量与
  weighted/centered Young 辅助引理。
- `09b_CleanJ2weight.lean`：无未来层、无网格负幂的 `abs_J2weight_clean`（显式 `δ`）及
  `abs_J2weight_clean_eps`（`(slopeEc*ε)*Tdiss + E(ε)*HmacroNext`）。
- `09c_CleanJ4.lean`：`DeltaDface` / `DeltaDwFace` 的未取绝对值先求差恒等式、
  `DwC2Local` 局部 `C²` 假设包、`abs_J4diff_le_clean_raw`（无 `1/dx²` 的原始界）与
  `abs_J4diff_le_clean_energy`（Young 吸收到 `errW^k` 梯度平方与时间差范数；`d0` 仍为显式参数）。
- `09d_CleanJ7.lean`：单通道 `sbp_channel_le` 与六通道 `sum_J7_sbp_le`，将实际 `J7` 的时间 SBP 项吸收成边界误差端点平方、时间平方和与 `O((dx²+dt)²/α)` 项。
  另有 `BoundarySBPData.restrict`：把时间区间 `0..r` 的边界 SBP 数据限制到任意前缀 `r'≤r`。
- `09e_CleanJ2corr.lean`：`Dnode_sub_Dface_eq` / `Dnode_succ_sub_Dface_eq`、`abs_J2corr_le_grad_raw` 与
  `abs_J2corr_clean_energy`、`abs_J2corr_clean_tdiss`（无未来层、无 `sqrt(2/dx)` 的 `HmacroNext + Tdiss` 吸收界）。
- `09f_CleanJ2BndWeight.lean`：`endpoint_weight_clean` 与 `bndWeightDiffBound_le_clean`
  （边界权重差 `≤ η*Tdiss + C*dx`；尚未去掉 `MainH1Bound ... (k+1)` 的前向引用）。
- `09g_CleanJ2Step.lean`：`j2StepC` / `j2StepC_nonneg` 与 `J2_clean_step`（只依赖第 `k` 层 `MainH1Bound` 的完整单步 `J2` 能量吸收界，使用统一显式常数 `j2StepC`；
  当前权重能量 `HmacroPrevCur k` 仍显式保留）；以及 `J2_clean_step_telescoped`、`J2_clean_step_macroWeight`
  （把当前权重能量换成标准 `HmacroNext` 逐层差 + 显式权重差上界，且 `macroWeight` 版只需当前层 `k+1` 的归纳假设）。
- `09h_CleanJ2WeightStep.lean`：`J2_clean_step_volWeight`（把干净的边界权重差吸收进望远镜 `J2` 单步；
  体积权重项 `volWeightDiffBound` 仍显式保留）。
- `09i_CleanJ2VolRate.lean`：`j2MuTRate` / `j2MuCRate` / `j2KeRate` / `j2DFaceRate` / `j2DwFaceRate` /
  `j2WeightCoeffRate` / `volWeightRate` 与 `volWeightDiffBound_div_dt_eq_rate`、`J2_clean_step_volRate`
  （去掉体积权重项中显式 `1/dt` 后的清洁 `J2` 望远镜单步）。
- `09j_CleanJ2VolGrad.lean`：`volWeightGradBound` / `volWeightGradRate`、
  `abs_HmacroVolVol_diff_le_gradCoeff`、`volWeightGradBound_div_dt_eq_rate`、
  `J2_clean_step_volGradRate`（体积权重差保留梯度因子且无未来层依赖；下一步吸收 `volWeightGradRate`）。
- `09k_CleanJ2VolAbsorb.lean`：`j2VolCmin`、`volWeightGradRate_le_of_coeff_bound` 与
  `J2_clean_step_volCoeffBound`（在给定系数速率上界 `R` 下，把体积权重梯度全部吸收到 `HmacroNext k`；
  `R` 的显式解析界仍待证明）。
- `09l_CleanJ2VolScalar.lean`：`j2VolRad` / `j2VolRadSum`、`j2VolC0` / `j2VolCT` / `j2VolCW` /
  `j2VolCR`、`j2VolScalarMajorant` 及其非负性，五个 `j2*Rate_nonneg`、五个分量上界引理及
  `j2WeightCoeffRate_le_majorant`、`J2_clean_step_explicitScalar`
  （已用显式主控量有限和替代抽象系数上界 `R`；下一步用 Young 吸收主控量）。
- `09m_CleanJ2VolYoung.lean`：`j2VolGradSum_le_Hmacro`、`grad_sq_sum_le_three`、
  `dx_sum_sq_le_two_normL2Sq`、`dx_sum_normRadSq_le_two_normXRSq`
  （最终主控量 Young 吸收所需的四个有限和估计）。
- `09n_CleanJ2VolYoungFinal.lean`：`abs_mul_young_three`、`adjacent_sq_sum_le_two`、
  `adjacent_sum_le_two`、`j2VolRad_le_sqrt_normRadSq`、`time_majorant_young`、`rad_majorant_young`
  （时间差与径向分量的 Young 求和上界；尚待合计全部主控分量）。
- `09o_CleanJ2VolYoungCombine.lean`：`volWeightGradRate_young`
  （`∀η>0, ∃C≥0, volWeightGradRate ≤ η*Tdiss + C*HmacroNext`，完成体积权重速率的全部 Young 吸收）。
- `09p_CleanJ2FinalStep.lean`：`J2_clean_step_final`
  （当前层假设下、完全吸收的 `J2` 望远镜单步：`-ΔH/dt + η*Tdiss^k + η*Tdiss^(k+1) + C*dx + C*HmacroNext^k + (j2StepC/η)*HmacroNext^(k+1)`）。
- `09q_CleanJ2Sum.lean`：`sum_J2_clean_steps`
  （统一步长系数 `C` 下的 `J2` 时间求和望远镜接口）。
- `09r_CleanJ2SumExists.lean`：`sum_J2_clean_steps_exists`
  （用 `Classical.choose` 逐层取系数并求和取得统一 `C`，得到无额外单步假设的 `J2` 时间求和望远镜界）。
- `09s_CleanJ3Sum.lean`：`Tdiss_nonneg_local`、`sum_J3_clean_eps` 与 `sum_J2_J3_clean`
  （清洁 `J3` 时间求和，以及 `J2+J3` 的统一 `Tdiss`/`HmacroNext` 时间求和联合账本）。
- `09t_CleanJ4SmallD0.lean`：`DwC2Local.withSmallD0` 与 `abs_J4diff_le_clean_energy_smallD0`
  （以 `deltaA*sqrt(dx)` 代入 `d0`，消除 `J4diff` 界中的自由 `d0`；`DwC2Local` 解析构造仍待完成）。
- `09u_CleanJ7Small.lean`：`boundaryErrSq_le_small` 与 `sum_J7_sbp_le_small`
  （把清洁 J7 界的边界误差平方替换为显式 `O(alpha*dx)`；`BoundarySBPData` 解析桥仍待完成）。
- `09v_CleanJ237Sum.lean`：`sum_J2_J3_J7_clean`
  （合并清洁 `J2+J3` 与 `J7` 的单一代数时间账本；仍显式条件于 `BoundarySBPData` 与各层归纳假设）。
- `09w_CleanJ4Absorb.lean`：`normDxSq_eq_dx_sum_dxDiff_sq`、`normDxSq_le_two_Hmacro`、
  `abs_J4diff_le_clean_absorbed`（`J4diff` 小 `d0` 界吸收为 `CT*Tdiss^k+CH*HmacroNext(k-1)+CD`；
  含 `δ=1` 推论与 `sum_J4diff_le` 时间求和；`J4conv`、局部 `C²` 构造及最终装配仍待完成）。
- `09x_CleanJ4SumExists.lean`：`sum_J4diff_exists`
  （逐层取三元组并求和得统一 `CT,CH,CD` 的 `J4diff` 求和界；仍条件于 `DwC2Local` 数据包）。
- `09y_CleanJ237J4Sum.lean`：`sum_J2_J3_J7_J4diff_clean`
  （将吸收后的 `J4diff` 求和并入 `J2+J3+J7` 清洁联合时间账本；`sum_J2_J3_J7_J4diff_clean_single` 给出合并主子集项后的单系数版本。仍条件于 `BoundarySBPData` 与 `DwC2Local` 数据包）。
- `09z_CleanJ4conv.lean`：`j4convErrMajorant`、`j4convErrK` 与
  `dx_mul_J4CoeffBound_le`、`j4convBK` / `dx_mul_J4BCoeffBound_le`（先约去 `J4CoeffBound`
  中 `1/dx` 的清洁逐点界；J4conv 本身的 Cauchy–Young 吸收仍待完成）。
- `09aa_CleanJ4convAbsorb.lean`：`avg_abs_sq_sum_le`、`j4convErrMajorant_sq_sum_le`、
  `dx_mul_j4convErrMajorant_sq_sum_le`、`abs_J4conv_le_err_correlation`
  （得到无显式网格负幂的未加权误差–时间差相关和界；如何吸收进 `dx` 加权的 `Tdiss`/`E0` 仍是未决尺度问题）。
- `09ac_CleanJ4FullSum.lean`：`sum_J2_J3_J7_J4_full_clean_conditional`
  （**条件于逐层 `J4conv` 清洁界**，把 `J4conv` 求和并入 `J2+J3+J7+J4diff` 总账）。
- `masterLHS_lower`、`storageLhs_ge_of_apriori` 及逐层舍入存储下界。
- J2 的精确分解 `J2 = J2weight + J2main + J2robin + J2corr`；体积项、Robin 项、修正项的显式估计；主能量望远镜：
  `J2_succ_le_telescoped`、`J2_succ_le_telescoped_of_weight_bound`、
  `J2_succ_le_telescoped_of_weight_feedback`、`J2_succ_le_with_macroWeightBound`。
- `HmacroNext`、`Hnext`、`Y` 的非负性；`InitialMatch` 下 `E0^0 = 0`、`Y^0 = 0`。
- 权重差能量时间增量的显式估计链：
  - `abs_W_time_step_le`、`abs_T_time_step_le`、`abs_Ca_time_step_le`；
  - `abs_epsN_time_step_le`、`abs_alphaT_time_step_le`、`abs_alphaCa_time_step_le`；
  - `abs_Dnode_time_step_le`、`abs_Dface_time_step_le`、`abs_dwFace_time_step_le`；
  - `abs_keN_time_step_le`、`abs_keFace_time_step_le`；
  - `abs_muT_time_step_le`、`abs_muC_time_step_le`；
  - 面平均版本 `abs_avg_muT_time_step_le`、`abs_avg_muC_time_step_le`；
  - 体积系数与边界项的全部组合界；
  - `abs_HmacroVol_diff_le_weightCoeff`、`abs_HmacroBnd_diff_le_bound`、
    `HmacroPrevCur_sub_HmacroNext_le_bound`、`abs_HmacroPrevCur_sub_HmacroNext_le_bound`。
- 粗吸收所需工具已备：`abs_le_one_add_sq`、`dx_sum_abs_le_norm`、`dx_weighted_radial_abs_le`、
  `sq_le_two_div_dx_mul_normL2Sq`、`MainH1Bound_dt_tdiss_le_mainRHS`、
  四个 `MainH1Bound_dt_norm...dtErr..._le`、`MainH1Bound_errT_sq_le`、`MainH1Bound_errCa_sq_le`。
- 数值—精确孔隙率差：`abs_epsN_sub_ex_le`、`abs_epsFace_sub_ex_le`；J4 展开界 `abs_J4_le_expanded`。
- J4 系数误差：`abs_DeltaBcoef_le`、`abs_DeltaAcoef_le`、`abs_DeltaDface_le`、`abs_DeltaDwFace_le`，
  以及散度 `abs_divX_DeltaDface_le`、`abs_divX_DeltaDwFace_le`、`abs_uDisc_num_le`、`abs_uDisc_sub_ex_le`，
  中心差分 `abs_DeltaX_le`。
- `FVMNew/E2E/11_GronwallStep.lean`：Gronwall、零初值吸收、常数账本 `c0E2E`/`epsE2E`、
  `E0_nonneg`、`Tdiss_nonneg_e2e`、`Y_succ_nonneg`、`Y_zero_of_initialMatch`、
  `Hnext_le_Y_succ`。
- 模块 10 已导入 `FVMNew.C2Diff`、`FVMNew.J5V2`，可按蓝图复用 `c2_diff_quotient` 与 `five_halves`。
- 逐点平方根误差界：`MainH1Bound_abs_errW_le`、`MainH1Bound_abs_errT_le`、`MainH1Bound_abs_errCa_le`；
  以及 `epsFaceDiffBound_le_sqrt`、`uDiscDiffBound_le_sqrt`。
- E2E 账本接口：`preAbsorb_e2e`（`MasterSummed → PreAbsorb`，蓝图常数）、
  `Hshift`（`Hshift 0 = 0`，`Hshift(k+1)=Hnext k`）、`Y_eq_Hshift_add_E0`、
  `Hshift_succ_nonneg`、`Hshift_le_Y`，用于接入 `sumStep_of_preAbsorb`。

## 尚未完成的关键缺口

1. **J2 审计链已在单步和有限时间求和层面闭合**：`09a`–`09r` 给出无未来层、无网格负幂的清洁单步 `J2_clean_step_final` 和 `sum_J2_clean_steps_exists`。旧 `10` 中带 `hmainNext` / 粗系数 / `sqrt(2/dx)` 的历史定理仍在源文件中，但**不可用于最终闭合**。
2. **J3、J4**：`abs_J3_clean_eps`、`sum_J3_clean_eps`、`sum_J2_J3_clean` 已完成；`J4diff` 的 `1/dx²` 问题已由 `09c` 恒等式消除，`09t` 代入 `d0`，`09w` 吸收成 `CT*Tdiss^k + CH*HmacroNext(k-1) + CD`。`09af` 已从 `Dw_smooth` + apriori 构造 `DwC2Local`，`09ag` 从联合账本删去该数据参数。**未完成**：`J4conv` 只有未加权相关和 `abs_J4conv_le_err_correlation`，`09ab`/`09ac` 的清洁吸收仍以未证逐层界为假设，未做到 `η*Tdiss+C*E0` 的尺度闭合。
3. **J1、J5、J6**：E2E 目录尚无 `J1/J5` 的完整定义与清洁定量估计；`J6` 只有定义、`J6vol_sbp` 的 SBP 恒等式及体积/边界分解，尚无定量估计与时间求和。旧顶层 `JDefs` 的 `J1/J5/J6` 定义不属于 E2E 语义，不能直接拼接。
4. **J7**：`sum_J7_sbp_le` 与 `sum_J7_sbp_le_small` 已完成时间 SBP–Young 吸收与边界误差显式化，`sum_J2_J3_J7_clean` 已与 `J2+J3` 合并；`09ai`/`09aj` 用有限和构造并代入了某个 `BoundarySBPData`，但构造的 `c=SA/ρ+SD/(dt·ρ)` 尚无统一 `O(1)` 界，真实半单元残差的时间差分解析桥仍未完成。
5. **总装未完成**：尚未在 E2E 中构造出模块 11 所需的 `pre_absorb_step` / 单步 `eq:pre_absorb`；E2E 版主存储求和、ε/η 反馈账本、`MasterSummed` 的清洁来源和归纳步尚未闭合。旧 `PreAbsorbGlue`/`10` 中依赖旧 `H,E,T` 或失效估计的链路不能当作 E2E 闭合证明。
6. **模块 07 的单步存在性/唯一性、统一可解性** 尚未在 E2E 中完成（只有齐次宏–径向结构及零解存在）。**尚无 `FVMNew/E2E/12_Theorem1E2E.lean`**，也无最终 Theorem 1 陈述与证明；最终仍需全量公理/占位符审计与语义对照。

## 下一步建议

优先顺序：① `J4conv` 的尺度吸收（或改用论文的直接 C² 估计路线）；② `J1/J5/J6` 的 E2E 定量估计及时间求和；③ 证明有限和 `c` 的统一 `O(1)` 界（边界残差时间差分解析桥）；④ 把清洁 `J2+J3+J7+J4diff` 账本（必要时加入条件 `J4conv` 界）与 `J1/J5/J6` 接入 E2E 主恒等式并完成 Gronwall 归纳；⑤ 补齐模块 07 与模块 12 的最终 Theorem 1。当前不能标记 goal 完成。
