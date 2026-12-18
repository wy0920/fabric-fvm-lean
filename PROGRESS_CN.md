# Theorem 1 形式化进度报告（截至 goal round 20 / 仓库 round 326）

## 1. 总体状态

**目标尚未完成**：主端点仍是带 96 个显式假设的条件加权能量定理，距论文的
H1–H3 → Theorem 1 端到端证明还有真实桥接缺口。没有发现 Lean 证明失败，也没有
发现与论文的数学冲突。

| 项目 | 当前值 |
|---|---|
| `lake build` | 成功（18736 jobs） |
| `FVMNew` 定理数 | 884 |
| 全 Lean 定理数（FVM+FVMNew） | 1106 |
| `sorry` / 自定义 `axiom` | 0 / 0 |
| 主端点 | `theorem1_endpoint`（red36），96 binders |
| 结构化 sampledG2 端点 | 85 binders |
| sampledG2Family（M≥2）端点 | 75 binders |
| sampledG2Family（M≥2, D2≠0）端点 | 74 binders |
| sampledG2Core（6 字段，hfam 构造）端点 | 75 / 74 binders |
| 14 个 alias 的 axioms | 全部 `[propext, Classical.choice, Quot.sound]` |

以上数字与检查均由 `scripts/verify_endpoints.ps1` 统一审计，最近一次完整运行
记录在 `VERIFICATION.md`。

## 2. 已完成的化简（选）

- 定理链从 159 个假设降为 96（实际 Unicode-aware 计数；历史旧口径少计 8 条
  `hΔt` 与 7 条 `hδ*`）。
- 通过分支处理消去 `hCb`（`S²+D²=0` 分支）与大量常数非负/定义等式假设。
- 条件端点：`M≥2` 时消去 `hKCa,hKW,hKD`（93）；
  `D2≠0` 版本（93 / 96）；
  `SampledG2` 接口端点（85）；sampledG2Family 端点（75 / 74）。
  **注意**：85/75/74 是结构化接口下的显式 binder 数；结构自身包含许多字段，
  不是展开后假设总数的净减少。
- H1–H3 桥接已搭起采样层：`BridgeSampling.lean`（`sample1/sample2`、H1/H2/H3
  点态界、Lipschitz、时间差、`H2.sample_*` 等），以及 `BridgeDischarge.lean`、
  `BridgeG2.lean`、`BridgeG2Family.lean` 中的条件性放电。
- `SampledG2Core` 用 `exists_exactInteriorData`/`exists_of_sampledG2` 把
  `hfam` 及 5 个数组识别字段改为构造，核心结构仅剩 6 字段；对应端点仍为
  75 / 74 binders。
  注意：构造出的 `hfam` 是 canonical 的（其余精确系数取 0、残差由
  ExactExistence 定义），故剩余 binder 类型随之改变；这是更小接口的条件命题，
  不是原 arbitrary-`hfam` family 端点的直接逻辑弱化。
- `DiscCoeffsExistence.nonempty_discCoeffs`：`DiscCoeffs` 是 18 个自由函数的
  记录，对任意 M,N 非空（可取全 0）；缺口是其连续公式/采样识别，而非存在性。
  `nonempty_newCoeffs` 同理：`NewCoeffs` 是 5 个自由函数的记录。
- Taylor 一致性桥接（rounds 89–128）：见 `BRIDGE_TAYLOR.md`，已给出
  `dtDiff`/`dxDiff`/`DeltaX`/`diffDiv`/`fluxDiv` 的 Taylor 余项界、
  变系数与采样光滑系数的导数形式，以及任意层 `(k,j)` 的时间-空间
  半离散残差原型；尚未实例化到 `FVMNew` 的 `R1..R3`/`hR1b..hD2b`。

## 3. 退化分支进展

### D2 = 0 分支

`D2ZeroBranch.lean` 证明 `D2_zero_necessary_conditions`：在 `2≤M`、`D2=0`、
`hD2b`（∀k）、`hdKe6,hdD6,hdDw6`、`c1,c2,c3≠0` 下：

1. `dKeT=dDCa=dDwW=0`（精确/离散系数一致）；
2. `dtDiff dt (hfam k).Tex/Caex/Wex k j = 0` 对全部 `k`、`j≤M`
   （精确解时间常数）。

另有一批分解小引理（`Ksum_eq_zero...`、`coeff_diff...`、
`l2sq_dtDiff...`、`dtDiff...`、`eq_zero_of_l2sq_eq_zero`）。
尚未证明该分支矛盾，也未构造反例。

### M = 1 分支

`M1Branch.lean`：`Ico 1 1=∅`、`range 1={0}`，且 `M=1` 时 `hD2b` 的
`Ico 1 M` 项消失（`M1_hD2b_reduce`），说明 `hDivD3,hDivW3,hdD4,hdDw4`
在该分支为空约束；尚未关闭该分支。

## 4. 真正缺口（详见 BRIDGE_TODO.md）

1. 连续模型解与连续 PDE 数据（`FVM` 基座只有 H1/H2/H3 声明，无连续解结构）。
2. 由连续解定义精确数组并证明其残差界；`hfam` 本身可由 `ExactExistence.lean`
   的 `exists_exactInteriorData`（现只需 `1≤M`）对任意精确数组吸收进 `R1,R2,R3` 构造。
   进一步，`SampledG2Family.exists_of_sampledG2` 说明任意 `SampledG2` 加
   `2≤M,D2≠0,c_i≥0,` 公共数组都可补全成 `SampledG2Family`。
3. 为 `co : DiscCoeffs` 的连续公式（`D_node, D_half, GamS, Gam0, Tin, ...` 无连续公式）；
   `DiscCoeffs`/`NewCoeffs` 的非空性已由 `nonempty_discCoeffs`/`nonempty_newCoeffs` 给出。
4. G1（离散解存在唯一性）：径向格式一般 `Mr` 的存在唯一性已证
   （`RadialExistence.lean`），且 `NumericalSolution` 的非空性已等价归约到
   耦合 T/Ca/W 解存在性（`nonempty_numericalSolution_iff_coupled`）。
   W 单步有限维线性算子已构造并证明在 `a j>0`、`K j≥0` 下对任意右端
   唯一可解（`WExistence.lean`、`WStep_existsUnique_solution`）。
   T/Ca 单步有限维算子也已在显式严格对角正性与网格 Peclet 条件下证明
   齐次最大值原理、核为零、满射及仿射单步唯一可解
   （`TCaExistence.lean`，`TStep_affine_existsUnique`、
   `CaStep_affine_existsUnique`）。这些额外充分条件尚未从 (H1)–(H3) 推出；
   `CoupledExistence.lean` 已完成逐行识别、`tNext/caNext/wNext` 递推，并在
   显式 `CoupledStepConditions` 下证明 `CoupledScheme` 存在与节点范围唯一性
   （`coupledScheme_exists_and_unique_of_conditions`）以及
   `Nonempty NumericalSolution`（`nonempty_numericalSolution_of_conditions`）。
   `G1Uniform.lean` 将逐层条件归约到 `CoupledUniformBounds`（一致系数界与
   网格 `B_T dx/2≤K_min`、`B_C dx≤D_min`），并用显式阈值
   `dt*sigmaMax<c_min`（`λ∂_TΓ_ce≤sigmaMax`）替代论文外的符号假设
   `λ∂_TΓ_ce≤0`。**范围更正（round 311）**：上述 G1 针对源项冻结的
   `CoupledScheme`，而主端点假设的是新层线性化的 `CoupledSchemeNew`；
   `G1NewBridge.lean` 在 `kappa=0,dTGam=H=0` 与边界 `D_half=D_node≠0` 下，
   通过构造 `frozenOldCoeffs`（令 `Gam0=Gam`、`GamS=-(1-eps)beta`）
   证明退化的冻结特例等价并转移存在唯一性（不再要求原 `co` 预先满足
   这些等式）。
   `G1Nonvacuous.lean` 给出 `M=N=1` 的显式非空见证，证明条件 G1 假设一致；
   `G1Sampled.lean` 在 `SampledG2` 接口上收集剩余上界并推出旧格式条件
   存在唯一性与 `NumericalSolution` 非空；`G1NewTriangular.lean` 进一步
   在 `kappa=0,H=0`、边界匹配下**允许任意 `dTGam`** 并构造出
   `CoupledSchemeNew` 的一个解（三角存在性，尚未证唯一性），并有
   `G1NewTriangularWitness.lean` 的非零 `dTGam` 具体见证；一般
   `CoupledSchemeNew` 的 G1
   仍开放。剩余：从 (H1)–(H3)/`Δt_sol`
   推出上述充分条件；
   G4 的 Taylor 一致性机器已在 `FVM.Consistency`（`time_taylor_data` 等），
   缺的是实例化到 `FVMNew` 残差界与完整连续解连接。
5. 最终 H1 范数/步长装配。
6. 主端点的 `M=1` 分支已补：`Theorem1OneLe.lean` /
   `theorem1_endpoint_of_eq_one`（89 binders，`KCa=KW=KD=0`），并有
   `theorem1_endpoint_of_eq_one_D2_ne_zero`（89 binders，`D2≠0`）；
   另有 `SampledG2` 接口上的 `theorem1_endpoint_of_eq_one_sampledG2`
   （79 binders），及其 `D2≠0` 版本
   `theorem1_endpoint_of_sampledG2_D2_ne_zero`（85 binders），以及
   `M=1` 的 `D2≠0` 版 `theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero`
   （79 binders）；
   `D2=0` 分支仍开放。`D2ZeroM1.lean` 已证该分支在 `M=1` 时的必要条件：
   三个精确时间差的 `l2sq` 均为零，从而逐点时间差为零；
   `D2ZeroTimeIndependent.lean` 进一步在共享精确数组下证明
   `Tex/Caex/Wex` 真正时间独立（`M=1` 与 `2≤M` 两版）。

## 5. 结论与建议

当前的条件性核心验证是稳固的（1106 定理，0 sorry，0 自定义 axiom，所有
alias 仅标准三公理）。后续真正推进定理 1 端到端，应以构造 `SampledG2Family`
的真实实例（连续解→采样→`hfam`/`co`）和补齐 H1–H3 解析界为主；继续向结构里
塞字段只改变显式 binder 计数，不改变数学缺口。

最近一次同步：见 repository HEAD（本地与 GitHub `origin/main` 一致）。
