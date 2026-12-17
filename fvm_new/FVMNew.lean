import FVM.Discrete.SBPRadial
import FVMNew.Section2
import FVMNew.StaticCond
import FVMNew.Flux
import FVMNew.Monotone
import FVMNew.Monotone2
import FVMNew.Kappa
import FVMNew.KappaBounds
import FVMNew.Condensation
import FVMNew.Thermo
import FVMNew.Model
import FVMNew.MuCoeff
import FVMNew.Assembly
import FVMNew.MassConservation
import FVMNew.Notation
import FVMNew.PhiUpper
import FVMNew.BasicDefs
import FVMNew.SobolevDisc
import FVMNew.ZeroInitAbsorb
import FVMNew.C2Diff
import FVMNew.Model
import FVMNew.ModelAndScheme
import FVMNew.Apriori
import FVMNew.SBP
import FVMNew.EpsLedger
import FVMNew.MainConst
import FVMNew.GronwallClosure
import FVMNew.WeightedCS
import FVMNew.Lemma3Flux
import FVMNew.RadialEnergy
import FVMNew.RadialEnergyIneq
import FVMNew.TanBound
import FVMNew.UniqueSol
import FVMNew.J1Young
import FVMNew.MainAssembly
import FVMNew.GronwallFinal
import FVMNew.J2Telescope
import FVMNew.J234Patterns
import FVMNew.J3Pattern
import FVMNew.J3Convection
import FVMNew.J4Coeff
import FVMNew.J5Gamma
import FVMNew.J5Storage
import FVMNew.J7TimeSum
import FVMNew.H3SBP
import FVMNew.H3Endpoint
import FVMNew.H3BTerm
import FVMNew.J6Endpoint
import FVMNew.SobolevInterp
import FVMNew.TwoPoint
import FVMNew.CSTelescope
import FVMNew.SobolevFull
import FVMNew.H3Neumann
import FVMNew.H3Dtw
import FVMNew.H3Sum
import FVMNew.J6Combine
import FVMNew.J1Merge
import FVMNew.J2Merge
import FVMNew.J5V2
import FVMNew.Errata
import FVMNew.CouplingV2
import FVMNew.BV2
import FVMNew.B2Lag
import FVMNew.V2Assembly
import FVMNew.MainTheorem
import FVMNew.MainTheoremScheme
import FVMNew.ErrorEq
import FVMNew.ErrorEq2
import FVMNew.ErrorEq3
import FVMNew.ErrorEq4
import FVMNew.PerStepFromSum
import FVMNew.EnergyAssembly
import FVMNew.PreAbsorbGlue
import FVMNew.H2Grid
import FVMNew.H2Absorb
import FVMNew.H2E0
import FVMNew.PreAbsorbInit
import FVMNew.EnergyIdentity
import FVMNew.DiffSBP
import FVMNew.TestedEqW
import FVMNew.EnergyStepW
import FVMNew.EnergyStepW2
import FVMNew.DiffStep
import FVMNew.EnergyStepGeneric
import FVMNew.EnergyStepInst
import FVMNew.EnergyStepBdry
import FVMNew.EnergyStepBdry2
import FVMNew.LedgerCombine
import FVMNew.SourceSplit
import FVMNew.TestedEqDt
import FVMNew.TestedEqDtBdry
import FVMNew.GradTime
import FVMNew.BdryStepDt
import FVMNew.LxOp
import FVMNew.JDefs
import FVMNew.MasterLHS
import FVMNew.MasterRows
import FVMNew.JInst
import FVMNew.DissipationLink
import FVMNew.Theorem1Closure
import FVMNew.EnergyTelescope
import FVMNew.RawMasterAssembly
import FVMNew.Theorem1FromBudget
import FVMNew.Theorem1FromBudgetJ5Rest
import FVMNew.Theorem1FromBudgetJ5Lag
import FVMNew.J2LedgerBounds
import FVMNew.J5RestBudget
import FVMNew.J5Lag
import FVMNew.J5LagBudget
import FVMNew.GammaSLag
import FVMNew.NoDcorrBudget
import FVMNew.TimeSumLedger
import FVMNew.AvgBound
import FVMNew.J2Main
import FVMNew.J2Bound
import FVMNew.J2Shape
import FVMNew.HEngAlign
import FVMNew.HEngStep
import FVMNew.Lemma21
import FVMNew.Lemma21Interior
import FVMNew.Lemma22_23
import FVMNew.Lemma31_41
import FVMNew.Lemma41

/-!
# 新版格式形式化（Section 2–3）

基础层（`Grid`、`dxDiff`、`divX`、`radLap`、`ipR`、SBP 等）位于本包的 `FVM` 库中；
新格式的全部新增内容在 `FVMNew` 命名空间下。

* `FVMNew.Section2`：Module B（径向权重 B.1/B.2）、C.1/C.2（非保守等价与对流模板）、
  Lemma 2.3(2)（带表面项的径向 SBP）、F.1（耦合块对称化与半正定）；
* `FVMNew.StaticCond`：Module D（`A_r` 三对角矩阵、M-矩阵可逆性）。
-/

namespace FVMNew

end FVMNew
