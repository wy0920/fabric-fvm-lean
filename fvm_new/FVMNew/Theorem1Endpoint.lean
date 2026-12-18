import FVMNew.Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36
import FVMNew.Theorem1TwoLe
import FVMNew.Theorem1TwoLeD2ne
import FVMNew.Theorem1OneLe
import FVMNew.Theorem1OneLeD2ne
import FVMNew.Theorem1OneSampledG2
import FVMNew.Theorem1SampledG2D2ne
import FVMNew.Theorem1OneSampledG2D2ne
import FVMNew.Theorem1Red36D2ne
import FVMNew.Theorem1SampledG2
import FVMNew.Theorem1SampledG2Family
import FVMNew.Theorem1SampledG2FamilyD2ne

/-!
# Theorem 1 endpoint

Stable short name for the most reduced Theorem-1 wrapper.  The full statement
and its assumptions are those of
`theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red36`
in `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36.lean`.
-/

namespace FVMNew

alias theorem1_endpoint :=
  theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red36

/-- Conditional `M ≥ 2` endpoint: removes `hKCa,hKW,hKD` (93 binders). -/
alias theorem1_endpoint_of_two_le :=
  theorem1_of_exactFamily_red36_of_two_le

/-- Conditional `M ≥ 2` and `D2 ≠ 0` endpoint: replaces `hD2pos` by nonvanishing (93 binders). -/
alias theorem1_endpoint_of_two_le_D2_ne_zero :=
  theorem1_of_exactFamily_red36_of_two_le_D2_ne_zero

/-- Conditional `M = 1` endpoint: removes `hKCa,hKW,hKD` and the four
vacuous `Ico 1 M` bounds (89 binders). -/
alias theorem1_endpoint_of_eq_one :=
  theorem1_of_exactFamily_red36_of_eq_one

/-- Conditional `M = 1` endpoint with `hD2pos` replaced by `D2 ≠ 0`
(89 binders). -/
alias theorem1_endpoint_of_eq_one_D2_ne_zero :=
  theorem1_of_exactFamily_red36_of_eq_one_D2_ne_zero

/-- Conditional `M = 1` endpoint on the `SampledG2` interface
(79 binders). -/
alias theorem1_endpoint_of_eq_one_sampledG2 :=
  theorem1_of_exactFamily_red36_sampledG2_of_eq_one

/-- `SampledG2` endpoint with `hD2pos` replaced by `D2 ≠ 0` (85 binders). -/
alias theorem1_endpoint_of_sampledG2_D2_ne_zero :=
  theorem1_of_exactFamily_red36_sampledG2_D2_ne_zero

/-- `M=1` `SampledG2` endpoint with `hD2pos` replaced by `D2 ≠ 0`
(79 binders). -/
alias theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero :=
  theorem1_of_exactFamily_red36_sampledG2_of_eq_one_D2_ne_zero

/-- Main-endpoint variant: replaces `hD2pos : 0 < D2` by `hD2ne : D2 ≠ 0` (96 binders). -/
alias theorem1_endpoint_D2_ne_zero :=
  theorem1_of_exactFamily_red36_D2_ne_zero

/-- Conditional sampled-G2 endpoint: removes `hCvT, hepslowT, hWepsT, hδW1, hwW`
from the 96-binder endpoint in exchange for one `SampledG2` interface binder. -/
alias theorem1_endpoint_of_sampledG2 :=
  theorem1_of_exactFamily_red36_sampledG2

/-- Conditional sampled exact-family endpoint: 79 explicit binders. -/
alias theorem1_endpoint_of_sampledG2Family :=
  theorem1_of_exactFamily_red36_sampledG2Family

/-- Conditional sampled exact-family endpoint with `hD2pos` replaced by `D2 ≠ 0`. -/
alias theorem1_endpoint_of_sampledG2Family_D2_ne_zero :=
  theorem1_of_exactFamily_red36_sampledG2Family_D2_ne_zero

end FVMNew
