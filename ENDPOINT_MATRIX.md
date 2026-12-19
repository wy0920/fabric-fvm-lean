# Theorem 1 endpoint matrix (updated at goal round 17 / repository round 323)

> 2026-12-19 cleanup: the historical `Red1`-`Red34` iterations were removed
> and the base module `Red35` was renamed to `Theorem1WeightedBase.lean`.
> The final conditional endpoint file `...VarRed36.lean` and all alias names
> remain unchanged.  This matrix is a conditional-interface inventory, not a
> claim of an unconditional end-to-end proof of the manuscript's Theorem 1.

All counts use the Unicode-aware `scripts/audit_binder_count.ps1` and are
checked by `scripts/verify_endpoints.ps1`.

| endpoint alias | file | explicit binders | status |
|---|---|---:|---|
| `theorem1_endpoint` (main) | `Theorem1Endpoint.lean` → `Red36` | 96 | proved |
| `theorem1_endpoint_of_two_le` | `Theorem1TwoLe.lean` | 93 | conditional `2 ≤ M` |
| `theorem1_endpoint_of_two_le_D2_ne_zero` | `Theorem1TwoLeD2ne.lean` | 93 | conditional `2 ≤ M`, `D2 ≠ 0` |
| `theorem1_endpoint_of_eq_one` | `Theorem1OneLe.lean` | 89 | conditional `M = 1`; `KCa=KW=KD=0`, four vacuous `Ico 1 M` bounds removed |
| `theorem1_endpoint_of_eq_one_D2_ne_zero` | `Theorem1OneLeD2ne.lean` | 89 | conditional `M = 1`, replaces `hD2pos` by `D2 ≠ 0` |
| `theorem1_endpoint_of_eq_one_sampledG2` | `Theorem1OneSampledG2.lean` | 79 | conditional `M = 1` on `SampledG2` |
| `theorem1_endpoint_of_sampledG2_D2_ne_zero` | `Theorem1SampledG2D2ne.lean` | 85 | `SampledG2`, replaces `hD2pos` by `D2 ≠ 0` |
| `theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero` | `Theorem1OneSampledG2D2ne.lean` | 79 | `M=1`, `SampledG2`, `D2 ≠ 0` |
| `theorem1_endpoint_D2_ne_zero` | `Theorem1Red36D2ne.lean` | 96 | main replaced `hD2pos` by `D2 ≠ 0` |
| `theorem1_endpoint_of_sampledG2` | `Theorem1SampledG2.lean` | 85 | conditional on `SampledG2` (22 fields) |
| `theorem1_endpoint_of_sampledG2Family` | `Theorem1SampledG2Family.lean` | 75 | conditional on `SampledG2Family` (11 own fields) + `2 ≤ M` |
| `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` | `Theorem1SampledG2FamilyD2ne.lean` | 74 | same family interface, `D2 ≠ 0` field |
| `theorem1_endpoint_of_sampledG2Core` | `Theorem1SampledG2Core.lean` | 75 | six-field `SampledG2Core`; `hfam` constructed |
| `theorem1_endpoint_of_sampledG2Core_D2_ne_zero` | `Theorem1SampledG2CoreD2ne.lean` | 74 | six-field `SampledG2Core`, `D2 ≠ 0` field |

### `SampledG2Core` (SampledG2Core.lean, 6 fields)

`toG2 : SampledG2`, `hM2 : 2 ≤ M`, `hD2nz : D2 ≠ 0`, and
`hc1,hc2,hc3 : 0 ≤ c1,c2,c3`.  The `hfam`, common arrays and the
identifications `hTex,hCaex,hWex,hfamCv,hfamEps` are no longer fields:
`SampledG2Core.family` chooses a `SampledG2Family` using
`SampledG2Family.exists_of_sampledG2` (and `exists_exactInteriorData`).
The two core endpoints therefore keep 75 / 74 explicit binders while
removing six structure fields relative to `SampledG2Family`.

**Caveat:** `SampledG2Core.family` picks a canonical family (`CvE := sampledCv`,
`epsE := sampledEps`, all other exact coefficient arrays `0`, residuals
defined by `ExactExistence`).  Hence the remaining binder types mention this
canonical `hfam`; the core endpoints are a different (smaller-interface)
conditional statement, not a direct logical weakening of the arbitrary-`hfam`
family endpoint.

## Structured conditional interfaces

### `SampledG2` (BridgeG2.lean, 22 fields)

Bundles:

* `hlN`-independent grid data: `R`, `Wtot`, `Wtilde`, `H2`, `hdx`, `hdt`, `hM`;
* sampling identifications `co.Cv = sampledCv`, `co.eps = sampledEps`,
  `co.Dw = sampledDw`, `co.epsH = sampledEps`, `co.u = sampledU`;
* constant alignments `CminT = h2.Cmin`, `epsMinT = FVM.epsMin p R`,
  `vW = h2.LDw * h2.LW`, `AmaxT = eps0*u_max*Cva`, `AmaxC = eps0*u_max`;
* range/time/space conditions for the sampled coefficients.

It discharges the nine explicit E binders
`hCvT, hepslowT, hWepsT, hδW1, hwW, hCminT, hepsMinT, hAT3, hAC3`
plus `hdx, hdt, hM` (shown by `SampledG2.CvT/epsLowT/epsUpperT/δW1/WW/AT3/AC3`).

### `SampledG2Family` (BridgeG2Family.lean, 11 own fields + nested `SampledG2`)

Adds `toG2`, `hM2 : 2 ≤ M`, `hfam : ∀ k, ExactInteriorData …`,
`hTex/hCaex/hWex`, the `hfam.CvE/epsE` sampling identifications, and
`hc1,hc2,hc3 : 0 ≤ c1,c2,c3`.

It discharges additionally `hfam`, `hTex,hCaex,hWex,hCv5,heps2b,hrho5`
and (via `hM2`) `hKCa,hKW,hKD`.

### `SampledG2Family` with `D2` parameter (12 own fields)

The D2≠0 version also carries `D2` and `hD2nz : D2 ≠ 0`, replacing the
explicit `hD2ne` binder.  In the negative branch the record update
`{hG2F with hD2nz := …}` gives the `-D2` instance.

## Honesty note

The reductions from 96 to 85 / 75 / 74 are **explicit-binder counts under
structured conditional interfaces**; the structures carry many fields and
so this is not a net reduction of unrolled mathematical assumptions.  The
main unconditional-interface endpoint remains the 96-binder `red36`
endpoint.  Full end-to-end Theorem 1 still requires constructing the
sampled exact family and proving the remaining analytic inputs (H1–H3
bridge), plus the `D2 = 0` degenerate branch (the `M = 1` branch is
closed by `theorem1_endpoint_of_eq_one`).

## Latest branch findings (rounds 63–71)

`D2ZeroBranch.lean` proves the `D2 = 0` necessary-condition package
`D2_zero_necessary_conditions`: for `2 ≤ M`, `D2 = 0`, `hD2b` for all layers,
`hdKe6,hdD6,hdDw6` and `c1,c2,c3 ≠ 0`, the exact and discrete coefficients
agree on `range M` and all exact time differences `dtDiff … k j` vanish for
`j ≤ M` at every layer.  `M1Branch.lean` records `Ico 1 1 = ∅`,
`M1_hD2b_reduce` (the `Ksum` term vanishes at `M = 1`), and the vacuity of
the `Ico 1 M` bounds there.  Round 316 closes the `M=1` endpoint branch
via `Theorem1OneLe.lean` (89 binders); the `D2=0` branch remains open.
Round 318 adds `D2ZeroM1.lean`: at `M=1,D2=0` and `c1,c2,c3≠0`, all
exact time differences vanish (`l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1`,
`dtDiff_eq_zero_all_of_hD2b_D2_zero_M1`), a necessary condition only.
Round 319 adds `D2ZeroTimeIndependent.lean`: vanishing `dtDiff` yields
time independence of the common `Tex/Caex/Wex` arrays for both `M=1`
and `2≤M`; still a necessary condition, not the `D2=0` endpoint.
Round 320 adds the `79`-binder `SampledG2` version of the `M=1` endpoint.
Round 321 adds its `D2≠0` companion `Theorem1SampledG2D2ne.lean` (85
binders).
Round 322 adds the `79`-binder `M=1`, `SampledG2`, `D2≠0` companion.
