# `theorem1_endpoint`: remaining hypothesis inventory

See also [PAPER_ASSUMPTION_AUDIT.md](PAPER_ASSUMPTION_AUDIT.md) for the
comparison against (H1)–(H3) in `JSC261208_NEW.tex` and the
provenance/priority classification of all 96 binders.

**Counting correction (round 28):** earlier counts in this document used an
ASCII-only regex and omitted eight Unicode-named hypotheses
`hΔt,hδT1,hδC1,hδW1,hδbT01,hδbTM1,hδbC01,hδbCM1`; add 8 to all earlier
binder counts.  The current actual count is 96.

At round 146 the most reduced Theorem-1 endpoint is

```lean
FVMNew.theorem1_endpoint
```

defined in `fvm_new/FVMNew/Theorem1Endpoint.lean` as an alias for

```lean
FVMNew.theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red36
```

in `fvm_new/FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36.lean`.

There is also a conditional `M ≥ 2` endpoint,

```lean
FVMNew.theorem1_endpoint_of_two_le
```

in `fvm_new/FVMNew/Theorem1TwoLe.lean` (93 binders).  It replaces `hM : 1 ≤ M`
by `hM2 : 2 ≤ M` and derives `hKCa,hKW,hKD` from `hDivD3,hDivW3,hdD4`
evaluated at `j = 1 ∈ Finset.Ico 1 M`.  The main endpoint remains the
96-binder `red36` endpoint because the `M = 1` branch is still open.

Also in `Theorem1TwoLeD2ne.lean`:

```lean
FVMNew.theorem1_endpoint_of_two_le_D2_ne_zero
```

(93 binders) replaces `hD2pos : 0 < D2` by `hD2ne : D2 ≠ 0`.
For `D2 > 0` it invokes the previous conditional endpoint; for `D2 < 0`
it calls it with `CD := -CD, D2 := -D2` (the `hD2b` product and the
`hCM2 * D2` factor of the conclusion are sign-invariant).

Finally, `Theorem1Red36D2ne.lean` provides the same replacement at the
96-binder level:

```lean
FVMNew.theorem1_endpoint_D2_ne_zero
```

This is the `red36` endpoint with `hD2pos : 0 < D2` replaced by
`hD2ne : D2 ≠ 0` (still 96 binders; strictly weaker assumption).

There is also a conditional sampled-G2 endpoint (round 46):

```lean
FVMNew.theorem1_endpoint_of_sampledG2
```

with **85 explicit binders**: it removes `hCvT, hepslowT, hWepsT, hδW1, hwW`
(since round 47 also `hCminT, hepsMinT`, derived from the `SampledG2`
fields `CminT = h2.Cmin` and `epsMinT = FVM.epsMin p R`; since round 48 also
`hAT3, hAC3`, derived from `co.epsH = sampledEps`, `co.u = sampledU` and the
`AmaxT/AmaxC` identifications; since round 49 also `hdx, hdt`, read from the
new `SampledG2` fields; since round 50 also `hM`, read from `hG2.hM`) in
exchange for one `SampledG2` structure binder (`BridgeG2.lean`).  The
structure has 22 fields (round 51 derives `hx0` from `hdx` as a lemma, so
`hx0` is no longer a field)
(sampling identifications of `co.Cv/eps/Dw` with
`sampledCv/sampledEps/sampledDw`, the matching lower-bound constants, and
range/time/space/membership side conditions).  This is a structured
conditional endpoint; the main unconditional interface remains `red36` with
96 binders.

Round 53 adds the stronger conditional endpoint

```lean
FVMNew.theorem1_endpoint_of_sampledG2Family
```

with **75 explicit binders**: it removes `hTex, hCaex, hWex, hCv5, heps2b,
hrho5` and (round 54) also `hfam`, which is now a field of the
`SampledG2Family` structure.  The structure (`BridgeG2Family.lean`, 10 fields
on top of the nested `SampledG2`; round 55 adds `hM2 : 2 ≤ M`, so 11 fields)
supplies the exact family, the common-exact
array equalities, the sampling identifications of `hfam.CvE/epsE`, and
`hc1,hc2,hc3 : 0 ≤ c1,c2,c3`; from these `hCv5, heps2b, hrho5` follow by
zero-difference.  Round 55 also deletes `hKCa,hKW,hKD`, derived from `hM2`
and `hDivD3,hDivW3,hdD4` at `1 ∈ Ico 1 M`.  As before this is a structured
conditional endpoint, not a net unrolled-assumption reduction.

Round 56 adds

```lean
FVMNew.theorem1_endpoint_of_sampledG2Family_D2_ne_zero
```

(**74 binders** since round 57): `D2` is a parameter of `SampledG2Family`
with field `hD2nz : D2 ≠ 0`, so the explicit `hD2ne` binder is gone.  The
proof uses the same `D2 > 0 / D2 < 0` sign-flip branch, calling the family
endpoint with `CD := -CD, D2 := -D2` and `{hG2F with hD2nz := …}` in the
negative case.

The theorem statement has **96 explicit hypothesis binders** (counted by the
`(h… :` patterns in the signature).  All of the paper's *proof-level* estimate
hypotheses have been eliminated from this endpoint:

* `hC` — supplied by `hC_of_all_slots`, which instantiates all seven `Cᵢ` slots
  (`C1expr..C5expr`, `C6seq`, `C7seq`) and their slot bounds.
* `h1–h7` — derived from `h1_of_J1_le_est`, `h2_of_J2_le_j2form`,
  `h3_of_J3_le_ledger`, `h4_of_J4_le_ledger`, `h5_of_J5_le_est_assembled`,
  `h6_of_J6_le_ledger_C6seq`, `h7_of_J7_le_const_l_te`.
* `hJ2` — derived from `hJ2eq : J2RHS = J2RHSOf` and `h2` above.
* `hH2` — derived from `hH2_of_perLayer`.
* `hTseq` — derived from `hTseq_of_coeff_bounds_rad`.
* `hvar` — derived from `hvar_of_coeff_time_bounds`.
* `hT2le` — since `red24` `T2` is inlined as the `Tseq ...` expression;
  `hT2pw`, `hT2k_nn` and `hT2nn` are local, and `hT2le` follows via
  `hT2le_of_pointwise_le`.
* `hAT2,hAC2,hAW2` — derived from `hwT,hwC,hwW` (positive slot weights) and
  `hdx` in `red9`; `hgradT,hgradC,hgradW` — derived from the same weight
  bounds by unfolding `gradT/gradC/gradW` in `red10`; `heps1` — from
  `heps6` in `red11`.  In `red12`, `Rf` is replaced by `p.Rf`
  (`hRf` from `p.hRf`), `eps0T` by `p.eps0` (`heps0T` from `p.heps0_lt_one`),
  and `hrhoT` from `p.hrho.le`.  In `red13`, `cTv,cCv,cWv` are set to `1`;
  `hcTv0,hcCv0,hcWv0` become trivial (`0<1`) and `hlT1,hlC1,hlW1` follow from
  `hwT,hwC,hwW` after unfolding `coeffT/coeffC/coeffW`.  In `red14`,
  `hM0pos` is derived from `hCsum_nn`, `hCEdef/hCCE_nonneg`, `hKeq`,
  `hKmax0`, and `hc0` (which give `K > 0`); in `red15`, `hbnd` and `hbnd0`
  are derived by unfolding `Bnd` and using `hmuTminT,hmuTlowT,hmuCminT,
  hmuClowT` plus the strict positivity of `Rt0,RtM,Rd0,RdM` from `Params`;
  in `red16`, `hEnn` is derived from `hEdef`, `E0 = l2sq e + l2sq xi +
  l2sq ze + etaSq`, `l2sq_nonneg`, and `hEtaSqN`; in `red17`, `hHnn` is
  derived from general `grad*`/`Bnd` nonnegativity (`Hbdy = Hgrad + Bnd`,
  `Hglob_zero`, `Hglob_succ`).  In `red18`, `hY0` is derived from
  `h2layer 0`, which forces `E 0 ≤ 0` and hence `E 0 = 0`; then
  `l2sq_zero_of_eq_zero` gives `sub2 Tex T 0 = sub2 Caex Ca 0 =
  sub2 Wex W 0 = 0`, hence `Hgrad 0 0 = Bnd 0 0 = 0`, `Hglob 0 = 0`,
  and finally `Hglob 0 + E 0 = 0`.  In `red19`, `K` is replaced by the
  explicit expression `Kmax * 16 * (1/2 + CE')^2 / c0`, so `hKeq` becomes
  reflexive and is removed.  In `red20`, `Cvar` is replaced by its explicit
  formula `vT + vC + vW + vbT0/cBT0 + vbTM/cBTM + vbC0/cBC0 + vbCM/cBCM`,
  so `hCvareq` becomes reflexive and is removed.  In `red21`, the energy
  sequence `E` is replaced by the definitional abbreviation
  `Eseq M dx Tex T Caex Ca Wex W etaSq`; `hEdef` is removed.  In `red22`,
  `C1..C7` are replaced by their defining lambda expressions (using the
  `C1expr..C7seq` definitions), removing `hC1def..hC7def`.  In `red23`,
  `CE',Csum',M2'` are replaced by their explicit `hCCE/hCCsum/hCM2`
  expressions, removing `hCEdef,hCSdef,hM2def`.  In `red24`, `T2` is
  replaced by its `Tseq` expression and `hT2eq` is removed.  In `red25`,
  `radLHS` is replaced by `fun k => 2/Rf^2 * dtEtaSq k`, and `hradT` is
  removed.  In `red26`, `GamEx,dTGamEx,HEx,GamSExact` are replaced by
  their `hfam`-field expressions and `hGam,hdTGam,hHE,hGS` are removed.
  In `red27`, `R1,R2,R3` are replaced by `fun k => (hfam k).R1` etc., removing
  `hR1,hR2,hR3`.  In `red28`, `CvEx,epsEx,rhosEx,dTEx,dCaEx,dWEx` are
  replaced by `hfam`/`dtDiff` expressions, removing `hCvE,hepsE,hrhosEx,
  hdTEx,hdCaEx,hdWEx`.  In `red29`, `J2RHS` is replaced by its `J2RHSOf ...`
  expression and `hJ2eq` is removed.  In `red30`, `J4,J6,J7` are replaced
  by their `FVMNew.J4/J6/J7` expressions and `hJ4,hJ6,hJ7` are removed.  In
  `red31`, `heps6` is derived from `heps32` and `hc01`
  (`eps ≤ c0/32 ≤ 1/32 ≤ 1/6`) and removed.  In `red32`, the seven
  nonnegativity hypotheses `hvT,hvC,hvW,hvbT0,hvbTM,hvbC0,hvbCM` are
  derived from the corresponding `hδ*1` variation bounds evaluated at
  `k=0,i=0`.  In `red33`, `hc1,hc2,hc3` are derived from `hCv5,heps2b,hrho5`
  at `(0,0)` using `0 ≤ |…|`.  In `red34`, `A,B` are replaced inside the
  `h5` call by `max A 0, max B 0`, deriving `hA0,hB0` and weakening
  `hAC,hBC` accordingly; the conclusion is independent of `A,B`.  In
  `red35`, `hc0 : 0 < c0` is derived from `heps` and `heps32`
  (`0 < eps ≤ c0/32`).  In `red36`, `hCb` is eliminated: for `S²+D² ≠ 0`
  it follows from `hRb21 0` and square nonnegativity; in the complementary
  branch `C1const` is independent of `Cb` and the theorem is instantiated
  with `Cb := 0`.
* also eliminated as derivable/nonnegative: `hM2'`, `hCsum'`, `hD2`, `hTe`,
  `hCvar`, `hH0`, `hCG`, `hK`, `hT1nn`, `hc7`, `hCD`, and many slot
  nonnegativity hypotheses (`hST,hSC,hSW,hSB0,hSBM,hSa_nn,hSw_nn`,
  `hAmaxT,hAmaxC,hKA,hKB,hcTm,hcC,hcT,hK1s..hK5s`).

## What remains (96 binders)

The remaining binders are *inputs* rather than theorem-level estimates.  In
broad groups they are:

1. **Exact data family / scheme / compatibility**:
   `hfam` (`∀k, ExactInteriorData …`), `hs` (`CoupledSchemeNew …`), `hlN`,
   the compatibility equalities `hTex,hCaex,hWex`, and the J7
   bound
   `hJ7b`.
2. **Basic positivity/smallness/radius data**: `hrad,hdx,hdt,hM,hc01,hΔt,heps,`
   `heps32,hTe_succ,hsmall,hD2pos,hCnn,hEc`.
3. **h3/h4/h6/h1/h5 coefficient inputs**:
   `hAT3,hAC3,hDivD3,hDivW3`; `hdA4,hdB4,hdD4,hdDw4`; `hEta6,hdKe6,hdD6,`
   `hdDw6,hdD06,hdDM6`;
   `hAC,hBC,hCG1,hCGt,hEtaSqN,hG5,hlam5,hCv5,`
   `heps2b,hrho5,hR1b,hR2b,hR3b,hD2b`;
   `hqeq1,htR1,hq21,hRb21,hGerr1`;
   `hcap2`.
4. **hTseq coefficient bounds**: `hCminT,hmuTminT,hepsMinT,hmuCminT,`
   `hc0cmacT,hCvT,hmuTlowT,hepslowT,hmuClowT,hWepsT`.
5. **hvar coefficient-variation bounds**: `hδT1,hδC1,hδW1,hδbT01,hδbTM1,`
   `hδbC01,hδbCM1,hcBT0,hcBTM,hcBC0,hcBCM,hlbT01,`
   `hlbTM1,hlbC01,hlbCM1`.
6. **Slot / model bounds**: `hKCa,hKW,hKD,hmuT,hmu,hwT,hwC,hwW,`
   `hslopeT,hslopeC,hslopeW,hb0,hbM,hSa,hSw`.
7. **Slot-definition equalities**: `hKmax0,h2layer`.

(The list above is a grouping of the exact signature, not a replacement for
reading the theorem statement; the binder count was extracted at round 144.)

## Status

No `sorry`, no custom `axiom`, `lake build` succeeds (18606 jobs at round 146;
699 `theorem`s).  `#print axioms FVMNew.theorem1_endpoint` depends only on
`[propext, Classical.choice, Quot.sound]` (checked at round 145).

No Lean proof failure or disagreement with the paper has been encountered.
