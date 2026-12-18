# Paper ↔ `theorem1_endpoint` assumption audit

Audited against `C:\Users\Administrator\Downloads\JSC261208_NEW.tex`
(1254 lines; line references below are to that file) at round 145–146.

**Counting correction (round 28):** earlier counts in this document were
produced by an ASCII-only regex and omitted eight Unicode-named hypotheses
`hΔt, hδT1, hδC1, hδW1, hδbT01, hδbTM1, hδbC01, hδbCM1`.  The current
actual binder count is **96**; historical round counts in this file are
ASCII-only figures and should be read with **+8**.  Counts from now on are
checked with the Unicode-aware helper
`scripts/audit_binder_count.ps1 <wrapper-file>`.

## 1. What the paper actually assumes

The paper has exactly one block of explicit analytic assumptions:

- **(H1)** (line 400): the continuous problem has a unique smooth solution
  \(T,C_a,\tilde W\in C^{4,3}\), with the radial regularities listed there,
  plus positive lower/upper bounds for \(T,C_a,\tilde W,C_f\) (and
  \(\tilde W_{\max}<\rho_w\varepsilon_0/(\rho(1-\varepsilon_0))\)).
- **(H2)** (lines 406–423): the positive safety margins \(\delta,\delta_f\)
  and windows \(\Omega_T,\Omega_{C_a},\Omega_{\tilde W},\Omega_{C_f}\);
  \(0<\lambda_{\min}\le\lambda\le\lambda_{\max}\),
  \(K_x/\mu,D_a,\tau,d_f>0\); \(C_v,K_e,D_w\) regularity; and the
  positivity/boundedness intervals for \(\varepsilon,\rho_s,C_v,K_e,D,D_w\).
- **(H3)** (line 425): \(\Gamma_{ce}\in C^2\) with
  \(H=\partial_{C_a}\Gamma_{ce}>0\); \(g\in C^3\); the bounds
  \(0<\alpha_{C_a,\min}\le\alpha_{C_a}\le\alpha_{C_a,\max}\) and
  \(0<\alpha_{T,\min}\le\alpha_T\le\alpha_{T,\max}\), hence the
  corresponding bounds for \(\mu_T=\alpha_T/(\lambda(1-\varepsilon))\)
  and \(\mu_C=\alpha_{C_a}/(1-\varepsilon)\).

In addition the theorem is stated for exact/discrete solutions:

- Theorem 1, line 450: "let \((T,C_a,\tilde W,C_f')\) solve the continuous
  equations, and let \((T_j^k,\dots)\) solve the discrete equations";
- Theorem 1, lines 451–459: the final step-size condition
  \(\Delta x\le\min\{L/2,1,\kappa^{2/3}\}\),
  \(\Delta t\le\min\{\Delta t_0,\kappa\Delta x^{1/2}\}\),
  \(\Delta r^2\le\min\{R_f^2/4,\delta_f/(2c_{\mathrm{avg}}),\kappa\Delta x^{1/2}\}\).
- The constants \(E_0,\Delta t_0,\kappa\) are **conclusions**, not assumptions
  (their definitions are at lines 970–974); \(c_0,\varepsilon,M_0,M_2\),
  \(c_{\mathcal Y},E_*\) are also proof-chosen quantities (lines 929, 948,
  960, 970).
- Taylor constants \(c_4,c_q,c_{\mathrm{avg}},C_{g,2},C_{g,3},\tilde c_m\)
  are stated to be consequences of smoothness (lines 366–390), and the
  truncation bounds `eq:wucha_R1`–`eq:wucha_bdry_dt` are likewise derived
  by Taylor expansion (lines 256–265, 366–390).

The paper's reproducibility paragraph (lines 1245–1249) says the Lean project
verifies the radial identities, Sobolev/radial-tangent lemmas, the per-step
estimates \(J_1\)–\(J_7\), and the Gronwall closure with \(E_*,c_{\mathcal Y},\kappa\),
while "the Taylor remainder bounds and the regularity assumptions (H1)–(H3)
are kept as explicit hypotheses."

## 2. Does `theorem1_endpoint` literally assume H1–H3?

No.  The 96 hypothesis binders of `FVMNew.theorem1_endpoint` do **not**
mention `H1`, `H2`, or `H3`.  One qualification: the older module
`FVM/Model/Assumptions.lean` does define structures `FVM.H1`, `FVM.H2`,
`FVM.H3`, and their package `FVM.Assumptions` (imported transitively via
`FVM.Model.CoupledScheme`), but they are **not used at all** in `FVMNew`:
a project-wide search finds only their declarations and the `h1/h2/h3`
fields of the package.  In `FVMNew` the H1–H3 content is replaced by a long
list of scalar/sequence consequences (coefficient bounds, positivity bounds,
Taylor-type bounds) and by the discretized exact-data structure `hfam`.

So the current endpoint is **not yet** a theorem of the form
"(H1)–(H3) ⇒ Theorem 1".  It is a theorem of the form
"96 explicit hypotheses ⇒ weighted energy estimate".  The main remaining
work is to derive (or choose) those 96 hypotheses from H1–H3 and the exact/
discrete solution premises.

## 3. The 96 binders by provenance (case-sensitive count)

| bucket | count | what it is | action |
|---|---:|---|---|
| A. paper premise / basic discretization setup | 7 | `hfam, hs, hlN, hdx, hdt, hM, hTe_succ` | keep only as long as it genuinely replaces the paper premise; see caveat below |
| B. initial/energy compatibility | 0 | — | `hY0` is discharged in red18 (see below) |
| C. proof-choice constants / smallness conditions | 16 | `hc01, heps, heps32, hΔt, hCG1, hCGt, hAC, hBC, hD2pos, hKmax0, hsmall, hCnn, hEc, hKCa, hKW, hKD` | not paper assumptions; choose/prove existentially or eliminate |
| D. pure bookkeeping / definition equalities | 3 | see §4 | inline/rewrite; no analytic content |
| E. consequences still to derive from H1–H3 and definitions | 70 | see §5 | **main remaining mathematical work** |

`A` caveat:

- `hfam : ∀k, ExactInteriorData …` is a **discretized exact-data carrier**.
  It bundles sampled exact fields, discrete exact equations with residual
  fields `R1,R2,R3`, and coefficient arrays.  It is not literally H1; from
  H1 + Taylor expansion one should construct it.
- `hs : CoupledSchemeNew …` is the formal counterpart of the theorem's
  premise that the discrete solution solves the scheme.
- `hlN,hdx,hdt,hM,hTe_succ` are indexing/mesh/time-horizon conventions, not
  H1–H3 assumptions.  In round 3 `Rf` was identified with `p.Rf` and `hRf`
  derived from `p.hRf` (so it disappeared from the binder list).

## 4. Pure bookkeeping (3)

These only identify different names for the same objects or record Lean's
constructor projections; they have no paper-level analytic content:

```
hTex, hCaex, hWex,
```

They should be discharged by unfolding/choosing the sequence definitions
(`E,C1..C7,CE',Csum',M2'`), not by adding hypotheses to the final theorem.

## 5. Consequences still to derive (70)

Round 2 removed: `hAT2,hAC2,hAW2` (from `hwT,hwC,hwW` and `hdx`, in
`...Red9`), `hgradT,hgradC,hgradW` (from the same weight bounds by unfolding
`gradT/gradC/gradW`, in `...Red10`), and `heps1` (from `heps6`, in
`...Red11`).  Round 3 (red12) additionally identified `Rf := p.Rf`,
`eps0T := p.eps0`, and derived `hRf`, `heps0T`, `hrhoT` from the
`FVM.Params` positivity fields.  Round 4 (red13) set `cTv,cCv,cWv := 1` and
derived `hcTv0,hcCv0,hcWv0` (trivial) and `hlT1,hlC1,hlW1` (from
`hwT,hwC,hwW`).  Round 5/6 (red14) derived `hM0pos` from `hCsum_nn`,
`hCEdef/hCCE_nonneg`, `hKeq`, `hKmax0`, `hc0`.  Round 7 (red15) derived
`hbnd,hbnd0` from `hmuTminT,hmuTlowT,hmuCminT,hmuClowT` and positivity of the
Robin resistances.  Round 8 (red16) derived `hEnn` from `hEdef`,
`E0 = l2sq e + l2sq xi + l2sq ze + etaSq`, `l2sq_nonneg`, and `hEtaSqN`.
Round 9 (red17) derived `hHnn` from general `grad*`/`Bnd` nonnegativity
(`Hbdy = Hgrad + Bnd`, `Hglob_zero`, `Hglob_succ`).  The remaining counts
below are after these removals.  Round 10 (red18) derived `hY0` from
`h2layer 0` (forcing `E 0 = 0`) plus `l2sq_zero_of_eq_zero`,
`Hgrad 0 0 = Bnd 0 0 = 0`, and `Hglob 0 = 0`; thus no separate
initial-energy compatibility hypothesis remains.  Round 11 (red19)
substituted the explicit formula `K := Kmax * 16 * (1/2+CE')^2/c0`, making
`hKeq` reflexive and removing it (and the separate `K` variable).  Round 12
(red20) substituted the explicit `Cvar` formula and removed `hCvareq`.
Round 13 (red21) replaced `E` by the definitional abbreviation `Eseq` and
removed `hEdef`.  Round 14 (red22) replaced `C1..C7` by their defining
lambdas over `C1expr..C7seq` and removed `hC1def..hC7def`.  Round 15
(red23) replaced `CE',Csum',M2'` by `hCCE,hCCsum,hCM2` expressions and
removed `hCEdef,hCSdef,hM2def`.  Round 16 (red24) inlined `T2` as its
`Tseq` expression and removed `hT2eq`.  Round 17 (red25) inlined `radLHS`
as `fun k => 2/Rf^2 * dtEtaSq k` and removed `hradT`.  Round 18 (red26)
inlined `GamEx,dTGamEx,HEx,GamSExact` as `hfam`-field expressions and
removed `hGam,hdTGam,hHE,hGS`.  Round 19 (red27) inlined `R1,R2,R3` as
`hfam`-field expressions and removed `hR1,hR2,hR3`.  Round 20 (red28)
inlined `CvEx,epsEx,rhosEx,dTEx,dCaEx,dWEx` as `hfam`/`dtDiff`
expressions and removed the six corresponding compatibility equalities.
Round 21 (red29) inlined `J2RHS` as its `J2RHSOf` expression and removed
`hJ2eq`.  Round 22 (red30) inlined `J4,J6,J7` as `FVMNew.J4/J6/J7`
expressions and removed `hJ4,hJ6,hJ7`.  Round 23 (red31) derived `heps6`
from `heps32` and `hc01` and removed it.  Round 24 (red32) derived
`hvT,hvC,hvW,hvbT0,hvbTM,hvbC0,hvbCM` from the corresponding `hδ*1`
variation bounds at `k=0,i=0` and removed them.

Round 25 (red33) derived `hc1,hc2,hc3` from the absolute-value bounds
`hCv5,heps2b,hrho5` at `(0,0)` and removed them.

Round 26 (red34) replaced `A,B` by `max A 0,max B 0` inside the `h5` call,
derived the two nonnegativity binders `hA0,hB0`, and re-derived the ordering
hypotheses for the truncated constants; the conclusion does not mention `A,B`.

Round 27 (red35) derived `hc0 : 0 < c0` from `heps` and `heps32`
(`0 < eps ≤ c0/32`) and removed that binder.

Round 28 (red36) omits `hCb`: when `S²+D² ≠ 0`, `hRb21 0` and
`(Rb 0)² ≥ 0` give `0 ≤ Cb`; when `S²+D² = 0`, the `C1const` term involving
`Cb` vanishes and the theorem is instantiated with `Cb := 0`.

Round 31 adds a conditional `M ≥ 2` endpoint
`theorem1_endpoint_of_two_le` (93 binders): under `2 ≤ M` the three bound
inputs `hDivD3,hDivW3,hdD4` contain `1 ∈ Finset.Ico 1 M`, so square
nonnegativity gives `0 ≤ KCa,0 ≤ KW,0 ≤ KD`; those three binders are
removed.  The main endpoint remains `red36` (96 binders) until the `M = 1`
branch is closed.

Round 32 adds `theorem1_endpoint_of_two_le_D2_ne_zero` (93 binders), which
replaces `hD2pos : 0 < D2` by `hD2ne : D2 ≠ 0`.  For `D2 < 0` it uses the
sign-flip branch `CD := -CD, D2 := -D2`; `hD2b` is invariant because its
RHS is the product `CD * D2`, and the conclusion factor `hCM2 * D2` is
invariant after clearing the denominator with `field_simp [hD2ne]`.

Round 33 extends the same sign-flip argument to the main 96-binder endpoint:
`theorem1_endpoint_D2_ne_zero` replaces `hD2pos : 0 < D2` by
`hD2ne : D2 ≠ 0` without changing the binder count.

Round 34 begins the H1–H3 bridge: `FVMNew/BridgeSampling.lean` defines grid
sampling `sample2 u dx dt k j = u (j*dx) (k*dt)`, proves the sampled
sub2/dtDiff identities and transfers the pointwise H1 bounds for `T`, `Ca`,
and `Wtilde` to sampled arrays (`FVM.H1.sample_T_mem` etc.).  The file is
not yet connected to the endpoint's 96 inputs.

Round 35 extends the sampling bridge with H2 lower bounds:
`H2.sample_Cv_ge`, `H2.sample_Ke_ge`, `H2.sample_Dw_ge` transfer
`Cmin ≤ p.Cv(Wtot)`, `Kmin ≤ p.Ke(Wtot)` and
`Dwmin ≤ p.Dw(Wtilde)` to sampled arrays (with the corresponding
membership/range hypotheses on the sampled `Wtot`/`Wtilde`).

Round 36 adds the sampled Lipschitz transfers
`H2.sample_Cv_lip`, `H2.sample_Ke_lip`, `H2.sample_Dw_lip`,
`H3.sample_Weq_lip`, `H3.sample_Gamma_lip`.

Round 37 adds the remaining sampled H3 transfers:
`H3.sample_Weq_bound`, `H3.sample_H_ge`, `H3.sample_Gamma_affine`,
`H3.sample_dT_lip`.

Round 38 adds sampled coefficient array definitions `sampledCv`, `sampledKe`,
`sampledDw`, `sampledEps` and the sampled epsilon lower bound
`H2.sample_eps_ge`.

Round 39 adds the sampled pointwise bounds `H2.sample_u_bound` and
`H2.sample_lam_bound`.

Round 40 adds sampled array definitions `sampledU`, `sampledLam`,
`sampledGamma`, `sampledDTGamma`, `sampledH`, `sampledWeq`
(the theorem count does not change; these are definitions).

Round 41 adds the sampled H2 time-Lipschitz transfers
`H2.sample_Cv_time_lip`, `H2.sample_Wtilde_time_lip`, and
`H2.sample_eps_time_lip` (the last one derived from `FVM.eps_sub`).

Round 42 adds their one-step forms `H2.sample_Cv_step_lip`,
`H2.sample_Wtilde_step_lip`, `H2.sample_eps_step_lip`.  These concern the
sampled exact coefficients; the G2 gap (time variation of the discrete
`co.Cv` arrays) remains explicit and needs a relation between `co` and the
samples.

Round 43 adds first conditional discharges in `FVMNew/BridgeDischarge.lean`:
`H2.hWepsT_of_sampled_eps` derives `∀k j, co.eps k j ≤ p.eps0` from
`co.eps = sampledEps …` and sampled `Wtilde ≥ 0`;
`H2.hδW1_of_sampled_Dw` derives the `hδW1` bound with
`vW := h2.LDw * h2.LW` from `co.Dw = sampledDw …`, `Ω_W` membership, the
global horizon bound `(k+1)dt ≤ Te` and spatial bounds.  Both still assume
the G2 identification `co = sampled …`, so no binder has been removed yet.

Round 44 adds two more conditional discharges in the same file:
`H2.hCvT_of_sampled_Cv` (from `co.Cv = sampledCv`, `CminT = h2.Cmin`, and
`Wtot` samples in `[0,WtotTop]`) and `H2.hepslowT_of_sampled_eps`
(from `co.eps = sampledEps`, `epsMinT = FVM.epsMin p R`, and sampled
`Wtilde ≤ W_max + δ`).

Round 45 adds `H2.hwW_of_sampled_Dw`: from `co.Dw = sampledDw`, the
auxiliary bound `1 ≤ h2.Dwmin`, and `Ω_W` membership of sampled `Wtilde`,
it derives `1 ≤ co.Dw k i` on `i ∈ range M`.

Round 46 packages the G2 interface as `SampledG2` (BridgeG2.lean) and builds
the conditional endpoint `theorem1_endpoint_of_sampledG2`
(Theorem1SampledG2.lean): it removes the five E binders
`hCvT, hepslowT, hWepsT, hδW1, hwW` and adds one structured `SampledG2`
hypothesis (16 fields), giving 92 explicit binders.  The structure bundles
the `co.Cv/eps/Dw` sampling identifications and all range/time/space side
conditions.  This is a conditional endpoint, not an unrolled assumption
count reduction; the main endpoint stays `theorem1_endpoint` (96 binders).

Round 47 removes two more binders from that conditional endpoint by deriving
`hCminT : 0 ≤ CminT` from `CminT = h2.Cmin` and `h2.Cmin_pos`, and
`hepsMinT : 0 ≤ epsMinT` from `epsMinT = FVM.epsMin p R` and
`h2.epsmin_pos`.  The conditional endpoint now has **90 explicit binders**
(still the same 16-field `SampledG2` structure).

Round 48 extends `SampledG2` with `hcoEpsH : co.epsH = sampledEps`,
`hcoU : co.u = sampledU`, and the constant identifications
`AmaxT = eps0*u_max*Cva`, `AmaxC = eps0*u_max`, and derives
`hAT3, hAC3` from `H2.sample_eps_ge`, `FVM.eps_antitone`,
`H2.sample_u_bound` and `p.hCva`.  The sampled-G2 conditional endpoint now has
**88 explicit binders** (the structure has 20 fields).

Round 49 adds `hdx : 0 < dx` and `hdt : 0 < dt` as `SampledG2` fields (now
22 fields), removes the corresponding two binders from the conditional
endpoint and reads them from `hG2`.  (`hTe_succ` cannot be derived: its `Te`
is an independent parameter, not `p.Te`.)  The sampled-G2 conditional endpoint
now has **86 explicit binders**.

Round 50 folds `hM : 1 ≤ M` into `SampledG2` as a field (now 23 fields) and
removes the corresponding binder from the conditional endpoint.  The
sampled-G2 conditional endpoint now has **85 explicit binders**.

Round 51 removes the `hx0` field from `SampledG2`: it is derivable from
`hdx` via `SampledG2.hx0`.  The structure now has 22 fields (explicit
binders unchanged at 85).  Also noted: `H1` cannot replace the all-`j`
fields `hW0/hWle`, because H1 only bounds `Wtilde` on the grid range
`0 ≤ j*dx ≤ p.L` and `0 ≤ k*dt ≤ p.Te`.

Round 52 adds `scripts/verify_endpoints.ps1` (audit of the five wrapper
binder counts 96/93/93/96/85, theorem count, `sorry` and custom axioms) and
`SAMPLEDG2_BINDERS.txt` (the 85-binder sampled-G2 list).

Round 53 adds `SampledG2Family` (`BridgeG2Family.lean`) and the conditional
endpoint `theorem1_endpoint_of_sampledG2Family` (79 explicit binders at
introduction).  It
removes `hTex,hCaex,hWex,hCv5,heps2b,hrho5` using the family's common-array
equalities, the `hfam.CvE/epsE` sampling identifications, and
`hc1,hc2,hc3 : 0 ≤ c1,c2,c3`; `hCv5, heps2b, hrho5` follow because the
corresponding differences are zero.  This is again a structured conditional
endpoint, not a net unrolled-assumption reduction.

Round 54 moves `hfam` itself into the `SampledG2Family` structure as a field
(the structure now has 10 fields on top of the nested `SampledG2`).  The
signature uses the structure binder early and writes `(hG2F.hfam k)` in the
later binder types.  The family conditional endpoint now has **78 explicit
binders**.

Round 55 adds `hM2 : 2 ≤ M` to `SampledG2Family` (11 fields on top of the
nested `SampledG2`), derives `0 ≤ KCa, 0 ≤ KW, 0 ≤ KD` from
`hDivD3,hDivW3,hdD4` at `1 ∈ Finset.Ico 1 M`, and removes `hKCa,hKW,hKD`.
The family conditional endpoint now has **75 explicit binders**.

Round 56 adds `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` (also 75
binders), replacing `hD2pos : 0 < D2` by `hD2ne : D2 ≠ 0` with the same
`CD := -CD, D2 := -D2` sign-flip branch used at the 96-binder level.

Round 57 adds `D2` as a `SampledG2Family` parameter and `hD2nz : D2 ≠ 0`
as a field (the structure now has 12 fields on top of nested `SampledG2`).
The D2≠0 family endpoint no longer has the `hD2ne` explicit binder and drops
to **74 explicit binders**; in the negative branch it uses
`{hG2F with hD2nz := …}` for the flipped parameter `-D2`.

Round 58 adds `ENDPOINT_MATRIX.md`, documenting the seven endpoints and
their explicit-binder counts (96/93/93/96/85/75/74), the fields of the
structured interfaces, and the caveat that these counts are not a net
reduction of unrolled assumptions.

Round 59 adds `BRIDGE_TODO.md`: a concrete missing-piece list for the
end-to-end proof, with the remaining 74 family binders grouped into
Taylor/residual bounds, coefficient/model bounds, chosen constants and
setup, plus the missing continuous solution, `ExactInteriorData` and
`DiscCoeffs` construction, G1/G4, final norm assembly and the `M=1`,
`D2=0` branches.

Round 60 extends `scripts/verify_endpoints.ps1` with an automated
`#print axioms` check for all seven endpoint aliases; all report
`[propext, Classical.choice, Quot.sound]`.

Round 61 factors the three zero-difference discharges into reusable named
lemmas `SampledG2Family.hCv5`, `SampledG2Family.heps2b`,
`SampledG2Family.hrho5` (theorem count 772→775).

Round 62 refreshes `MILESTONE.md` to the current 775-theorem / 18682-job
snapshot, the 96/85/75/74 endpoint matrix, and the `BRIDGE_TODO.md` gap
list (replacing stale round-135 remaining-work notes).

Round 63 adds `FVMNew/D2ZeroBranch.lean`:
`Ksum_eq_zero_of_hD2b_D2_zero` shows that for `2 ≤ M`, `D2 = 0`, and
nonnegative `K1s,K2s,K3s,A`, the `hD2b` inequality has strictly positive
`Ico 1 M` contribution and hence forces `K1s = K2s = K3s = 0`.  This is a
necessary condition for the still-open `D2 = 0` branch, not a proof of it.

Round 64 adds `coeff_diff_eq_zero_of_hD2b_D2_zero`: under the same `D2 = 0`,
`2 ≤ M` and `hD2b` conditions, using `hdKe6,hdD6,hdDw6` it derives
`dKeT = dDCa = dDwW = 0` for every `j ∈ range M`, i.e. exact and discrete
coefficients agree pointwise on the grid.

Round 65 adds `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero`: under the same
conditions with `c1,c2,c3 ≠ 0`, the three `k = 0` time-difference `l2sq`
terms (`Tex,Caex,Wex`) in `hD2b` all vanish.  This is a further necessary
condition for the open `D2 = 0` branch.

Round 66 adds `eq_zero_of_l2sq_eq_zero` (strictly positive trapezoid weights
turn `l2sq = 0` into pointwise zero for `j ≤ M`) and
`dtDiff_eq_zero_of_hD2b_D2_zero`, which gives
`dtDiff dt (hfam 0).Tex 0 j = 0`, and the analogous `Caex,Wex` statements,
for every `j ≤ M` under the same `D2 = 0`, `c1,c2,c3 ≠ 0` hypotheses.

Round 67 parameterizes this to every time layer (`l2sq_dtDiff_eq_zero_at_of_hD2b_D2_zero`)
and proves `dtDiff_eq_zero_all_of_hD2b_D2_zero`: if `hD2b k` holds for all
`k`, then `dtDiff dt (hfam k).Tex k j = 0` and the `Caex,Wex` analogues for
all `k` and `j ≤ M`.  Thus `D2 = 0` forces the exact sequences to be time
independent at every layer.

Round 68 records the full reproducible endpoint audit (build, binder counts,
theorem count, `sorry`/axiom counts, `#print axioms` for all seven aliases)
in `VERIFICATION.md`.

Round 69 adds `FVMNew/M1Branch.lean`: `Ico_one_one_eq_empty`,
`sum_Ico_one_one`, `range_one_eq_singleton`, and `M1_hD2b_reduce`, showing
that for `M = 1` the `Ico 1 M` contribution in `hD2b` vanishes and the
bounds `hDivD3,hDivW3,hdD4,hdDw4` over `Ico 1 M` are vacuous.

Round 70 re-runs the full endpoint audit after the M=1 additions:
786 theorems, 18686 jobs; all endpoint binder counts and `#print axioms`
checks pass, and `VERIFICATION.md` is updated.

Round 71 adds the combined `D2_zero_necessary_conditions` theorem, packaging
coefficient agreement on `range M` and all-layer time-independence of the
exact sequences for the open `D2 = 0` branch.

Round 72 adds `PROGRESS_CN.md`, a Chinese consolidated progress report
covering the verified state, endpoint counts, branch findings and the real
bridge gaps.

Round 73 refreshes the full audit record to 787 theorems / 18686 jobs and
adds the latest `D2 = 0` and `M = 1` branch findings to `ENDPOINT_MATRIX.md`.

Round 74 adds `FVMNew/ExactExistence.lean`: `exists_exactInteriorData` shows
that for `2 ≤ M` any chosen exact arrays extend to an `ExactInteriorData`
by defining the free residuals `R1,R2,R3` as the corresponding residual
expressions (boundary values at `j=0,M`, zero off-stencil).  Thus the `hfam`
field is not an extra existence assumption on the exact arrays; the real
content lives in the residual bounds and sampling identifications.

Round 75 strengthens `exists_exactInteriorData` to record equality of all 15
non-residual exact array fields with the given parameters.

Round 76 adds `SampledG2Family.exists_of_sampledG2`: from any `SampledG2`
interface, `2 ≤ M`, `D2 ≠ 0`, nonnegative `c1,c2,c3` and chosen common
arrays, `exists_exactInteriorData` builds a `SampledG2Family` with the same
`toG2`.  Thus the sampled family interface is satisfiable for any sampled
tuning basis; the remaining content is the analytic residual bounds.

Round 77 adds the six-field `SampledG2Core` interface and two endpoints:
`theorem1_endpoint_of_sampledG2Core` (75 binders) and
`theorem1_endpoint_of_sampledG2Core_D2_ne_zero` (74 binders).  Their
explicit binder counts equal the previous family endpoints, but the
structure assumption drops from 12 fields to 6: `hfam`, `hTex`,
`hCaex`, `hWex`, `hfamCv`, `hfamEps` are no longer assumed; `hfam` is
constructed by `SampledG2Core.family` via `exists_of_sampledG2`.
Caveat: the constructed family is canonical (`CvE=sampledCv`,
`epsE=sampledEps`, all other exact coefficient arrays `0`, residuals
defined), so the remaining binder types mention this canonical family; the
core endpoints are a smaller-interface conditional statement, not a direct
logical weakening of the arbitrary-`hfam` family endpoint.

Round 79 adds `FVMNew/DiscCoeffsExistence.lean` (`nonempty_discCoeffs`):
`DiscCoeffs M N` is a free record of 18 functions and is inhabited for all
`M,N` (e.g. all zero).  The remaining gap is the continuous formula for
those fields and its sampling identification, not the existence of a
`DiscCoeffs`.

Round 80 weakens the `exists_exactInteriorData` hypothesis from `2 ≤ M` to
`1 ≤ M` (the boundary branches `j=0,M` are distinct for `M ≥ 1` and the
proof never needed `M ≥ 2`); this covers the `M = 1` case as well.

Round 81 adds `nonempty_newCoeffs`: `NewCoeffs M N` is a free five-function
record (`kappa,aT,aCa,g,beta`) and is inhabited for every `M,N`.

Round 82 re-runs the extended nine-endpoint audit: 794 theorems, 0 `sorry`,
0 custom axiom, all endpoint binder counts and all nine alias axiom checks
pass (`OK`); `VERIFICATION.md` is refreshed.

Round 83 adds the reverse projection `SampledG2Family.toCore` and
`toCore_toG2`, forgetting a family's exact-family fields to its six-field
core.

Round 84 strengthens `SampledG2Family.exists_of_sampledG2` to also record
the six field equalities (`toG2,hM2,hD2nz,hc1,hc2,hc3`), and proves
`SampledG2Core.toCore_family`: `(C.family Tex Caex Wex).toCore = C`, i.e.
`family` is a section of `toCore`.

Round 85 adds extensionality `SampledG2Core.ext` (equality of `toG2` suffices).

Round 86 re-runs the nine-endpoint audit (797 theorems, 0 `sorry`, 0 custom
axiom, all binder and alias axiom checks `OK`); `VERIFICATION.md` is refreshed.

Round 87 clarifies the G4 status: `FVM.Consistency` already contains Taylor
consistency machinery (`Taylor1D`, `TaylorOrder1`, `InstantiateTime`,
`RadialTrunc*`, `CoupledTrunc`, e.g. `time_taylor_data`); the missing step
is instantiating those remainder bounds into the `FVMNew` residual
hypotheses and the full continuous-solution bridge.

Round 88 adds `SampledG2Core.nonempty_of_sampledG2`: any `SampledG2` with
`2 ≤ M`, `D2 ≠ 0`, nonnegative `c1,c2,c3` yields a `SampledG2Core`.

Round 89 adds `FVMNew/BridgeTaylor.lean` (`abs_dtDiff_sub_deriv_le`): the
existing time-Taylor bound (`time_part_bound` / `time_taylor_data`) is
rewritten in the FVMNew `dtDiff` form on the sampled time table
`(k,j) ↦ ψ(t + k*dt)`.

Round 90 adds `abs_dxDiff_sub_deriv_le`: the spatial one-sided Taylor
remainder bound in FVMNew `dxDiff` form on the sampled grid `i ↦ ψ(i*dx)`,
with the same `M2*dx/2` coefficient.

Round 91 adds `BridgeTaylor.diffDiv_const`: for `j ≥ 1`,
`diffDiv dx (fun _ => K) v j = K * (v(j+1) - 2*v j + v(j-1)) / dx^2`,
the exact three-point central second-difference identity.

Round 92 adds `FVMNew/BridgeTaylor2.lean`:
`abs_centralSecondDiff_sub_iteratedDeriv_two_le` (for `C^3` `φ` with
`|φ'''| ≤ M3`, `|centralSecondDiff − φ''| ≤ M3*dx/3`) and
`abs_diffDiv_one_sample_second_deriv_le` (the `diffDiv` sampled-grid form
for `j ≥ 1`).

Round 93 adds `FVMNew/BridgeOperators.lean`: `divX_const` (constant
coefficient), `DeltaX_eq_dxDiff_add` (`DeltaX` as average of neighbouring
`dxDiff`s for `j ≥ 1`), and `fluxDiv_const` (`fluxDiv` with constant
coefficient equals `a * DeltaX` for `j ≥ 1`).

Round 94 adds `dxDiff_sample` and `DeltaX_sample`: on the sampled grid
`i ↦ ψ(i*dx)`, `dxDiff`/`DeltaX` unfold to the adjacent-node difference
quotients of `ψ`.

Round 95 adds `abs_centralDiff_sub_deriv_le`: for `C^3` `φ` with
`|φ'''| ≤ M3`, the symmetric difference quotient approximates `φ'` to
`M3 * dx^2 / 6`; `abs_DeltaX_sample_sub_deriv_le` is its `DeltaX`
sampled-grid corollary (`j ≥ 1`).

Round 96 adds `abs_fluxDiv_const_sample_sub_deriv_le`: for `C^3` `φ` with
`|φ'''| ≤ M3`, `j ≥ 1`, the constant-coefficient `fluxDiv` sampled on
`i ↦ φ(i*dx)` approximates `a * φ'` with error at most `|a|*M3*dx^2/6`.

Round 97 re-runs the nine-endpoint audit after the Taylor and operator
additions (811 theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 98 adds `BridgeOperators.diffDiv_variable_eq`: for `j ≥ 1`,
`diffDiv dx K v j = K j*(v(j+1)-2v j+v(j-1))/dx²
+ (K j-K(j-1))*(v j-v(j-1))/dx²`, separating the constant-coefficient
central second difference from the coefficient-variation correction.

Round 99 adds `abs_diffDiv_variable_sub_const_second_le`: for
`j ≥ 1`, `φ ∈ C³`, `|φ'''| ≤ M3`, the variable-coefficient `diffDiv`
residual against `K_j*φ''` is bounded by `|K_j|*M3*dx/3` plus the absolute
coefficient-variation correction term.

Round 100 adds `abs_diffDiv_variable_sub_const_second_le_of_bounds`: under
`|K_j-K_{j-1}| ≤ LK*dx` and `|φ(j*dx)-φ((j-1)*dx)| ≤ G*dx`, the
variable-coefficient `diffDiv` residual against `K_j*φ''` is at most
`|K_j|*(M3*dx/3) + LK*G`.

Round 101 adds `abs_sampled_shift_diff_le` (`|φ(x+dx)-φ x| ≤ dx|φ'(x)| +
M2*dx²/2` from `taylor1_bound`) and the smoothed variable-diffDiv bound
`abs_diffDiv_variable_sub_const_second_le_of_smooth`, with error
`|K_j|*(M3*dx/3) + LK*(|φ'((j-1)dx)| + M2*dx/2)`.

Round 102 adds `fluxDiv_variable_eq`: for `j ≥ 1`,
`fluxDiv dx K v j = K_j*DeltaX dx v j + (K_j-K_{j-1})*avg v(j-1)/dx`,
separating the constant-coefficient centred flux from the coefficient-
variation correction at the left face.

Round 103 adds `abs_fluxDiv_variable_sub_const_deriv_le`: under
`|K_j-K_{j-1}| ≤ LK*dx`, the variable-coefficient `fluxDiv` residual
against `K_j*φ'` is at most `|K_j|*M3*dx²/6 + LK*|avg v(j-1)|`.

Round 104 re-runs the nine-endpoint audit after the variable-coefficient
bridge additions (818 theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 105 adds `abs_avg_le` (`|avg v j| ≤ (|v j|+|v(j+1)|)/2`) and the
pointwise variable-flux bound
`abs_fluxDiv_variable_sub_const_deriv_le_pointwise`, replacing the average
by its explicit sample triangle bound.

Round 106 adds `abs_spatial_variable_operator_sub_le`: the combined
variable-coefficient advection + diffusion residual against
`K_j*φ' + D_j*φ''` bounded by four explicit terms (two Taylor errors and
two coefficient-variation terms).

Round 108 adds `abs_avg_sample_sub_point_le`: the sampled average at
`j-1` differs from the node value `φ(j*dx)` by at most half of
`dx|φ'((j-1)dx)| + M2*dx²/2`.

Round 109 adds `abs_fluxDiv_variable_sub_const_deriv_le_centered`: the
variable-coefficient `fluxDiv` residual is rewritten around `φ(j*dx)`,
using `abs_avg_sample_sub_point_le` in the coefficient-variation term.

Round 110 adds `abs_spatial_variable_operator_sub_le_centered`: the combined
node-centered variable-coefficient advection-diffusion spatial residual
bound (using the centered flux estimate).

Round 111 adds `abs_time_plus_spatial_residual_le`: the time Taylor bound
(`abs_dtDiff_sub_deriv_le` at `t=0`) combined with the centered spatial
residual into a single semidiscrete residual prototype.

Round 112 re-runs the nine-endpoint audit after the residual prototype
addition (825 theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 113 adds the discrete product rule `divX_mul_eq`: for `j ≥ 1`,
`divX dx (a*v) j = a_j*divX v j + v_{j-1}*divX a j`.

Round 114 adds `fluxDiv_eq_divX_avg` (`fluxDiv dx K v = divX dx (K * avg v)`
definitionally) and its product form `fluxDiv_divX_mul_eq` for `j ≥ 1`.

Round 115 adds `divX_avg_eq_DeltaX`: for `j ≥ 1`,
`divX dx (avg v) j = DeltaX dx v j`.

Round 116 adds `abs_fluxDiv_variable_sub_const_deriv_le_divX`: without a
coefficient Lipschitz assumption,
`|fluxDiv − K_j*φ'| ≤ |K_j|*(M3*dx²/6) + |avg v(j-1)|*|divX K j|`.

Round 117 adds `abs_spatial_variable_operator_sub_le_noLip`: the combined
spatial variable-coefficient residual bound without Lipschitz assumptions,
keeping both coefficient-variation terms explicit.

Round 118 adds `abs_diffDiv_const_sub_second_le`: for constant coefficient
`d`, `|diffDiv − d*φ''| ≤ |d|*M3*dx/3` (no coefficient-variation term).

Round 119 adds `abs_spatial_const_operator_sub_le`: the constant-coefficient
spatial advection+diffusion residual bound
`|a|*M3*dx²/6 + |d|*M3*dx/3`.

Round 120 adds `abs_time_plus_spatial_const_residual_le`: the constant-
coefficient time-space semidiscrete residual prototype with bound
`Mtt*dt/2 + |a|*M3*dx²/6 + |d|*M3*dx/3`.

Round 121 adds `divX_eq_dxDiff_pred` (`divX dx v j = dxDiff dx v (j-1)`
for `j ≥ 1`) and `abs_divX_sample_sub_deriv_le`: for `C²` `κ` with
`|κ''| ≤ M2`, `|divX(sample κ) j − κ'((j-1)dx)| ≤ M2*dx/2`.

Round 122 adds `abs_divX_sample_le`
(`|divX(sample κ) j| ≤ |κ'((j-1)dx)| + M2*dx/2`) and
`abs_fluxDiv_variable_sample_sub_const_deriv_le`, the sampled-smooth-
coefficient derivative form of the variable flux estimate.

Round 123 adds the sampled-coefficient diffusion derivative form
`abs_diffDiv_variable_sample_sub_const_second_le`: for `D i = δ(i*dx)`,
the error against `δ(j*dx)*φ''(j*dx)` is bounded by
`|δ(j*dx)|*M3*dx/3 + (|δ'|+M2δ*dx/2)*(|φ'|+M2φ*dx/2)`, with the two
`dxDiff(j-1)` derivative corollaries.

Round 124 adds `abs_spatial_variable_sample_operator_sub_le`: the combined
continuous-coefficient spatial residual bound using sampled smooth `κ,δ`.

Round 125 adds `abs_time_plus_spatial_variable_sample_residual_le`: the
fully continuous-coefficient time-space semidiscrete residual prototype
(time Taylor bound plus the sampled-smooth-coefficient spatial bound).

Round 126 re-runs the nine-endpoint audit after that addition (843
theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 127 adds `abs_dtDiff_at_sub_deriv_le`: the time-Taylor bound at an
arbitrary layer `k` on the sampled table `m ↦ ψ(m*dt)`.

Round 128 adds `abs_time_plus_spatial_variable_sample_residual_at_le`:
the fully continuous-coefficient time-space residual prototype at an
arbitrary time layer `k` and spatial index `j`.

Round 129 adds `BRIDGE_TAYLOR.md`, an index of the Taylor-consistency
bridges (rounds 89–128), and re-runs the nine-endpoint audit (845
theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 130 aligns `BRIDGE_TODO.md` and `PROGRESS_CN.md` with the Taylor
bridge index (documentation only).

Round 131 adds boundary one-sided difference Taylor corollaries
`abs_dxDiff_sample_zero_sub_deriv_le` and `abs_dxDiff_sample_zero_le`
for the `dxDiff ... 0` terms in `ExactInteriorData`'s boundary equations.

Round 132 adds boundary diffusion-flux Taylor prototypes:
`(2/dx)*D0*dxDiff 0` approximates `(2/dx)*D0*φ'(0)` with error
`|D0|*M2` (`abs_boundary_diffusion_flux_zero_sub_deriv_le`), plus the
`dxDiff (j-1)` version.

Round 133 adds `abs_boundary_convection_diffusion_zero_sub_deriv_le`:
the boundary convection+diffusion combination
`a*dxDiff + (2/dx)*D0*dxDiff` has error `|a|*M2*dx/2 + |D0|*M2`
against its continuous counterpart (matching the T/C boundary equations).

Round 134 adds the right-boundary `dxDiff (j-1)` version
`abs_boundary_convection_diffusion_pred_sub_deriv_le` with the same
error bound.

Round 135 adds `abs_boundary_robin_zero_sub_deriv_le` and
`abs_boundary_robin_pred_sub_deriv_le`: boundary convection-diffusion plus
the Robin terms appearing in `hTb0/hTbM` and `hCab0/hCabM`, with the same
Taylor error bounds.

Round 136 adds `abs_boundary_diffusion_flux_pred_neg_sub_deriv_le` for the
negative right-boundary diffusion sign of `hWbM`.

Round 137 re-runs the nine-endpoint audit after the boundary Taylor
prototypes (854 theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 138 adds `abs_boundary_T_zero_residual_le`: the left-boundary
time-difference plus convection-diffusion-Robin residual prototype
(excluding the algebraic `exactGamCE/GamSExact` coupling terms).

Round 139 adds `abs_boundary_T_pred_residual_le`: the right-boundary
`dxDiff (j-1)` version of the time-difference plus convection-diffusion-
Robin residual prototype.

Round 140 adds `abs_boundary_W_zero_residual_le` and
`abs_boundary_W_pred_residual_le`: W-equation boundary time-space
prototypes (time difference + boundary diffusion flux), matching
`hWb0`/`hWbM`.

Round 141 re-runs the nine-endpoint audit after these prototypes (858
theorems, 0 `sorry`, 0 custom axiom, all checks `OK`).

Round 142 records in `BRIDGE_TODO.md` the explicit diagonal conditions in
`FVM/Model/Solvability.lean` for G1 (including the T sign condition
`λ ∂_TΓ_ce ≤ 0`, which is not among (H1)–(H3)).

Round 143 adds in `FVM/Model/Solvability.lean` the G1 diagonal positivity
lemmas `tDiag_pos` and `caDiag_pos`; FVMNew still has 858 theorems.

Round 144 adds the radial discrete maximum-principle local lemmas
`radLap_interior_nonpos` and `radLap_zero_nonpos` to `Solvability.lean`
(all-Lean theorem count 1019; FVMNew count 858).

Round 145 adds `radial_step_nonpos`, `radLap_neg` and `radial_step_zero`:
the homogeneous one-step radial problem with zero boundary value has
only the zero solution (all-Lean theorem count 1022).

Round 146 adds `radLap_sub`, `radOp0_sub` and `radialScheme_unique_on`:
uniqueness of the radial scheme on nodes `0..Mr` under
`p.df>0`, `dr>0`, `dt>0`, `Mr≥1` (all-Lean theorem count 1025).

Round 147 re-runs the nine-endpoint audit after the G1 lemmas (FVMNew
858 theorems, all-Lean 1025, all checks `OK`).

Round 148 adds `radialScheme_exists_one`: existence of a `RadialScheme`
on the one-cell grid `Mr=1` (explicit geometric recurrence).  This is only
a special case; general `Mr` existence and the coupled system remain open.

Round 149 re-runs the nine-endpoint audit after that existence theorem
(FVMNew 858, all-Lean 1026, all checks `OK`).

Round 150 adds `FVM/Model/RadialExistence.lean`: a finite-dimensional
linear operator for one radial step, its injectivity from the homogeneous
zero-step theorem, hence surjectivity and the general existence theorem
`radialScheme_exists`, combined with uniqueness in
`radialScheme_exists_and_unique` (all-Lean count 1037; full build 18704 jobs).

Round 151 adds `nonempty_numericalSolution_of_coupled`: given a
`CoupledScheme` solution and matching `CoupledInitial`, the radial component
of `NumericalSolution` is discharged by `radialScheme_exists`.  The
coupled T/Ca/W existence is still open.

Round 152 adds `nonempty_numericalSolution_iff_coupled`: under the radial
positivity hypotheses, `Nonempty NumericalSolution` is equivalent to the
existence of T,Ca,W satisfying `CoupledScheme` and `CoupledInitial`
(all-Lean count 1039).

Round 153 adds `G1_STATUS.md`, a consolidated statement of what is proved
for radial G1 and the remaining open coupled-scheme and threshold gap
(documentation only).

Round 154 adds `diffDiv_sub_divX_mul_DeltaX` (the W diffusion operator
`diffDiv − divX·DeltaX` equals the symmetric mean-coefficient second
difference) and its local maximum principle `WOp_nonpos_of_local_max`
(all-Lean count 1041).

Round 155 re-runs the nine-endpoint audit after these G1 lemmas
(FVMNew 858, all-Lean 1041, all checks `OK`).

Round 156 adds `W_boundary_left_nonpos` and `W_boundary_right_nonpos`:
the two W boundary-flux terms are nonpositive at a local maximum when
their diffusion coefficients are nonnegative (all-Lean count 1043).

Round 157 adds `W_step_nonpos`, `WOp_neg` and `W_step_zero`: under
`a j > 0`, `K j ≥ 0`, the homogeneous one-step W problem (with zero old
layer) has only the zero grid (all-Lean count 1046).

Round 158 adds `WOp_add` and `WOp_smul`: linearity of the W diffusion
operator `diffDiv dx K v j − divX dx K j * DeltaX dx v j`
(all-Lean count 1048).

Round 159 adds `FVM/Model/WExistence.lean`: the finite-vector W step
`WStepFun`, its additivity/homogeneity and the linear endomorphism
`WStepLin` (all-Lean 1052; full build 18706 jobs).

Round 160 adds `WStepLin_injective` (kernel zero from `W_step_zero`) and
`WStepLin_surjective` (finite-dimensional injective⇒surjective): the W
one-step implicit problem is uniquely solvable for every right-hand side
under `M≥1, a j>0, K j≥0, dx>0, dt>0` (all-Lean 1054).

Round 161 adds the named corollary `WStep_exists_solution`
(all-Lean 1055).

Round 162 adds `WStep_existsUnique_solution`: unique solvability
`∃! x, WStepLin … x = b` (all-Lean 1056).

Round 163 re-runs the nine-endpoint audit after these G1 results
(FVMNew 858, all-Lean 1056, all checks `OK`).

Round 164 refreshes the Chinese progress summary with the radial and W
G1 status and the all-Lean count 1056 (documentation only).

Round 173 adds `WStep_affine_existsUnique`: affine W step with old layer
and forcing has a unique solution (all-Lean 1057).

Round 307 (goal round 1) adds `FVM/Model/TCaExistence.lean`: generic
finite-dimensional one-step maximum principles and unique solvability
for the temperature and vapor operators. These results are conditional
on explicit sufficient diagonal-positivity and mesh-Peclet inequalities
(`|b i| dx/2 ≤ K i` for T, `|c i| dx ≤ D i` for Ca) and nonnegative
boundary diagonal terms. They have not been discharged from (H1)–(H3);
the file does not assert that those hypotheses are necessary, and no
mathematical contradiction with the paper has been established.
FVMNew count remains 858; all-Lean count becomes 1073; full build
18708 jobs; endpoint audit `OK`.

Round 308 (goal round 2) adds `FVM/Model/CoupledExistence.lean`: it
identifies the actual `CoupledScheme` rows with the finite-dimensional
operators and proves conditional existence and node-wise uniqueness of
the coupled `T/Ca/W` solution, plus `Nonempty NumericalSolution`, under
`CoupledStepConditions` (strict diagonal positivity, boundary
`D_node > 0`, nonnegative `D_w`, and mesh-Peclet inequalities
`|ε_H u C_va| dx/2 ≤ K_e`, `|ε_H u| dx ≤ D_half`).  These conditions
remain sufficient hypotheses to be discharged from (H1)–(H3)/`Δt_sol`;
no necessity or paper contradiction is asserted.  All-Lean theorem count
is 1077 (+4 theorems, plus 49 auxiliary lemmas); full build 18710 jobs;
endpoint audit `OK`.

Round 309 (goal round 3) adds `FVM/Model/G1Uniform.lean`: it reduces the
per-layer `CoupledStepConditions` to uniform sufficient bounds
`C_v ≥ c_min > 0`, `λ∂_TΓ_ce ≤ 0`, `ε ≥ ε_min > 0`, `ε < 1`, `H ≥ 0`,
`K_e ≥ K_min > 0`, `|ε_H u C_va| ≤ B_T` with `B_T dx / 2 ≤ K_min`,
`D_half ≥ D_min > 0`, `|ε_H u| ≤ B_C` with `B_C dx ≤ D_min`, plus
endpoint `D_node > 0`, `D_w ≥ 0`.  These are sufficient assumptions;
their derivation from the paper's hypotheses remains open.  All-Lean
theorem count is 1080 (+3); full build 18712 jobs; endpoint audit `OK`.

Round 310 (goal round 4) refines the T diagonal step: it removes the
round-309 external sign assumption `λ∂_TΓ_ce ≤ 0` and instead assumes
`σ := λ∂_TΓ_ce ≤ sigmaMax` with the explicit time-step inequality
`dt * sigmaMax < cMin`.  Then `C_v/dt - σ ≥ cMin/dt - sigmaMax > 0`;
the old sign condition is the special case `sigmaMax = 0`.  All wrapper
statements, the theorem count (1080), and the build result (18712 jobs,
audit `OK`) are unchanged.

Round 311 (goal round 5) records that the endpoint's `hs` is
`CoupledSchemeNew` (new-layer linearized `Γ_ce`/`Γ_s`), so the
`FVM.Model` G1 results for the earlier frozen-source `CoupledScheme` do
not by themselves discharge it.  `FVMNew/G1NewBridge.lean` proves
equivalence with the old scheme and transfers G1 only under the
degenerate conditions `nc.kappa=0`, `dTGam=H=0`, `Gam=Gam0`,
`GamS=−(1−ε)β`, boundary `D_half=D_node≠0`.  FVMNew theorem count
858→860, all-Lean 1080→1082, full build 18714 jobs, endpoint audit `OK`.
General `CoupledSchemeNew` G1 remains an open gap, not a proof failure.

Round 312 (goal round 6) adds `FVMNew/G1Nonvacuous.lean`: concrete
`M=N=1, dx=dt=1` coefficients with `Cv=1`, `eps=1/2`, `Ke=D_half=1`,
`D_node=1`, zero advection/coupling coefficients satisfy
`CoupledUniformBounds`, witnessed by `goodDiscCoeffs_uniformBounds`.
`coupled_schemeNew_exists_trivial` gives a new-scheme solution for every
initial grid via the frozen-linearization bridge.  This is a
consistency/non-vacuity witness, not a general G1 result.  FVMNew
theorems 860→862, all-Lean 1082→1084, full build 18716 jobs, audit `OK`.

Round 313 (goal round 7) removes two assumptions from the frozen bridge
by constructing `frozenOldCoeffs co nc` with `Gam0 := co.Gam` and
`GamS := −(1−ε)nc.beta`.  Under `kappa=0`, `dTGam=H=0`, boundary
`D_half=D_node≠0`, `coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs`
and `coupledSchemeNew_exists_and_unique_frozenOldCoeffs` no longer
require pre-existing `Gam=Gam0` or a matched `GamS`.  FVMNew theorem count
862→864, all-Lean 1084→1086; build 18716 jobs; audit `OK`.  This remains
the degenerate frozen-linearization case only.

Round 314 (goal round 8) adds `FVMNew/G1Sampled.lean`: on the structured
`SampledG2` interface, `SampledG2G1Bounds` collects the *remaining*
explicit analytic bounds (`lam*dTGam≤sigmaMax` with
`dt*sigmaMax<h2.Cmin`, `H≥0`, `Ke≥Kmin>0`, mesh inequalities,
`D_half≥Dmin>0`, boundary `D_node>0`).  `toUniformBounds` constructs
`CoupledUniformBounds` using `SampledG2`'s sampled-coefficient bounds
(`CvT`, `epsLowT`, `epsUpperT`, `AT3`, `AC3`, `WW`); two wrappers yield
conditional old-scheme existence/uniqueness and `NumericalSolution`
nonemptiness.  These remaining fields are not yet derived from
(H1)–(H3).  FVMNew theorem count 864→866, all-Lean 1086→1088; build
18718 jobs; audit `OK`.

Round 315 (goal round 9) adds
`coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen`: composition
of `SampledG2G1Bounds` with the frozen-linearization bridge gives
conditional `CoupledSchemeNew` existence/uniqueness on the `SampledG2`
interface in that special case.  FVMNew theorem count 866→867, all-Lean
1088→1089; build 18718 jobs; audit `OK`.

Round 316 (goal round 10) adds the `M=1` endpoint branch
`theorem1_of_exactFamily_red36_of_eq_one` / `theorem1_endpoint_of_eq_one`
(89 binders) in `FVMNew/Theorem1OneLe.lean`.  At `M=1`,
`Finset.Ico 1 M = ∅`, so `hdD4,hdDw4,hDivD3,hDivW3` are removed as
vacuous and `KCa=KW=KD=0` removes `hKCa,hKW,hKD`.  The ten-endpoint audit
passes with standard axioms only.  FVMNew theorem count 867→868,
all-Lean 1089→1090; build 18720 jobs.  This closes only the `M=1`
endpoint branch, not the main H1–H3 or G4/G1-new gaps.

Round 317 (goal round 11) adds `M=1, D2≠0` variant
`Theorem1OneLeD2ne.lean` / `theorem1_endpoint_of_eq_one_D2_ne_zero`
(89 binders): `hD2pos` is replaced by `D2≠0` while retaining the four
vacuous-bound eliminations and `KCa=KW=KD=0`.  Eleven endpoints pass the
audit with standard axioms.  FVMNew theorem count 868→869, all-Lean
1090→1091; build 18722 jobs.  The `D2=0` case remains open.

Round 318 (goal round 12) adds `FVMNew/D2ZeroM1.lean`: at `M=1,D2=0`,
the `Ico 1 M` sum in `hD2b` is empty, so with `c1,c2,c3≠0` the
nonnegative error-square part must be zero.  The three new theorems
`l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1`,
`dtDiff_eq_zero_all_of_hD2b_D2_zero_M1`, and
`dtDiff_eq_zero_of_hD2b_D2_zero_M1` show all exact time differences
vanish, without `hdKe6/hdD6/hdDw6`.  FVMNew theorem count 869→872,
all-Lean 1091→1094; build 18724 jobs; audit `OK`.  These are necessary
conditions for the `D2=0, M=1` branch, not a proof of that endpoint.

Round 319 (goal round 13) adds `FVMNew/D2ZeroTimeIndependent.lean`:
`grid_time_independent_of_dtDiff_eq_zero` turns vanishing `dtDiff` into
layer-zero equality.  With common exact arrays (`hTex,hCaex,hWex`),
`exact_time_independent_of_hD2b_D2_zero_M1` and
`exact_time_independent_of_hD2b_D2_zero` show time independence of all
three exact arrays for `M=1` and `2≤M` respectively.  FVMNew theorem
count 872→875, all-Lean 1094→1097; build 18726 jobs; audit `OK`.  This
is still a necessary condition, not a proof of the `D2=0` endpoint.

Round 320 (goal round 14) adds `FVMNew/Theorem1OneSampledG2.lean` /
`theorem1_endpoint_of_eq_one_sampledG2` (79 binders): the `M=1` branch
with the `SampledG2` interface replacing the sampled coefficient bounds.
Twelve endpoints pass the audit; FVMNew theorem count 875→876, all-Lean
1097→1098; build 18728 jobs.

Round 321 (goal round 15) adds `FVMNew/Theorem1SampledG2D2ne.lean` /
`theorem1_endpoint_of_sampledG2_D2_ne_zero` (85 binders): `SampledG2`
endpoint with `hD2pos` replaced by `D2≠0`.  Thirteen endpoints pass the
audit; FVMNew theorem count 876→877, all-Lean 1098→1099; build 18730
jobs.

Round 322 (goal round 16) adds `FVMNew/Theorem1OneSampledG2D2ne.lean` /
`theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero` (79 binders): the
`M=1` `SampledG2` endpoint with `D2≠0`.  Fourteen endpoints pass the
audit; FVMNew theorem count 877→878, all-Lean 1099→1100; build 18732
jobs.

Round 323 (goal round 17) adds `FVMNew/G1NewTriangular.lean`:
`coupledSchemeNew_exists_of_kappa_zero_H_zero` gives existence for
`CoupledSchemeNew` under uniform bounds on `frozenOldCoeffs co nc`,
`kappa=0`, `H=0`, matched boundary diffusivities, while allowing
arbitrary `co.dTGam`.  It constructs the temperature sequence first and
then solves `Ca` and `W` old-scheme rows with synthetic `Gam0`/`Gam`
containing the known `dTGam` term.  Only existence is proved.  FVMNew
theorem count 878→879, all-Lean 1100→1101; build 18734 jobs; audit `OK`.

Round 324 (goal round 18) adds `FVMNew/G1NewTriangularWitness.lean`:
`triDiscCoeffs_uniformBounds` and
`coupledSchemeNew_exists_triangular_witness` provide a concrete
nonzero-`dTGam` model (`dTGam=lam=1`, `dx=1`, `dt=1/2`, `sigmaMax=1`)
with a `CoupledSchemeNew` solution for every initial grid.  FVMNew
theorem count 879→881, all-Lean 1101→1103; build 18736 jobs; audit
`OK`.

Round 325 (goal round 19) adds `exists_uniformBounds_with_nonzero_dTGam`
and `exists_coupledSchemeNew_with_nonzero_dTGam`; FVMNew theorem count
881→883, all-Lean 1103→1105; build 18736 jobs.

### 5.1 h3 coefficient bounds (4)

`hAT3, hAC3, hDivD3, hDivW3`

Consequences of H1–H3 (bounded smooth coefficients, positive weights).

### 5.2 h4 coefficient bounds (4)

`hdA4, hdB4, hdD4, hdDw4`

Derivative-difference bounds; consequences of H1–H3.

### 5.3 h6 coefficient bounds (6)

`hEta6, hdKe6, hdD6, hdDw6, hdD06, hdDM6`

Should follow from H1–H3; `hEta6` is the nonnegativity of
`2/Rf²·dtEtaSq k` (if `dtEtaSq` is a squared error increment, it should be
immediate from its definition rather than a new hypothesis).

### 5.4 h5/J5 inputs (10)

`hEtaSqN, hG5, hlam5, hCv5, heps2b, hrho5, hR1b, hR2b, hR3b, hD2b`

These are constants and bounds used in the \(J_5\) estimate.  They are not
paper assumptions; derive from H1–H3 and the definitions of the discrete
coefficients.

### 5.5 h1/J1 and radial inputs (7)

`hJ7b, hrad, hqeq1, htR1, hq21, hRb21, hGerr1`

Mix of Taylor/radial-bound consequences and proof-parameter conditions.  In
particular:

- `hJ7b` is the Taylor truncation estimate for \(J_7\);
- `hGerr1` is a smoothness bound for the exact tangential source;
- `hqeq1,htR1,hq21,hRb21` are radial parameter inequalities that must be
  realised by defining `q,Rb` (or by using the actual definitions);
- `hT2nn,hT2pw,hT2k_nn` were removed in round 146: the wrapper set
  `T2 := Tseq` via the bookkeeping equality `hT2eq`, and derived the three
  bounds from `hT1nn0`; round 16 (red24) then inlined `T2` directly as its
  `Tseq` expression and removed `hT2eq` itself.  (Previously `hT2k_nn` was
  not derivable from `hT2nn`,
  since a positive partial sum does not imply a positive last term.)

### 5.6 h2/J2 inputs (1)

`hcap2`

The remaining \(J_2\) bound input; it is the Cauchy--Schwarz/absorption cap
estimate for the \(J_2\) boundary/interior terms, so it must be derived from
H1–H3, the coefficient bounds, and Young's inequality.

### 5.7 hTseq coefficient bounds (10)

`hCminT, hmuTminT, hepsMinT, hmuCminT, hc0cmacT, hCvT,
hmuTlowT, hepslowT, hmuClowT, hWepsT`

These are lower/upper bounds for coefficients entering the `hTseq` reduction;
they are expressed through chosen constants (`CminT`, etc) but their
mathematical content is H2/H3 positivity and boundedness.

### 5.8 hvar coefficient-variation bounds (15)

`hδT1, hδC1, hδW1, hδbT01, hδbTM1, hδbC01, hδbCM1,
hcBT0, hcBTM, hcBC0, hcBCM, hlbT01, hlbTM1, hlbC01, hlbCM1`

The coefficient time-variation bounds used by
`hvar_of_coeff_time_bounds`.  They should follow from the C²/C³ regularity
in H1–H3 and Taylor estimates.

### 5.9 slot/model bounds (12)

`hmuT, hmu, hwT, hwC, hwW, hslopeT, hslopeC, hslopeW,
hb0, hbM, hSa, hSw`

These are bounds used by `hC_of_all_slots`.  They are consequences of the
coefficient bounds in H2/H3 and H1 bounds, not separate paper assumptions.

### 5.10 Gronwall/absorption input (1)

`h2layer`

The per-layer absorbed inequality yielding `hH2`; in the paper it is derived
from the energy absorption step (lines 929–948), not assumed.

## 6. Priority list: what to push next

1. **Connect `FVM.H1/H2/H3/Assumptions` (already defined in
   `FVM/Model/Assumptions.lean`) to the 81 remaining consequences.**
   Currently those structures exist but are unused; the largest remaining gap
   is the bridge from them (plus Taylor expansion and the sampled-grid setup)
   to the scattered coefficient/radius/Taylor bounds of `FVMNew`.
2. **Create `hfam` from H1 + Taylor** (or prove the exact discrete identities
   and residual bounds), and derive `hJ7b`, `hrad`, `hGerr1`, the `hq/hRb/h tR`
   parameter conditions from the actual definitions.
3. **Eliminate proof-choice constants** (bucket C): choose
   \(c_0=\min\{c_{\mathrm{mac}},3/4\}\),
   \(\varepsilon=\min\{1/6,c_0/32\}\) as in line 929, choose
   \(M_0,M_2,c_{\mathcal Y},E_0,\Delta t_0,\kappa\) as in lines 948–974, and
   prove `hsmall`, `h2layer`, `hKmax0`, etc., instead of
   assuming them.
4. **(Done in red18)** initial/energy consistency (`hY0`) was derived from
   `h2layer 0` and the energy definition.
5. **Inline the 3 bookkeeping equalities** (mechanical): remove `hJ...`
   etc. by defining
   the sequences directly in terms of the RHS expressions.
6. **Re-assemble the full Theorem 1 conclusion.** The current endpoint proves
   a weighted energy estimate
   `Hglob(l+1)+E(l+1)+c0·Δt·ΣTseq ≤ 4 M2' e^{8M0 Te} D2`,
   not yet the complete H1/L∞ theorem (Theorem 1 lines 460–475) with
   \(E_0,\Delta t_0,\kappa\) and the final step-size condition (451–459).
   After the above reductions one must add the coercivity/Sobolev step,
   the discrete \(L^\infty\) bound, and the induction closure.

## 7. Short answer

- **Paper-original assumptions:** only (H1)–(H3) (regularity, positivity and
  coefficient bounds) plus the theorem premise that exact and discrete
  solutions solve the corresponding equations; the step-size condition is
  part of Theorem 1's statement, and \(E_0,\Delta t_0,\kappa\), the \(c\)'s,
  \(c_0,\varepsilon,M_0,M_2\) are proof-defined constants, not assumptions.
  An older Lean statement of H1–H3 exists in `FVM/Model/Assumptions.lean`
  (`FVM.H1`, `FVM.H2`, `FVM.H3`, `FVM.Assumptions`), but the `FVMNew`
  endpoint does not use it yet.
- **In the current Lean endpoint:** roughly `hfam/hs` carry the paper premise
  (as discretized objects); `hlN/hdx/hdt/hM/hTe_succ` are basic setup (and
  `Rf,eps0T` are identified with `FVM.Params` fields in red12);
  70 binders are consequences that still need to be proved from H1–H3;
  16 are proof-choice constants/smallness conditions; 3 are pure definition
  equality; there are **no** initial-energy compatibility conditions left.
- **Therefore:** the endpoint is a valid conditional weighted-energy theorem,
  but a full paper-to-Lean Theorem 1 proof still needs the H1–H3 bridge and
  the final norm/step-size assembly.  No Lean proof failure or conflict with
  the paper was found in this audit.
