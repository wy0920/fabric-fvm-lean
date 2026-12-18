# Theorem 1 bridge: what is still missing for end-to-end

This is the honest gap list after goal round 141.  No Lean proof failure or
conflict with the paper has been found; the main theorem is a conditional
weighted-energy result.

## Current best endpoints

* Main interface: `theorem1_endpoint` (`red36`) — **96 explicit binders**.
* Structured sampling interface: `theorem1_endpoint_of_sampledG2` — 85.
* Sampled exact-family interface: `theorem1_endpoint_of_sampledG2Family` — 75
  (requires `2 ≤ M`).
* Same with `D2 ≠ 0` as a family field:
  `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` — **74** explicit binders.
* **New core endpoints** (`SampledG2Core`, six fields: `toG2`, `hM2`,
  `hD2nz`, `hc1,hc2,hc3`): `theorem1_endpoint_of_sampledG2Core` — 75 and
  `theorem1_endpoint_of_sampledG2Core_D2_ne_zero` — 74.  Same binder counts
  as the family endpoints but `hfam,hTex,hCaex,hWex,hfamCv,hfamEps` are
  constructed (not assumed) via `SampledG2Core.family`.
  Caveat: the constructed family is canonical (`CvE=sampledCv`,
  `epsE=sampledEps`, other exact coefficient arrays `0`, residuals defined),
  so the remaining binder types mention this canonical family; these are a
  smaller-interface conditional statement, not a direct weakening of the
  arbitrary-`hfam` family endpoint.

See `ENDPOINT_MATRIX.md` for the exact matrix and caveat: the structured
endpoints are **conditional interfaces**, not a net unrolled-assumption
reduction.

## Taylor-consistency bridges already built (rounds 89–128)

`BRIDGE_TAYLOR.md` indexes the proved generic semidiscrete consistency
bounds for `dtDiff`, `dxDiff`, `DeltaX`, `diffDiv`, `fluxDiv`, sampled
smooth coefficients, and the arbitrary-layer time-space residual prototype.
They are not yet instantiated to the `FVMNew` residual arrays `R1,R2,R3`
or to the endpoint assumptions `hR1b,hR2b,hR3b,hD2b`; this instantiation,
the boundary/nonlinear terms and the continuous solution remain gaps below.

## What `SampledG2` / `SampledG2Family` already provide (as fields)

* `R`, `Wtot`, `Wtilde`, `H2`, `hdx`, `hdt`, `hM`; for the family also
  `hM2 : 2 ≤ M`, `D2`, `hD2nz : D2 ≠ 0`;
* sampling identifications
  `co.Cv = sampledCv p Wtot dx dt`, `co.eps = sampledEps p Wtilde dx dt`,
  `co.Dw = sampledDw p Wtilde dx dt`, `co.epsH = sampledEps p Wtilde dx dt`,
  `co.u = sampledU p dx dt`;
* constant alignments `CminT = h2.Cmin`, `epsMinT = FVM.epsMin p R`,
  `vW = h2.LDw * h2.LW`, `AmaxT = p.eps0*h2.u_max*p.Cva`,
  `AmaxC = p.eps0*h2.u_max`;
* family fields `hfam : ∀k, ExactInteriorData p M N dx dt co k`,
  `hTex/hCaex/hWex`, `hfam.CvE/epsE` sampling identifications,
  `hc1,hc2,hc3 : 0 ≤ c1,c2,c3`;
* range/time/space/membership side conditions (`hWtot`, `hW0`, `hWle`,
  `hWmem`, `hDwmin1`, `hTe`, `hxL`, derived `hx0`).

These yield the discharges listed in `ENDPOINT_MATRIX.md`.

## Remaining 74 explicit binders of the best family endpoint

`hG2F hs hlN hJ7b hEta6 hdKe6 hdD6 hdDw6 hdD06 hdDM6 hrad hc01 heps heps32
hsmall hdA4 hdB4 hdD4 hdDw4 hDivD3 hDivW3 hΔt hAC hBC hCG1 hCGt hEtaSqN hG5
hlam5 hR1b hR2b hR3b hD2b hqeq1 htR1 hq21 hRb21 hGerr1 hcap2 hmuTminT
hmuCminT hc0cmacT hmuTlowT hmuClowT hcBT0 hcBTM hcBC0 hcBCM hδT1 hδC1
hδbT01 hδbTM1 hδbC01 hδbCM1 hlbT01 hlbTM1 hlbC01 hlbCM1 hCnn hEc hmuT hmu
hwT hwC hslopeT hslopeC hslopeW hb0 hbM hSa hSw hKmax0 h2layer hTe_succ`

They fall into three groups:

1. **Taylor/truncation and residual bounds** — `hJ7b, hEta6, hdKe6, hdD6,
   hdDw6, hdD06, hdDM6, hdA4, hdB4, hdD4, hdDw4, hDivD3, hDivW3, hR1b,
   hR2b, hR3b, hD2b, hqeq1, htR1, hq21, hRb21, hGerr1, hcap2, hG5`.
2. **Coefficient/model bounds, variation and slot bounds** — `hrad, hlam5,
   hδT1, hδC1, hδbT01, hδbTM1, hδbC01, hδbCM1, hlbT01, hlbTM1, hlbC01,
   hlbCM1, hmuT, hmu, hwT, hwC, hslopeT, hslopeC, hslopeW, hb0, hbM, hSa,
   hSw, h2layer`.
3. **Chosen constants / smallness / sign conditions** — `hc01, heps, heps32,
   hsmall, hΔt, hAC, hBC, hCG1, hCGt, hEtaSqN, hmuTminT, hmuCminT,
   hc0cmacT, hmuTlowT, hmuClowT, hcBT0, hcBTM, hcBC0, hcBCM, hCnn, hEc,
   hKmax0`.
4. **Setup** — `hs, hlN, hTe_succ`.

## Missing bridge pieces

1. **Concrete continuous model data**: the FVM base layer has `Params`,
   `PhysRange`, `H1/H2/H3`, but no continuous PDE solution structure.
   `ExactExistence.lean` (`exists_exactInteriorData`) shows that for `1 ≤ M` and any
   chosen exact arrays the free residuals `R1,R2,R3` can absorb the
   equations, so `hfam : ExactInteriorData` itself is an **algebraic
   completion**, not an extra existence assumption.  What is still missing
   is the continuous-solution definition and the analytic proof that its
   residuals satisfy the bound hypotheses (`hR1b,. ..,hD2b`) and the
   sampling identifications.
   `SampledG2Family.exists_of_sampledG2` further shows that any `SampledG2`
   plus `2 ≤ M`, `D2 ≠ 0`, nonnegative `c1,c2,c3` and common arrays can be
   completed to a `SampledG2Family` (with the same `toG2`).
2. **Discrete coefficient construction**: `co : DiscCoeffs` is a free record
   of 18 functions and is inhabited for every `M,N`
   (`DiscCoeffsExistence.nonempty_discCoeffs`, e.g. all zeros).  The real gap
   is the continuous formula identifying its fields
   (`D_node, D_half, epsH, Gam, GamS, Gam0, Tin, Tenv, Cain, Caenv`, ...)
   with sampled continuous quantities.  `SampledG2Family` only identifies
   `Cv, eps, Dw, epsH, u` with samples.
   `NewCoeffs` is likewise a free five-function record
   (`nonempty_newCoeffs`); its fields also need continuous formulas.
3. **G2 coefficient identification**: the sampling bridge proves bounds for
   `sampledCv/sampledEps/...`, and `SampledG2Family` states
   `co.Cv = sampledCv`, etc.  It does not construct `co` with these equalities.
4. **G1 (existence/uniqueness of the discrete numerical solution, threshold
   `Δt_sol`)**: after round 308 the coupled scheme is conditionally closed
   under `CoupledStepConditions` (see the round-308 entry below and
   `G1_STATUS.md`); discharging those inequalities from (H1)–(H3) remains
   an analytic gap.  The base layer does contain Taylor
   consistency machinery under `FVM.Consistency` (`Taylor1D`, `TaylorOrder1`,
   `InstantiateTime`, `RadialTrunc*`, `CoupledTrunc`), including
   `time_taylor_data`; what is still missing is the instantiation of these
   remainder bounds into the `FVMNew` residual hypotheses (`hR1b,. ..,hD2b`)
   and the connection to the full continuous solution.
   `FVM/Model/Solvability.lean` records sufficient diagonal conditions
   (`λ ∂_TΓ_ce ≤ 0` for T, `H ≥ 0` for Ca, `ρ(1−ε)/Δt > 0` for W); the
   T condition `λ ∂_TΓ_ce ≤ 0` is not among (H1)–(H3) and would be needed
   for the base M-matrix existence argument.  This is already recorded in
   that file as a missing hypothesis, not a Lean proof failure.
   New base lemmas (rounds 143–144): `tDiag_pos`, `caDiag_pos` (diagonal
   strict positivity) and `radLap_interior_nonpos`, `radLap_zero_nonpos`
   (local maximum principle for the radial Laplacian).  Full discrete
   existence/uniqueness is still not proved.
   Round 145 adds `radial_step_nonpos`, `radLap_neg` and `radial_step_zero`
   (the homogeneous one-step radial problem with zero boundary has only
   the zero grid).
   Round 146 adds `radLap_sub`, `radOp0_sub`, and `radialScheme_unique_on`
   (uniqueness of `RadialScheme` on nodes `0..Mr` under `p.df>0, dr>0,
   dt>0, Mr≥1`).
   Round 148 adds `radialScheme_exists_one` (special `Mr=1`).
   **Round 150 resolves the general radial scheme**: in
   `FVM/Model/RadialExistence.lean`, `radialStepLin` is a finite-dimensional
   linear endomorphism on `Fin (Mr+1) → ℝ`; `radialStepLin_injective`
   follows from `radial_step_zero`, `LinearMap.injective_iff_surjective`
   gives surjectivity, and the resulting recursion proves
   `radialScheme_exists` and `radialScheme_exists_and_unique` (nodes
   `0..Mr`, under `p.df>0, dr>0, dt>0, Mr≥1`).
   The **coupled T/Ca/W system G1 and the threshold `Δt_sol` remain open**.
   Round 151 adds `nonempty_numericalSolution_of_coupled`: any coupled
   solution with its initial data, together with radial existence
   (`p.df>0, dr>0, dt>0, Mr≥1`), yields a `NumericalSolution`; the radial
   component is therefore discharged and only the coupled scheme exists
   as a remaining part of G1.
   Round 152 makes this an exact iff
   (`nonempty_numericalSolution_iff_coupled`): G1 is now reduced exactly to
   the existence of `T,Ca,W` satisfying `CoupledScheme` and
   `CoupledInitial`.
   Round 154 adds for the W operator
   `diffDiv_sub_divX_mul_DeltaX` (equal to the symmetric mean-coefficient
   second difference) and its local maximum principle
   `WOp_nonpos_of_local_max` when `K j + K (j-1) ≥ 0`.
   Round 156 adds `W_boundary_left_nonpos` and `W_boundary_right_nonpos`
   (boundary-flux local maximum signs for the W equation).
   Round 157 assembles the W maximum principle into `W_step_nonpos`,
   `WOp_neg` and `W_step_zero`: the homogeneous one-step W problem with
   `a j > 0`, `K j ≥ 0` has only the zero grid.  The finite-dimensional
   W step operator and the T/Ca max principles remain open.
   Round 158 adds `WOp_add` and `WOp_smul` (linearity of the W diffusion
   operator), preparing the finite-dimensional W step map.
   Round 159 adds `FVM/Model/WExistence.lean` with `WStepFun`,
   `WStepFun_add/smul` and the linear endomorphism `WStepLin`.
   Round 160 adds `WStepLin_injective` and `WStepLin_surjective`
   (W one-step unique solvability under `M≥1`, `a j>0`, `K j≥0`,
   `dx>0`, `dt>0`); the coefficient-threshold identification remains open.
   Round 307 (goal round 1) adds `FVM/Model/TCaExistence.lean`:
   `TStepFun/TStepLin` and `CaStepFun/CaStepLin` are solved under explicit
   strict diagonal and mesh-Peclet hypotheses. For `T`: `d j = tDiag > 0`,
   `|b i|*dx/2 ≤ K i` for interfaces `i<M`, and nonnegative Robin diagonal
   terms. For `Ca`: `d j = caDiag > 0`, `|c i|*dx ≤ D i` for `i<M`, and
   nonnegative boundary diagonal terms. Both give homogeneous maximum
   principles, trivial kernels, surjectivity, arbitrary-RHS existence and
   affine unique solvability (`T_step_zero`, `TStepLin_injective`,
   `TStep_exists_solution`, `TStep_affine_existsUnique`, and the `Ca`
   analogues). These extra hypotheses are not yet discharged from
   (H1)–(H3) or `Δt_sol`, and the generic rows are not yet identified with
   the actual `co` arrays; coupled time recursion remains open.
   Round 308 (goal round 2) adds `FVM/Model/CoupledExistence.lean`:
   every interior and boundary row of `CoupledScheme` is identified with
   `TStepLin`, `CaStepLin`, and `WStepLin`; `CoupledStepConditions`
   collects explicit sufficient conditions; and recursive `tSeq`,
   `caSeq`, `wSeq` yield `coupledScheme_exists_of_conditions`,
   `coupledScheme_unique_on_of_conditions`, and
   `coupledScheme_exists_and_unique_of_conditions`. Combined with radial
   existence, `nonempty_numericalSolution_of_conditions` gives a
   `NumericalSolution`. Thus G1 is closed conditional on
   `CoupledStepConditions`; discharging those inequalities from
   (H1)–(H3) and the step-size threshold is the remaining G1 task.
   Round 309 (goal round 3) adds `FVM/Model/G1Uniform.lean`:
   `CoupledUniformBounds` collects uniform sufficient bounds
   (`cMin`, a bound on `λ∂_TΓ_ce`, `epsMin`, `eps < 1`, `H ≥ 0`,
   `Kmin`, `B_T` with `B_T dx/2 ≤ Kmin`, `Dmin`, `B_C` with
   `B_C dx ≤ Dmin`, endpoint `D_node > 0`, and `D_w ≥ 0`).
   `CoupledUniformBounds.toStepConditions` derives the per-layer
   `CoupledStepConditions`; `coupledScheme_exists_and_unique_of_uniform_bounds`
   and `nonempty_numericalSolution_of_uniform_bounds` are conditional
   G1 wrappers.  These uniform bounds are still explicit sufficient
   hypotheses, not consequences of (H1)–(H3) established here.
   Round 310 (goal round 4) replaces the round-309 sign assumption
   `λ∂_TΓ_ce ≤ 0` by the time-step threshold
   `σ := λ∂_TΓ_ce ≤ sigmaMax`, `dt * sigmaMax < cMin`, which directly
   proves `C_v/dt − σ ≥ cMin/dt − sigmaMax > 0`.  This aligns the
   diagonal step with an explicit `Δt_sol`-type condition rather than an
   extra sign assumption.  The wrapper statements and counts are unchanged.
   Round 311 (goal round 5) records the scope distinction: the endpoint's
   `hs` is `CoupledSchemeNew`, not the `CoupledScheme` used in
   `FVM.Model` G1 results.  `FVMNew/G1NewBridge.lean` proves the exact
   equivalence and G1 transfer only in the degenerate frozen-linearization
   case (`nc.kappa=0`, `dTGam=H=0`, `Gam=Gam0`, matched `GamS`, and
   boundary `D_half=D_node≠0`): `coupledSchemeNew_iff_coupledScheme_of_kappa_zero`,
   `coupledSchemeNew_exists_and_unique_of_kappa_zero`.
   General `CoupledSchemeNew` existence/uniqueness remains an open G1 gap.
   Round 312 (goal round 6) adds `FVMNew/G1Nonvacuous.lean`: a concrete
   `M=N=1`, `dx=dt=1` coefficient record proves
   `goodDiscCoeffs_uniformBounds` and, via the bridge,
   `coupled_schemeNew_exists_trivial` for every initial grid.  This shows
   the conditional G1 assumptions are consistent and non-vacuous; it does
   not prove the general new scheme's existence/uniqueness.
   Round 313 (goal round 7) strengthens the frozen bridge with
   `frozenOldCoeffs co nc` (`Gam0 := co.Gam`,
   `GamS := −(1−ε) nc.beta`):
   `coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs` and
   `coupledSchemeNew_exists_and_unique_frozenOldCoeffs` need only
   `kappa=0`, `dTGam=H=0`, and boundary `D_half=D_node≠0`; the original
   `Gam=Gam0` and pre-matched `GamS` assumptions are removed.  FVMNew
   theorem count 862→864, all-Lean 1084→1086; build 18716 jobs; audit `OK`.
   Round 314 (goal round 8) adds `FVMNew/G1Sampled.lean`:
   `SampledG2G1Bounds G` collects the remaining explicit bounds
   (`lam*dTGam≤sigmaMax`, `dt*sigmaMax<h2.Cmin`, `H≥0`, `Ke≥Kmin>0`,
   `AmaxT dx/2≤Kmin`, `D_half≥Dmin>0`, `AmaxC dx≤Dmin`, boundary
   `D_node>0`).  `SampledG2G1Bounds.toUniformBounds` constructs
   `CoupledUniformBounds` using `G.CvT/epsLowT/epsUpperT/AT3/AC3/WW`;
   `coupledScheme_exists_and_unique_of_sampledG2G1` and
   `nonempty_numericalSolution_of_sampledG2G1` give conditional old-scheme
   G1 and `NumericalSolution` on the `SampledG2` interface.  FVMNew
   theorem count 864→866, all-Lean 1086→1088; build 18718 jobs; audit `OK`.
   Round 315 (goal round 9) adds
   `coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen`: the
   `SampledG2` G1 bounds composed with the frozen-linearization bridge
   yield conditional `CoupledSchemeNew` existence/uniqueness in that
   special case.  FVMNew theorem count 866→867, all-Lean 1088→1089.
   Round 316 (goal round 10) adds `FVMNew/Theorem1OneLe.lean` and alias
   `theorem1_endpoint_of_eq_one` (89 binders).  For `M=1` it uses
   `Finset.Ico 1 M = ∅` to eliminate `hdD4,hdDw4,hDivD3,hDivW3`, sets
   `KCa=KW=KD=0`, and calls `red36` without `hKCa,hKW,hKD`.  The audit
   now covers ten endpoints; FVMNew theorem count 867→868, all-Lean
   1089→1090, build 18720 jobs.
   Round 317 (goal round 11) adds `Theorem1OneLeD2ne.lean` and alias
   `theorem1_endpoint_of_eq_one_D2_ne_zero` (89 binders), replacing
   `hD2pos` by `D2≠0` in the `M=1` branch via
   `theorem1_of_exactFamily_red36_D2_ne_zero`.  The audit now covers
   eleven endpoints; FVMNew theorem count 868→869, all-Lean 1090→1091,
   build 18722 jobs.
   Round 318 (goal round 12) adds `FVMNew/D2ZeroM1.lean`: for `M=1`
   and `D2=0`, the empty `Ico 1 M` sum leaves only the nonnegative
   error-square part of `hD2b` bounded by zero.  With `c1,c2,c3≠0`,
   `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1`,
   `dtDiff_eq_zero_all_of_hD2b_D2_zero_M1`, and
   `dtDiff_eq_zero_of_hD2b_D2_zero_M1` show that all three exact time
   differences vanish (without needing `hdKe6/hdD6/hdDw6`).  FVMNew
   theorem count 869→872, all-Lean 1091→1094; build 18724 jobs; audit `OK`.
   Round 319 (goal round 13) adds `FVMNew/D2ZeroTimeIndependent.lean`:
   `grid_time_independent_of_dtDiff_eq_zero` upgrades vanishing
   `dtDiff` to layer-zero equality; with common `Tex/Caex/Wex`,
   `exact_time_independent_of_hD2b_D2_zero_M1` and the `2≤M` counterpart
   `exact_time_independent_of_hD2b_D2_zero` show all exact arrays are
   time-independent.  FVMNew theorem count 872→875, all-Lean 1094→1097;
   build 18726 jobs; audit `OK`.  These are still necessary conditions.
   Round 320 (goal round 14) adds `FVMNew/Theorem1OneSampledG2.lean` and
   alias `theorem1_endpoint_of_eq_one_sampledG2` (79 binders): the `M=1`
   branch on the `SampledG2` interface, discharging the sampled
   coefficient bounds via `G.CvT/epsLowT/epsUpperT/WW/AT3/AC3`.  Audit
   covers twelve endpoints; FVMNew theorem count 875→876, all-Lean
   1097→1098; build 18728 jobs.
   Round 321 (goal round 15) adds `FVMNew/Theorem1SampledG2D2ne.lean`
   and alias `theorem1_endpoint_of_sampledG2_D2_ne_zero` (85 binders):
   `SampledG2` endpoint with `hD2pos` replaced by `D2≠0`.  Audit covers
   thirteen endpoints; FVMNew theorem count 876→877, all-Lean
   1098→1099; build 18730 jobs.
   Round 322 (goal round 16) adds `FVMNew/Theorem1OneSampledG2D2ne.lean`
   and alias `theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero`
   (79 binders): `M=1` `SampledG2` endpoint with `D2≠0`.  Audit covers
   fourteen endpoints; FVMNew theorem count 877→878, all-Lean
   1099→1100; build 18732 jobs.
   Round 323 (goal round 17) adds `FVMNew/G1NewTriangular.lean` and
   proves `coupledSchemeNew_exists_of_kappa_zero_H_zero`: with
   `CoupledUniformBounds p dx dt (frozenOldCoeffs co nc)`, `kappa=0`,
   `H=0`, and matched boundary diffusivities, arbitrary `co.dTGam` is
   allowed and a `CoupledSchemeNew` solution is constructed via
   `tSeq`/`caSeq`/`wSeq`.  This extends the frozen bridge but is only
   existence (no uniqueness yet).  FVMNew theorem count 878→879,
   all-Lean 1100→1101; build 18734 jobs; audit `OK`.
   Round 324 (goal round 18) adds `FVMNew/G1NewTriangularWitness.lean`:
   the concrete `triDiscCoeffs` record (`dTGam=lam=1`, `dx=1`,
   `dt=1/2`, `sigmaMax=1`) satisfies `CoupledUniformBounds` and yields
   `coupledSchemeNew_exists_triangular_witness` for every initial grid.
   This shows the triangular extension is non-vacuous and actually uses
   nonzero `dTGam`.  FVMNew theorem count 879→881, all-Lean 1101→1103;
   build 18736 jobs; audit `OK`.
   Round 325 (goal round 19) adds two existential corollaries in the
   witness file: uniform bounds and a new-scheme solution can be chosen
   with `co.dTGam` not identically zero.  FVMNew theorem count 881→883,
   all-Lean 1103→1105; build 18736 jobs.
   `BridgeTaylor.abs_dtDiff_sub_deriv_le` now rewrites the time-Taylor
   bound in the FVMNew `dtDiff` form on a sampled time table.
   `BridgeTaylor.abs_dxDiff_sub_deriv_le` gives the spatial counterpart in
   FVMNew `dxDiff` form.
   `BridgeTaylor.diffDiv_const` rewrites constant-coefficient `diffDiv` as
   the three-point central second difference over `dx²`.
   `BridgeTaylor2.abs_centralSecondDiff_sub_iteratedDeriv_two_le` gives the
   second-order Taylor remainder `±M3*dx/3`, with the `diffDiv` sampled-grid
   corollary `abs_diffDiv_one_sample_second_deriv_le`.
   `BridgeOperators.lean` adds the elementary identities `divX_const`,
   `DeltaX_eq_dxDiff_add`, and `fluxDiv_const`.
   Its `dxDiff_sample` and `DeltaX_sample` unfold these operators on the
   sampled grid `i ↦ ψ(i*dx)`.
   `BridgeTaylor2.abs_centralDiff_sub_deriv_le` gives the symmetric
   difference quotient first-derivative bound `±M3*dx²/6`, with the
   `DeltaX` sampled-grid corollary `abs_DeltaX_sample_sub_deriv_le`.
   `BridgeOperators.abs_fluxDiv_const_sample_sub_deriv_le` combines this
   with `fluxDiv_const` to bound the constant-coefficient `fluxDiv`
   consistency error by `|a|*M3*dx²/6`.
   `BridgeOperators.diffDiv_variable_eq` splits variable-coefficient
   `diffDiv` into the constant-coefficient central second difference plus
   the coefficient-variation correction term.
   `abs_diffDiv_variable_sub_const_second_le` bounds its residual against
   `K_j*φ''` by `|K_j|*M3*dx/3` plus that correction term.
   With `|K_j-K_{j-1}| ≤ LK*dx` and `|φ(j*dx)-φ((j-1)*dx)| ≤ G*dx`, the
   quantified form `abs_diffDiv_variable_sub_const_second_le_of_bounds`
   gives the clean bound `|K_j|*M3*dx/3 + LK*G`.
   `abs_sampled_shift_diff_le` bounds the sampled shift by
   `dx|φ'|+M2*dx²/2`, yielding the smoothed bound
   `abs_diffDiv_variable_sub_const_second_le_of_smooth`.
   `BridgeOperators.fluxDiv_variable_eq` similarly decomposes variable-
   coefficient `fluxDiv` into `K_j*DeltaX` plus a coefficient-variation
   correction at the left face.
   `abs_fluxDiv_variable_sub_const_deriv_le` combines this with the `DeltaX`
   Taylor bound to give the variable-coefficient flux consistency residual
   `|K_j|*M3*dx²/6 + LK*|avg v(j-1)|`.
   `abs_avg_le` and `abs_fluxDiv_variable_sub_const_deriv_le_pointwise`
   replace that average by the explicit sample bound
   `(|φ((j-1)dx)|+|φ(jdx)|)/2`.
   `abs_spatial_variable_operator_sub_le` combines the variable-coefficient
   advection and diffusion estimates into a single spatial residual bound
   against `K_j*φ' + D_j*φ''`.
   `abs_avg_sample_sub_point_le` bounds the sampled `avg` at `j-1` relative
   to the node value `φ(j*dx)` by half the one-step Taylor remainder.
   `abs_fluxDiv_variable_sub_const_deriv_le_centered` uses this to rewrite
   the variable-coefficient flux residual around `φ(j*dx)`.
   `abs_spatial_variable_operator_sub_le_centered` uses the centered flux
   bound in the combined advection-diffusion spatial residual estimate.
   `abs_time_plus_spatial_residual_le` combines the time Taylor bound with
   this spatial residual as a first semidiscrete-residual prototype.
   `BridgeOperators.divX_mul_eq` adds the discrete product rule for `divX`.
   `fluxDiv_eq_divX_avg` and `fluxDiv_divX_mul_eq` give the
   `divX(K * avg v)` rewriting and its product form.
   `divX_avg_eq_DeltaX` identifies `divX(avg v)` with the centred slope
   `DeltaX v` for `j ≥ 1`.
   `abs_fluxDiv_variable_sub_const_deriv_le_divX` gives a product-rule flux
   estimate without a coefficient Lipschitz assumption.
   `abs_spatial_variable_operator_sub_le_noLip` combines it with the
   non-Lipschitz `diffDiv` decomposition into a full spatial residual bound.
   `abs_diffDiv_const_sub_second_le` specializes the diffusion bound to
   constant coefficient `d`: `|d|*M3*dx/3`.
   `abs_spatial_const_operator_sub_le` combines the constant-coefficient
   advection and diffusion Taylor bounds into one spatial residual.
   `abs_time_plus_spatial_const_residual_le` adds the time Taylor bound to
   this constant-coefficient spatial residual.
   `divX_eq_dxDiff_pred` and `abs_divX_sample_sub_deriv_le` identify
   `divX` with `dxDiff` at `j-1` and bound the sampled coefficient
   derivative error by `M2*dx/2`.
   `abs_divX_sample_le` and `abs_fluxDiv_variable_sample_sub_const_deriv_le`
   substitute this into the variable flux estimate, giving its
   coefficient-derivative form.
   `abs_diffDiv_variable_sample_sub_const_second_le` gives the analogous
   sampled-smooth-coefficient derivative form for the diffusion term.
   `abs_spatial_variable_sample_operator_sub_le` combines the two into a
   fully continuous-coefficient spatial residual bound.
   `abs_time_plus_spatial_variable_sample_residual_le` adds the time
   Taylor bound to form the fully continuous-coefficient time-space
   semidiscrete residual prototype.
   `BridgeTaylor.abs_dtDiff_at_sub_deriv_le` states the time-Taylor bound at
   an arbitrary layer `k` (not only layer 0).
   `abs_time_plus_spatial_variable_sample_residual_at_le` combines it with
   the continuous-coefficient spatial bound for arbitrary `(k,j)`.
   `abs_dxDiff_sample_zero_sub_deriv_le` and `abs_dxDiff_sample_zero_le`
   provide boundary one-sided difference Taylor bounds for `dxDiff ... 0`.
   `abs_boundary_diffusion_flux_zero_sub_deriv_le` and
   `abs_boundary_diffusion_flux_pred_sub_deriv_le` give first boundary
   diffusion-flux residual prototypes `(2/dx)*D0*dxDiff` with error
   `|D0|*M2`.
   `abs_boundary_convection_diffusion_zero_sub_deriv_le` combines boundary
   convection and diffusion with error `|a|*M2*dx/2 + |D0|*M2`.
   `abs_boundary_convection_diffusion_pred_sub_deriv_le` is its right-boundary
   `dxDiff (j-1)` version.
   `abs_boundary_robin_zero_sub_deriv_le` and
   `abs_boundary_robin_pred_sub_deriv_le` include the boundary Robin terms
   from `hTb0/hTbM` and `hCab0/hCabM`.
   `abs_boundary_diffusion_flux_pred_neg_sub_deriv_le` covers the negative
   right-boundary diffusion sign of `hWbM`.
   `abs_boundary_T_zero_residual_le` combines the arbitrary-layer time
   difference with the left T boundary convection-diffusion-Robin term.
   `abs_boundary_T_pred_residual_le` gives its right-boundary `dxDiff (j-1)`
   counterpart matching `hTbM`/`hCabM`.
   `abs_boundary_W_zero_residual_le` and `abs_boundary_W_pred_residual_le`
   give the analogous W boundary time-space prototypes.
5. **Final norm/step-size assembly** (`H1` norm estimates, `E0`, `Δt0`, `κ`,
   step-size conditions) is not connected to the weighted-energy endpoint.
6. **Degenerate branches**: main endpoint still assumes `1 ≤ M`; the
   `M = 1` branch is now closed by `theorem1_endpoint_of_eq_one` (89
   binders), while
   `0 < D2` (the `D2 = 0` branch is open; the `D2 ≠ 0` endpoint excludes it).
   `M1Branch.lean` records that for `M = 1`, `Ico 1 1 = ∅`, the `hD2b`
   `Ksum` contribution vanishes (`M1_hD2b_reduce`), and the `Ico 1 M`
   bounds `hDivD3,hDivW3,hdD4,hdDw4` are vacuous.
   `D2ZeroBranch.lean` (`Ksum_eq_zero_of_hD2b_D2_zero`) records a necessary
   condition for `D2 = 0`: for `2 ≤ M`, `hD2b` forces `K1s = K2s = K3s = 0`.
   Its corollary `coeff_diff_eq_zero_of_hD2b_D2_zero` further gives
   `dKeT = dDCa = dDwW = 0` on `range M` (exact and discrete coefficients
   agree).
   With `c1,c2,c3 ≠ 0`, `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero` also makes
   the three `k = 0` time-difference `l2sq` terms vanish.
   `dtDiff_eq_zero_of_hD2b_D2_zero` upgrades this to pointwise
   `dtDiff dt (hfam 0).Tex/Caex/Wex 0 j = 0` for all `j ≤ M`.
   `dtDiff_eq_zero_all_of_hD2b_D2_zero` extends this to every time layer
   `k`: under `D2 = 0` the exact `Tex,Caex,Wex` sequences are
   time-independent on the whole grid.
   `D2_zero_necessary_conditions` packages both conclusions.

## Practical next work

The structured-interface frontier is saturated: further shrinking the
explicit binder count by adding fields to `SampledG2Family` would not
advance the actual end-to-end proof.  Real progress requires constructing
the missing continuous-solution/exact-family data (items 1–3) and discharging
the analytic bounds above from H1–H3, or closing the remaining `D2 = 0`
branch (item 6; `M=1` is closed by round 316).
