# G1 status (after goal round 27 / repository round 332)

G1 is the existence/uniqueness of the discrete numerical solution, including
the radial scheme and the coupled T/Ca/W scheme.  This note records what is
proved in Lean and what remains open.

## Proved: radial scheme (general Mr)

In `fvm_new/FVM/Model/RadialExistence.lean`, under
`Mr ≥ 1`, `p.df > 0`, `dr > 0`, `dt > 0`:

* `radialStepLin` is the finite-dimensional linear endomorphism of
  `(Fin (Mr+1) → ℝ)` encoding one implicit radial step.
* `radialStepLin_injective` follows from the local maximum principle
  (`radLap_interior_nonpos`, `radLap_zero_nonpos`) and the homogeneous
  zero-step theorem `radial_step_zero`.
* Finite-dimensional `LinearMap.injective_iff_surjective` yields
  surjectivity, and recursion over time gives:
  * `radialScheme_exists : ∃ C, RadialScheme p Mr dr dt C`;
  * `radialScheme_exists_and_unique` combines existence with
    `radialScheme_unique_on` (two solutions agree on nodes `0..Mr`).

Earlier ingredients in `FVM/Model/Solvability.lean`:
`tDiag_pos`, `caDiag_pos`, `radLap_interior_nonpos`, `radLap_zero_nonpos`,
`radial_step_nonpos`, `radLap_neg`, `radial_step_zero`,
`radLap_sub`, `radOp0_sub`, `radialScheme_unique_on`,
`radialScheme_exists_one` (special `Mr=1`).
For the coupled W equation, round 154 adds the identity
`diffDiv_sub_divX_mul_DeltaX`:
`diffDiv dx K v j - divX dx K j * DeltaX dx v j
 = ((K j + K (j-1))/2) * (v(j+1)-2v j+v(j-1))/dx²` (`j≥1`, `dx≠0`),
and the local maximum principle `WOp_nonpos_of_local_max` under
`K j + K (j-1) ≥ 0`.  This is a first step toward the W one-step
existence/injectivity argument.
Round 156 adds the boundary pieces `W_boundary_left_nonpos` and
`W_boundary_right_nonpos`: at a local maximum the W boundary fluxes
`(2/dx)*K0*dxDiff 0` and `-((2/dx)*K*dxDiff (M-1))` are nonpositive when
the boundary diffusion coefficients are nonnegative.
Round 157 assembles this into `W_step_nonpos` and `W_step_zero`
(`WOp_neg` gives oddness): if `a j > 0`, `K j ≥ 0`, and the homogeneous
one-step W equations hold (zero old layer), then every node of the new
layer is zero.  This covers the W component of the single-step kernel;
constructing the finite-dimensional W step operator and the T/Ca analogue
remain open.
Round 158 adds the W operator linearity lemmas `WOp_add`, `WOp_smul`, a
preparation for packaging the W step as a finite-dimensional linear map.
Round 159 adds `FVM/Model/WExistence.lean`: `WStepFun` on
`Fin (M+1) → ℝ`, the additivity/homogeneity proofs `WStepFun_add/smul`,
and the finite-dimensional real linear endomorphism `WStepLin`.
Injectivity from `W_step_zero` and the resulting surjectivity/existence
are the next step.
Round 160 completes this step: `WStepLin_injective` follows from
`W_step_zero`, and finite-dimensional `LinearMap.injective_iff_surjective`
gives `WStepLin_surjective`.  Therefore, under `M≥1`, `a j>0`, `K j≥0`,
`dx>0`, `dt>0`, the one-step W implicit linear problem is uniquely
solvable for every right-hand side.  The nonlinear threshold conditions
that identify `a` and `K` with the actual coefficients, and the T/Ca
analogues, remain open.

## Proved: generic temperature and vapor one-step operators (round 307)

`fvm_new/FVM/Model/TCaExistence.lean` extends the finite-dimensional
programme to the homogeneous `T` and `Ca` stencils obtained after moving
all new-layer unknowns to the left.

* `TStepFun`/`TStepLin`: finite-vector temperature step with Robin
  diagonal terms `r0,rM`. Under `M ≥ 1`, `dx > 0`, `d j > 0`,
  `|b i| * dx / 2 ≤ K i` for every interface `i < M`, and `r0,rM ≥ 0`,
  the homogeneous step has only the zero solution
  (`T_step_nonpos`, `T_step_zero`). Hence `TStepLin` is injective,
  surjective, and every right-hand side (and affine step) is uniquely
  solvable (`TStepLin_injective`, `TStepLin_surjective`,
  `TStep_exists_solution`, `TStep_affine_existsUnique`).
* `CaStepFun`/`CaStepLin`: finite-vector vapor step using the symmetric
  mean-coefficient diffusion stencil. Under `M ≥ 1`, `dx > 0`,
  `d j > 0`, `|c i| * dx ≤ D i` for every interface `i < M`, and
  `r0,rM ≥ 0`, the same chain is proved
  (`Ca_step_nonpos`, `Ca_step_zero`, `CaStepLin_injective`,
  `CaStepLin_surjective`, `CaStep_exists_solution`,
  `CaStep_affine_existsUnique`).

The hypotheses are explicit sufficient coefficient inequalities: for `T`,
`d` is `tDiag` and `b` is the advective coefficient; for `Ca`, `d` is
`caDiag`, `c` is the advective coefficient and `D` is `D_half`. The
mesh-Peclet inequalities and strict diagonal positivity are not yet
derived from (H1)–(H3), and the generic operators have not yet been
identified row-by-row with the actual `co` arrays of `CoupledScheme`.
No Lean proof failed and no contradiction with the paper has been
established; these remain hypotheses/gaps.

## Proved: actual coupled scheme existence and uniqueness (round 308)

`fvm_new/FVM/Model/CoupledExistence.lean` (1300+ lines) performs the
row-by-row identification with the actual `co` arrays of `CoupledScheme`
and closes the conditional recursion.

* `tDiagArr`, `tAdvArr`, `tDiffArr`, `tRhs`, `caDiagArr`, `caAdvArr`,
  `caDiffArr`, `caRhs`, `wCoeffExt`, `wDiffExt`, `wRhs` define the actual
  one-step coefficients and right-hand sides.
* The `*_of_step` and `*_to_step`, `*_to_step_row` lemmas identify every
  interior and boundary row of all three equations with `TStepLin`,
  `CaStepLin`, `WStepLin`.  They are purely algebraic/time-layer
  statements (with ordinary `dx>0`, `dt>0` and boundary nonvanishing).
* `CoupledStepConditions` collects explicit sufficient conditions for all
  layers `k < N`: strict positivity of `tDiag` and `caDiag`, the
  mesh-Peclet inequalities
  `|ε_H u C_va| Δx / 2 ≤ K_e` (T) and `|ε_H u| Δx ≤ D_half` (Ca),
  `D_node k 0 > 0`, `D_node k M > 0`, `ρ(1−ε)>0`, and `D_w ≥ 0`.
* `tNext`, `caNext`, `wNext` choose one-step solutions and `tSeq`,
  `caSeq`, `wSeq` recurse over all natural-number layers (stuttering
  after `N`).  `coupledScheme_exists_of_conditions` proves
  `∃ T Ca W, CoupledScheme … ∧ CoupledInitial …`.
* `T_step_eq_tNext`, `Ca_step_eq_tNext`, `W_step_eq_tNext` and the
  `*Next_congr_nodes` lemmas prove that every scheme solution must use
  the same next layer; `coupledScheme_unique_on_of_conditions` proves
  node-wise uniqueness on `0 ≤ k ≤ N`, `0 ≤ j ≤ M`;
  `coupledScheme_exists_and_unique_of_conditions` packages both.
* `nonempty_numericalSolution_of_conditions` combines existence with
  radial `radialScheme_exists`, hence gives a `NumericalSolution` under
  `CoupledStepConditions` plus radial positivity.

This closes G1 **conditional on `CoupledStepConditions`**.  These
conditions are sufficient and still have to be derived from (H1)–(H3)
and the step-size threshold; the file does not assert they are necessary.

## Proved: reduction to uniform coefficient bounds (rounds 309–310)

`fvm_new/FVM/Model/G1Uniform.lean` introduces `CoupledUniformBounds`, a
layer-independent set of explicit sufficient bounds:

* `C_v ≥ c_min > 0`, `σ := λ ∂_TΓ_ce ≤ σ_max`, and
  `Δt · σ_max < c_min` (an explicit time-step threshold replacing the
  round-309 sign assumption `λ ∂_TΓ_ce ≤ 0`, which is the special case
  `σ_max = 0`);
* `ε ≥ ε_min > 0`, `ε < 1`, `H ≥ 0`;
* `K_e ≥ K_min > 0` and `|ε_H u C_va| ≤ B_T` with
  `B_T Δx / 2 ≤ K_min`;
* `D_half ≥ D_min > 0` and `|ε_H u| ≤ B_C` with `B_C Δx ≤ D_min`;
* boundary `D_node k 0 > 0`, `D_node k M > 0`, and `D_w ≥ 0`.

`CoupledUniformBounds.toStepConditions` constructs
`CoupledStepConditions` from these bounds using `tDiag_pos`,
`caDiag_pos`, and the two mesh inequalities.  The wrappers
`coupledScheme_exists_and_unique_of_uniform_bounds` and
`nonempty_numericalSolution_of_uniform_bounds` give conditional
existence, node-wise uniqueness, and a `NumericalSolution` directly from
the uniform bounds.  The bounds are still sufficient assumptions, not
derived from (H1)–(H3); in particular the two mesh-Peclet inequalities
and `D_node > 0` remain explicit.

Round 310 updates `CoupledUniformBounds.toStepConditions`: instead of
calling `tDiag_pos` with a nonpositive sign it proves
`C_v / Δt − σ ≥ c_min / Δt − σ_max > 0` directly from
`Δt · σ_max < c_min`.  The fields `hTsign` are now `sigmaMax`,
`hSigma_le`, and `hdtSigma`; all wrapper theorem statements are unchanged.

## Scope correction and degenerate `CoupledSchemeNew` bridge (round 311)

The main endpoint `FVMNew.theorem1_endpoint` assumes
`hs : CoupledSchemeNew` (linearized `Γ_ce`/`Γ_s` in the new `T,C_a`).
All `FVM.Model` G1 results through round 310 concern the earlier
`CoupledScheme` with frozen sources.  Thus those results do **not** by
themselves discharge the main endpoint's `hs`; the general
`CoupledSchemeNew` existence/uniqueness problem remains open.

`FVMNew/G1NewBridge.lean` records the first exact bridge.  Under the
degenerate identities

* `nc.kappa = 0` (so `sC = sT = 0`, `s0 = −(1−ε)β`);
* `co.dTGam = 0`, `co.H = 0`, `co.Gam = co.Gam0`;
* `co.GamS = −(1−ε) β`;
* `co.D_half k 0 = co.D_node k 0`,
  `co.D_half k (M−1) = co.D_node k M` (and nonzero boundary values),

the two schemes are equivalent for the same arrays:
`coupledSchemeNew_iff_coupledScheme_of_kappa_zero`.  Consequently
`coupledSchemeNew_exists_and_unique_of_kappa_zero` transfers the
`CoupledUniformBounds` existence/uniqueness result to
`CoupledSchemeNew` in this frozen-linearization case.  This is only a
sanity/starting bridge, not the general new-scheme G1 theorem.

## Proved: reduction of G1 to the coupled scheme

In the same file, under the same radial positivity hypotheses and for
arbitrary `M,N,dx,dt,dr,co,T0,Ca0,W0`:

* `nonempty_numericalSolution_of_coupled`: a coupled solution with matching
  initial data plus the radial existence theorem constructs a
  `NumericalSolution`;
* `nonempty_numericalSolution_iff_coupled`:
  `Nonempty NumericalSolution ↔ ∃ T Ca W, CoupledScheme … ∧ CoupledInitial …`.

Thus the radial component is fully discharged, and round 308 discharges
the coupled T/Ca/W existence/uniqueness step conditionally on the stated
coefficient conditions.

## Still open

* Deriving `CoupledStepConditions` (or the uniform sufficient bounds of
  `G1Uniform.lean`) from the paper's assumptions and threshold
  hypotheses.  The diagonal sign conditions recorded in
  `FVM/Model/Solvability.lean`:
  `λ ∂_TΓ_ce ≤ 0` (T), `H ≥ 0` (Ca), `ρ(1−ε)/Δt > 0` (W).  The T sign
  condition is not among (H1)–(H3); it was already recorded as an
  additional condition in that file, not as a Lean proof failure.
  The new rounds also expose sufficient mesh-Peclet inequalities
  `|ε_H u C_va| Δx / 2 ≤ K_e` for `T` and
  `|ε_H u| Δx ≤ D_half` for `Ca`; their derivation from the paper's
  assumptions or the step-size threshold is still open.
* `Δt_sol` threshold estimates and the final H1-norm step-size assembly.
* General existence/uniqueness for `CoupledSchemeNew`: the triangle
  coupling through `gamCE` and `gamS`, and the different boundary flux
  factor (`D_node` vs `D_half`) must be handled beyond the degenerate
bridge of round 311.  No Lean proof failure or paper contradiction is
  asserted here.

## Proved: non-vacuity witness (round 312)

`FVMNew/G1Nonvacuous.lean` defines `goodDiscCoeffs` and
`zeroNewCoeffs` on `M = N = 1`, `dx = dt = 1`, and proves
`goodDiscCoeffs_uniformBounds : Nonempty (CoupledUniformBounds p 1 1 (goodDiscCoeffs 1 1))`
for every `p : Params`.  Consequently
`coupled_schemeNew_exists_trivial` gives an explicit model in which
`CoupledSchemeNew` has a solution for every initial grid `T0,Ca0,W0`
(through the frozen-linearization bridge).  This shows the conditional
G1 assumptions are consistent/non-vacuous; it is a witness result, not
the general `CoupledSchemeNew` G1 proof.

## Round 313: removed two preconditions from the frozen bridge

Added `frozenOldCoeffs co nc`: it copies `co` and sets
`Gam0 := co.Gam` and `GamS := −(1−ε) nc.beta`.  The strengthened theorem
`coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs` proves
`CoupledSchemeNew … co nc ↔ CoupledScheme … (frozenOldCoeffs co nc)`
under only `nc.kappa=0`, `co.dTGam=0`, `co.H=0`, boundary
`D_half=D_node≠0`.  The original preconditions `co.Gam=co.Gam0` and a
pre-matched `co.GamS` are no longer needed: they are supplied by the
constructed frozen record.  The wrapper
`coupledSchemeNew_exists_and_unique_frozenOldCoeffs` transfers
`CoupledUniformBounds` existence/uniqueness directly, and
`G1Nonvacuous.lean` now uses this stronger wrapper.

## Round 314: G1 bounds interface on top of `SampledG2`

`FVMNew/G1Sampled.lean` connects the G1 uniform bounds to the structured
sampled interface `SampledG2`.  The structure `SampledG2G1Bounds G`
collects only the remaining explicit bounds:

* `sigmaMax`, `co.lam*co.dTGam ≤ sigmaMax`, `dt*sigmaMax < G.h2.Cmin`;
* `H ≥ 0`;
* `Kmin > 0`, `Kmin ≤ co.Ke`, `AmaxT * dx / 2 ≤ Kmin`;
* `Dmin > 0`, `Dmin ≤ co.D_half`, `AmaxC * dx ≤ Dmin`;
* boundary `co.D_node k 0 > 0`, `co.D_node k M > 0`.

`SampledG2G1Bounds.toUniformBounds` constructs `CoupledUniformBounds`
using `G.CvT`, `G.epsLowT`, `G.epsUpperT`, `G.AT3`, `G.AC3`, and
`G.WW` for the fields already supplied by `SampledG2`/H2.  The two
theorem wrappers `coupledScheme_exists_and_unique_of_sampledG2G1` and
`nonempty_numericalSolution_of_sampledG2G1` then yield conditional
existence/uniqueness and a `NumericalSolution`.  The remaining fields of
`SampledG2G1Bounds` are still analytic inputs, not consequences of
(H1)–(H3) proved here.

Round 315 adds
`coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen`: for the
frozen-linearization case (`co.dTGam=0`, `co.H=0`, `nc.kappa=0`,
boundary `D_half=D_node≠0`), the `SampledG2` interface plus
`SampledG2G1Bounds` gives existence and node-wise uniqueness directly
for `CoupledSchemeNew`.  It composes `SampledG2G1Bounds.toUniformBounds`
with the strengthened `frozenOldCoeffs` bridge; it is still the frozen
special case, not general `CoupledSchemeNew` G1.

Round 316 makes no change to G1.  It adds the conditional `M=1` branch
of the main Theorem-1 endpoint (`theorem1_endpoint_of_eq_one`, 89
binders); see `STATUS_NEW.md` and `Theorem1OneLe.lean`.

Round 317 also makes no change to G1.  It adds the `M=1, D2≠0` variant
`theorem1_endpoint_of_eq_one_D2_ne_zero` (89 binders).

Round 318 makes no change to G1.  It adds `D2ZeroM1.lean` with the
`M=1, D2=0` necessary conditions for exact time differences.

Round 319 also makes no change to G1.  It adds the time-independence
corollaries `D2ZeroTimeIndependent.lean`.

Round 320 also makes no change to G1.  It adds the conditional `M=1`
endpoint on the `SampledG2` interface (`79 binders`).

Round 321 also makes no change to G1.  It adds the `SampledG2` endpoint
with `D2 ≠ 0` (`85 binders`).

Round 322 also makes no change to G1.  It adds the `M=1` `SampledG2`
endpoint with `D2 ≠ 0` (`79 binders`).

## Round 323: triangular existence beyond the frozen bridge

`FVMNew/G1NewTriangular.lean` proves
`coupledSchemeNew_exists_of_kappa_zero_H_zero`.  Starting from
`CoupledUniformBounds p dx dt (frozenOldCoeffs co nc)`, `nc.kappa=0`,
`co.H=0`, and matched boundary diffusivities `D_half=D_node` at `0` and
`M`, it now allows **arbitrary `co.dTGam`** and constructs a solution of
`CoupledSchemeNew`:

* the temperature sequence is `tSeq` for `frozenOldCoeffs co nc`;
* after that temperature sequence is chosen, the `Ca` and `W` equations
  are old-scheme rows for synthetic coefficient records whose `Gam0`
  and `Gam` contain the known term
  `co.dTGam k j * (T (k+1) j - T k j)`;
* `caSeq` and `wSeq` for those records close the new `Ca` and `W` rows.

This is strictly beyond round 311's `dTGam=0` bridge and does not use a
pre-existing old-scheme solution.  Limit: only existence is proved here;
uniqueness, `co.H ≠ 0`, and `nc.kappa ≠ 0` remain open.

## Round 324: non-vacuous nonzero-`dTGam` witness

`FVMNew/G1NewTriangularWitness.lean` defines `triDiscCoeffs` with
`dTGam = lam = 1`, `dx=1`, `dt=1/2`, and proves
`triDiscCoeffs_uniformBounds` (`sigmaMax=1`).  Then
`coupledSchemeNew_exists_triangular_witness` applies round 323's
triangular existence theorem with this nonzero-`dTGam` record and
`zeroNewCoeffs`, yielding a `CoupledSchemeNew` solution for every
initial grid.  This shows the extension is non-vacuous (not just the
old `dTGam=0` case).

Round 325 adds two explicit corollaries:
`exists_uniformBounds_with_nonzero_dTGam` and
`exists_coupledSchemeNew_with_nonzero_dTGam`.  They state existentially
that the uniform-bounds record and a `CoupledSchemeNew` solution can be
chosen with `co.dTGam` not identically zero.

Round 326 adds the concrete evaluation
`triDiscCoeffs_dTGam_zero_zero : (triDiscCoeffs 1 1).dTGam 0 0 = 1`.
No uniqueness result for the triangular case is claimed.

Round 327 adds `triDiscCoeffs_satisfies_triangular_hypotheses`, checking
the concrete nonzero `dTGam`, `H=0`, `kappa=0`, and matched boundary
diffusion factors together.

Round 328 derives `triDiscCoeffs_stepConditions : Nonempty
(CoupledStepConditions p 1 (1/2) (triDiscCoeffs 1 1))` from the same
uniform-bounds witness.

Round 329 exports `gamCE_eq_of_H_zero`:
`gamCE co k j T Ca = co.Gam k j + co.dTGam k j*(T(k+1)j-Tkj)` when
`co.H k j = 0`, the simplification used in the triangular proof.

Rounds 330–332 (goal rounds 25–27) added no new Lean results.  The
verified state remains 887 FVMNew / 1109 all-Lean theorems, 0 sorry,
0 custom axioms, build 18736 jobs, and the triangular-case uniqueness
gap is still open.
