# Verification record (goal round 24 / repository round 329)

## 2026-12-19 cleanup checkpoint (Route 1)

The exploratory Route A/Route B Lean files and the broken `261208` modeling
drafts were removed from `main` and archived on the local branch
`archive/routeA-routeB-attempt-20261219`.  The `Red1`-`Red34` iteration copies
and 274 compilation logs were also deleted.  This record below is historical;
the current clean baseline reports:

* `lake build`: `Build completed successfully (18668 jobs)`;
* `FVMNew` theorems: `853`; all `FVM` + `FVMNew` theorems: `1075`;
* `sorry=0`, custom `axioms=0`;
* all fourteen conditional endpoint audits `OK`;
* every endpoint's `#print axioms` is `[propext, Classical.choice, Quot.sound]`.

The only exported Theorem-1 statement remains the **conditional**
`FVMNew.theorem1_endpoint` (96 explicit hypotheses), not an unconditional
continuous-to-discrete H^1/L^infty theorem.  See `README.md` and
`BRIDGE_TODO.md` for the exact scope boundary.

Repository: `paper-fvm-formalization`
Lean package: `fvm_new` (Lean 4 / Mathlib v4.36.0)

## Commands and results

The single command

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_endpoints.ps1
```

(run from the repository root, or run the script in a PowerShell session)
performs all checks below.  On repository round 325:

* `lake build` completed with `Build completed successfully (18736 jobs)`;
* `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_endpoints.ps1 -SkipBuild`
  printed `OK` (binder + axiom audit for fourteen endpoints).

The round-323 snapshot was 18734 jobs and all-Lean count 1101.

| check | result |
|---|---|
| `lake build` | `Build completed successfully (18736 jobs)` |
| `FVMNew` theorems (`^theorem\s`) | 887 |
| all Lean theorems (`FVM` + `FVMNew`) | 1109 |
| `sorry` in `FVMNew/*.lean` | 0 |
| custom `axiom` in `FVMNew/*.lean` | 0 |
| binder count `red36` (main) | 96 |
| binder count `Theorem1TwoLe` | 93 |
| binder count `Theorem1TwoLeD2ne` | 93 |
| binder count `Theorem1OneLe` (`M=1`) | 89 |
| binder count `Theorem1OneLeD2ne` (`M=1, D2≠0`) | 89 |
| binder count `Theorem1OneSampledG2` (`M=1` + SampledG2) | 79 |
| binder count `Theorem1SampledG2D2ne` (`SampledG2, D2≠0`) | 85 |
| binder count `Theorem1OneSampledG2D2ne` (`M=1, SampledG2, D2≠0`) | 79 |
| binder count `Theorem1Red36D2ne` | 96 |
| binder count `Theorem1SampledG2` | 85 |
| binder count `Theorem1SampledG2Family` | 75 |
| binder count `Theorem1SampledG2FamilyD2ne` | 74 |
| binder count `Theorem1SampledG2Core` | 75 |
| binder count `Theorem1SampledG2CoreD2ne` | 74 |

All fourteen endpoint aliases were checked with `#print axioms` and depend only
on

```text
[propext, Classical.choice, Quot.sound]
```

The exact binder lists are in `THEOREM1_BINDERS.txt`,
`SAMPLEDG2_BINDERS.txt`, `SAMPLEDG2FAMILY_BINDERS.txt`, and
`SAMPLEDG2FAMILYD2NE_BINDERS.txt`.

## Audit boundary

The main endpoint is conditional: 96 explicit binders remain.  The
structured sampled interface endpoints (85/75/74) are conditional on
structures with many fields and are not a net unrolled-assumption
reduction.  The `SampledG2Core` endpoints keep 75/74 explicit binders but
replace the 12-field family assumption by a 6-field core (`hfam` is
constructed via `SampledG2Core.family`).  See `ENDPOINT_MATRIX.md` and
`BRIDGE_TODO.md`.

No Lean proof failure and no disagreement with the paper has been found.

Round 307 added 16 generic one-step existence theorems for the `T` and
`Ca` operators in `FVM/Model/TCaExistence.lean`. They are conditional on
explicit diagonal-positivity and mesh-Peclet coefficient inequalities.

Round 308 adds `FVM/Model/CoupledExistence.lean` (4 theorems, 49 lemmas).
It identifies all actual `CoupledScheme` rows with the finite-dimensional
operators, constructs recursive sequences, and proves
`coupledScheme_exists_of_conditions`,
`coupledScheme_unique_on_of_conditions`,
`coupledScheme_exists_and_unique_of_conditions`, and
`nonempty_numericalSolution_of_conditions` under the explicit
`CoupledStepConditions`.  `#print axioms` on these four theorems reports
only `[propext, Classical.choice, Quot.sound]`.

The remaining gap is discharging `CoupledStepConditions` (diagonal
positivity, boundary `D_node` positivity, and mesh-Peclet inequalities)
from the paper assumptions or threshold hypotheses; no Lean proof failure
or definite mathematical contradiction has been found.

Round 309 adds `FVM/Model/G1Uniform.lean` (3 theorems):
`CoupledUniformBounds.toStepConditions`,
`coupledScheme_exists_and_unique_of_uniform_bounds`, and
`nonempty_numericalSolution_of_uniform_bounds`.  It reduces the per-layer
conditions to uniform coefficient bounds and the mesh inequalities
`B_T dx/2 ≤ K_min`, `B_C dx ≤ D_min`.  `#print axioms` on these three
theorems reports only `[propext, Classical.choice, Quot.sound]`.

Round 310 refines `G1Uniform.lean`: the T diagonal positivity now uses
the explicit threshold `dt * sigmaMax < cMin` with
`λ∂_TΓ_ce ≤ sigmaMax`, rather than assuming `λ∂_TΓ_ce ≤ 0`.  The full
build and nine-endpoint audit remain `18712 jobs` and `OK`; theorem count
is unchanged at 1080.

Round 311 adds `FVMNew/G1NewBridge.lean` (2 theorems):
`coupledSchemeNew_iff_coupledScheme_of_kappa_zero` and
`coupledSchemeNew_exists_and_unique_of_kappa_zero`.  This is a degenerate
frozen-linearization bridge from `CoupledSchemeNew` to the earlier
`CoupledScheme`; the general new-scheme G1 remains open.  `#print axioms`
on both reports only
`[propext, Classical.choice, Quot.sound]`.

Round 312 adds `FVMNew/G1Nonvacuous.lean` (2 theorems):
`goodDiscCoeffs_uniformBounds` and `coupled_schemeNew_exists_trivial`.
It gives a concrete consistent instance of the conditional G1 bounds and
an explicit new-scheme solution witness for every initial grid; #print
axioms reports only `[propext, Classical.choice, Quot.sound]`.

Round 313 strengthens `G1NewBridge.lean` with `frozenOldCoeffs` and two
new theorems `coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs` and
`coupledSchemeNew_exists_and_unique_frozenOldCoeffs`, removing the
preconditions `Gam=Gam0` and a pre-matched `GamS`.  The build remains
18716 jobs and endpoint audit `OK`; theorem counts become
FVMNew 864 / all-Lean 1086.

Round 314 adds `FVMNew/G1Sampled.lean`: `SampledG2G1Bounds` collects the
remaining explicit coefficient bounds, `SampledG2G1Bounds.toUniformBounds`
constructs `CoupledUniformBounds` from `SampledG2`, and the wrappers
`coupledScheme_exists_and_unique_of_sampledG2G1` and
`nonempty_numericalSolution_of_sampledG2G1` give conditional G1 results
on the `SampledG2` interface.  The build reports 18718 jobs and audit
`OK`; theorem counts become FVMNew 866 / all-Lean 1088.

Round 315 adds
`coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen` in
`FVMNew/G1Sampled.lean`, composing the `SampledG2` G1 bounds with the
strengthened frozen bridge.  The build remains 18718 jobs and audit
`OK`; counts become FVMNew 867 / all-Lean 1089.

Round 316 adds the `M=1` endpoint branch in `FVMNew/Theorem1OneLe.lean`
(alias `FVMNew.theorem1_endpoint_of_eq_one`, 89 binders):
`theorem1_of_exactFamily_red36_of_eq_one` removes `hKCa,hKW,hKD` and the
four vacuous `Ico 1 M` bounds by setting `KCa=KW=KD=0`.  The audit now
checks ten endpoints; build reports 18720 jobs and `OK`; counts become
FVMNew 868 / all-Lean 1090.

Round 317 adds `FVMNew/Theorem1OneLeD2ne.lean` and alias
`FVMNew.theorem1_endpoint_of_eq_one_D2_ne_zero` (89 binders): the
`M=1` branch with `hD2pos` replaced by `D2 ≠ 0`, using
`theorem1_of_exactFamily_red36_D2_ne_zero`.  Audit covers eleven
endpoints; build reports 18722 jobs and `OK`; counts become FVMNew 869 /
all-Lean 1091.

Round 318 adds `FVMNew/D2ZeroM1.lean` with three theorems for the
`M=1, D2=0` necessary conditions: `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero_M1`,
`dtDiff_eq_zero_all_of_hD2b_D2_zero_M1`, and the single-layer pointwise
corollary `dtDiff_eq_zero_of_hD2b_D2_zero_M1`.  Build reports 18724 jobs;
audit `OK`; counts become FVMNew 872 / all-Lean 1094.

Round 319 adds `FVMNew/D2ZeroTimeIndependent.lean` with three theorems:
`grid_time_independent_of_dtDiff_eq_zero`,
`exact_time_independent_of_hD2b_D2_zero_M1`, and
`exact_time_independent_of_hD2b_D2_zero` (the `M≥2` counterpart).
Build reports 18726 jobs; audit `OK`; counts become FVMNew 875 /
all-Lean 1097.

Round 320 adds `FVMNew/Theorem1OneSampledG2.lean` and alias
`FVMNew.theorem1_endpoint_of_eq_one_sampledG2` (79 binders): the `M=1`
branch on the `SampledG2` interface.  Audit covers twelve endpoints;
build reports 18728 jobs and `OK`; counts become FVMNew 876 / all-Lean
1098.

Round 321 adds `FVMNew/Theorem1SampledG2D2ne.lean` and alias
`FVMNew.theorem1_endpoint_of_sampledG2_D2_ne_zero` (85 binders): the
`SampledG2` endpoint with `hD2pos` replaced by `D2 ≠ 0`.  Audit covers
thirteen endpoints; build reports 18730 jobs and `OK`; counts become
FVMNew 877 / all-Lean 1099.

Round 322 adds `FVMNew/Theorem1OneSampledG2D2ne.lean` and alias
`FVMNew.theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero` (79 binders):
the `M=1` `SampledG2` endpoint with `D2≠0`.  Audit covers fourteen
endpoints; build reports 18732 jobs and `OK`; counts become FVMNew 878 /
all-Lean 1100.

Round 323 adds `FVMNew/G1NewTriangular.lean` with
`coupledSchemeNew_exists_of_kappa_zero_H_zero`: under uniform bounds on
`frozenOldCoeffs co nc`, `kappa=0`, `H=0`, and matched boundary
diffusivities, arbitrary `co.dTGam` is allowed for existence of a
`CoupledSchemeNew` solution.  This is a genuine extension of the frozen
bridge; uniqueness of this triangular case is not yet proved.  Build
reports 18734 jobs; audit `OK`; counts become FVMNew 879 / all-Lean
1101.

Round 324 adds `FVMNew/G1NewTriangularWitness.lean`:
`triDiscCoeffs_uniformBounds` and
`coupledSchemeNew_exists_triangular_witness` give a concrete nonzero
`dTGam` model (`dTGam=lam=1`, `dx=1`, `dt=1/2`, `sigmaMax=1`) with a
`CoupledSchemeNew` solution for every initial grid.  Build reports
18736 jobs; audit `OK`; counts become FVMNew 881 / all-Lean 1103.

Round 325 adds `exists_uniformBounds_with_nonzero_dTGam` and
`exists_coupledSchemeNew_with_nonzero_dTGam` in the witness file:
explicit existentials with `co.dTGam` not identically zero.  Counts
become FVMNew 883 / all-Lean 1105; build remains 18736 jobs; audit `OK`.

Round 326 adds `triDiscCoeffs_dTGam_zero_zero` (a concrete evaluation
of the witness's `dTGam`), giving FVMNew 884 / all-Lean 1106.

Round 327 adds `triDiscCoeffs_satisfies_triangular_hypotheses`, giving
FVMNew 885 / all-Lean 1107.

Round 328 adds `triDiscCoeffs_stepConditions`, giving FVMNew 886 /
all-Lean 1108.

Round 329 adds `gamCE_eq_of_H_zero` (exported algebraic identity for the
triangular proof), giving FVMNew 887 / all-Lean 1109.
