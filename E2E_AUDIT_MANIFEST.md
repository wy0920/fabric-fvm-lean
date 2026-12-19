# E2E audit manifest (JSC261208 clean-chain checkpoint, 2026-12-20)

This manifest records the exact scope of the clean E2E chain in `fvm_new/FVMNew/E2E`.
It is an audit summary, not a completion claim: no E2E `Theorem 1` has been proved.

## Verified clean results

All files below are imported by `fvm_new/FVMNew.lean`. The full build succeeds and
the principal theorems have only `[propext, Classical.choice, Quot.sound]` in
`#print axioms`; the E2E source has no `sorry`, `admit`, custom `axiom` or
`unsafe`.

* **J3** --- `09a_CleanJ3.lean`: `abs_J3_clean`, `abs_J3_clean_eps`.
  No future-layer `MainH1Bound` premise and no negative power of `dx`.
* **J2** --- `09f`--`09r`: clean weighted-boundary, volume-rate and gradient
  absorption chain. In particular `J2_clean_step_final` and
  `sum_J2_clean_steps_exists` are the single-step and finite-time clean
  forms. The old estimates in `10_EstimateJ6_J7.lean` are not used for the
  clean ledger.
* **J4diff** --- `09c`, `09t`, `09w`, `09x`: exact finite-difference identity,
  substitution `d0 = deltaA*sqrt(dx)`, absorption
  `|J4diff^k| <= CT*Tdiss^k + CH*HmacroNext(k-1) + CD`
  (`k >= 1`), and finite-choice summed form `sum_J4diff_exists`.
  The analytic source of `DwC2Local` (`M1,M2,P2,DP`) is constructed in
  `09ad`--`09af` from `Dw_smooth` and the explicit apriori hypotheses.
* **J7** --- `09d_CleanJ7.lean`, `09u_CleanJ7Small.lean`:
  `sum_J7_sbp_le` and `sum_J7_sbp_le_small` under the explicit
  `BoundarySBPData` data package. `BoundarySBPData.restrict` restricts a
  package to a shorter time prefix. `09ai` shows every finite prefix admits
  some `BoundarySBPData` by finite sums, but the constructed coefficient
  `c` is not shown `O(1)`; the analytic uniform bound is the remaining gap.
* **Combined clean ledger** --- `09s`, `09v`, `09y`, `09ag`, `09aj`:
  `sum_J2_J3_clean`, `sum_J2_J3_J7_clean`, and the single-coefficient form
  `sum_J2_J3_J7_J4diff_clean_single`.
   `sum_J2_J3_J7_J4diff_clean_single_no_packages` substitutes the analytic
   `DwC2Local` constructor and the finite-prefix `BoundarySBPData`
   constructor. It still has explicit layerwise `MainH1Bound`/box/apriori
   hypotheses, and its boundary coefficient is the explicit finite ratio
   `(boundarySBPDataOf ...).c`, not a proved uniform constant.
   `09ak_BoundaryConstantInterface.lean` isolates this as the single scalar
   hypothesis `(boundarySBPDataOf ...).c ≤ C0`; the scalar bound is still open.

## Partial J4conv cleanup and the unresolved scale gap

`09z_CleanJ4conv.lean` proves the pointwise clean coefficient bounds
`dx_mul_J4CoeffBound_le` and `dx_mul_J4BCoeffBound_le`.
`09aa_CleanJ4convAbsorb.lean` proves the error-majorant square-sum estimate
`dx_mul_j4convErrMajorant_sq_sum_le` and the correlation bound
`abs_J4conv_le_err_correlation`.

The correlation sums are **unweighted**, while `Tdiss` and `E0` are
`dx`-weighted squared norms. A direct Cauchy--Schwarz estimate therefore gives
the order `sqrt(E0*Tdiss)/dx`. Hence no theorem of the form
`|J4conv| <= eta*Tdiss + C*E0` is proved. The files
`09ab_CleanSumInterface.lean` and `09ac_CleanJ4FullSum.lean` only provide
interfaces **conditional** on a per-layer clean `J4conv` bound; they must not
be cited as a proof of that bound.

## Open boundary, including resolved sub-steps

1. `DwC2Local` from `Dw_smooth`: `09ad`--`09af` construct it. In particular
   `09af_DwC2LocalConstruction.lean` proves `dwC2Local_of_smooth`: given
   `ExactInRanges`, `0 ≤ E0`, `MainH1Bound ... k`, `AprioriStepCond`,
   `m.dx < 1` and `k+1 < m.N`, it defines `P2 i = dwMean` at the new pair,
   `DP i` as the difference of consecutive mean derivatives, and proves all
   `DwC2Local` fields. `09ag_CleanJ4NoData.lean` uses this constructor to
   remove the `data` parameter from
   `sum_J2_J3_J7_J4diff_clean_single_of_smooth` (the only remaining local
   hypothesis here is the strict `dx < 1` mesh regime). Then
   `09aj_CleanJ237J4NoPackages.lean` also substitutes the finite-prefix
   `BoundarySBPData` construction, eliminating both explicit data packages
   from the combined ledger; the boundary coefficient is an explicit finite
   ratio whose uniform bound is still open.
2. Analytic construction of `BoundarySBPData` from the semi-cell boundary
   residuals (including time-difference of the six boundary coefficient
   sequences). The finite-sum uniform bounds for the old six residuals are
   automatic (`09ah_BoundaryResidualBoundsExists.lean`), but this does not
   supply the time-difference estimates. `09ai_BoundarySBPDataExists.lean`
   shows every finite prefix admits *some* `BoundarySBPData` by taking
   `c = SA/ρ + SD/(dt*ρ)` from finite sums. The unresolved analytic content is
   the uniform bound `c = O(1)` (equivalently the boundary residual time
   difference estimates explicit in the paper); the bare existence of `c` is
   not a convergence estimate.
3. Closing the `J4conv` weighted/unweighted scale gap, or replacing this
   route by a direct clean `J4` estimate.
4. E2E definitions and clean quantitative estimates for `J1`, `J5`, `J6`
   (and their time sums). The old non-E2E `JDefs` cannot be reused directly.
5. E2E internal single-step existence/uniqueness and uniform solvability
   (module 07).
6. E2E master tested inequality / `pre_absorb_step` assembly, weighted-energy
   Gronwall induction, and a final `12_Theorem1E2E.lean`.
7. Final full axiom, placeholder and paper-semantics audit.

The durable status narrative and per-round proof log remain in
`E2E_STATUS.md`.
