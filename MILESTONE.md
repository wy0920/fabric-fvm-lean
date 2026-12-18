# Milestone (volume snapshot updated at round 326 / goal round 20)

Lean 4 / Mathlib formalization of the FVM Theorem-1 pipeline in
`fvm_new/` (Lean `v4.36.0`, Mathlib `v4.36.0`).

## Verification snapshot

| item | value |
|---|---|
| `lake build` | `Build completed successfully (18736 jobs)` |
| `FVMNew` theorems (`^theorem `) | 884 |
| all-Lean theorems (`FVM` + `FVMNew`) | 1106 |
| `sorry` / custom `axiom` / `admit` (FVM + FVMNew) | 0 / 0 / 0 |
| `#print axioms theorem1_of_exactFamily` / `theorem1_of_exactFamily_allSlots` | `[propext, Classical.choice, Quot.sound]` |
| short final endpoint | `FVMNew.theorem1_endpoint` (`Theorem1Endpoint.lean`) |
| explicit binders of endpoints (main / sampledG2 / family / family D2≠0) | 96 / 85 / 75 / 74 |
| `M=1` endpoint (`theorem1_endpoint_of_eq_one`) | 89 binders |
| `M=1, D2≠0` endpoint (`theorem1_endpoint_of_eq_one_D2_ne_zero`) | 89 binders |
| `M=1` SampledG2 endpoint (`theorem1_endpoint_of_eq_one_sampledG2`) | 79 binders |
| SampledG2Core endpoints (6-field core, `hfam` constructed) | 75 / 74 binders |
| endpoint matrix | `ENDPOINT_MATRIX.md` |
| end-to-end gap list | `BRIDGE_TODO.md` |
| last synced commit | see repository HEAD |

## Current frontier (round 326)

The endpoint reduction reached **96 explicit binders** for the main endpoint.
The latest conditional reductions are documented in `ENDPOINT_MATRIX.md`:

* `theorem1_endpoint_of_sampledG2` (85 binders, structured `SampledG2` interface);
* `theorem1_endpoint_of_sampledG2Family` (75 binders, `2 ≤ M`);
* `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` (74 binders).

These structured endpoints are conditional interfaces carrying many fields;
they are not a net unrolled-assumption reduction.  `BRIDGE_TODO.md` lists
the remaining concrete bridge construction work (continuous solution and
sampled exact family, `DiscCoeffs` construction, G1/G4, final norm
assembly, and the `M=1`, `D2=0` branches).  For G1, the generic `T`, `Ca`,
and `W` one-step finite-dimensional operators are identified with all
actual `CoupledScheme` rows, and `CoupledExistence.lean` proves
conditional existence and node-wise uniqueness of the coupled solution
(and `Nonempty NumericalSolution`) under the explicit
`CoupledStepConditions`.  Discharging those diagonal-positivity and
mesh-Peclet inequalities from (H1)–(H3)/`Δt_sol` remains open.  The
uniform-bound reduction in `G1Uniform.lean` (`CoupledUniformBounds`,
`coupledScheme_exists_and_unique_of_uniform_bounds`) packages the same
frontier using layer-independent coefficient bounds.  Its T diagonal
step now uses the explicit threshold `dt * sigmaMax < cMin` with
`λ∂_TΓ_ce ≤ sigmaMax` instead of an external sign assumption.
Scope caveat: the main endpoint's `hs` is `CoupledSchemeNew`, whereas
those G1 results concern the earlier frozen-source `CoupledScheme`.
`FVMNew/G1NewBridge.lean` adds only the degenerate frozen-linearization
bridge (`kappa=0`, `dTGam=H=0`, `Gam=Gam0`, matched `GamS` and boundary
`D_half=D_node`); general `CoupledSchemeNew` existence/uniqueness is open.
`G1Nonvacuous.lean` supplies an explicit `M=N=1` non-vacuity witness for
the conditional bounds and for the frozen-linearization new-scheme case.
`G1Sampled.lean` connects the uniform bounds to `SampledG2` via
`SampledG2G1Bounds`, leaving only the remaining explicit analytic bounds.
`G1NewTriangular.lean` extends new-scheme existence to arbitrary
`dTGam` under `kappa=0`, `H=0`, and matched boundary diffusivities.
The sampling bridge lives in
`BridgeSampling.lean`, `BridgeDischarge.lean`, `BridgeG2.lean`,
`BridgeG2Family.lean`; the endpoint audits are in `scripts/`.

## Main conditional theorem

`FVMNew.theorem1_of_exactFamily` (`FVMNew/Theorem1FromExactFamily.lean`) is
the end-to-end conditional Theorem 1.  Its error equations (`hE`) and budget
(`hbudget`) are produced from an exact-data family plus `CoupledSchemeNew`:

* `masterErrorEqsFull_of_exactInterior`, `masterErrorEqsFull_all_of_exactFamily`;
* `budget_eq_of_exactInterior`, `hbudget_of_exactInterior`, `hbudget_all_of_exactFamily`;
* `theorem1_of_exactFamily` calls `theorem1_of_budget_Full` directly.

The paper estimates remain available through explicit interfaces
(`PremiseReductions.lean`, `LedgerReductions.lean`):

* `hTseq`: `hTseq_of_coeff_bounds_rad`, `hTseq_of_coeff_bounds`
* `hvar`: `hvar_of_coeff_time_bounds`
* `hH2`: `hH2_of_perLayer`, `hH2_of_perLayer_Tseq`, `hH2_Tseq_of_perLayer`
* `hT2le`: `hT2le_of_pointwise_le`, `hT2le_of_eq`, `hT2le_of_zero`
* `h1`: `h1_of_J1_le_pieces`, `h1_of_J1_le_pieces_auto`,
  `h1_of_J1_le_est`, `h1_of_J1_le_est_auto`
* `h2`/`hJ2`: `J2RHSOf`, `hJ2_of_J2RHSOf`, `h2_of_J2_le_j2form`
* `h3`/`h4`: `h3_of_J3_le_ledger`, `h4_of_J4_le_ledger`
* `h5`: `h5_of_J5_le_est_assembled`
* `h6`: `h6_of_J6_le_ledger`
* `h7`: `h7_of_J7_time_sum_bound`

The `J₁` radial parameters are always satisfiable for `tq,tR,Rf>0`
(`exists_J1_radial_params`, `J1_radial_params_spec`, `radialN`).

## `hC` ledger assembly (rounds 42–99)

Generic templates (`FVMNew/HLedgerReduction.lean`):

* `hC_of_telescoping_bounds`, `hC_of_constant_bounds`,
  `hC_of_mixed_bounds`, `hC_of_component_bounds`;
* named assembly: `hC_of_named_component_bounds`,
  `hC_of_named_component_bounds_hvar`,
  `hC_of_named_component_bounds_hvar_C2expr`,
  `hC_of_named_component_bounds_hvar_C2expr_named`;
* named constants: `hCCE`, `hCCsum`, `hCM2` and their nonnegativity lemmas.

Per-component bounds (`FVMNew/LedgerReductions.lean`):

* `C₁`: `C1const`, `C1coef`, `C1expr`, `C1_mixed_absorption_const`,
  `C1_slot_bound`, `C1coef_nonneg`, `C1const_nonneg`;
* `C₂`: `C2expr`, `C2expr_eq`, `C2expr_hC2eq`, `C2_mixed_absorption`,
  `C2_mixed_absorption_gen`, `C2_variable_absorption` (`hvar`-driven,
  using `Hgrad_succ_self_le_of_hvar`);
* `C₃`: `C3_le_Hglob_absorption`, `C3_slot_bound`;
* `C₄`: `C4_le_const_absorption`, `C4_slot_bound`;
* `C₅`: `C5coef`, `C5_mixed_absorption`, `C5_slot_bound`;
* `C₆`: `C6_weighted_const_absorption`, `weighted_sum_le_const`;
* `C₇`: `C7const`, `C7const_eq`, `C7const_nonneg`.

The slot-by-slot map and the final assembly recipe are in
`fvm_new/STATUS_NEW.md`.

### Rounds 101–111: all-slot hC assembly completed

* Named sequences: `C1expr`, `C2expr`, `C3expr`, `C4expr`, `C5expr`,
  `C6seq`, `C7seq`; named constants `C3K`, `C4K`, `C5K`, `C6K`, `C7const`.
* Slot bounds: `C1_slot_bound`, `C3_slot_bound`, `C4_slot_bound`,
  `C5_slot_bound`, `C6_slot_bound`, `C6_slot_bound_l`, `C7_slot_bound`;
  `C2_variable_absorption` is used through `C2expr_eq`.
* Capstone `FVMNew/HCFullSlots.lean`:
  `hC_of_all_slots` instantiates all seven slots of
  `hC_of_named_component_bounds_hvar_C2expr_named` and yields the `hC`
  estimate with constants `hCCE`, `hCCsum`, `hCM2`.
* Wrapper `FVMNew/Theorem1AllSlots.lean`: `theorem1_of_exactFamily_allSlots`
  feeds `hC_of_all_slots` into the `hC` argument of
  `theorem1_of_exactFamily` and recovers the full Theorem-1 conclusion.

### Rounds 112–134: discharging the remaining `h1–h7` / `hH2` / `hTseq` / `hvar` inputs

Successive wrapper variants remove theorem-level estimate hypotheses by
appealing to the proved reductions:

`theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var`

(`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2Var.lean`) no longer assumes
`hC`, `h1–h7`, `hJ2`, `hH2`, `hTseq`, `hvar`, or `hT2le`; it derives them from
`h7_of_J7_le_const_l_te`, `h6_of_J6_le_ledger_C6seq`, `h4_of_J4_le_ledger`,
`h3_of_J3_le_ledger`, `h5_of_J5_le_est_assembled`, `h1_of_J1_le_est`,
`h2_of_J2_le_j2form`, `hH2_of_perLayer`, `hTseq_of_coeff_bounds_rad`,
`hvar_of_coeff_time_bounds`, and `hT2le_of_pointwise_le`, plus the all-slot
`hC_of_all_slots` theorem.  The remaining hypotheses are the exact-data family,
the scheme, compatibility equalities, and the paper's model coefficient /
regularity inputs.

## Remaining work

See `BRIDGE_TODO.md` for the current concrete list: construct the continuous
solution / sampled exact family and discrete coefficients, discharge the
remaining analytic bounds (Taylor/residual, coefficient/model, constants),
close the final norm assembly, and handle the `M=1` and `D2=0` branches.

No Lean proof failure or disagreement with the paper has been encountered.
