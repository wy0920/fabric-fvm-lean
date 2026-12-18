# Milestone (volume snapshot updated at round 135)

Lean 4 / Mathlib formalization of the FVM Theorem-1 pipeline in
`fvm_new/` (Lean `v4.36.0`, Mathlib `v4.36.0`).

## Verification snapshot

| item | value |
|---|---|
| `lake build` | `Build completed successfully (18672 jobs)` |
| `FVMNew` theorems (`^theorem `) | 758 |
| `sorry` / custom `axiom` / `admit` (FVM + FVMNew) | 0 / 0 / 0 |
| `#print axioms theorem1_of_exactFamily` / `theorem1_of_exactFamily_allSlots` | `[propext, Classical.choice, Quot.sound]` |
| short final endpoint | `FVMNew.theorem1_endpoint` (`Theorem1Endpoint.lean`) |
| last synced commit | see repository HEAD |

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

1. Discharge the remaining model coefficient bounds, coefficient-variation
   bounds, smallness conditions, regularity/Taylor-remainder hypotheses, and
   the initial nonnegativity/`Hglob 0=0` inputs.
2. Optionally eliminate the compatibility equalities `hEdef/hC1def..hC7def/
   hCEdef/hCSdef/hM2def/hJ4/hJ6/hJ7` by inlining the sequence definitions.

No Lean proof failure or disagreement with the paper has been encountered.
