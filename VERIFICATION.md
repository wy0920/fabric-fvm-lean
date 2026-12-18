# Verification record (goal round 1 / repository round 307)

Repository: `paper-fvm-formalization`
Lean package: `fvm_new` (Lean 4 / Mathlib v4.36.0)

## Commands and results

The single command

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_endpoints.ps1
```

(run from the repository root, or run the script in a PowerShell session)
performs all checks below.  On repository round 307:

* `lake build` completed with `Build completed successfully (18708 jobs)`;
* `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_endpoints.ps1 -SkipBuild`
  printed `OK` (binder + axiom audit for nine endpoints).

The previous round-176 snapshot was 18706 jobs and all-Lean count 1057.

| check | result |
|---|---|
| `lake build` | `Build completed successfully (18708 jobs)` |
| `FVMNew` theorems (`^theorem\s`) | 858 |
| all Lean theorems (`FVM` + `FVMNew`) | 1073 |
| `sorry` in `FVMNew/*.lean` | 0 |
| custom `axiom` in `FVMNew/*.lean` | 0 |
| binder count `red36` (main) | 96 |
| binder count `Theorem1TwoLe` | 93 |
| binder count `Theorem1TwoLeD2ne` | 93 |
| binder count `Theorem1Red36D2ne` | 96 |
| binder count `Theorem1SampledG2` | 85 |
| binder count `Theorem1SampledG2Family` | 75 |
| binder count `Theorem1SampledG2FamilyD2ne` | 74 |
| binder count `Theorem1SampledG2Core` | 75 |
| binder count `Theorem1SampledG2CoreD2ne` | 74 |

All nine endpoint aliases were checked with `#print axioms` and depend only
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
explicit diagonal-positivity and mesh-Peclet coefficient inequalities;
their discharge from (H1)–(H3) and identification with the `co` rows of
`CoupledScheme` are still open.
