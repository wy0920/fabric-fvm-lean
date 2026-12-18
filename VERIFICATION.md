# Verification record (goal round 76)

Repository: `paper-fvm-formalization`
Lean package: `fvm_new` (Lean 4 / Mathlib v4.36.0)

## Commands and results

The single command

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_endpoints.ps1
```

(run from the repository root, or run the script in a PowerShell session)
performs all checks below.  On round 76 it printed `OK` (axiom/binder audit;
the preceding full build reported 18688 jobs).

| check | result |
|---|---|
| `lake build` | `Build completed successfully (18688 jobs)` |
| `FVMNew` theorems (`^theorem\s`) | 789 |
| `sorry` in `FVMNew/*.lean` | 0 |
| custom `axiom` in `FVMNew/*.lean` | 0 |
| binder count `red36` (main) | 96 |
| binder count `Theorem1TwoLe` | 93 |
| binder count `Theorem1TwoLeD2ne` | 93 |
| binder count `Theorem1Red36D2ne` | 96 |
| binder count `Theorem1SampledG2` | 85 |
| binder count `Theorem1SampledG2Family` | 75 |
| binder count `Theorem1SampledG2FamilyD2ne` | 74 |

All seven endpoint aliases were checked with `#print axioms` and depend only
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
reduction.  See `ENDPOINT_MATRIX.md` and `BRIDGE_TODO.md`.

No Lean proof failure and no disagreement with the paper has been found.
