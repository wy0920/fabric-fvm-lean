# Lean 4 companion formalization

*Lean 4 verification of the algebraic and discrete-energy ingredients for the
 manuscript "A Semi-Implicit Finite Volume Scheme with Convergence Analysis for
 Coupled Heat and Moisture Transfer in Fabrics".*

## Scope and current status (2026-12-19 cleanup)

This repository is a **companion formalization library**, not an unconditional
end-to-end proof of the four-variable continuous-to-discrete Theorem 1.  The
main exported `FVMNew.theorem1_endpoint` is a conditional weighted-energy
estimate with 96 explicit hypotheses.  It does not include the final
unconditional H^1/L^infty error theorem, the continuous PDE solution theory, or
the four-variable radial tangent-scheme error analysis.

The active `e2e-blueprint` branch contains a separate, audited E2E clean chain
under `fvm_new/FVMNew/E2E` (clean `J2`/`J3`, absorbed `J4diff`, conditional
`J7`, and the combined ledger).  It is still **not** an E2E proof of
Theorem 1.  The exact proved/open boundary, including the unresolved `J4conv`
weighted/unweighted scale gap and the missing E2E `J1/J5/J6`, analytic and
existence bridges, is recorded in `E2E_AUDIT_MANIFEST.md`; the detailed
round-by-round proof ledger is `E2E_STATUS.md`.

What is machine-checked:

* the radial geometry, M-matrix/positivity facts, flux recursion and static
  condensation algebra of Section 2;
* exact discrete radial mass conservation and gas-liquid cancellation;
* the discrete Gronwall and Sobolev inequalities used in the ledger;
* the algebraic per-step estimates J_1-J_7 and the conditional weighted-energy
  closure, **given their explicit coefficient/Taylor/absorption hypotheses**;
* the endpoint aliases and their axiom audits.

What is deliberately kept as explicit hypotheses or is not formalized here:

* Taylor remainder bounds behind the truncation estimates (the algebraic
  combination steps are formalized; the continuous C^{4,3} regularity is not);
* numerical one-step stability estimates and their induction;
* the continuous four-variable PDE/radial scheme/error assembly of the newer
  JSC261208 manuscript;
* the final H^1/L^infty bounds and the kappa/step-size closure from those
  extra hypotheses.

## Verification

Toolchain: Lean `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (pinned in
`fvm_new/lean-toolchain` and `fvm_new/lake-manifest.json`).

From the repository root:

```powershell
pwsh scripts/verify_endpoints.ps1
```

or, manually:

```powershell
cd fvm_new
lake build
```

Latest cleanup audit:

* `lake build`: `Build completed successfully (18668 jobs)`;
* `sorry`: 0 in `FVMNew/*.lean`;
* custom `axiom`: 0 in `FVMNew/*.lean`;
* `FVMNew` theorems (`^theorem`): 853;
* all `FVM` + `FVMNew` theorems: 1075;
* all 14 endpoint aliases pass the binder/axiom audit; their `#print axioms`
  reports only `[propext, Classical.choice, Quot.sound]`.

See [VERIFICATION.md](VERIFICATION.md) for the historical audit log and
[ENDPOINT_MATRIX.md](ENDPOINT_MATRIX.md) for the endpoint interface matrix.
[fvm_new/SYMBOLS.md](fvm_new/SYMBOLS.md) maps the manuscript notation to the
Lean names.

## Repository layout

* `fvm_new/FVM/` - model parameters, discrete operators/norms, radial
  geometry, truncation/consistency definitions and algebraic existence
  ingredients;
* `fvm_new/FVMNew/` - Section 2-4 lemma ledgers, `J_1`-`J_7` estimates,
  exact-family/RT decomposition, and conditional Theorem 1 endpoints;
* `fvm_new/FVMNew.lean` - library umbrella import;
* `scripts/audit_binder_count.ps1` - Unicode-aware endpoint binder counter;
* `scripts/verify_endpoints.ps1` - build, binder-count, theorem-count,
  `sorry`/axiom and `#print axioms` audit.

## Cleanup record

The 2026-12-17 to 2026-12-19 exploratory Route A/Route B files (continuous PDE,
four-variable radial tangent scheme, numeric coefficient bridges and the Route
B core) were removed from `main` after review found several modeling/type
errors and no completion of the new manuscript's error proof.  They are kept
only in the local archive branch `archive/routeA-routeB-attempt-20261219` and
must not be treated as verified results.

The historical `Red1`-`Red34` intermediate copies and 274 compilation logs
were removed.  The one base module still needed by the final conditional
endpoint was renamed to `Theorem1WeightedBase.lean`; the final wrapper keeps
its descriptive file name `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36.lean`.
The historical round-by-round reports and generated binder `.txt` snapshots
were also removed; the repository now keeps only this README,
`VERIFICATION.md`, `ENDPOINT_MATRIX.md`, and `fvm_new/SYMBOLS.md`.  Removed
material remains available in git history and on the archive branch.

## License

MIT - see [LICENSE](LICENSE).
