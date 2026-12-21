# Lean 4 companion formalization

*Lean 4 verification of the algebraic and discrete-energy ingredients for the
 manuscript "A Semi-Implicit Finite Volume Scheme with Convergence Analysis for
 Coupled Heat and Moisture Transfer in Fabrics".*

## Scope and current status (2026-12-21)

This repository is a **Lean 4 companion formalization**, not an unconditional
proof of the continuous-to-discrete Theorem 1. The strongest end-to-end result
is `FVMNew.E2E.theorem1_e2e` in
`fvm_new/FVMNew/E2E/12_Theorem1.lean`. It constructs an actual four-field
discrete trajectory through all time layers and proves, for every step, unique
solvability of the twelve-row scheme from the already constructed prefix. It
also gives both printed discrete \(H^1\) bounds and the three discrete
\(L^\infty\) bounds.

The wrapper is explicitly conditional. Its hypotheses include the sampled
exact-solution range, regularity and quadrature interfaces, the radial PDE
interface, the macroscopic `TruncationHyp`, and the paper's mesh restriction
`PaperMesh` instantiated at the defined positive constants `theorem1E`,
`theorem1Kappa`, and `theorem1Dt0`. The continuum-to-sampled truncation
interfaces and a uniform-in-refinement-family constant theorem are not derived
here. The exact scope and remaining assumptions are recorded at the top of
`E2E_STATUS.md` and `E2E_AUDIT_MANIFEST.md`.

In particular, `TruncationHyp` is a sampled macro interface written at the
literal `(dx² + dt)` scale. The comparison of the continuous radial mean with
its discrete average is a separate hypothesis, `ExactCfQuad`. Neither
interface asserts that its bounds follow from the continuous PDE and its full
radial truncation terms; that analytic implication remains outside this
formalization.

The earlier `FVMNew.theorem1_endpoint` remains the historical conditional
weighted-energy endpoint with its explicit interface and is not the E2E
Theorem 1 wrapper.

What is machine-checked:

* the radial geometry, M-matrix/positivity facts, flux recursion and static
  condensation algebra of Section 2;
* exact discrete radial mass conservation and gas-liquid cancellation;
* the macro finite-volume storage identity, the tested inequality, and all
  seven actual time-step ledgers `J₁`–`J₇`, with each hypothesis explicit;
* the homogeneous four-field energy inequality and elimination of its kernel,
  giving existence and uniqueness on the physical nodes for the actual
  nonhomogeneous twelve-row step;
* zero-initial endpoint absorption and the actual discrete Grönwall estimate;
* the principal/radial norm conversion, the paper's three mesh conditions,
  prefix-only trajectory induction, and the final conditional wrapper
  `theorem1_e2e`;
* the historical endpoint aliases and their axiom audits.

What is still an explicit interface or is not formalized here:

* deriving `TruncationHyp`, the sampled regularity/ranges and the radial PDE
  data from a continuous four-variable PDE solution and its smoothness;
* a formal theorem with constants uniform over an arbitrary family of
  refinements, rather than over one sampled exact-data object;
* the continuous well-posedness theory for the four-variable system.

## Verification

Toolchain: Lean `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (pinned in
`fvm_new/lean-toolchain` and `fvm_new/lake-manifest.json`).

Primary check for the E2E result:

```powershell
cd fvm_new
lake build FVMNew
lake env lean Stage0Audit.lean
```

`pwsh scripts/verify_endpoints.ps1` (from the repository root) additionally
checks the historical endpoint aliases and then runs the same E2E
`Stage0Audit.lean`. On POSIX shells, `bash scripts/verify.sh` performs the
build, source scan and E2E axiom audit in one command.

Latest E2E audit:

* `lake build FVMNew`: `Build completed successfully (18874 jobs)`;
* `lake env lean Stage0Audit.lean`: 53 positive axiom reports, all exactly
  `[propext, Classical.choice, Quot.sound]`, plus three expected negative
  checks for removed historical names;
* no `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, or
  `native_decide` in `fvm_new/FVMNew/E2E`;
* the final assembly modules (`07b`, `11`, `12`) compile without linter
  warnings; some earlier E2E modules retain harmless legacy linter warnings.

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
* `scripts/verify_endpoints.ps1` - historical endpoint binder/axiom audit plus
  the E2E `Stage0Audit.lean` check;
* `scripts/verify.sh` - POSIX build, placeholder scan and E2E axiom audit;
* `fvm_new/Stage0Audit.lean` - axiom audit for the E2E theorem and its
  dependencies.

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
were also removed; the repository keeps this README, `VERIFICATION.md`,
`ENDPOINT_MATRIX.md`, `E2E_STATUS.md`, `E2E_AUDIT_MANIFEST.md`, and
`fvm_new/SYMBOLS.md`.  Removed material remains available in git history and
on the archive branch.

## License

MIT - see [LICENSE](LICENSE).
