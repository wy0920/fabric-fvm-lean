# Lean 4 formalization

Lean 4 formalization accompanying the manuscript
*A Semi-Implicit Finite Volume Scheme with Convergence Analysis for Coupled
Heat and Moisture Transfer in Fabrics*.

This repository contains one final proof development. Its entry point is
[`FVMNew.lean`](fvm_new/FVMNew.lean), exposing the conditional convergence
theorem [`FVMNew.E2E.theorem1_e2e`](fvm_new/FVMNew/E2E/12_Theorem1.lean#L193)
and the consolidated Proposition 1 result
[`FVMNew.E2E.proposition1_e2e`](fvm_new/FVMNew/E2E/13_Proposition1.lean#L194).

## Main result

`FVMNew.E2E.theorem1_e2e` states the following for the four-field finite-volume
scheme.

* Given a sampled exact solution satisfying the explicit range, regularity,
  quadrature and radial-PDE interfaces, an admissible initial state, and the
  sampled macroscopic truncation bounds `TruncationHyp`, the scheme admits a
  discrete trajectory on all time layers satisfying `InitialMatch` and all
  twelve scheme equations `FourVarSchemeEqs`.
* For every time step `l < N`, the next physical-node layer is the unique
  solution of the actual twelve-row step from the already constructed prefix.
* Under the paper's three mesh restrictions `PaperMesh`, instantiated at the
  explicit positive constants `theorem1E`, `theorem1Kappa` and `theorem1Dt0`,
  the trajectory satisfies for every `0 ≤ n ≤ N`:
  * the weighted `H¹` energy estimate `MainH1Bound`;
  * the printed `H¹` estimate with unweighted radial time differences
    `PaperMainH1Bound`;
  * the three discrete `L^∞` error bounds, for every spatial node, with
    coefficient `sqrt ((1 + 1 / L) * theorem1E)`.

The proof is prefix-causal: no equation, bound or regularity assertion for an
unconstructed future layer is used in the proof of a step.

## Proposition 1

[`FVMNew.E2E.proposition1_e2e`](fvm_new/FVMNew/E2E/13_Proposition1.lean#L194)
collects all three clauses of Proposition 1:

* **Radial condensation profile.** `Proposition1Radial` states strict
  positivity, strict monotonicity, the sharp upper bound
  `phi i ≤ gamma_r / (1 + gamma_r) < 1`, and positive condensed stiffness
  `kappa_r > 0`.
* **Sorption coupling.** `Proposition1Coupling` states the four entries and
  quadratic form of the weighted sorption block, identifying it with the
  symmetric rank-one positive-semidefinite matrix
  `kappa_r (alpha_T, -alpha_C)^T (alpha_T, -alpha_C)`.
* **Discrete conservation.** `Proposition1Conservation` states the radial
  mean balance `delta_t C_f = qhat`, the sorption identity
  `Gamma_s = (1 - eps) delta_t C_f`, exact condensation cancellation, and
  latent-heat consistency for every solution of the twelve-row scheme.

## Scope

The theorem is conditional on the interfaces listed above. In particular:

* `TruncationHyp` is a sampled macroscopic truncation interface with the
  literal `(dx² + dt)` scale. The radial average comparison is the separate
  hypothesis `ExactCfQuad`.
* Deriving these sampled interfaces, the range and regularity data, and the
  radial PDE data from a continuous four-variable PDE solution is outside this
  development.
* The explicit constants are fixed for one sampled exact-data object; a
  uniform-in-refinement-family constant theorem is not formalized here.
* Continuous well-posedness of the four-variable PDE system is not formalized.

## Verification

Toolchain: Lean `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`, pinned by
`lean-toolchain` and `fvm_new/lake-manifest.json`.

From the repository root:

```powershell
pwsh scripts/verify.ps1
```

or directly:

```powershell
cd fvm_new
lake build FVMNew
lake env lean Stage0Audit.lean
```

On POSIX shells, `bash scripts/verify.sh` performs the same build, source scan
and axiom audit.

The source scan covers all retained Lean files under `FVM/` and `FVMNew/`.
`Stage0Audit.lean` prints the axiom dependencies of the final theorem and its
principal proof stages. Each positive report must contain exactly
`[propext, Classical.choice, Quot.sound]`.

## Repository layout

* `fvm_new/FVMNew/E2E/` — the final end-to-end development: model and scheme,
  energy identities, the seven per-step ledgers, homogeneous solvability,
  Grönwall closure, norm conversion, mesh conditions, the final theorem, and
  the consolidated Proposition 1 wrapper.
* `fvm_new/FVMNew/` — supporting lemmas imported by the final development.
* `fvm_new/FVM/` — base grid, discrete operators, radial geometry and model
  definitions.
* `fvm_new/FVMNew.lean` — library entry point importing the final theorem and
  the Proposition 1 wrapper.
* `fvm_new/Stage0Audit.lean` — axiom audit.
* `scripts/verify.ps1`, `scripts/verify.sh` — build, source-scan and axiom
  verification scripts.

## License

MIT — see [LICENSE](LICENSE).
