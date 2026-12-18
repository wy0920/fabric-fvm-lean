# Lean 4 formalization accompanying the manuscript

*A semi-implicit finite volume scheme with convergence analysis for coupled heat and moisture transfer in fabrics*

This repository contains the Lean 4 formalization that accompanies the manuscript.
It is provided so that referees can check every analytic statement used in the paper
against a machine-verified proof.

---

## 1. What is verified

The formalization covers **Sections 2–4 of the manuscript**:

| Paper item | Lean theorem(s) | Module |
|---|---|---|
| Radial weights, exact geometric partition (`Σ w_{r,i} = R_f²/2`) | `radW_pos`, `radW_telescope`, `radW_sum`, `wR_sum` | `FVMNew/Section2.lean`, `FVMNew/Notation.lean` |
| Non-conservative equivalence `δ_x̄(pδ_xv) − δ_x̄p·Δ_xv = p̄δ_x²v` | `diffDiv_sub_divX_mul_DeltaX` | `FVMNew/Section2.lean` |
| Convection template | `conv_template`, `conv_div_expand`, `diffDiv_expand` | `FVMNew/Section2.lean`, `FVMNew/Assembly.lean` |
| Radial SBP with surface flux term (Lemma 2.3(2)) | `sbp_radial_surface`, `ipRGrad_one` | `FVMNew/Section2.lean` |
| Thermodynamic symmetrization / rank-1 PSD coupling block (Prop. 1(ii)) | `coupling_psd`, `coupling_psd_model`, `coupling_psd_v2` | `FVMNew/Section2.lean`, `FVMNew/Model.lean`, `FVMNew/CouplingV2.lean` |
| `A_r` is a non-singular M-matrix (D.1) | `Ar_injective`, `Ar_row0`, `Ar_row_mid`, `Ar_row_last` | `FVMNew/StaticCond.lean` |
| `0 < φ_0 < … < φ_{M_r−1} ≤ γ_r/(1+γ_r) < 1`, `κ_r > 0` (Prop. 1(i)) | `phi_mono`, `phi_le_gamma`, `phi_le_gamma_lt_one` | `FVMNew/Monotone*.lean`, `FVMNew/PhiUpper.lean` |
| Flux recursion, including the last row (D.2) | `flux_step_zero`, `flux_step_mid`, `flux_last_step`, `flux_recursion_of_steps` | `FVMNew/Flux.lean` |
| `κ_r` closed form and two-sided bounds (D.4) | `kappaR_eq`, `kappaR_bounds` | `FVMNew/Kappa*.lean` |
| Static condensation `q̂ = κ_r C'_{M_r} − β_r`, `Γ_s = s_{C_a}C_a − s_T T + s_0` (E.1) | `qhat_eq`, `qhat_affine`, `gammas_eq`, `gammas_affine` | `FVMNew/Condensation.lean`, `FVMNew/Model.lean` |
| Block-tridiagonal coefficient tables (E.2) | `T_row_assembly`, `Ca_row_assembly`, `T_b0_assembly`, `T_bM_assembly`, `W_b0_assembly`, `Ca_b0_assembly`, `Ca_bM_assembly` | `FVMNew/Assembly.lean` |
| Exact discrete radial mass conservation, `Γ_ce` cancellation (Prop. 1(iii)) | `radial_mass_conservation`, `phase_change_cancel` | `FVMNew/MassConservation.lean` |
| Truncation errors `eq:wucha_R1/R2/R4/tan/bdry_dt` | `lemma21_combine`, `lemma22_combine`, `lemma23_combine`, `tan_remainder_bound`, `tan_remainder_time_diff`, `weighted_remainder_bound`, `boundary_expansion`, `boundary_remainder_bound` | `FVMNew/Lemma2*.lean`, `FVMNew/Lemma31_41.lean`, `FVMNew/Lemma41.lean` |
| Lemma 1(a) discrete Gronwall | `discrete_gronwall`, `gronwall_closure`, `gronwall_final` | `FVMNew/BasicDefs.lean`, `FVMNew/GronwallClosure.lean`, `FVMNew/GronwallFinal.lean` |
| Lemma 1(b) discrete Sobolev inequalities (a)(b)(c) | `sobolev_linf`, `sobolev_slope`, `interp_average`, `two_point_bound`, `sum_abs_sq_le`, `sobolev_interp` | `FVMNew/SobolevDisc.lean`, `FVMNew/SobolevInterp.lean`, `FVMNew/TwoPoint.lean`, `FVMNew/CSTelescope.lean`, `FVMNew/SobolevFull.lean` |
| Internal auxiliary lemma H1 (`C²` difference quotient) | `c2_diff_quotient` | `FVMNew/C2Diff.lean` |
| Internal auxiliary lemma H2 (zero-initial `L²` absorption) | `zero_init_L2_absorb`, `young_diff` | `FVMNew/ZeroInitAbsorb.lean` |
| Lemma 2 a priori bounds | `lemma2_linf`, `lemma2_slope`, `lemma2_slope_le_one` | `FVMNew/Apriori.lean` |
| Lemma 3(i) conservative flux and radial `δ_t`-energy | `lemma3_qeta`, `lemma3_radial_energy` | `FVMNew/Lemma3Flux.lean`, `FVMNew/RadialEnergyIneq.lean` |
| Lemma 3(ii) tangent boundary decomposition | `lemma3_tan_bound` | `FVMNew/TanBound.lean` |
| Unique solvability threshold `Δt_sol` (Section 4.3) | `unique_core`, `unique_core_W`, `dtSol`, `CW`, `unique_cond_v2`, `CsolV2` | `FVMNew/UniqueSol.lean`, `FVMNew/BV2.lean` |
| `eq:sbp_macro` (macro half-cell summation by parts) | `sbp_macro` | `FVMNew/SBP.lean` |
| Internal auxiliary lemma H3 (boundary time SBP + Robin/Neumann) | `time_sbp`, `h3_endpoint`, `h3_bterm_sum`, `h3_dtw`, `h3_neumann_endpoint`, `h3_sum_budget` | `FVMNew/H3*.lean` |
| `J_1` … `J_7` per-step estimates | `est_J1`, `j2_combine`, `j3_convection`, `j4_coeff_sum`, `j5_gamma_T`, `j6_combine`, `j7_time_sum`, `lag_young`, `lag_A_sq`, `five_halves` | `FVMNew/J1Merge.lean`, `FVMNew/J2Merge.lean`, `FVMNew/J3Convection.lean`, `FVMNew/J4Coeff.lean`, `FVMNew/J5*.lean`, `FVMNew/J6*.lean`, `FVMNew/J7TimeSum.lean`, `FVMNew/B2Lag.lean` |
| `ε` ledger of Section 4.3 | `eps_ledger`, `eps_ledger_min`, `epsLedger` | `FVMNew/EpsLedger.lean` |
| Main theorem constants `E_*`, `c_𝓎`, `κ` and closure | `Estar`, `cY`, `kappaConst`, `main_energy_bound`, `s0_div_le_of_kappa` | `FVMNew/MainConst.lean`, `FVMNew/MainAssembly.lean` |
| Errata: two-node bound for the weight time quotient; `ε/2` budget split | `half_sum_abs_le`, `two_node_strict_example`, `weight_diff_bundle`, `eps_half_split`, `eps_three_halves_ne` | `FVMNew/Errata.lean`, `FVMNew/BV2.lean` |

The two files `fvm_new/AUDIT_NEW.md` and `fvm_new/SYMBOLS.md` contain the complete
paper↔Lean correspondence tables, including every assumption that is kept explicit.

---

## 2. Repository layout

```
.
├── fvm_new/                the Lean 4 package (self-contained)
│   ├── FVMNew/             877 theorems, 0 sorry, 0 axiom   ← Sections 2–4
│   ├── FVM/                23 modules: the small base layer
│   │                       (grid, discrete operators, parameters) that FVMNew builds on;
│   │                       vendored here so the repository has no external path dependency
│   ├── FVMNew.lean         umbrella module (imports every FVMNew module)
│   ├── AUDIT_NEW.md        paper ↔ Lean correspondence table
│   ├── SYMBOLS.md          symbol table (paper notation ↔ Lean names)
│   ├── lakefile.toml       requires mathlib v4.36.0 only
│   └── lake-manifest.json  pins Mathlib v4.36.0 (commit fc4f59e…)
├── scripts/verify.sh       build + sorry/axiom check
├── lean-toolchain          leanprover/lean4:v4.36.0
├── LICENSE
└── README.md
```

The package defines two Lean libraries, `FVM` (the vendored base layer) and `FVMNew`
(the formalization of the manuscript); `FVMNew` imports `FVM`, and `lake build` compiles both.
The only external requirement is Mathlib.

---

## 3. How to check

Requirements: [elan](https://github.com/leanprover/elan) (any recent version).

```bash
# from the repository root
./scripts/verify.sh
```

which runs, in order:

```bash
cd fvm_new
lake exe cache get   # one-off, ~2 GB
lake build
grep -rn '\bsorry\b' FVMNew/     # must be empty
grep -rn '^axiom'   FVMNew/      # must be empty
```

A successful build ends with

```
Build completed successfully (18429 jobs).
```

(or a number of the same order), and the two greps return nothing.
Verified on Lean `v4.36.0` / Mathlib `v4.36.0`; the reference run reports
**877 theorems, 0 `sorry`, 0 `axiom`**.

To inspect a single result, open `fvm_new/FVMNew/<Module>.lean`; every theorem carries a
docstring that names the corresponding paper label (e.g. `eq:est_J2`, `lm:Sobolev`(c)).

---

## 4. Scope: what is and is not formalized

This repository is a **modular** machine-checked verification of the analytic ingredients of
Sections 3–4. It is deliberately not an end-to-end formalization of Theorem 1: no single Lean
theorem takes "a discrete solution of the scheme" as a hypothesis and concludes the
`H¹ / L^∞ / space–radius / flux` estimate. What is checked, and what is not, is the following.

**(a) Fully proved, self-contained (no hypotheses beyond Mathlib).**

* all radial geometric identities and the radial SBP identity with surface flux;
* `A_r` is a non-singular `M`-matrix; `φ` is strictly increasing with the sharp bound
  `0 < φ_0 < ⋯ < φ_{M_r−1} ≤ γ_r/(1+γ_r) < 1`; the closed form of `κ_r` with its two-sided
  bounds; the flux recursion including the last row;
* exact discrete radial mass conservation and the gas–liquid cancellation of `Γ_ce`;
* the discrete Gronwall inequality, the three discrete Sobolev inequalities, and the
  elementary inequalities that the `ε`-ledger relies on (AM–GM, Cauchy–Schwarz,
  `(a+b)² ≤ 2a²+2b²`, `(a+b+c)² ≤ 3(a²+b²+c²)`, `(a+b)(a+b+c) ≤ (5/2)(a²+b²+c²)`);
* the **algebraic core** of each per-step estimate `J_1^k`–`J_7^k`: the absolute-value and
  Young manipulations, the `ε/N` budget allocations (`j2_combine`, `j6_combine`), the
  half-cell time summation by parts (`time_sbp`) and the `H`-telescoping identities.

**(b) Kept as explicit hypotheses, mirroring the paper.**

* the **Taylor remainder bounds** behind `eq:wucha_R4`, `eq:wucha_tan`, `eq:wucha_bdry_dt`:
  the truncation theorems are the constant-combination step that takes the remainder bounds
  as hypotheses; deriving them from `C⁴` regularity is not formalized;
* the **regularity assumption (H1)–(H3)** and the coefficient data of the scheme.

**(c) Known gap.**

* The **inductive closure** of Theorem 1 is machine-checked.  `FVMNew/MainTheorem.lean`
  defines the grid-level energies `Henergy` (`𝓗`) and `Yenergy` (`𝓨 = 𝓗 + 𝓔₀`), the
  cumulative quantity `Sseq` (`S_m = 4M₂D² + 8M₀Δt Σ_{k≤m}𝓨^k`) and the *per-step energy
  inequality* as a `Prop` (`PerStep`), and proves
  `theorem1_of_perStep`:
  `PerStep → 𝓨^{l+1} + c₀Δt Σ_{k≤l}𝓣 ≤ 4M₂ e^{8M₀T_e} D²`  (via `gronwall_final`).
* What is **not** formalized is the derivation of the raw master inequality `RawMaster`
  from the scheme itself; the closure `RawMaster → PerStep → Theorem 1` is machine-checked
  by `theorem1_of_rawMaster`.  The decomposition towards `RawMaster` is:
  * per-row tested energy steps (`tested_*_int_dt_step2`, `*_b0_step`, `*_bM_step`) are
    assembled into row storage identities (`master_T/Ca/W_row`) and decomposed into
    gradient/convection/`Γ_ce`/`Γ_s`/Robin/RT components (`master_*_row_decomp`);
  * the components are identified with `J₂`, `J₃`, the `J₁` grid part and the `J₅` tangent
    `ip` (`grad_robin_components_eq_J2`, `conv_components_eq_J3`,
    `TgamS_add_CagamS_eq_J1`, `gamCE_components_eq_ip`);
  * this yields `master_macro_identity`, and under an explicit RT/`Γ_ce`/radial budget
    hypothesis the master tested inequality (`master_tested_of_budget`, time-summed
    `master_tested_summed_of_budget`; `summed_dissipation_le_Jsum`);
  * `J₃`/`J₄`/`J₆` constants are absorbed into `Henergy`/`C_D D²`, and `J₁`/`J₂`/`J₅` have
    ledger forms; `ledger_sum7_summed` + `masterSummed_of_raw` produce `MasterSummed`.
  * The boundary rows use the paper's boundary-node `D_node` convention (left/right
    rectangle + integration-by-parts simplification): `Ca_b0/Ca_bM` use `D_node k 0` /
    `D_node k M`; `master_macro_identity` and the RT budgets contain no `Dcorr`, while the
    `(D_node − D_half)` boundary splitting remains part of the paper's `J₂`.
   * The RT decomposition into `J₄`, `J₅rest`, `J₆`, `J₇` and the radial budget are now
     proved from the exact cell relations (`ExactBudget`, `ExactBudgetCW`,
     `ExactBudgetFull`, `ExactFamily`, `Theorem1FromExactFamily`).
   * The layer-change terms `Hbdy j(j+1) − Hbdy (j+1)(j+1)` are handled by the `hvar`
     bound (`Hgrad_succ_self_le_of_hvar`, `C2_variable_absorption`); the coefficient
     variation/lower-bound inputs themselves are still hypotheses.
   * `J₁`'s radial parameters (`tq,tR,q,Rb,n₁,n₂,Cb,S,D`) are discharged by
     `exists_J1_radial_params` / `J1_radial_params_spec` (`h1_of_J1_le_pieces_auto`).
   * The generic `hC` ledger is assembled componentwise
     (`hC_of_component_bounds`, `hC_of_named_component_bounds`,
     `hC_of_named_component_bounds_hvar`, `hC_of_named_component_bounds_hvar_C2expr`);
     `FVMNew/HCFullSlots.lean`'s `hC_of_all_slots` now instantiates all seven
     slots with `C1expr..C5expr`, `C6seq`, `C7seq` and the named constants
     `C1const`, `C3K`–`C6K`, `C7const`.  The wrapper chain culminating in
     `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var`
     (`FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2Var.lean`) routes these
     through `theorem1_of_exactFamily` and discharges `h1–h7`, `hJ2`, `hH2`,
     `hTseq`, `hvar`, `hT2le`; the remaining inputs are the exact-data family,
     the scheme and the model coefficient/regularity hypotheses.
     The short endpoint name is `FVMNew.theorem1_endpoint`; the explicit
     remaining-hypothesis inventory is in `THEOREM1_ENDPOINT_ASSUMPTIONS.md`
     and the paper-provenance audit is in `PAPER_ASSUMPTION_AUDIT.md`.
* The scheme is recorded in `CoupledSchemeNew` (`FVMNew/Model.lean`) in the unified-tangent
  form, with `gamCE` shared by all nine macro rows; the vapor boundary rows use the paper's
  `D_node` boundary coefficient. The legacy `Assembly.lean` still contains the earlier
  `D_half/D_node`-factor variant.

Statements are therefore verified **modulo** (b). Where the paper writes a single constant
`E_c(ε)`, the Lean statements keep the coefficients explicit instead of introducing one symbol.

---

## 5. Version pinning

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` |
| Mathlib | `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) |

The manifest pins the full dependency set, so a single
`lake exe cache get` covers both packages.

---

## 6. License

MIT — see `LICENSE`.

### Theorem-1 exact-relation interface (Stage 4)

The end-to-end conditional Theorem 1 is 	heorem1_of_exactFamily
(FVMNew/Theorem1FromExactFamily.lean). Its hE and hbudget premises are no longer
free: they are produced from an exact data family ∀ k, ExactInteriorData ... k and
CoupledSchemeNew by

* masterErrorEqsFull_of_exactInterior / masterErrorEqsFull_all_of_exactFamily
  (nine exact cell relations + scheme rows ⇒ MasterErrorEqsFull with explicit RTs);
* udget_eq_of_exactInterior, hbudget_of_exactInterior, hbudget_all_of_exactFamily
  (T/Ca/W tested RT sums = J4 + J5rest + J6 + J7, under adLHS ≤ tq+tR).

The remaining paper estimates now have reduction interfaces in
FVMNew/PremiseReductions.lean and FVMNew/LedgerReductions.lean
(hTseq, hvar, hH2, hT2le, h1–h7, h2/hJ2). A precise list of what is
proved and what is still a hypothesis is maintained in
[vm_new/STATUS_NEW.md](fvm_new/STATUS_NEW.md).

### hC ledger reductions (Stage 4, rounds 42-79)

The `hC` absorption ledger is now assembled componentwise:

* generic templates: `hC_of_telescoping_bounds`, `hC_of_constant_bounds`,
  `hC_of_mixed_bounds`, `hC_of_component_bounds` (FVMNew/HLedgerReduction.lean);
* per-component bounds: `C1_mixed_absorption_const`, `C2_variable_absorption`
  (driven by the `hvar` coefficient-variation bound), `C3_le_Hglob_absorption`,
  `C4_le_const_absorption`, `C5_mixed_absorption`,
  `C6_weighted_const_absorption`, `C7const` (FVMNew/LedgerReductions.lean);
* named assembly: `hC_of_named_component_bounds` and its `hvar`-driven version
  `hC_of_named_component_bounds_hvar` (FVMNew/HLedgerReduction.lean).

A slot-by-slot map to the seven `C_i` bounds and the still-open analytic inputs
is kept in [fvm_new/STATUS_NEW.md](fvm_new/STATUS_NEW.md).

The current exact list of all 96 explicit hypothesis binders of
`theorem1_endpoint` (Unicode-aware count) is [THEOREM1_BINDERS.txt](THEOREM1_BINDERS.txt).
Recount with `pwsh scripts/audit_binder_count.ps1 <wrapper-file>`.
The 85 binders of the conditional `theorem1_endpoint_of_sampledG2` are in
[SAMPLEDG2_BINDERS.txt](SAMPLEDG2_BINDERS.txt); `scripts/verify_endpoints.ps1`
checks all wrapper binder counts, theorem count, `sorry`/custom-axiom counts,
and the `#print axioms` list of all seven endpoint aliases.
The 75 binders of the conditional `theorem1_endpoint_of_sampledG2Family` are in
[SAMPLEDG2FAMILY_BINDERS.txt](SAMPLEDG2FAMILY_BINDERS.txt).
The 74 binders of `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` are in
[SAMPLEDG2FAMILYD2NE_BINDERS.txt](SAMPLEDG2FAMILYD2NE_BINDERS.txt).
The full endpoint/binder-count matrix is [ENDPOINT_MATRIX.md](ENDPOINT_MATRIX.md).
The latest reproducible audit record is [VERIFICATION.md](VERIFICATION.md).
中文进度总报告见 [PROGRESS_CN.md](PROGRESS_CN.md)。
Taylor consistency index: [BRIDGE_TAYLOR.md](BRIDGE_TAYLOR.md).
G1 formal status: [G1_STATUS.md](G1_STATUS.md).
The concrete missing bridge pieces for an end-to-end proof (continuous
solution, `ExactInteriorData`/`DiscCoeffs` construction, G1/G4, final norm
assembly, `M=1` and `D2=0` branches) are listed in
[BRIDGE_TODO.md](BRIDGE_TODO.md).
The current frontier and blocked reduction attempts are recorded in
[NEXT_STEPS.md](NEXT_STEPS.md).
