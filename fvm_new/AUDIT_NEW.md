# Correspondence between the manuscript and the Lean development

> **Counting correction (round 28):** earlier binder counts in this file used
> an ASCII-only regex and omitted `hΔt` and the seven `hδ*1` hypotheses
> (8 Unicode-named binders in total).  Actual binder counts are the listed
> numbers + 8; after `red36` the actual count is **96** (doc's historical
> figures use the old ASCII-only convention).

This file maps every statement of Sections 3–4 of the manuscript to the Lean 4 theorem(s)
that formalize it, and records for each item whether it is

* **proved** — a self-contained theorem, no hypotheses beyond those of the paper;
* **partial** — the stated Lean theorem covers a part of the paper's claim (for instance the
  constant-combination step given the analytic remainder bounds, or the algebraic core of an
  estimate whose final assembly is not formalized);
* **hypothesis** — the paper's claim is not derived but carried as an explicit hypothesis.

Everything below was checked against the sources; the build is `lake build` on
Lean `v4.36.0` / Mathlib `v4.36.0` with 0 `sorry`, 0 `admit`, 0 custom `axiom`.
Module paths are relative to `fvm_new/FVMNew/`.

---

## 1. Section 3 — construction of the scheme

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| Radial weights: positivity, recursion, `Σ_{i} w_{r,i} = R_f²/2` | `radW_zero`, `radW_last`, `radW_pos`, `radW_telescope`, `radW_sum` | `Section2` | proved |
| Paper-form weights `w_i` (`= 2·radW/(R_f²)`, trapezoid) | `wR_zero`, `wR_mid`, `wR_last`, `wR_sum` | `Notation` | proved |
| `delta-x-bar(p delta_x v) - delta_x-bar(p)·Delta_x v = p-bar·delta_x² v` | `diffDiv_sub_divX_mul_DeltaX` | `Section2` | proved |
| Convection template | `conv_template`, `conv_div_expand`, `diffDiv_expand` | `Section2`, `Assembly` | proved |
| Radial SBP identity with surface flux term (Lemma 2.3(2)) | `sbp_radial_surface`, `ipRGrad_one` | `Section2`, `MassConservation` | proved |
| `A_r` tridiagonal matrix, positivity of its coefficients | `Ar_row0`, `Ar_row_mid`, `Ar_row_last`, `alphaR_pos`, `betaR_pos`, `lamR_pos` | `StaticCond` | proved |
| `A_r` is a non-singular `M`-matrix (rows sum `> 0`, irreducibly diagonally dominant) | `Ar_injective` | `StaticCond` | proved |
| `φ` recursion, positivity, monotonicity, sharp upper bound (Prop. 1(i)) | `phi_recursion`, `phi_0_pos`, `phi_mono`, `phi_le_gamma`, `phi_le_gamma_lt_one`, `phi_lt_one` | `Monotone`, `Monotone2`, `PhiUpper` | proved |
| Non-negativity of `1 - φ_i` used in the condensation | `phi_nonpos_of_nonpos`, `Ar_zero_expand`, `Ar_mid_expand` | `Monotone`, `PhiUpper` | proved |
| Flux recursion `F_{i+1} = φ_i F_i + β_i` (D.2), including the last row | `flux_step_zero`, `flux_step_mid`, `flux_last_step`, `flux_recursion_of_steps`, `flux_step_all` | `Flux`, `Kappa` | proved |
| Closed form of the condensation coefficient `κ_r` (D.4) | `kappaR_eq` | `Kappa` | proved |
| Two-sided bounds on `κ_r` | `sum_radW_phi_pos`, `sum_radW_phi_lt`, `sum_radW_all`, `kappaR_bounds` | `KappaBounds` | proved |
| `q-hat = κ_r C'_{M_r} - β_r`, affine dependence (E.1) | `qhat_eq`, `qhat_affine`, `gammas_eq` | `Condensation` | proved |
| `Γ_s = s_{C_a}C_a - s_T T + s_0` (E.1) | `gammas_affine`, `gammas_affine_old` | `Model` | proved |
| Thermodynamic symmetry: rank-1 PSD of the `2x2` coupling block (Prop. 1(ii)) | `coupling_psd`, `coupling_symm`, `coupling_psd_model` | `Section2`, `Model` | proved |
| Same for the unified-tangent (v2) block, i.e. with `s_T -> s_T - d_T Γ_ce`, `s_{C_a} -> s_{C_a} + H` | `coupling_psd_v2` | `CouplingV2` | proved |
| Coefficient-row identities of the assembled system (E.2) | `T_row_assembly`, `Ca_row_assembly`, `T_b0_assembly`, `T_bM_assembly`, `W_b0_assembly`, `Ca_b0_assembly`, `Ca_bM_assembly`; manuscript vapor boundaries `Ca_b0_assembly_v2`, `Ca_bM_assembly_v2` | `Assembly`, `V2Assembly` | proved |
| Exact discrete radial mass conservation, `Γ_ce` cancellation (Prop. 1(iii)) | `radial_mass_conservation`, `phase_change_cancel`, `phase_change_cancel_apply` | `MassConservation` | proved |
| Positivity of the thermodynamic coefficients | `alphaT_pos`, `alphaCa_pos`, `hasDerivAt_RH_T`, `hasDerivAt_RH_Ca` | `Thermo` | proved |
| Truncation errors `eq:wucha_R1`, `eq:wucha_R2` | `lemma21_combine`, `lemma22_combine`, `lemma23_combine`, `time_part_bound`, `center_part_bound`, `interior_part_combine` | `Lemma21`, `Lemma21Interior`, `Lemma22_23` | partial |
| Truncation errors `eq:wucha_R4`, `eq:wucha_tan`, `eq:wucha_bdry_dt` | `tan_remainder_bound`, `tan_remainder_time_diff`, `weighted_remainder_bound`, `weighted_time_diff_bound`, `boundary_expansion`, `flux_derivative_coeff`, `boundary_remainder_bound` | `Lemma31_41`, `Lemma41` | partial |

The truncation items are **partial** in the following precise sense: the Lean theorems are the
constant-combination steps that take the Taylor remainder bounds as hypotheses
(`|R| <= c (dx² + dt)` etc.). Deriving those bounds from the `C⁴` regularity of the exact
solution is not formalized.

---

## 2. Section 4 — a priori estimates and convergence

### 2.1 Assumptions and main result

| Paper item | Lean object | Module | Status |
|---|---|---|---|
| Assumptions (H1)–(H3) | `HypothesisH1`, `HypothesisH2`, `HypothesisH3` (structures) | `ModelAndScheme` | hypothesis |
| Error functionals, `E_0`, `T^{k±1/2}` | `errT`, `errCa`, `errW`, `errCf`, `E0`, `Tdiss` | `ModelAndScheme` | proved (definitions) |
| Discrete norms | `wMac`, `l2sq`, `slopeSq` | `SobolevDisc` | proved |
| Theorem 1 (`th:ErrorEstimates`), constants `E_*`, `c_y`, `κ` | `Estar`, `kappaConst`, `stepSum_le`, `s0_div_le`, `s0_le`, `s0_div_le_of_kappa` | `MainConst` | partial (constants and closure only; no end-to-end statement) |

### 2.2 Preliminaries

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| Lemma 1(a): discrete Gronwall | `discrete_gronwall` | `BasicDefs` | proved |
| Lemma 1(b)(a): `‖v‖_∞² <= (2/dx)‖v‖²` | `sobolev_linf` | `SobolevDisc` | proved |
| Lemma 1(b)(b): slope-vs-function inequality | `sobolev_slope` | `SobolevDisc` | proved |
| Lemma 1(b)(c): discrete interpolation `‖v‖_∞² <= ε‖δ_x v‖² + (1/ε + 1/L)‖v‖²` | `two_point_bound`, `sum_abs_sq_le`, `sum_abs_le_sqrt`, `interp_average`, `sobolev_interp` | `TwoPoint`, `CSTelescope`, `SobolevInterp`, `SobolevFull` | proved (with constant `8L` in place of `ε`) |
| Internal auxiliary lemma H1 (`C²` composite difference quotient) | `c2_diff_quotient` | `C2Diff` | partial (algebraic core; the decomposition itself is a hypothesis) |
| Internal auxiliary lemma H2 (zero-initial `L²` absorption) | `young_diff`, `zero_init_L2_absorb` | `ZeroInitAbsorb` | proved |
| Macro half-cell summation by parts (`eq:sbp_macro`) | `sbp_macro` | `SBP` | proved |

### 2.3 Lemma 2 (a priori bounds)

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| `‖e^{k}‖_∞` bound (`eq:apriori_Linf`) | `lemma2_linf` | `Apriori` | proved (constant `sqrt(2/dx)` instead of `sqrt(1 + 1/L)`) |
| Slope bound `|δ_x e| <= 1` (`eq:apriori_slope`, `eq:slope_bounds`) | `lemma2_slope`, `lemma2_slope_le_one` | `Apriori` | proved |

### 2.4 Lemma 3 (radial energy, conservative flux, tangent surface)

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| Conservative flux bound `|q-hat|` (Lemma 3(i), first part) | `weighted_cs`, `weighted_cs_abs`, `weighted_sum_bound`, `lemma3_qeta` | `WeightedCS`, `Lemma3Flux` | proved |
| Radial `δ_t`-energy (Lemma 3(i), second part) | `two_mul_sub_ge`, `sum_two_mul_sub`, `sum_sq_diff_le`, `lemma3_radial_energy` | `RadialEnergy`, `RadialEnergyIneq` | partial (the SBP identity `hident` is a hypothesis) |
| Tangent surface decomposition (Lemma 3(ii)) | `lemma3_tan_bound` | `TanBound` | proved (explicit `C_{b1}`, `C_{b2}`) |

### 2.5 Per-step estimates

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| `J_1^k`: cross-scale sorption/desorption cancellation | `abs_mul_le_young`, `qeta_sq_le`, `j1_cross_young`, `est_J1` | `J1Young`, `J1Merge` | proved (absorbed form) |
| `J_2^k`: summation by parts and weight-variation remainders | `Hsq_sub`, `Hsq_step`, `Hsq_step_div`, `weight_variation`, `j2_combine`, `j2_telescope`, `est_J2` | `J2Telescope`, `J234Patterns`, `J2Merge`, `V2Assembly` | proved (assembled form) |
| `J_3^k`: convection and non-conservative interior diffusion | `slope_young`, `j3_point`, `j3_convection` | `J3Pattern`, `J3Convection` | proved |
| `J_4^k`: Darcy and non-conservative diffusion coefficient errors | `sqrt_sum_sq_le`, `j4_coeff`, `j4_coeff_sum` | `J4Coeff` | proved |
| `J_5^k`: unified phase-change error, storage weight, interior truncation | `five_halves`, `three_sq_le`, `lag_young`, `lag_A_sq`, `lag_part`, `cf_mean_error`, `cf_storage_error`, `abs_mul_sq_le`, `j5_gamma_T`, `est_J5` | `J5V2`, `B2Lag`, `J5Storage`, `J5Gamma`, `V2Assembly` | proved (assembled form) |
| `J_6^k`: divergence-form diffusion coefficient errors | `young_sqrt`, `young_sqrt_real`, `j6_endpoint`, `j6_combine`, `j6_combine_uniform` | `J6Endpoint`, `J6Combine` | proved |
| `J_7^k`: six boundary half-cell truncations, time accumulation | `j7_time_sum` | `J7TimeSum` | proved |

| Theorem 1: inductive closure | `Sseq`, `PerStep`, `Sseq_succ`, `Sseq_zero`, `perStep_le_S`, `Sseq_growth`, `theorem1_of_perStep` | `MainTheorem` | proved (conditional on `PerStep`) |
### 2.6 Internal auxiliary lemma H3 (boundary time summation by parts)

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| Exact time summation by parts (`eq:bdry_sbp_id`) | `time_sbp`, `time_sbp_wb`, `time_sbp_dt` | `H3SBP` | proved |
| Robin case: endpoint term | `h3_endpoint` | `H3Endpoint` | proved |
| Robin case: `δ_t b` term | `h3_bterm_point`, `h3_bterm_sum` | `H3BTerm` | proved |
| Robin case: `δ_t w` term | `h3_dtw` | `H3Dtw` | proved |
| Neumann case (`eq:bdry_sbp_neumann`): endpoint term | `h3_neumann_endpoint` | `H3Neumann` | proved |
| Time accumulation of both cases | `h3_sum_budget`, `h3_sum_budget_le` | `H3Sum` | proved |

### 2.7 Section 4.4 — assembly and closure

| Paper item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| Unique solvability of one step; threshold `Δt_sol` | `unique_core`, `unique_core_W`, `dtSol_le_left`, `dtSol_le_right`, `CsolV2`, `CsolV2_pos`, `unique_cond_v2` | `UniqueSol`, `BV2` | proved |
| `ε`-ledger (`c_0`, `ε = min{1/6, c_0/32}`, the four deductions) | `epsLedger`, `epsLedger_pos`, `epsLedger_le_sixth`, `epsLedger_le_c0`, `eps_ledger`, `eps_ledger_min` | `EpsLedger` | proved |
| Discrete Gronwall closure (`eq:gronwall_final`) | `sm_growth`, `gronwall_closure`, `gronwall_bound_form`, `gronwall_final` | `GronwallClosure`, `GronwallFinal` | proved |
| Energy assembly of the final estimate | `cY_pos`, `cY_le_one`, `main_energy_bound` | `MainAssembly` | partial (takes the per-step bounds as hypotheses) |

### 2.8 Errata recorded in the manuscript

| Item | Lean theorem(s) | Module | Status |
|---|---|---|---|
| The interface average of a nonlinear weight must be bounded by the **two-node** sum, not by the averaged difference | `half_sum_abs_le`, `two_node_strict_example`, `weight_diff_bundle`, `weight_diff_bundle_eta` | `Errata`, `BV2` | proved |
| The `ε/2` budget split of the cross-gradient and boundary Young terms | `eps_half_split`, `eps_three_halves_ne`, `eps_varwise_split` | `Errata` | proved |

---

## 3. Summary

| Status | Count |
|---|---|
| proved | 51 rows |
| partial | 7 rows (the `eq:wucha_*` truncation steps, H1, the Lemma 3(i) energy, `J_2`, `J_5`, the Theorem 1 constants, the energy assembly) |
| hypothesis | 2 rows (assumptions (H1)–(H3), and the Taylor-data row) |

Known gaps, restated plainly:

1. There is no end-to-end Lean theorem stating Theorem 1 for a discrete solution of the scheme.
2. There is no assembled `est_J2` / `est_J5` theorem; those two estimates are verified through
   their pieces.
3. `CoupledSchemeNew` (`Model.lean`) records the scheme in the unified-tangent form of the final
   manuscript, but no theorem consumes it: the inequality theorems take scalar/sequence data
   directly. The assembled coefficient rows (`Assembly.lean`) are proved for the modular formula.
4. Taylor remainder bounds and the regularity assumptions stay explicit hypotheses.

These points are also stated in `README.md`, Section 4.

---

## 4. Theorem-1 pipeline (Stages A–D, modules added after the table above)

| Step | Lean name(s) | Module | Status |
|---|---|---|---|
| Inductive closure (PerStep -> final bound) | `Sseq`, `PerStep`, `Sseq_succ`, `Sseq_zero`, `perStep_le_S`, `Sseq_growth`, `theorem1_of_perStep` | `MainTheorem` | proved |
| Grid-level statement (conditional on PerStep) | `errTseq`, `errCaseq`, `errWseq`, `Yseq`, `Tseq`, `theorem1_scheme`, `theorem1_estar` | `MainTheoremScheme` | proved |
| Error equations, macro rows | `error_eq_T_int`, `error_eq_Ca_int`, `error_eq_W_int`, `error_eq_T_b0`, `error_eq_T_bM`, `error_eq_Ca_b0`, `error_eq_Ca_bM`, `error_eq_W_b0`, `error_eq_W_bM` | `ErrorEq`–`ErrorEq3` | proved |
| Error equations, radial | `error_eq_radial_interior`, `error_eq_radial_center`, `error_eq_radial_surface`, `error_eq_radial_init` | `ErrorEq4` | proved |
| SumStep -> PerStep | `SumStep`, `perStep_of_sumStep`, `sum_range_succ_shift` | `PerStepFromSum` | proved |
| PreAbsorb + H2Absorb -> SumStep | `PreAbsorb`, `H2Absorb`, `sumStep_of_preAbsorb` | `EnergyAssembly` | proved |
| Grid-level weighted zero-initial L2 absorption | `h2_l2sq`, `h2Absorb_of_h2`, `h2_E0` | `H2Grid`, `H2Absorb`, `H2E0` | proved |
| Energy step: time term, diffusion SBP, tested equation | `l2sq_time_ge`, `l2sq_dt_ge`, `sbp_diff`, `diffDiv_Ico_sum`, `test_W_int`, `energy_step_of_pointwise` | `EnergyIdentity`, `DiffSBP`, `DiffStep`, `TestedEqW`, `EnergyStepGeneric` | proved |
| Energy step: three interior rows and six boundary rows | `energy_step_T_int`, `energy_step_Ca_int`, `energy_step_W_int'`, `energy_step_T_b0`, `energy_step_T_bM`, `energy_step_Ca_b0`, `energy_step_Ca_bM`, `energy_step_W_b0`, `energy_step_W_bM` | `EnergyStepInst`, `EnergyStepBdry`, `EnergyStepBdry2` | proved |
| Half-integer time-index shift | `sum_Icc_one_pred`, `sum_half_shift_le` | `PreAbsorbInit` | proved |
| δ_t-testing setup: μ_T, μ_C; bilinear SBP; tested equations | `muT`, `muC`, `sbp_diff2`, `tested_W_int_dt`, `tested_T_int_dt`, `tested_Ca_int_dt`, `tested_{T,Ca,W}_{b0,bM}_dt` | `MuCoeff`, `TestedEqDt`, `TestedEqDtBdry` | proved |
| δ_t-testing: grad-time identities and energy steps | `grad_time_step`, `diffDiv_time_leibniz`, `tested_{T,Ca}_int_dt_step2`, `tested_W_int_dt_step`, `{T,Ca,W}_{b0,bM}_step`, `b0_combine`, `bM_combine` | `GradTime`, `BdryStepDt` | proved |
| L_x operator, inner product, SBP | `Lx`, `ip`, `sbp_Lx`, `ip_eq_FVM`, `ip_abs_le`, `ip_abs_le_young` | `LxOp` | proved |
| J_1..J_7 grid-level definitions (with parameters for quantities absent from the Lean model) | `J1`..`J7`, `J2_eq`, `storageMac`, `storageMac_split` | `JDefs`, `MasterLHS` | definitions only |
| Bounds for the J_i pieces | `j3_{T,Ca}_bound`, `j4_{A,B,D,Dw}_bound`, `J5_{tangent,Cv,eps,rhos}_young`, `J1_GamS_young`, `J6_{T,Ca,W}_bound`, `J6_bdry{0,M}_bound`, `J6_bound`, `J7_time_sum_bound`, `J2_{T,Ca,W}_telescope`, `J2_telescoped`, `wtvar_{T,Ca}_bound`, `J2_robin_{T0,TM,Ca0,CaM}_bound`, `abs_mul_mul_le` | `JInst` | proved |
| J_5 (manuscript grouping) ingredients | `l2sq_dGam_le`, `J5_tangent_final`, `l2sq_sub_add_le`, `J5_l2sq_v_le`, `l2sq_const_mul`, `l2sq_mul_sq_le`, `ip_abs_le_young_l2sq`, `CG_step`, `CG_sum_step`, `J5_ips_le`, `J5_R_sum_bound` | `JInst` | proved |
| J_5 (`eq:est_J5`) closing: the `1/(2ε)` Young remainders via `l2sq_dtDiff_le` | `l2sq_nonneg`, `J5_Theta_mu_le`, `J5_young_arith`, `J5_young_rem_le` | `JInst` | proved |
| J_5 (`eq:est_J5`) closing: square-bound term (`C_ΓΔt ≤ ε`) and combined step | `E3`, `J5_first_term_le`, `J5_le_est_step` | `JInst` | proved |
| J_5 (`eq:est_J5`) final explicit estimate and `est_J5` assembly | `E3_le_E0`, `J5_R_eps_le`, `J5_le_est`, `J5_le_est_assembled` | `JInst` | proved |
| J_1 (`eq:est_J1`) grid-level assembly (`est_J1` + Γ_s Young terms + E0 form) | `J1_GamS_young_C`, `J1_le_pieces`, `J1_le_est` | `JInst` | proved (radial data and Γ_s-error bounds are explicit hypotheses) |
| Ledger closure: summed ledger and `MasterSummed` → `PreAbsorb` | `MasterSummed`, `preAbsorb_of_masterSummed`, `ledger_sum7_summed` | `PreAbsorbGlue` | proved (`MasterSummed` is the explicit interface from the energy-step assembly) |
| Master inequality → ledger: `RawMaster` + J bounds + `T₂` shift ⇒ `MasterSummed` | `RawMaster`, `masterSummed_of_raw` | `PreAbsorbGlue` | proved (`RawMaster` is the explicit interface from the energy-step assembly) |
| J_2 (`eq:est_J2`) ledger shape: dissipative average form → `Tseq`; telescoping form | `J2_T_le_Tseq`, `J2_le_ledger` | `J2Shape` | proved (H is `Hbdy`; comparison with a global `H` sequence is still open) |
| J_2 energy `Hbdy` → constant-coefficient `Henergy` | `Hbdy_le_Henergy` | `J2Main` | proved (explicit coefficient upper-bound hypotheses) |
| Discrete Poincaré-type bound (`‖δ_x v‖² ≤ (8/Δx²)‖v‖²`) and slope-sum identity | `dx_sum_dxDiff_sq`, `slopeSq_le_l2sq` | `AvgBound` | proved |
| J_6 (`eq:est_J6`) ledger shape: dissipative terms via Poincaré → `Tseq` | `dx_slope_mul_le`, `J6_le_ledger` | `JInst` | proved (coefficient-error terms remain as `C₆`) |
| Interior-sum weighted bound `Δx·Σ_{Ico} f² ≤ l2sq f` | `dx_Ico_sum_le_l2sq` | `AvgBound` | proved |
| J_3 (`eq:est_J3`) ledger shape | `J3_le_ledger` | `JInst` | proved |
| J_4 (`eq:est_J4`) ledger shape | `J4_le_ledger` | `JInst` | proved |
| Storage lower bound `eq:lhs_storage`: `c₀(‖δ_te‖²+‖δ_tξ‖²+‖δ_tζ‖²) ≤ storageMac` | `storageMac_ge` | `MasterLHS` | proved (coefficient bounds explicit) |
| `c_mac := min{C_min μ_{T,min}, ε_min μ_{C,min}, ρ(1−ε₀)}` and its storage bound | `cmac`, `storageMac_ge_cmac` | `MasterLHS` | proved |
| Paper's `c₀ := min{c_mac,3/4}` and `ε := min{1/6,c₀/32}` selection | `c0Ledger`, `c0Ledger_pos`, `c0Ledger_le_cmac`, `c0Ledger_le_three_quarters`, `c0Ledger_le_one`, `preAbsorb_of_masterSummed_epsLedger` | `EpsLedger`, `PreAbsorbGlue` | proved |
| Interior central-difference bound `Σ_{Ico}(Δ_x v)² ≤ slopeSq v / Δx` | `Ico_DeltaX_sq_le_slopeSq` | `AvgBound` | proved |
| J_3 constant term absorbed into `Henergy` | `J3_le_ledger_H` | `JInst` | proved (coefficient positivity hypotheses) |
| J_4 constant term absorbed into `C_D D²` | `J4_le_ledger_D` | `JInst` | proved (exact-solution gradient bound explicit) |
| Master tested inequality: per-row storage identities (`T`, `Ca`, `W`) from interior δ_t tests + boundary steps | `master_T_row`, `master_Ca_row`, `master_W_row` | `MasterRows` | proved |
| Combine the three row storage identities into `storageMac` | `storageMac_eq_of_rows` | `MasterRows` | proved |
| Decompose each row RHS into gradient / convection / Γ_ce / Γ_s / Robin / RT components | `master_T_row_decomp`, `master_Ca_row_decomp`, `master_W_row_decomp` | `MasterRows` | proved |
| `ip` linearity and scalar-pull lemmas | `ip_add_right`, `ip_sub_right`, `ip_mul_left_eq_mul_right`, `ip_mul_left_eq_mul_right_assoc` | `MasterRows` | proved |
| `Γ_s` components of `T`+`Ca` rows = `J₁` grid `ip` part | `TgamSComp_eq_ip`, `CagamSComp_eq_ip`, `TgamS_add_CagamS_eq_ip`, `TgamS_add_CagamS_eq_J1` | `MasterRows` | proved |
| `Γ_ce` components of `T`+`Ca`+`W` rows = `ip(Γ_ce err)(λμ_Tδ_te−μ_Cδ_tξ+δ_tζ)` | `TgamCEComp_eq_ip`, `CagamCEComp_eq_ip`, `WgamCEComp_eq_ip`, `gamCE_components_eq_ip` | `MasterRows` | proved |
| Gradient and Robin components = `J₂` minus the `D_node−D_half` boundary corrections | `grad_comp_eq`, `TgradComp_eq`, `CagradComp_eq`, `WgradComp_eq`, `TrobComp_eq`, `CarobComp_eq`, `grad_robin_components_eq_J2` | `MasterRows` | proved |
| Convection components of `T`+`Ca`+`W` rows = `J₃` | `conv_factor`, `sum_Ico_conv_identity`, `conv_comp_eq`, `TconvComp_eq`, `CaconvComp_eq`, `WconvComp_eq`, `conv_components_eq_J3` | `MasterRows` | proved |
| Nine `δ_t` error equations bundled as `MasterErrorEqs` | `MasterErrorEqs` | `MasterRows` | structure |
| Master macro identity (paper boundary `D_node`): `storageMac = J₂+J₃+ip(Γ_ce err)+J₁_grid+RT parts` | `master_macro_identity` | `MasterRows` | proved (from `MasterErrorEqs`) |
| Master tested inequality conditional on RT/Γ_ce/radial budget: `storageMac + radLHS ≤ J₁+⋯+J₇` (budget has no `Dcorr`) | `master_tested_of_budget` | `MasterRows` | proved (budget hypothesis explicit) |
| `D_node−D_half` boundary splitting remains inside `J₂` (and `Dcorr` as its algebraic difference); exact `J₂` equality in the degenerate `D_node=D_half` case | `Dcorr`, `grad_robin_components_eq_J2_of_dnode` | `MasterRows` | proved |
| `J₅` split into tangent `ip dGam v` and remainder `J5rest`; tangent instantiation `dGam=Γ_ce err` | `J5rest`, `J5_eq_tangent_add_rest`, `J5_tangent_eq` | `MasterRows` | proved |
| Master tested inequality with the `Γ_ce` tangent term canceled: budget `RTsum + radLHS ≤ (tq+tR)+J4+J5rest+J6+J7` | `master_tested_of_budget_J5rest` | `J5RestBudget` | proved |
| Summed version of the `J5rest` budget | `master_tested_summed_of_budget_J5rest` | `J5RestBudget` | proved |
| Convert the `J5rest` budget back to the `ip`-included budget used by `master_tested_of_budget` / `theorem1_of_budget_and_J2` | `hbudget_with_ip_of_J5rest` | `J5RestBudget` | proved |
| Full paper `ΔΓ_ce` = tangent `gamCEerr` + lag `gamCElag`; `dGamCE_eq_gamCEerr_add_lag` | `gamCElag`, `dGamCE`, `dGamCE_eq_gamCEerr_add_lag` | `J5Lag` | proved |
| `J₅` with full `ΔΓ_ce` split as `ip gamCEerr + J5restDelta` (rest includes lag weighted term) | `J5restDelta`, `J5_eq_tangent_add_rest_delta` | `J5Lag` | proved |
| Master budget with full-`ΔΓ_ce` lag term included in `J5restDelta`, single-layer and summed | `master_tested_of_budget_J5restDelta`, `master_tested_summed_of_budget_J5restDelta` | `J5Lag` | proved |
| Paper-literal error equations using full `dGamCE` (`MasterErrorEqsDGam`) and conversion to `MasterErrorEqs` by moving lag terms into RT (T/W add, Ca subtract) | `MasterErrorEqsDGam`, `MasterErrorEqsDGam.toMasterErrorEqs` | `J5Lag` | proved |
| RT component shift identities when lag is moved into RT (`TrtComp_shift`, `CartComp_shift`, `WrtComp_shift`, `ip_lag_combine`) | `TrtComp_shift`, `CartComp_shift`, `WrtComp_shift`, `ip_lag_combine` | `J5LagBudget` | proved |
| Paper-literal budget path: `MasterErrorEqsDGam` + lag-free `J5rest` budget ⇒ master inequality with `J5(dGamCE)` (conclusion has full `ΔΓ_ce`) | `master_tested_of_budget_J5lag` | `J5LagBudget` | proved |
| Summed version of the paper-literal `J5lag` budget path | `master_tested_summed_of_budget_J5lag` | `J5LagBudget` | proved |
| Full `Γ_s` error: `dGamS = gamSerr + gamSlag`, where `gamSlag = Γ_s(x,t_{k+1}) − gamS(Tex,Caex)` | `gamSlag`, `dGamS`, `dGamS_eq_gamSerr_add_lag` | `GammaSLag` | proved |
| Paper-literal error equations with full `ΔΓ_ce` and full `Γ_s` error (`MasterErrorEqsFull`); conversion to `MasterErrorEqsDGam` by moving `Γ_s` lag into RT (T: ×`λ`, Ca: unweighted) | `MasterErrorEqsFull`, `MasterErrorEqsFull.toMasterErrorEqsDGam` | `GammaSLag` | proved |
| `J₁(dGamS) − J₁(gamSerr)` equals the weighted `ip` of `Γ_s` lag | `J1_dGamS_sub_gamSerr` | `GammaSLag` | proved |
| Full paper-error-equation budget: `MasterErrorEqsFull` + lag-free `J5rest` budget ⇒ master inequality with `J₁(dGamS)` and `J5(dGamCE)` | `master_tested_of_budget_Full` | `FullBudget` | proved |
| Summed version of the full-error-equation (`dGamS` + `dGamCE`) master budget | `master_tested_summed_of_budget_Full` | `FullBudget` | proved |
| Full paper-literal top-level Theorem 1: `MasterErrorEqsFull` (`dGamCE` + `dGamS`) + lag-free `J5rest` budget + `h1` for `J₁(dGamS)` + `h5` for `J₅(dGamCE)` | `theorem1_of_budget_Full` | `Theorem1FromBudgetFull` | proved |
| Exact-coefficient interior model: exact data `ExactInteriorData` (exact solution/coefficients and exact cell relations with remainders `R₁,R₂,R₃`) | `ExactInteriorData`, `exactA`, `exactB`, `exactGamCE` | `ExactInterior` | structure/defs |
| Interior T error equation with explicit `RT_T` (exact-minus-scheme coefficient errors + `R₁` + `(Cv−CvE)δ_t T_ex`) | `ExactInteriorData.error_T_int` | `ExactInterior` | proved |
| Interior Ca error equation with explicit `RT_C` | `ExactInteriorData.error_Ca_int` | `ExactInterior` | proved |
| Interior W error equation with explicit `RT_W` | `ExactInteriorData.error_W_int` | `ExactInterior` | proved |
| Difference-operator linearity helpers for exact RT bookkeeping | `fluxDiv_sub_left`, `divX_sub`, `diffDiv_sub_left`, `DeltaX_sub` | `ExactInterior` | proved |
| Exact boundary relations in `ExactInteriorData`: `hTb0/hTbM/hCab0/hCabM/hWb0/hWbM` with exact boundary coefficient `DnodeE` | `ExactInteriorData` | `ExactInterior` | structure fields |
| Boundary T error equations with explicit `RT0_T`, `RTM_T` | `ExactInteriorData.error_T_b0`, `ExactInteriorData.error_T_bM` | `ExactInterior` | proved |
| Boundary Ca error equations with explicit `RT0_C`, `RTM_C` | `ExactInteriorData.error_Ca_b0`, `ExactInteriorData.error_Ca_bM` | `ExactInterior` | proved |
| Boundary W error equations with explicit `RT0_W`, `RTM_W` | `ExactInteriorData.error_W_b0`, `ExactInteriorData.error_W_bM` | `ExactInterior` | proved |
| `dxDiff` subtraction linearity helper | `dxDiff_sub` | `ExactInterior` | proved |
| Explicit RT sequences/elements from exact relations: `exactRT_T/C/W`, `exactRT0_T`, `exactRTM_T`, `exactRT0_C`, `exactRTM_C`, `exactRT0_W`, `exactRTM_W` | defs | `ExactInterior` | definitions |
| Assembly: exact interior data (all 9 exact cell relations) + `CoupledSchemeNew` ⇒ `MasterErrorEqsFull` with the explicit RTs | `masterErrorEqsFull_of_exactInterior` | `ExactInterior` | proved |
| T-row RT budget components: coefficient-error convection = `J₄` T part (`conv_comp_eq`); diffusion = `J₆` `Lx` term; storage = `J₅rest` C_v term; interior/boundary `R₁` = `J₅rest`/`J₇` | `TrtComp_Tconv_eq`, `TrtComp_Tdiff_eq`, `TrtComp_Tstor_eq`, `TrtComp_TR_int_eq`, `TrtComp_TR_bdry_eq`, `ip_Lx_eq` | `ExactBudget` | proved |
| T-row decomposition `exactRT_T = conv + diff + stor + R₁` (pointwise & tested) | `exactRT_T_pointwise`, `TrtComp_exactRT_T_decomp` | `ExactBudget` | proved |
| T-row complete budget identity `TrtComp(exactRT_T) = J₄_T + J₆_T + J₅rest_T + J₇_T` | `TrtComp_exactRT_T_eq_budget` | `ExactBudget` | proved |
| Ca-row RT budget components: `ΔB` convection (`J₄`), `ΔD` nonconservative (`J₄`), conservative diffusion + boundary splitting (`J₆`, with `dDnodeCa`), `ε` storage (`J₅rest`), `R₂` interior/boundary (`J₅rest`/`J₇`) | `CartComp_Cconv_eq`, `CartComp_Cnc_eq`, `CartComp_Cdiff_eq`, `CartComp_Cstor_eq`, `CartComp_CR_int_eq`, `CartComp_CR_bdry_eq` | `ExactBudgetCW` | proved |
| W-row RT budget components: `ΔD_w` conservative (`J₆`), nonconservative (`J₄`), `ρ_s` storage (`J₅rest`), `R₃` interior/boundary (`J₅rest`/`J₇`) | `WrtComp_Wdiff_eq`, `WrtComp_Wnc_eq`, `WrtComp_Wstor_eq`, `WrtComp_WR_int_eq`, `WrtComp_WR_bdry_eq` | `ExactBudgetCW` | proved |
| W-row pointwise/decomposition and complete budget identity | `exactRT_W_pointwise`, `exactRT0_W_pointwise`, `exactRTM_W_pointwise`, `WrtComp_exactRT_W_decomp`, `WrtComp_exactRT_W_eq_budget` | `ExactBudgetCW` | proved |
| Ca-row pointwise/decomposition and complete budget identity | `exactRT_C_pointwise`, `exactRT0_C_pointwise`, `exactRTM_C_pointwise`, `CartComp_exactRT_C_decomp`, `CartComp_exactRT_C_eq_budget` | `ExactBudgetCW` | proved |
| Full three-row budget equality with explicit coefficient-error instantiations (`dAT,dBCa,dDCa,dDwW,dKeT,dDnCa`; `CvE,epsE,rhosEx`; `R1,R2,R3`; `rT0...`) | `budget_eq_of_exactInterior` | `ExactBudgetFull` | proved |
| `hbudget` from exact relations: `RTsum + radLHS ≤ (tq+tR) + J₄ + J₅rest + J₆ + J₇` under `radLHS ≤ tq+tR` | `hbudget_of_exactInterior` | `ExactBudgetFull` | proved |
| Exact-family bridge: `∀ k, ExactInteriorData` + `CoupledSchemeNew` ⇒ all-layer `MasterErrorEqsFull` with exact RTs (requires sequence compatibility) | `masterErrorEqsFull_all_of_exactFamily` | `ExactFamily` | proved |
| Exact-family bridge: all-layer concrete `hbudget` inequality under `∀ k≤l, radLHS k ≤ tq k + tR k` | `hbudget_all_of_exactFamily` | `ExactFamily` | proved |
| `theorem1_of_budget_Full` wrapper: `hE`/`hbudget` supplied by exact data family + `CoupledSchemeNew` + compatibilities + `radLHS ≤ tq+tR`; remaining paper estimates (`h1–h7`, `hC`, `hH2`, `hTseq`, `hJ2`, `hvar`, `hT2le`, etc.) stay as hypotheses | `theorem1_of_exactFamily` | `Theorem1FromExactFamily` | proved |
| Premise reductions: `hTseq` from global coefficient lower bounds with `radLHS = (2/R_f²)ΔtEtaSq`; `hvar` from coefficient time-change bounds; `hH2` from per-layer H2 with `K = Kmax·16C_end²/c₀` | `hTseq_of_coeff_bounds_rad`, `hvar_of_coeff_time_bounds`, `hH2_of_perLayer` | `PremiseReductions` | proved |
| Premise reduction: pointwise `T2 k ≤ Tseq k` ⇒ `hT2le` | `hT2le_of_pointwise_le` | `PremiseReductions` | proved |
| Default-radial `hTseq` (`radLHS = (2/R_f²)ΔtEtaSq`, no separate `hrad`) | `hTseq_of_coeff_bounds` | `PremiseReductions` | proved |
| Per-layer H2 ⇒ `H2Absorb` with explicit `T := Tseq` sequence | `hH2_of_perLayer_Tseq` | `PremiseReductions` | proved |
| `eps` 缩放 `epsScale = eps/(2cTm²+2cC²+2)` 后，`J3_le_ledger`/`J4_le_ledger` 直接给出 `h3`/`h4` 形态（显式 `C3`/`C4`） | `epsScale`, `h3_of_J3_le_ledger`, `h4_of_J4_le_ledger` | `LedgerReductions` | proved |
| 逐层 `|J7| ≤ c(Δx²+Δt)` ⇒ theorem1 中 `h7`（`C7 = Te·c(Δx²+Δt)`） | `h7_of_J7_time_sum_bound` | `LedgerReductions` | proved |
| `J6` 的 `eps` 缩放 `epsScale6` 及逐层 `J6_le_ledger` ⇒ theorem1 中 `h6` 形状（含时间求和，`C6 = ΔtΣE6`） | `epsScale6`, `h6_of_J6_le_ledger` | `LedgerReductions` | proved |
| `J5` 的小参数缩放 `epsScale5 = eps/3` 及 `J5_le_est_assembled` ⇒ theorem1 中 `h5` 形状（系数 `2ε`，显式 `C5`） | `epsScale5`, `h5_of_J5_le_est_assembled` | `LedgerReductions` | proved |
| 单层 `J1_le_pieces`（`GamS=0`）⇒ theorem1 中 `h1` 形状（显式 `C1`，含 `GamS`/测试自积项） | `h1_of_J1_le_pieces` | `LedgerReductions` | proved |
| `hJ2` 的自然选择：`J2RHSOf k = J2 k + (1/dt)(Hbdy(k+1)−Hbdy k)`，该选择下 `hJ2` 自动成立 | `J2RHSOf`, `hJ2_of_J2RHSOf` | `PremiseReductions` | proved |
| `J2_le_j2form` ⇒ `h2` 对 `J2RHSOf` 的界（显式 `C2 = C(Hgrad_{k+1}+Hgrad_k) + (1/dt)(Bnd_{k+1}−Bnd_k)`） | `h2_of_J2_le_j2form` | `LedgerReductions` | proved |
| theorem1 `hH2` 的直接形态（`T` 取默认 `Tseq`，含三类 `dtDiff` 与 `dtEtaSq`） | `hH2_Tseq_of_perLayer` | `PremiseReductions` | proved |
| `hC` 的一致性特例：`C₁=…=C₇=0`、`CE'=Csum'=M2'=0` 时账本不等式自动成立 | `hC_of_zeroC` | `PremiseReductions` | proved |
| `hC` 的逐层吸收归约：`C₁+…+C₅` 满足能量差 + H/E 预算 + D² 界、`C₆+C₇` 满足端点同型界 ⇒ `hC`（`CE'=aΔt+a₆`, `Csum'=bΔt+b₆`, `M2'=cΔt(l+1)+c₆`） | `hC_of_telescoping_bounds` | `HLedgerReduction` | proved |
| `hC` 的常数界吸收：`C₁+…+C₅ ≤ K15`、`C₆+C₇ ≤ K67`、`lΔt ≤ Te`、`D2>0` ⇒ `hC`，`CE'=Csum'=0`、`M2'=((Te+Δt)K15+K67)/D2` | `hC_of_constant_bounds` | `HLedgerReduction` | proved |
| `hC` 混合吸收：逐层 `C₁+…+C₅ ≤ a(E^{k+1}−E^k)+bΔt(H^{k+1}+H^k+E^k)+K15`，端点 `C₆+C₇ ≤ a₆(E^{m+1}+E^m)+b₆Δt(...)+K67` ⇒ `hC`，状态项入 `CE',Csum'`、常数项入 `M2'·D2` | `hC_of_mixed_bounds` | `HLedgerReduction` | proved |
| `hC` 分项版吸收：对 `C₁,…,C₇` 分别给定同型界，逐项相加后套用混合吸收（便于直接对接 `h1–h7` 各自的 `C_i`） | `hC_of_component_bounds` | `HLedgerReduction` | proved |
| `h1` 径向参数存在性：对任意 `tq,tR` 与 `Rf>0`，可取 `q=tq,Rb=1,Cb=1,S=1,D=0` 及足够大 `n1=n2`，使 `tq=q·Rb`、`tR≤2/Rf²·n2n1`、`q²≤4/Rf²(n1²+n2²)`、`Rb²≤Cb(S²+D²)` | `exists_J1_radial_params` | `PremiseReductions` | proved |
| 径向参数具体选择 `radialN Rf tq tR = max 1 (max (|tq|Rf) (tR Rf²/2))` 及其条件验证；自动选参的 `h1`（不再需要 `q,Rb,n1,n2,Cb,S,D` 假设） | `radialN`, `J1_radial_params_spec`, `h1_of_J1_le_pieces_auto` | `PremiseReductions`/`LedgerReductions` | proved |
| `hT2le` 特例：`T2=Tseq`，或 `T2=0` 且 `Tseq≥0` | `hT2le_of_eq`, `hT2le_of_zero` | `PremiseReductions` | proved |
| `Tseq` 非负及分量界：`l2sq(dte)≤Tseq`, `l2sq(dtxi)≤Tseq`, `l2sq(dtze)≤Tseq` | `Tseq_nonneg`, `l2sq_dte_le_Tseq`, `l2sq_dtxi_le_Tseq`, `l2sq_dtze_le_Tseq` | `PremiseReductions` | proved |
| 测试权时间差商界：`‖μ_T δ_t e‖² ≤ cTm²·Tseq`，`‖μ_C δ_t ξ‖² ≤ cC²·Tseq`（含 `Tseq` 分量界） | `l2sq_muT_dte_le_Tseq`, `l2sq_muC_dtxi_le_Tseq` | `PremiseReductions` | proved |
| 耦合测试权界：`‖λ μ_T δ_t e‖² ≤ cT²·Tseq`（`|λμ_T|≤cT`） | `l2sq_lam_muT_dte_le_Tseq` | `PremiseReductions` | proved |
| `E0` 非负与其三个 `l2sq` 分量界（`l2sq e, l2sq ξ, l2sq ζ ≤ E0`） | `E0_nonneg`, `l2sq_sub2T_le_E0`, `l2sq_sub2Ca_le_E0`, `l2sq_sub2W_le_E0` | `PremiseReductions` | proved |
| `J1_le_est`（带 `hGerr`）⇒ `h1` 形状，`C1 = 常数 + (εCG/2+(cTm²+cC²)/(εΔt²))·(E0^{k+1}+E0^k)` | `h1_of_J1_le_est` | `LedgerReductions` | proved |
| `slopeSq ≤ 2·Hglob` 吸收：温度权 `1 ≤ K_e μ̄_T` 且 `gradC,gradW≥0`、`Bnd≥0` 时，`slopeSq T ≤ 2Hglob` | `slopeSq_le_two_Hglob` | `LedgerReductions` | proved |
| `slopeSq C_a ≤ 2·Hglob`、`slopeSq ζ ≤ 2·Hglob` 吸收界（对应权下界与其余梯度/边界项非负） | `slopeSq_Ca_le_two_Hglob`, `slopeSq_W_le_two_Hglob` | `LedgerReductions` | proved |
| `J₃/J₄` 的 `Δ_x` 平方和吸收：`dx·Σ_{Ico 1 M} (Δ_x v)^2 ≤ slopeSq v`（`Δ_x=(v_{j+1}−v_{j−1})/(2dx)`） | `deltaX_sq_sum_le_slopeSq` | `LedgerReductions` | proved |
| `μ_C` 加权 `Δ_x` 平方和：`dx·Σ μ_C²(Δ_x C_a)² ≤ cC²·slopeSq C_a`；`h₃` 的 `C₃` 四类状态项整体吸收为 `((AmaxT²+AmaxC²+KCa cC²+KW)/(2ε_s))·Hglob` | `deltaX_muC_sq_le_slopeSq`, `C3_le_Hglob_absorption` | `LedgerReductions` | proved |
| `h₄` 的 `C₄` 常数吸收：以精确解四个斜率/中心差分常数界 `ST,SC,Sa,Sw` 表示 `C₄ ≤ (KA·ST+KB·SC+KD·Sa+KW·Sw)/(4ε_s)`（纯常数，可进 `M2'·D2`） | `C4_le_const_absorption` | `LedgerReductions` | proved |
| `h₅` 的 `C₅` 混合吸收：`C5coef·(E0^k+E0^{k+1})+CD·D2 ≤ C5coef·(E0^{k+1}−E0^k)+(2C5coef/Δt)Δt(H^{k+1}+H^k+E0^k)+CD·D2`（`C5coef=3ε₅Ec²+(4cT²+cTm²+5cC²+3)/(ε₅Δt²)`） | `C5coef`, `C5_mixed_absorption` | `LedgerReductions` | proved |
| `h₆` 的常数型余项吸收：逐层 `C k ≤ K`、`(m+1)Δt ≤ Te` ⇒ `Δt·Σ_{k≤m} C k ≤ Te·K` | `weighted_sum_le_const` | `LedgerReductions` | proved |
| `h₁` 的 `C₁` 混合吸收：`K1 + C1coef·(E0^k+E0^{k+1}) ≤ C1coef·(E0^{k+1}−E0^k)+(2C1coef/Δt)Δt(H^{k+1}+H^k+E0^k)+K1`（`C1coef=εCG/2+(cTm²+cC²)/(εΔt²)`） | `C1coef`, `C1_mixed_absorption` | `LedgerReductions` | proved |
| `h₂` 的 `C₂` 逐层混合吸收：在 `Hgrad k(k+1)≤Hglob(k+1)`、`Hgrad k k≤Hglob k`、`Bnd k(k+1)≤Hglob(k+1)`、`Bnd k k≥0`、`Hglob≥0` 下，`dt·C₂ ≤ (C+1/dt)dt(Hglob(k+1)+Hglob k+E0^k)` | `C2_mixed_absorption` | `LedgerReductions` | proved |
| `Hgrad k(k+1)≤Hglob(k+1)`（`Bnd≥0`）与 `Bnd k(k+1)≤Hglob(k+1)`（`Hgrad≥0`）；`h7` 的常数余项 `C7const=Te·c·(dx²+Δt)` 及其非负性 | `Hgrad_le_Hglob_succ`, `Bnd_le_Hglob_succ`, `C7const`, `C7const_nonneg` | `LedgerReductions` | proved |
| `Hglob` 型界转混合型：`C≤K·H^{k+1}`（`K≥0`）⇒ `C≤(K/Δt)Δt(H^{k+1}+H^k+E0^k)` | `Hglob_bound_to_mixed` | `LedgerReductions` | proved |
| `h6` 的 `C₆` 逐层常数吸收 + 时间求和：精确解五个常数界 `ST,SC,SW,SB0,SBM` ⇒ `Δt·Σ_{k≤m} C₆^k ≤ Te·(K1ST+K2SC+K3SW+K4SB0+K5SBM)/(4ε₆)` | `C6_weighted_const_absorption` | `LedgerReductions` | proved |
| 名称化组件界 ⇒ 一般 `hC` 组装：七条 `C_i` 槽位界（`C1/C5` 混合型、`C2` 边界混合型、`C3` 的 `Hglob` 型、`C4/C6/C7` 常数型）⇒ `hC`，显式 `CE'=(C1coef+C5coef)Δt`、`Csum'`、`M2'` | `hC_of_named_component_bounds` | `HLedgerReduction` | proved |
| `C1coef ≥ 0`、`C5coef ≥ 0` 的基本充分条件（用于自动满足组装的系数非负前提） | `C1coef_nonneg`, `C5coef_nonneg` | `LedgerReductions` | proved |
| 用 `hvar` 系数时间变化界推出跨层梯度界：`Hgrad (j+1)(j+1) ≤ (1+Δt·Cvar)·Hglob (j+1)` | `Hgrad_succ_self_le_of_hvar` | `LedgerReductions` | proved |
| `C₂` 广义混合吸收：把同层项界放松为 `Hgrad k k ≤ (1+q)Hglob k`（`q≥0`），给出 `dt·C₂ ≤ (C+1/Δt+Cq)Δt(Hglob^{k+1}+Hglob^k+E0^k)` | `C2_mixed_absorption_gen` | `LedgerReductions` | proved |
| `C₂` 的 `hvar` 驱动吸收：`k≥1` 用 `Hgrad_succ_self_le_of_hvar` 取 `q=Δt·Cvar`，`k=0` 用 `Hglob 0=Hbdy 0 0`；得 `dt·C₂ ≤ (C+1/Δt+C·Δt·Cvar)Δt(Hglob^{k+1}+Hglob^k+E0^k)` | `C2_variable_absorption` | `LedgerReductions` | proved |
| 把 `C₂` 槽位完全由 `hvar` 驱动（外加 `C2` 的表达式定义 `hC2eq`、梯度/边界非负）的 `hC` 组装；`Csum'` 增 `C·Δt·Cvar` 项 | `hC_of_named_component_bounds_hvar` | `HLedgerReduction` | proved |
| `h1` 的常数项 `C1const = (n1²+n2²)/(4Rf²)+4Cb(S²+D²)+n1²+n2²/Rf⁴` 及其非负性（`Rf>0,Cb≥0`） | `C1const`, `C1const_nonneg` | `LedgerReductions` | proved |
| `C1_mixed_absorption` 的具体常数版：`K1` 取 `C1const`（非负性由 `C1const_nonneg` 自动给出） | `C1_mixed_absorption_const` | `LedgerReductions` | proved |
| `Hglob` 型界直接槽位化：`C≤K·H^{k+1}`、`K,H^k,E0^k≥0` ⇒ `C≤K(H^{k+1}+H^k+E0^k)` | `Hglob_bound_to_slot` | `LedgerReductions` | proved |
| `C1const`、`C1coef` 与 `h1_of_J1_le_est` 中常数/系数写法的对齐等式 | `C1const_eq`, `C1coef_eq` | `LedgerReductions` | proved |
| `C7const` 与 `h7_of_J7_time_sum_bound` 常数项 `Te·c·(dx²+Δt)` 的等式 | `C7const_eq` | `LedgerReductions` | proved |
| 序列级 `C₁`、`C₅` 槽位界（逐点 `C1_mixed_absorption_const` / `C5_mixed_absorption`，可直接作为 `hC_of_named_component_bounds_hvar` 的 `hC1`/`hC5` 假设） | `C1_slot_bound`, `C5_slot_bound` | `LedgerReductions` | proved |
| 序列级 `C₃` 槽位界（`C3_le_Hglob_absorption` 强化为 `K3(Hglob^{k+1}+Hglob^k+E0^k)`，可直接作为 `hC3` 假设） | `C3_slot_bound` | `LedgerReductions` | proved |
| 序列级 `C₄` 槽位界（四个精确解正则性常数界对 `k≤l` 一致，可直接作为 `hC4` 假设） | `C4_slot_bound` | `LedgerReductions` | proved |
| `h₂` 的逐层 `C₂` 余项表达式定义 `C2expr` 及展开等式 `C2expr_eq`（`hC2eq` 的自然候选） | `C2expr`, `C2expr_eq` | `LedgerReductions` | proved |
| 取 `C2 := C2expr` 时 `hC2eq` 自动成立的桥接引理 | `C2expr_hC2eq` | `LedgerReductions` | proved |
| `hvar` 驱动组装定理在 `C2 := C2expr` 下的特化（`hC2eq` 自动由 `C2expr_eq` 给出） | `hC_of_named_component_bounds_hvar_C2expr` | `HLedgerReduction` | proved |
| 最终吸收常数 `CE'`、`Csum'`、`M2'` 的命名定义（供与 `theorem1_of_exactFamily` 的 `hC` 参数逐项对齐） | `hCCE`, `hCCsum`, `hCM2` | `HLedgerReduction` | — |
| 最终吸收常数非负性：`hCCE≥0`、`hCCsum≥0`、`hCM2≥0`（对应系数/常数非负） | `hCCE_nonneg`, `hCCsum_nonneg`, `hCM2_nonneg` | `HLedgerReduction` | proved |
| `hC_of_named_component_bounds_hvar_C2expr` 的命名常数版结论（`CE'=hCCE`，`Csum'=hCCsum`，`M2'=hCM2`） | `hC_of_named_component_bounds_hvar_C2expr_named` | `HLedgerReduction` | proved |
| `h1_of_J1_le_est` 的自动径向参数版：用 `radialN` 消去 `q,Rb,n1,n2,Cb,S,D` 与四个径向条件，`C₁` 用 `C1const`/`C1coef` 表示 | `h1_of_J1_le_est_auto` | `LedgerReductions` | proved |
| `h₁` 槽位 `C₁` 序列表达式定义 `C1expr` 及展开等式 `C1expr_eq` | `C1expr`, `C1expr_eq` | `LedgerReductions` | proved |
| `h₃` 槽位 `C₃` 序列表达式定义 `C3expr` 及展开等式 `C3expr_eq` | `C3expr`, `C3expr_eq` | `LedgerReductions` | proved |
| `h₄`/`h₅` 槽位 `C₄`/`C₅` 序列表达式定义及展开等式 | `C4expr`, `C4expr_eq`, `C5expr`, `C5expr_eq` | `LedgerReductions` | proved |
| `h₆` 的逐层常数界 `C6const` 定义及非负性 | `C6const`, `C6const_nonneg` | `LedgerReductions` | proved |
| `h₆` 槽位 `C₆` 加权序列定义 `C6seq` 及展开等式 | `C6seq`, `C6seq_eq` | `LedgerReductions` | proved |
| `h₆` 序列级槽位界：`C6seq m ≤ Te·C6const`（`(m+1)Δt≤Te`） | `C6_slot_bound` | `LedgerReductions` | proved |
| `h₇` 常数槽位序列 `C7seq` 及槽位界 `C7seq m ≤ C7const` | `C7seq`, `C7_slot_bound` | `LedgerReductions` | proved |
| `h₆` 的 `l·Δt≤Te` 版槽位界：对所有 `m≤l`，`C6seq m ≤ (Te+Δt)·C6const`（与 `hC_of_component_bounds` 的 `Te` 口径一致） | `C6_slot_bound_l` | `LedgerReductions` | proved |
| `C₃` 槽位的 `Hglob` 系数 `C3K` 定义及非负性 | `C3K`, `C3K_nonneg` | `LedgerReductions` | proved |
| `C₄` 槽位常数界 `C4K` 定义及非负性 | `C4K`, `C4K_nonneg` | `LedgerReductions` | proved |
| `C₅` 槽位常数项 `C5K = CD·D2` 定义及非负性 | `C5K`, `C5K_nonneg` | `LedgerReductions` | proved |
| `C₆` 槽位 `K6 = (Te+Δt)·C6const` 定义及非负性 | `C6K`, `C6K_nonneg` | `LedgerReductions` | proved |
| **全槽位 `hC` 汇聚定理**：取 `C1expr..C5expr`、`C6seq`、`C7seq` 与 `C1const/C3K/C4K/C5K/C6K/C7const`，由七条槽位界与 `hvar` 直接得到 `hCCE/hCCsum/hCM2` 形式的 `hC` | `hC_of_all_slots` | `HCFullSlots` | proved |
| **Theorem 1 全槽位包装**：在 `theorem1_of_exactFamily` 的输入（用等式固定 `E/C1..C7/CE'/Csum'/M2'` 为槽位表达）下，用 `hC_of_all_slots` 填补 `hC`，得到 Theorem 1 结论 | `theorem1_of_exactFamily_allSlots` | `Theorem1AllSlots` | proved |
| `h7` 的全局常数 `C7seq` 版：由 `l·Δt≤Te` 与 `|J7|≤c(Δx²+Δt)` 对所有 `m≤l` 得到 `h7`（`C7 = C7seq c (Te+Δt) dx dt`） | `h7_of_J7_le_const_l` | `LedgerReductions` | proved |
| `h6_of_J6_le_ledger` 的 `C6seq` 形式（第三项直接写成 `C6seq`） | `h6_of_J6_le_ledger_C6seq` | `LedgerReductions` | proved |
| `h7` 的 `C7seq c Te` 版（在更强的 `(l+1)Δt≤Te` 下，使 `C7` 正好为全槽位 `hC` 的 `C7seq c Te dx dt`） | `h7_of_J7_le_const_l_te` | `LedgerReductions` | proved |
| **无 `h7` 版全槽位包装**：用 `h7_of_J7_le_const_l_te` 替换 `h7` 假设（新增 `hJ7b : ∀k≤l, |J7 k|≤c7(Δx²+Δt)`、`hT2nn`、`hTe_succ`） | `theorem1_of_exactFamily_allSlots_no_h7` | `Theorem1AllSlotsNoH7` | proved |
| **无 `h7`/无 `h6` 版全槽位包装**：用 `h6_of_J6_le_ledger_C6seq` 替换 `h6` 假设（新增 `hEta6` 与 `dKe/dD/dDw/dDn/dDnM` 的逐层平方界） | `theorem1_of_exactFamily_allSlots_no_h7_h6` | `Theorem1AllSlotsNoH7H6` | proved |
| **无 `h7`/`h6` 且 `hT2le` 点态化**：用 `hT2pw : T2 k≤Tseq k` 经 `hT2le_of_pointwise_le` 推出 `hT2le` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2` | `Theorem1AllSlotsNoH7H6T2` | proved |
| **再消去 `h4`**：用 `h4_of_J4_le_ledger` 从 `dAT/dBCa/dDCa/dDwW` 的平方界推出 `h4` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4` | `Theorem1AllSlotsNoH7H6T2H4` | proved |
| **再消去 `h3`**：用 `h3_of_J3_le_ledger` 从 `co.epsH/co.u/co.D_half/co.Dw` 的逐层界推出 `h3` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3` | `Theorem1AllSlotsNoH7H6T2H4H3` | proved |
| **再消去 `h5`**：用 `h5_of_J5_le_est_assembled` 从 `J5` 各项的逐层界推出 `h5` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5` | `Theorem1AllSlotsNoH7H6T2H4H3H5` | proved |
| **再消去 `h1`**：用 `h1_of_J1_le_est` 从 `q,Rb` 径向参数与 `dGam`/`T2` 等界推出 `h1` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1` | proved |
| **再消去 `h2` 与 `hJ2`**：令 `J2RHS = J2RHSOf`，用 `h2_of_J2_le_j2form` 从 `hAT2/hAC2/hAW2/hcap2` 推出 `h2` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2` | proved |
| **再消去 `hTseq`**：用 `hTseq_of_coeff_bounds_rad` 从系数正下界、`c0≤cmac`、`radLHS=(2/Rf²)dtEtaSq` 推出 `hTseq` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2Tseq` | proved |
| **再消去 `hH2`**：用 `hH2_of_perLayer` 从 `K = Kmax·16(1/2+CE')²/c0` 与 `h2layer` 推出 `hH2` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2` | proved |
| **再消去 `hvar`**：用 `hvar_of_coeff_time_bounds` 从系数时间变化界与正下界推出 `hvar` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2Var` | proved |
| **再消去冗余假设 `hTe`/`hCvar`/`hH0`**：由 `hTe_succ` 推出 `l·Δt≤Te`、由 `hCvareq` 推出 `0≤Cvar`、由 `hY0+hHnn+hEnn` 推出 `Hglob 0=0` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed` | proved |
| **再消去 `hCG`/`hK`**：由 `hCG1 : 1≤CG` 推出 `0≤CG`；由 `hKeq,hKmax0,hc0` 推出 `0≤K` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red2` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed2` | proved |
| **再消去七个非负性假设**：由 `hslopeT/hslopeC/hslopeW/hb0/hbM/hSa/hSw` 在 `k=0`（`0≤l`）处取非负项推出 `0≤ST,SC,SW,SB0,SBM,Sa,Sw` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red3` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed3` | proved |
| **再消去 12 个非负性假设**：从 `hAT3/hAC3/hdA4/hdB4/hmuT/hmu/hlam5/hdKe6/hdD6/hdDw6/hdD06/hdDM6` 在 `k=0`（或 0 点）处推出 `hAmaxT,hAmaxC,hKA,hKB,hcTm,hcC,hcT,hK1s..hK5s` 非负 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red4` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed4` | proved |
| **再消去 `hc7`**：由 `hJ7b 0` 与 `dx²+dt>0` 推出 `0≤c7` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red5` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed5` | proved |
| **再消去 `hCD`**：由 `hD2b 0` 的左端非负（`l2sq_nonneg`、`hK1s0..`、`epsScale5≥0` 等）与 `D2>0` 推出 `0≤CD` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red6` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed6` | proved |
| **再消去 `hT1nn`**：由 `Tseq_nonneg` 与 `hEta6` 推出 `∀k,0≤Tseq ... k` | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red7` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed7` | proved |
| **消去 `T2` 的三个界假设**：用等式 `hT2eq : T2 = Tseq`（取 `T2 := Tseq`）替代 `hT2nn/hT2pw/hT2k_nn`，三个界改为由 `hT2eq` 与 `hT1nn0` 推出；绑定数 159→157 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red8` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed8` | proved |
| **消去 `hAT2/hAC2/hAW2`**：由 `hwT/hwC/hwW`（权下界）与 `hdx` 推出三个非负求和界；绑定数 157→154 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red9` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed9` | proved |
| **消去 `hgradT/hgradC/hgradW`**：展开 `gradT/gradC/gradW`，由同一组 `hwT/hwC/hwW` 与 `hdx` 推出非负；绑定数 154→151 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red10` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed10` | proved |
| **消去 `heps1`**：由 `heps6 : eps ≤ 1/6` 推出 `eps ≤ 3`；绑定数 151→150 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red11` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed11` | proved |
| **用 Params 字段推出 `hRf/hrhoT/heps0T`**：以 `p.Rf` 代 `Rf`（`hRf←p.hRf`）、`p.eps0` 代 `eps0T`（`heps0T←p.heps0_lt_one`）、`hrhoT←p.hrho.le`；绑定数 150→147 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red12` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed12` | proved |
| **取 `cTv=cCv=cWv=1` 并消去相关六个界**：`hcTv0,hcCv0,hcWv0` 变平凡，`hlT1,hlC1,hlW1` 由 `hwT,hwC,hwW` 展开 `coeffT/coeffC/coeffW` 推出；绑定数 147→141 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red13` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed13` | proved |
| **由 `hKeq` 与 `hCsum_nn` 推出 `hM0pos`**：`CE'≥0` ⇒ `1/2+CE'>0`，故 `K>0`，于是 `(max Cvar 0+Csum')+K>0`；绑定数 141→140 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red14` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed14` | proved |
| **由 μT/μC 下界推出 `hbnd/hbnd0`**：展开 `Bnd`，用 `hmuTminT,hmuTlowT,hmuCminT,hmuClowT` 与 `p.hRt0,RtM_pos p,p.hRd0,RdM_pos p` 推出边界项非负；绑定数 140→138 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red15` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed15` | proved |
| **由 `E0` 定义推出 `hEnn`**：展开 `hEdef`/`E0`，用 `l2sq_nonneg` 与 `hEtaSqN` 推出 `∀k,0≤E k`；绑定数 138→137 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red16` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed16` | proved |
| **由梯度与边界项推出 `hHnn`**：对任意 `k,m` 证明 `gradT/gradC/gradW/Hgrad≥0`、`Bnd≥0`，用 `Hbdy=Hgrad+Bnd` 与 `Hglob_zero/Hglob_succ` 得 `∀k,0≤Hglob`；绑定数 137→136 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red17` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed17` | proved |
| **由 `h2layer 0` 推出 `hY0`**：`h2layer 0` 的空和给 `E 0 ≤ 0`，结合 `E 0 ≥ 0` 得 `E 0=0`；由 `l2sq_zero_of_eq_zero` 得 k=0 的 `sub2` 全为 0，于是 `Hgrad 0 0=Bnd 0 0=0`、`Hglob 0=0`、`Hglob 0+E 0=0`；绑定数 136→135 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red18` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed18` | proved |
| **代入 `K` 的表达式消去 `hKeq`**：用 `Kmax * 16 * (1/2+CE')^2 / c0` 全局代替 `K`，`hKeq` 变自反并删除；`hK0/hKpos` 对显式公式直接证非负/正；绑定数 135→134 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red19` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed19` | proved |
| **代入 `Cvar` 的表达式消去 `hCvareq`**：用 `vT/1+vC/1+vW/1+vbT0/cBT0+vbTM/cBTM+vbC0/cBC0+vbCM/cBCM` 全局代替 `Cvar`，`hCvareq` 变自反并删除；`hCvar0` 直接证该和为非负；绑定数 134→133 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red20` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed20` | proved |
| **用 `Eseq` 缩写内联 `E` 并删除 `hEdef`**：定义 `Eseq M dx Tex T Caex Ca Wex W etaSq := fun k => E0 …`，全局用 `Eseq …` 代替 `E`，并调整 `hEnn/hE0v/hE0zero/hE0expr/hE0h/hC'` 的证明；绑定数 133→132 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red21` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed21` | proved |
| **内联 `C1..C7` 的定义并删除七个定义等式**：按 `hC1def..hC7def` 的右端 lambda 全局替换 `C1..C7`，简化 `hC'` 与 `h1'..h7'` 的 `simpa`；绑定数 132→125 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red22` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed22` | proved |
| **内联 `CE',Csum',M2'` 并删除三个定义等式**：用 `hCCE`, `hCCsum`, `hCM2` 表达式全局替换这三个变量；同时该文件用自己的 `Eseq23` 缩写避免与 `red22` 重名；绑定数 125→122 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red23` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed23` | proved |
| **内联 `T2` 并删除 `hT2eq`**：用 `Tseq M dx p.Rf … dtEtaSq` 全局替换 `T2`，`hT2k_nn/hT2pw/hT2nn` 改由 `hT1nn0`/`le_refl` 直接得到；该文件能量缩写为 `Eseq24`；绑定数 122→121 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red24` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed24` | proved |
| **内联 `radLHS` 并删除 `hradT`**：用 `fun k => 2 / p.Rf ^ 2 * dtEtaSq k` 全局替换 `radLHS`，`hTseq'` 调用处给局部 `hradT := fun _ => rfl`；该文件能量缩写为 `Eseq25`；绑定数 121→120 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red25` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed25` | proved |
| **用 hfam 字段替换 `GamEx,dTGamEx,HEx,GamSExact`**：替换为 `fun k => (hfam k).GamE` 等，删除 `hGam,hdTGam,hHE,hGS`；最终调用处用局部 `rfl` 等式；该文件能量缩写为 `Eseq26`；绑定数 120→116 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red26` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed26` | proved |
| **用 hfam 字段替换 `R1,R2,R3`**：替换为 `fun k => (hfam k).R1` 等，删除 `hR1,hR2,hR3`；保护 `.R1` 字段访问和命名参数；该文件能量缩写为 `Eseq27`；绑定数 116→113 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red27` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed27` | proved |
| **用 hfam 字段和 dtDiff 替换六个变量**：替换 `CvEx,epsEx,rhosEx,dTEx,dCaEx,dWEx`，删除 `hCvE,hepsE,hrhosEx,hdTEx,hdCaEx,hdWEx`；修复命名参数；该文件能量缩写为 `Eseq28`；绑定数 113→107 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red28` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed28` | proved |
| **内联 `J2RHS` 并删除 `hJ2eq`**：用 `fun k => J2RHSOf … k` 全局替换 `J2RHS`，`h1'` 由 `le_rfl` 直接得，`h2'` 由 `h2_of_J2_le_j2form`+`C2expr` 化简直接得；该文件能量缩写为 `Eseq29`；绑定数 107→106 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red29` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed29` | proved |
| **内联 `J4,J6,J7` 并删除 `hJ4,hJ6,hJ7`**：用 `fun k => FVMNew.J4/J6/J7 … (hfam k) …` 替换，`hJ*eq` 改由 `simp [hTex k,hCaex k,hWex k]` 证明，最终调用处用局部 `rfl` 等式；该文件能量缩写为 `Eseq30`；绑定数 106→103 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red30` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed30` | proved |
| **由 `heps32`+`hc01` 推出 `heps6`**：`eps ≤ c0/32 ≤ 1/32 ≤ 1/6`，删去 binder 并改局部 `have`；该文件能量缩写为 `Eseq31`；绑定数 103→102 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red31` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed31` | proved |
| **由 `hδ*1` 在 `k=i=0` 处推出七个变化常数非负**：`0 ≤ abs(差) ≤ dt*vT` 且 `dt>0` ⇒ `vT≥0`，同理 `vC,vW,vbT0,vbTM,vbC0,vbCM`；七个 binder 删除改局部 `have`；该文件能量缩写为 `Eseq32`；绑定数 102→95 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red32` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed32` | proved |
| **由绝对值界在 `(0,0)` 推出 `hc1,hc2,hc3`**：由 `hCv5,heps2b,hrho5` 与 `0 ≤ abs(…)` 直接得 `0≤c1,c2,c3`；三个 binder 删除改局部 `have`；该文件能量缩写为 `Eseq33`；绑定数 95→92 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red33` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed33` | proved |
| **用正部 `max A 0,max B 0` 推出 `hA0,hB0`**：在 `h5` 调用处用截断后的 `A,B`，由 `hG5` 得 `hG'`，由 `hAC,hBC,hCG0` 得 `hAC',hBC'`；结论不含 `A,B`，故最终定理不变；绑定数 92→90 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red34` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed34` | proved |
| **由 `heps`+`heps32` 推出 `hc0`**：`0 < eps ≤ c0/32` ⇒ `0<c0`；删去 binder 改局部 `have`；该文件能量缩写为 `Eseq35`；绑定数 90→89 | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red35` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed35` | proved |
| **分支消去 `hCb`**：`S²+D²>0` 时由 `hRb21 0` 与平方非负得 `0≤Cb`；`S²+D²=0` 时 `C1const` 与 `Cb` 无关，以 `Cb:=0` 调用 `red35`；实际绑定数 97→96（修正后口径） | `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red36` | `Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36` | proved |
| **条件 `M≥2` 端点消去 `hKCa,hKW,hKD`**：由 `hDivD3,hDivW3,hdD4` 在 `j=1∈Ico 1 M` 处与平方非负推出三者非负，再调用 red36；93 binders | `theorem1_of_exactFamily_red36_of_two_le` | `Theorem1TwoLe` | proved (conditional) |
| **条件 `M≥2, D2≠0` 端点**：用 `hD2ne : D2≠0` 取代 `hD2pos`；`D2<0` 时翻转 `CD,D2` 为 `-CD,-D2`，由 `hD2b` 乘积不变、`hCM2*D2` 经 `field_simp` 化回原结论；93 binders | `theorem1_of_exactFamily_red36_of_two_le_D2_ne_zero` | `Theorem1TwoLeD2ne` | proved (conditional) |
| **主端点 `D2≠0` 版本**：在 `red36` 上同样用 `D2>0 / D2<0` 分支，把 `hD2pos` 换成 `hD2ne : D2≠0`（96 binders，binder 数不变、假设更弱） | `theorem1_of_exactFamily_red36_D2_ne_zero` | `Theorem1Red36D2ne` | proved |
| **H1–H3 桥接采样接口**：定义 `sample2 u dx dt k j = u (j*dx) (k*dt)`，证 `sub2_sample2/dtDiff_sample2` 及 `FVM.H1.sample_T_mem/sample_Ca_mem/sample_Wtilde_mem` | `sample2`, `H1.sample_*_mem` | `BridgeSampling` | proved (bridge start; not yet connected to endpoint) |
| **H2 系数下界采样转移**：新增 `sample1` 与 `H2.sample_Cv_ge/sample_Ke_ge/sample_Dw_ge`（在采样 Wtot/Wtilde 满足范围/Ω_W 条件时） | `sample1`, `H2.sample_*_ge` | `BridgeSampling` | proved (bridge) |
| **H2/H3 采样 Lipschitz 转移**：新增 `H2.sample_Cv_lip/sample_Ke_lip/sample_Dw_lip`, `H3.sample_Weq_lip/sample_Gamma_lip` | `H2.sample_*_lip`, `H3.sample_*_lip` | `BridgeSampling` | proved (bridge) |
| **H3 采样界补充**：新增 `H3.sample_Weq_bound/sample_H_ge/sample_Gamma_affine/sample_dT_lip` | `H3.sample_*` | `BridgeSampling` | proved (bridge) |
| **采样系数数组与 ε 下界**：定义 `sampledCv/sampledKe/sampledDw/sampledEps`，证 `H2.sample_eps_ge` | `sampled*`, `H2.sample_eps_ge` | `BridgeSampling` | proved (bridge) |
| **H2 采样 `u`/`λ` 界**：新增 `H2.sample_u_bound`, `H2.sample_lam_bound` | `H2.sample_u_bound`, `H2.sample_lam_bound` | `BridgeSampling` | proved (bridge) |
| **更多采样系数数组定义**：新增 `sampledU/sampledLam/sampledGamma/sampledDTGamma/sampledH/sampledWeq`（仅定义，theorem 总数不变） | `sampledU` 等 | `BridgeSampling` | definitions |
| **H2 时间 Lipschitz 采样转移**：新增 `H2.sample_Cv_time_lip/sample_Wtilde_time_lip/sample_eps_time_lip`（末者由 `FVM.eps_sub` 推出） | `H2.sample_*_time_lip` | `BridgeSampling` | proved (bridge) |
| **H2 单步时间变差界**：新增 `H2.sample_Cv_step_lip/sample_Wtilde_step_lip/sample_eps_step_lip`（`|f(k+1)-f(k)|≤L·dt`，针对采样精确系数） | `H2.sample_*_step_lip` | `BridgeSampling` | proved (bridge) |
| **首批 E 假设条件性桥接**：`H2.hWepsT_of_sampled_eps`（`co.eps=sampledEps` + 采样 Wtilde≥0 ⇒ hWepsT）；`H2.hδW1_of_sampled_Dw`（`co.Dw=sampledDw` + Ω_W + 时间/空间界 ⇒ hδW1，vW=LDw·LW） | `H2.hWepsT_of_sampled_eps`, `H2.hδW1_of_sampled_Dw` | `BridgeDischarge` | proved (conditional on G2 identification) |
| **更多 E 假设条件性桥接**：`H2.hCvT_of_sampled_Cv`（`co.Cv=sampledCv`, `CminT=h2.Cmin` ⇒ hCvT）；`H2.hepslowT_of_sampled_eps`（`co.eps=sampledEps`, `epsMinT=epsMin` ⇒ hepslowT） | `H2.hCvT_of_sampled_Cv`, `H2.hepslowT_of_sampled_eps` | `BridgeDischarge` | proved (conditional on G2 identification) |
| **`hwW` 条件性桥接**：`H2.hwW_of_sampled_Dw`（`co.Dw=sampledDw`, `1≤h2.Dwmin`, 采样 Wtilde∈Ω_W ⇒ `1≤co.Dw`） | `H2.hwW_of_sampled_Dw` | `BridgeDischarge` | proved (conditional on G2 identification + Dwmin≥1) |
| **结构化 G2 接口**：`SampledG2` 打包 `co.Cv/eps/Dw` 与采样系数的识别、常数对齐及范围/时间/空间 side conditions | `SampledG2`, `SampledG2.CvT/epsLowT/epsUpperT/δW1/WW` | `BridgeG2` | structure + discharges |
| **条件 sampled-G2 端点**：删去 `hCvT,hepslowT,hWepsT,hδW1,hwW`（5 条），换成一个 `SampledG2` 前提；显式 binders 96→92（`SampledG2` 含 16 字段，属结构化条件端点） | `theorem1_of_exactFamily_red36_sampledG2`, alias `theorem1_endpoint_of_sampledG2` | `Theorem1SampledG2` | proved (conditional) |
| **sampled-G2 端点进一步降至 90 binders**：由 `hG2.hCminT` + `h2.Cmin_pos` 推 `hCminT`，由 `hG2.hepsMinT` + `h2.epsmin_pos` 推 `hepsMinT`，删除这两个 binder | 同上 | `Theorem1SampledG2` | proved (conditional) |
| **sampled-G2 端点降至 88 binders**：`SampledG2` 扩为 20 字段，加入 `hcoEpsH/hcoU/hAmaxT/hAmaxC`；证 `SampledG2.AT3/AC3` 并删除 `hAT3,hAC3` binder | `SampledG2.AT3`, `SampledG2.AC3`, `theorem1_endpoint_of_sampledG2` | `BridgeG2`, `Theorem1SampledG2` | proved (conditional) |
| **sampled-G2 端点降至 86 binders**：`SampledG2` 增 `hdx,hdt` 字段（22 字段），删端点 `hdx,hdt` binder；`hTe_succ` 的 `Te` 独立于 `p.Te`，仍保留 | `theorem1_endpoint_of_sampledG2` | `Theorem1SampledG2` | proved (conditional) |
| **sampled-G2 端点降至 85 binders**：`SampledG2` 增 `hM : 1≤M` 字段（23 字段），删端点 `hM` binder | `theorem1_endpoint_of_sampledG2` | `Theorem1SampledG2` | proved (conditional) |
| **`hx0` 去字段化**：由 `hdx` 推出 `SampledG2.hx0`，从 `SampledG2` 删除 `hx0` 字段（22 字段，binders 仍 85） | `SampledG2.hx0` | `BridgeG2` | proved |
| **端点审计脚本与 sampledG2 binder 清单**：`scripts/verify_endpoints.ps1`（核对 5 个 wrapper 96/93/93/96/85、定理数、sorry/axiom）；`SAMPLEDG2_BINDERS.txt` | — | `scripts/`, `SAMPLEDG2_BINDERS.txt` | tooling |
| **sampled-G2 family 结构**：`SampledG2Family`（保留 hfam 参数；字段 toG2、hTex/hCaex/hWex、hfam.CvE/epsE 采样识别、hc1/hc2/hc3） | `SampledG2Family` | `BridgeG2Family` | structure |
| **sampled-G2 family 条件端点 (79 binders)**：删 `hTex,hCaex,hWex,hCv5,heps2b,hrho5`，由 family 字段推出（0 差） | `theorem1_of_exactFamily_red36_sampledG2Family`, alias `theorem1_endpoint_of_sampledG2Family` | `Theorem1SampledG2Family` | proved (conditional) |
| **`hfam` 去 binder 化 (78 binders)**：`hfam` 作为 `SampledG2Family` 字段（10 字段），后续 binder 类型写 `(hG2F.hfam k)`；删 `hfam` binder，79→78 | 同上 | `BridgeG2Family`, `Theorem1SampledG2Family` | proved (conditional) |
| **family 端点加入 `M≥2` (75 binders)**：`SampledG2Family` 增 `hM2 : 2≤M` 字段（11 字段）；由 `hDivD3,hDivW3,hdD4` 在 `1∈Ico 1 M` 推出 `hKCa,hKW,hKD` 并删除三个 binder | 同上 | `Theorem1SampledG2Family` | proved (conditional) |
| **family 端点 `D2≠0` 版本 (75 binders)**：把 `hD2pos` 换成 `hD2ne : D2≠0`，用 `D2>0/D2<0` 符号翻转分支 | `theorem1_of_exactFamily_red36_sampledG2Family_D2_ne_zero`, alias `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` | `Theorem1SampledG2FamilyD2ne` | proved (conditional) |
| **`hD2nz` 去 binder 化 (74 binders)**：`SampledG2Family` 增 `D2` 参数与 `hD2nz` 字段（12 字段）；D2ne family 端点删 `hD2ne` binder，负分支用 `{hG2F with hD2nz := …}` 翻转 | 同上 | `BridgeG2Family`, `Theorem1SampledG2FamilyD2ne` | proved (conditional) |
| **端点矩阵汇总**：`ENDPOINT_MATRIX.md` 列出 7 个端点、显式 binders、结构化接口字段及 honesty note | — | `ENDPOINT_MATRIX.md` | documentation |
| **端到端缺口清单**：`BRIDGE_TODO.md` 列剩余 74 binders 分类、SampledG2Family 字段、缺失的连续解/hfam/DiscCoeffs 构造、G1/G4、最终装配、退化分支 | — | `BRIDGE_TODO.md` | documentation |
| **自动化 axiom 审计**：`scripts/verify_endpoints.ps1` 新增 7 个 alias 的 `#print axioms` 检查，全部为 `[propext, Classical.choice, Quot.sound]` | — | `scripts/verify_endpoints.ps1` | tooling |
| **family 放电引理命名化**：新增 `SampledG2Family.hCv5/.heps2b/.hrho5` 三条可复用引理 | `SampledG2Family.hCv5`, `.heps2b`, `.hrho5` | `BridgeG2Family` | proved |
| **MILESTONE 现状刷新**：更新为 775 theorems / 18682 jobs、96/85/75/74 endpoints、桥接缺口指针 | — | `MILESTONE.md` | documentation |
| **D2=0 分支必要条件**：`Ksum_eq_zero_of_hD2b_D2_zero`（`2≤M`,`D2=0`,`hD2b`,非负 ⇒ `K1s=K2s=K3s=0`） | `Ksum_eq_zero_of_hD2b_D2_zero` | `D2ZeroBranch` | proved |
| **D2=0 系数差推论**：`coeff_diff_eq_zero_of_hD2b_D2_zero`（加 `hdKe6,hdD6,hdDw6` ⇒ `dKeT=dDCa=dDwW=0` on `range M`） | `coeff_diff_eq_zero_of_hD2b_D2_zero` | `D2ZeroBranch` | proved |
| **D2=0 时间差 l2sq 消失**：`l2sq_dtDiff_eq_zero_of_hD2b_D2_zero`（且 `c1,c2,c3≠0` ⇒ 三个 k=0 时间差 l2sq 项为 0） | `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero` | `D2ZeroBranch` | proved |
| **`l2sq=0` 逐点化**：新增 `eq_zero_of_l2sq_eq_zero` | `eq_zero_of_l2sq_eq_zero` | `D2ZeroBranch` | proved |
| **D2=0 时间差逐点消失**：`dtDiff_eq_zero_of_hD2b_D2_zero`（`dtDiff dt (hfam 0).Tex/Caex/Wex 0 j=0`，`j≤M`） | `dtDiff_eq_zero_of_hD2b_D2_zero` | `D2ZeroBranch` | proved |
| **全时间层参数化**：`l2sq_dtDiff_eq_zero_at_of_hD2b_D2_zero`（任意 k） | `l2sq_dtDiff_eq_zero_at_of_hD2b_D2_zero` | `D2ZeroBranch` | proved |
| **全时间层 D2=0 时间差消失**：`dtDiff_eq_zero_all_of_hD2b_D2_zero`（∀k,j≤M） | `dtDiff_eq_zero_all_of_hD2b_D2_zero` | `D2ZeroBranch` | proved |
| **全量验证记录**：新增 `VERIFICATION.md`，记录完整 audit 命令、782 theorems、96/93/93/96/85/75/74、7 alias axioms 与审计边界 | — | `VERIFICATION.md` | documentation |
| **M=1 分支基本事实**：`Ico_one_one_eq_empty`, `sum_Ico_one_one`, `range_one_eq_singleton`, `M1_hD2b_reduce`（M=1 时 `hD2b` 的 Ksum 项消失） | `M1_hD2b_reduce` 等 | `M1Branch` | proved |
| **D2=0 必要条件汇总**：`D2_zero_necessary_conditions`（系数一致 + 全层时间差为0） | `D2_zero_necessary_conditions` | `D2ZeroBranch` | proved |
| **中文进度总报告**：`PROGRESS_CN.md` 汇总 787 定理、endpoint 计数、分支进展与真实缺口 | — | `PROGRESS_CN.md` | documentation |
| **ExactInteriorData 存在性构造**：`exists_exactInteriorData`（任意精确数组可经 R1/R2/R3 残差吸收扩展为 ExactInteriorData） | `exists_exactInteriorData` | `ExactExistence` | proved |
| **SampledG2Family 存在性**：`SampledG2Family.exists_of_sampledG2`（任意 SampledG2 + M≥2,D2≠0,c_i≥0,公共数组 ⇒ 可补全为同 toG2 的 family） | `SampledG2Family.exists_of_sampledG2` | `ExactExistence` | proved |
| **SampledG2Core 接口与构造**：6 字段核心 + `SampledG2Core.family`（构造 hfam） | `SampledG2Core`, `SampledG2Core.family`, `.family_toG2` | `SampledG2Core` | proved |
| **SampledG2Core 端点**：`theorem1_endpoint_of_sampledG2Core`（75）、`..._D2_ne_zero`（74），同显式 binder 数但结构 12→6 字段 | 两个 alias | `Theorem1SampledG2Core`, `Theorem1SampledG2CoreD2ne` | proved |
| **DiscCoeffs 非空性**：`nonempty_discCoeffs`（DiscCoeffs 为 18 自由函数记录，任意 M,N 可全 0 构造） | `nonempty_discCoeffs` | `DiscCoeffsExistence` | proved |
| **ExactExistence 放宽到 M≥1**：`exists_exactInteriorData` 的 `2≤M` 改为 `1≤M` | `exists_exactInteriorData` | `ExactExistence` | proved |
| **NewCoeffs 非空性**：`nonempty_newCoeffs`（5 个自由函数记录，可全 0 构造） | `nonempty_newCoeffs` | `DiscCoeffsExistence` | proved |
| **Family→Core 投影**：`SampledG2Family.toCore`, `toCore_toG2` | `SampledG2Family.toCore` | `SampledG2Core` | proved |
| **Section 性质**：`SampledG2Core.toCore_family`（`(C.family ...).toCore = C`）；`exists_of_sampledG2` 同时返回六个字段等式 | `SampledG2Core.toCore_family` | `SampledG2Core`, `ExactExistence` | proved |
| **Core 外延性**：`@[ext] SampledG2Core.ext`（只需 toG2 相等） | `SampledG2Core.ext` | `SampledG2Core` | proved |
| **Core 非空性**：`SampledG2Core.nonempty_of_sampledG2` | `SampledG2Core.nonempty_of_sampledG2` | `SampledG2Core` | proved |
| **Taylor→dtDiff 桥接**：`abs_dtDiff_sub_deriv_le`（time_part_bound 改写为 FVMNew dtDiff 形式） | `abs_dtDiff_sub_deriv_le` | `BridgeTaylor` | proved |
| **Taylor→dxDiff 桥接**：`abs_dxDiff_sub_deriv_le`（空间一阶 Taylor 余项，FVMNew dxDiff 形式） | `abs_dxDiff_sub_deriv_le` | `BridgeTaylor` | proved |
| **常系数 diffDiv 恒等式**：`diffDiv_const`（`diffDiv dx (fun _=>K) v j = K*(v(j+1)-2v j+v(j-1))/dx²`，j≥1） | `diffDiv_const` | `BridgeTaylor` | proved |
| **二阶中心差分 Taylor 界**：`abs_centralSecondDiff_sub_iteratedDeriv_two_le` + `abs_diffDiv_one_sample_second_deriv_le`（误差 ≤ M3*dx/3） | 两个定理 | `BridgeTaylor2` | proved |
| **基础算子恒等式**：`divX_const`, `DeltaX_eq_dxDiff_add`, `fluxDiv_const` | 三个定理 | `BridgeOperators` | proved |
| **采样算子展开**：`dxDiff_sample`, `DeltaX_sample` | 两个定理 | `BridgeOperators` | proved |
| **中心差商一阶导数 Taylor 界**：`abs_centralDiff_sub_deriv_le` + `abs_DeltaX_sample_sub_deriv_le`（≤ M3*dx²/6） | 两个定理 | `BridgeTaylor2` | proved |
| **常系数 fluxDiv 相容性界**：`abs_fluxDiv_const_sample_sub_deriv_le`（误差 ≤ |a|*M3*dx²/6） | `abs_fluxDiv_const_sample_sub_deriv_le` | `BridgeOperators` | proved |
| **变系数 diffDiv 分解**：`diffDiv_variable_eq`（常系数中心二阶差 + 系数变差修正项） | `diffDiv_variable_eq` | `BridgeOperators` | proved |
| **变系数 diffDiv Taylor 分解界**：`abs_diffDiv_variable_sub_const_second_le` | 同名定理 | `BridgeOperators` | proved |
| **变系数 diffDiv 定量界**：`..._of_bounds`（在 LK dx / G dx 界下 ≤ |Kj|M3dx/3 + LK G） | 同名定理 | `BridgeOperators` | proved |
| **采样位移 Taylor 界**：`abs_sampled_shift_diff_le`（≤ dx|φ'|+M2 dx²/2） | 同名定理 | `BridgeOperators` | proved |
| **平滑化变系数 diffDiv 界**：`abs_diffDiv_variable_sub_const_second_le_of_smooth` | 同名定理 | `BridgeOperators` | proved |
| **变系数 fluxDiv 分解**：`fluxDiv_variable_eq`（`K_j*DeltaX + (ΔK)*avg v(j-1)/dx`） | 同名定理 | `BridgeOperators` | proved |
| **变系数 fluxDiv Taylor 界**：`abs_fluxDiv_variable_sub_const_deriv_le` | 同名定理 | `BridgeOperators` | proved |
| **平均项三角界**：`abs_avg_le`；**逐点变系数 flux 界**：`..._deriv_le_pointwise` | 两个定理 | `BridgeOperators` | proved |
| **空间变系数联合残差界**：`abs_spatial_variable_operator_sub_le`（对流+扩散四项和） | 同名定理 | `BridgeOperators` | proved |
| **平均项中心 Taylor 界**：`abs_avg_sample_sub_point_le`（相对 φ(jdx) 的半余项界） | 同名定理 | `BridgeOperators` | proved |
| **中心化变系数 flux 界**：`abs_fluxDiv_variable_sub_const_deriv_le_centered` | 同名定理 | `BridgeOperators` | proved |
| **节点中心化空间联合残差界**：`abs_spatial_variable_operator_sub_le_centered` | 同名定理 | `BridgeOperators` | proved |
| **时间-空间半离散残差原型**：`abs_time_plus_spatial_residual_le` | 同名定理 | `BridgeOperators` | proved |
| **离散 divX 乘积法则**：`divX_mul_eq` | 同名定理 | `BridgeOperators` | proved |
| **fluxDiv 的 divX-avg 形式**：`fluxDiv_eq_divX_avg`；乘积形式 `fluxDiv_divX_mul_eq` | 两个定理 | `BridgeOperators` | proved |
| **divX(avg)=DeltaX**：`divX_avg_eq_DeltaX` | 同名定理 | `BridgeOperators` | proved |
| **乘积法则型 flux 估计**：`abs_fluxDiv_variable_sub_const_deriv_le_divX`（无 Lipschitz 假设） | 同名定理 | `BridgeOperators` | proved |
| **无 Lip 空间联合残差界**：`abs_spatial_variable_operator_sub_le_noLip` | 同名定理 | `BridgeOperators` | proved |
| **常系数扩散 Taylor 界**：`abs_diffDiv_const_sub_second_le`（≤ |d|*M3dx/3） | 同名定理 | `BridgeOperators` | proved |
| **常系数空间联合残差界**：`abs_spatial_const_operator_sub_le`（|a|M3dx²/6+|d|M3dx/3） | 同名定理 | `BridgeOperators` | proved |
| **常系数时间-空间残差原型**：`abs_time_plus_spatial_const_residual_le` | 同名定理 | `BridgeOperators` | proved |
| **divX 与 dxDiff(j-1) 等式**：`divX_eq_dxDiff_pred`；**系数导数 Taylor 界**：`abs_divX_sample_sub_deriv_le` | 两个定理 | `BridgeOperators` | proved |
| **采样系数导数形式的 flux 界**：`abs_divX_sample_le`, `abs_fluxDiv_variable_sample_sub_const_deriv_le` | 两个定理 | `BridgeOperators` | proved |
| **dxDiff(j-1) 导数界**：`abs_dxDiff_sample_pred_sub_deriv_le`, `abs_dxDiff_sample_pred_le`；**采样系数扩散导数界**：`abs_diffDiv_variable_sample_sub_const_second_le` | 三个定理 | `BridgeOperators` | proved |
| **连续系数空间联合残差界**：`abs_spatial_variable_sample_operator_sub_le` | 同名定理 | `BridgeOperators` | proved |
| **连续系数时间-空间残差原型**：`abs_time_plus_spatial_variable_sample_residual_le` | 同名定理 | `BridgeOperators` | proved |
| **任意层 dtDiff Taylor 界**：`abs_dtDiff_at_sub_deriv_le` | 同名定理 | `BridgeTaylor` | proved |
| **任意层时间-空间残差原型**：`abs_time_plus_spatial_variable_sample_residual_at_le` | 同名定理 | `BridgeOperators` | proved |
| **边界单侧差分 Taylor 界**：`abs_dxDiff_sample_zero_sub_deriv_le`, `abs_dxDiff_sample_zero_le` | 两个定理 | `BridgeOperators` | proved |
| **边界扩散通量 Taylor 原型**：`abs_boundary_diffusion_flux_zero_sub_deriv_le`, `abs_boundary_diffusion_flux_pred_sub_deriv_le` | 两个定理 | `BridgeOperators` | proved |
| **边界对流-扩散联合 Taylor 原型**：`abs_boundary_convection_diffusion_zero_sub_deriv_le` | 同名定理 | `BridgeOperators` | proved |
| **右边界对流-扩散联合原型**：`abs_boundary_convection_diffusion_pred_sub_deriv_le` | 同名定理 | `BridgeOperators` | proved |
| **边界 Robin 组合原型**：`abs_boundary_robin_zero_sub_deriv_le`, `abs_boundary_robin_pred_sub_deriv_le` | 两个定理 | `BridgeOperators` | proved |
| **右边界 W 负号扩散通量**：`abs_boundary_diffusion_flux_pred_neg_sub_deriv_le` | 同名定理 | `BridgeOperators` | proved |
| **左边界 T 时间-空间残差原型**：`abs_boundary_T_zero_residual_le` | 同名定理 | `BridgeOperators` | proved |
| **右边界 T/C 时间-空间残差原型**：`abs_boundary_T_pred_residual_le` | 同名定理 | `BridgeOperators` | proved |
| **W 边界时间-空间原型**：`abs_boundary_W_zero_residual_le`, `abs_boundary_W_pred_residual_le` | 两个定理 | `BridgeOperators` | proved |
| **最终 endpoint 短名**：`theorem1_endpoint` 是上述最简 wrapper 的 `alias` | `theorem1_endpoint` | `Theorem1Endpoint` | alias |
| Summed master tested inequality (`k = 0,…,m`) from per-layer budget | `master_tested_summed_of_budget` | `MasterRows` | proved |
| Dissipation lower bound `c₀𝓣^{k+1/2} ≤ storageMac + (2/R_f²)δ_tη` | `Tseq_le_storage_add_rad` | `DissipationLink` | proved |
| Summed dissipation bound `c₀ΔtΣ𝓣 ≤ ΔtΣ(J₁+⋯+J₇)` from storage lower bound and summed master inequality | `summed_dissipation_le_Jsum` | `DissipationLink` | proved |
| Theorem 1 closure from `RawMaster` + `J₁–J₇` estimates + `H2Absorb` | `theorem1_of_rawMaster` | `Theorem1Closure` | proved |
| Global gradient energy `Hglob` and exact telescope decomposition `Σ(Hbdy k(k+1)−Hbdy k k)` into `Hglob(m+1)−Hglob(0)` + layer-change terms | `sum_range_succ_sub_of_zero`, `Hglob`, `sum_Hbdy_diff_eq` | `EnergyTelescope` | proved |
| Abstract telescope bound and `J₂` global-`H` telescope: `ΣJ₂ + (1/Δt)(Hglob(m+1)−Hglob 0) ≤ ΣRHS + (1/Δt)Σ|layer-change|` | `sum_telescope_le_add_abs`, `sum_J2_telescope_globalH` | `EnergyTelescope` | proved |
| `Hbdy` layer-change bound: under coefficient-variation and lower-bound hypotheses, `|Hbdy j m − Hbdy (j+1) m| ≤ (Σ δᵢ/cᵢ)·Hbdy j m` | `coeffT/C/W`, `bcT0/TM/C0/CM`, `gradT/C/W_eq_sum`, `abs_weighted_grad_diff_le`, `grad_weighted_change_le`, `boundary_change_le`, `abs_Hbdy_layer_change_le` | `EnergyTelescope` | proved |
| Absorbing the layer-change bound into the `J₂` global-`H` telescope: `ΣJ₂ + (1/Δt)(Hglob(m+1)−Hglob 0) ≤ ΣRHS + C·ΣHbdy j(j+1)` | `sum_J2_telescope_globalH_of_var` | `EnergyTelescope` | proved |
| `Hglob (m+1) ≤ Henergy` under layer-`m` coefficient upper bounds | `Hglob_succ_le_Henergy` | `EnergyTelescope` | proved |
| `Henergy ≤ Hglob (m+1)` under layer-`m` coefficient lower bounds | `Henergy_le_Hglob_succ` | `EnergyTelescope` | proved |
| Grid-level `Yseq` bridge: `Yseq (m+1) = Henergy + E0 ≤ Hglob (m+1) + E0` under coefficient lower bounds | `Yseq_le_Hglob_add_E0` | `EnergyTelescope` | proved |
| Zero-initial energy lemmas: `Henergy = 0`, `E0 = 0` (with `etaSq = 0`), and `Yseq 0 = 0` | `Henergy_zero_eq_zero`, `E0_zero_eq_zero`, `Yseq_zero_eq_zero` | `EnergyTelescope` | proved |
| Zero initial error implies `Hglob 0 = 0` | `Hglob_zero_eq_zero` | `EnergyTelescope` | proved |
| Energy inequality assembly: master sum + storage dissipation lower bound + `J₂` global-`H` telescope ⇒ `c₀Σ𝓣 + (1/Δt)(Hglob(m+1)−Hglob 0) ≤ Σ(J₁+J₃+⋯+J₇) + ΣJ₂RHS + C·ΣHbdy` | `energy_inequality_of_master_and_J2` | `EnergyTelescope` | proved |
| `RawMaster` from the energy inequality: `H:=Hglob`, `J₆/J₇` time-summed, layer-change absorbed into `Csum ΔtΣ(H+E)` | `rawMaster_of_energy` | `RawMasterAssembly` | proved |
| Direct conditional Theorem 1 from the energy inequality + `J₁–J₇` estimates + `hC` + `H2Absorb` | `theorem1_of_energy_inequality` | `RawMasterAssembly` | proved |
| Direct conditional Theorem 1 from the summed master inequality and `J₂` ledger bound (via energy-inequality assembly) | `theorem1_of_master_and_J2` | `RawMasterAssembly` | proved |
| Direct conditional Theorem 1 from `MasterErrorEqs` + master budget + `J₂` ledger bound (eliminating `hsum` via `master_tested_summed_of_budget`) | `theorem1_of_budget_and_J2` | `Theorem1FromBudget` | proved |
| Direct conditional Theorem 1 using the paper's `J5rest` budget (no `ip` term; `J₅` tangent restored via `J5_eq_tangent_add_rest`) | `theorem1_of_budget_J5rest` | `Theorem1FromBudgetJ5Rest` | proved |
| Paper-literal direct conditional Theorem 1: `MasterErrorEqsDGam` + lag-free `J5rest` budget ⇒ Theorem 1 with full `dGamCE` | `theorem1_of_budget_J5lag` | `Theorem1FromBudgetJ5Lag` | proved |
| `J₂` ledger bound from coefficient bounds (deriving the nonnegativity/gradient hypotheses internally) | `J2_le_ledger_of_bounds` | `J2LedgerBounds` | proved |
| Global `hJ2` from uniform coefficient bounds (`∀ k≤l`), with explicit `J2LedgerRHS` | `J2LedgerRHS`, `J2_ledger_of_global_bounds` | `J2LedgerBounds` | proved |
| Nonnegativity of `Hgrad`, `Hbdy`, and `Hglob` from nonnegative coefficients/boundary coefficients | `Hgrad_nonneg`, `Hbdy_nonneg`, `Hglob_nonneg_of_layer_bounds` | `EnergyTelescope` | proved |
| `Δt`-order layer-change bound: coefficient variation `Δt·vᵢ` and lower bounds ⇒ `|Hbdy j m − Hbdy (j+1) m| ≤ Δt·(Σ vᵢ/cᵢ)·Hbdy j m` | `abs_Hbdy_layer_change_le_of_dt` | `EnergyTelescope` | proved |
| `hvar` from global coefficient-variation/lower bounds | `hvar_of_layer_bounds` | `EnergyTelescope` | proved |
| `hTseq` from global coefficient lower bounds: `c₀𝓣 ≤ storageMac + (2/R_f²)ΔtEtaSq` for every layer | `hTseq_of_layer_bounds` | `DissipationLink` | proved |
| `hHnn` from coefficient positive lower bounds and boundary nonnegativity | `Hglob_nonneg_of_bounds` | `EnergyTelescope` | proved |
| Paper boundary discretization: `Ca_b0/Ca_bM` (and boundary error equations) use boundary nodal `D_node k 0` / `D_node k M`; master macro identity and RT budgets contain no `Dcorr`; `J₂` retains the `(D_node−D_half)` splitting | `Ca_b0`, `Ca_bM`, `rhsCab0`, `rhsCabM`, `Ca_b0_step`, `Ca_bM_step`, `energy_step_Ca_b0`, `energy_step_Ca_bM`, `tested_Ca_b0_dt`, `tested_Ca_bM_dt`, `master_Ca_row`, `master_Ca_row_decomp`, `master_macro_identity`, `master_tested_of_budget`, `master_tested_summed_of_budget` | `Model`, `ErrorEq3`, `BdryStepDt`, `EnergyStepBdry2`, `TestedEqDtBdry`, `MasterRows` | proved |
| `J₁` grid/radial split: `J₁(tq,tR) = (tq+tR) + J₁(0,0)` | `J1_eq_grid_add_radial` | `NoDcorrBudget` | proved |
| `D_node = D_half` (both ends) ⇒ `Dcorr = 0` | `Dcorr_eq_zero_of_dnode` | `NoDcorrBudget` | proved |
| Time-summed `|J|` ledger wrappers for the ledger's `J₆`/`J₇` shapes | `abs_time_sum_le_ledger`, `J7_time_sum_le_ledger` | `TimeSumLedger` | proved |
| `J_6` constant term absorbed into `C_D D²` | `J6_le_ledger_D` | `JInst` | proved |
| Alignment of `Henergy` with the manuscript's H^{k+1} | `HeqDefMac_eq_Henergy`, `gradTerm_eq_slopeSq` | `HEngAlign`, `HEngStep` | proved |
| **Remaining** | the generic `hC` ledger and its seven-slot instantiation are proved (`hC_of_component_bounds` → `hC_of_named_component_bounds_hvar` → `hC_of_all_slots`), and `theorem1_of_exactFamily_allSlots` feeds the result into `theorem1_of_exactFamily`; still to do: discharge the remaining `h1–h7` inputs, `hH2/hTseq/hvar/hT2le`, coefficient-variation/lower-bound modeling inputs and reduced J-estimate side conditions | — | partial |

**Total**: 858 theorems, 0 `sorry`, 0 `axiom` (all theorems of Sections 2–4 plus the
Theorem-1 pipeline above). The exact-family route
(`masterErrorEqsFull_of_exactInterior`, `masterErrorEqsFull_all_of_exactFamily`,
`budget_eq_of_exactInterior`, `hbudget_of_exactInterior`, `hbudget_all_of_exactFamily`,
`theorem1_of_exactFamily`) does take `CoupledSchemeNew` + an `ExactInteriorData` family
as hypotheses.

## 当前主链（Theorem 1）

顶层条件定理为 `theorem1_of_budget_and_J2`（预算含 `ip`）、
`theorem1_of_budget_J5rest`（论文无 `ip` 的 `J5rest` 预算）与
`theorem1_of_budget_J5lag`（`MasterErrorEqsDGam` + 无 lag 的 `J5rest` 预算）与
`theorem1_of_budget_Full`（完整 `MasterErrorEqsFull` + 无 lag 的 `J5rest` 预算）：
输入为误差方程、master 预算、系数界与 `J₁–J₇` 账本估计、`hC`、`H2Absorb`。其中可继续下降的接口：

* `hsum`：由 `master_tested_summed_of_budget` 在定理内部消去；
* `hTseq`：`hTseq_of_layer_bounds`（全局系数下界）；
* `hvar`：`hvar_of_layer_bounds`（`Δt` 阶系数变化界与系数下界）；
* `hHnn`：`Hglob_nonneg_of_bounds`（系数正下界、边界非负）；
* `hJ2`：`J2_ledger_of_global_bounds` / `J2_le_ledger_of_bounds`（系数上下界、`D_node` 边界差界、`J₂` 斜率界等；右端为 `J2LedgerRHS`）。

边界模型现已按论文的左/右矩形 + 分部积分合并后的形式对齐：`Ca_b0/Ca_bM` 使用边界
节点 `D_node k 0` / `D_node k M`，`master_macro_identity` 与预算中不再有 `Dcorr`。
`J₂` 定义中的 `(D_node−D_half)` 边界分裂仍保留（这是论文 `J₂` 本身的分裂项）。

`hbudget` 已从精确关系推出：`ExactBudget`/`ExactBudgetCW` 给出 T/Ca/W 三行的
显式 RT budget 分量，`ExactBudgetFull.budget_eq_of_exactInterior` 与
`hbudget_of_exactInterior` 给出三行合并后的 `hbudget`；`ExactInterior.masterErrorEqsFull_of_exactInterior`
同时从 `ExactInteriorData` + `CoupledSchemeNew` 得到 `MasterErrorEqsFull`。
跨层版本 `masterErrorEqsFull_all_of_exactFamily` / `hbudget_all_of_exactFamily`
（`ExactFamily`）已装箱进 `Theorem1FromExactFamily.theorem1_of_exactFamily`。

一般 `hC` 账本已组件化组装：`hC_of_component_bounds`、`hC_of_named_component_bounds`、
`hC_of_named_component_bounds_hvar`，以及 `C2 := C2expr` 的命名常数版
`hC_of_named_component_bounds_hvar_C2expr_named`；`C₁/C₃/C₄/C₅` 的序列级槽位界
（`C1_slot_bound`、`C3_slot_bound`、`C4_slot_bound`、`C5_slot_bound`）已证，
`C₂` 由 `hvar` 驱动（`C2_variable_absorption`）。
当前尚未从实际模型推出的输入主要是：把 `h1–h7` 的实际估计逐条实例化到七个 `hC` 槽位、
系数界/系数时间变化界等模型常数实例化，以及各小参数/斜率/正则性条件。
