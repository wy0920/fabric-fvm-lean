# Theorem 1 formalization: current frontier and blockers

State after goal round 21 (repository round 327) / endpoint `red36`:

- `FVMNew.theorem1_endpoint` is the alias of
  `theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red36`.
- Actual explicit hypothesis binders: **96**, counted by the Unicode-aware
  `scripts/audit_binder_count.ps1` (not an ASCII-only regex):
  A = 7, B = 0, C = 16, D = 3, E = 70.
- `lake build` succeeds (18736 jobs), 885 `FVMNew` `theorem`s and 1107
  all-Lean theorems, 0 `sorry`, 0 custom
  `axiom`; `#print axioms FVMNew.theorem1_endpoint` gives
  `[propext, Classical.choice, Quot.sound]`.
- Exact current binder list: `THEOREM1_BINDERS.txt`.

H1–H3 bridge start: `FVMNew/BridgeSampling.lean` defines the grid sampling
`sample2 u dx dt k j = u (j*dx) (k*dt)`, its difference/time-difference
lemmas, and transfers the pointwise H1 bounds to sampled `T`, `Ca`, `Wtilde`.
It also transfers the H2 coefficient lower bounds to sampled
`p.Cv(Wtot)`, `p.Ke(Wtot)` and `p.Dw(Wtilde)` arrays
(`H2.sample_Cv_ge`, `H2.sample_Ke_ge`, `H2.sample_Dw_ge`).
The sampled Lipschitz forms are also available:
`H2.sample_Cv_lip`, `H2.sample_Ke_lip`, `H2.sample_Dw_lip`,
`H3.sample_Weq_lip`, `H3.sample_Gamma_lip`.
Additional H3 transfers: `H3.sample_Weq_bound`, `H3.sample_H_ge`,
`H3.sample_Gamma_affine`, `H3.sample_dT_lip`.
Sampled coefficient arrays `sampledCv`, `sampledKe`, `sampledDw`, `sampledEps`
and the sampled epsilon lower bound `H2.sample_eps_ge` are also defined.
Sampled `u`/`λ` bounds are `H2.sample_u_bound`, `H2.sample_lam_bound`.
Additional sampled arrays: `sampledU`, `sampledLam`, `sampledGamma`,
`sampledDTGamma`, `sampledH`, `sampledWeq`.
H2 sampled time-Lipschitz transfers: `H2.sample_Cv_time_lip`,
`H2.sample_Wtilde_time_lip`, `H2.sample_eps_time_lip`.
H2 one-step versions: `H2.sample_Cv_step_lip`, `H2.sample_Wtilde_step_lip`,
`H2.sample_eps_step_lip`.  These bound the *sampled exact* coefficients, not
the discrete `co.Cv` arrays; the G2 gap (discrete coefficient time variation)
still needs an explicit connection between `co` and the samples.
`FVMNew/BridgeDischarge.lean` now gives two conditional discharges from the
sampling bridge: `H2.hWepsT_of_sampled_eps` and
`H2.hδW1_of_sampled_Dw` (both assume the G2 identification
`co.eps = sampledEps ...`, respectively `co.Dw = sampledDw ...`).
Round 44 adds `H2.hCvT_of_sampled_Cv` and
`H2.hepslowT_of_sampled_eps` (conditional on `co.Cv = sampledCv` /
`co.eps = sampledEps`, `CminT = h2.Cmin`, `epsMinT = FVM.epsMin p R`).
Round 45 adds `H2.hwW_of_sampled_Dw` (conditional on
`co.Dw = sampledDw`, `1 ≤ h2.Dwmin`, and sampled `Wtilde ∈ Ω_W`).
Round 46 adds the structured `SampledG2` interface and the conditional
endpoint `theorem1_endpoint_of_sampledG2`, which removes the five
E hypotheses `hCvT, hepslowT, hWepsT, hδW1, hwW` in exchange for one
`SampledG2` structure binder (16 fields).  This is a structured conditional
endpoint, not a net unrolled-assumption reduction; the main 96-binder endpoint
remains `theorem1_endpoint`.
Round 47 additionally derives `hCminT` and `hepsMinT` from the `SampledG2`
field equalities and positivity fields, reducing the conditional endpoint
to **90 explicit binders**.
Round 48 extends `SampledG2` (now 20 fields) with `co.epsH`/`co.u` sampling
identifications and `AmaxT/AmaxC` equalities, derives `hAT3, hAC3`, and
reduces the conditional endpoint to **88 explicit binders**.
Round 49 adds `hdx, hdt` to `SampledG2` (22 fields), removes those two
binders and reduces the conditional endpoint to **86 explicit binders**
(`hTe_succ` remains because its `Te` is unrelated to `p.Te`).
Round 50 adds `hM : 1 ≤ M` to `SampledG2` (23 fields) and removes the
corresponding binder, reaching **85 explicit binders**.
Round 51 derives `hx0` from `hdx` as `SampledG2.hx0` and removes that field
(22 fields, 85 binders unchanged).  H1 integration was examined but cannot
replace the all-`j` fields `hW0/hWle` (H1 only bounds the grid range).
Round 52 adds `scripts/verify_endpoints.ps1` and `SAMPLEDG2_BINDERS.txt`;
all five wrapper binder counts and the `sorry`/axiom checks pass.
Round 53 adds `SampledG2Family` and the 79-binder conditional endpoint
`theorem1_endpoint_of_sampledG2Family`, discharging
`hTex,hCaex,hWex,hCv5,heps2b,hrho5` through the sampled exact-family
interface (structured, not a net unrolled assumption reduction).
Round 54 folds `hfam` itself into `SampledG2Family` (10 fields) and rewrites
the later binder types to `(hG2F.hfam k)`, reducing the family conditional
endpoint to **78 explicit binders**.
Round 55 adds `hM2 : 2 ≤ M` to `SampledG2Family` (11 fields) and derives
`hKCa,hKW,hKD` via `1 ∈ Ico 1 M`, reducing the family endpoint to
**75 explicit binders**.
Round 56 adds `theorem1_endpoint_of_sampledG2Family_D2_ne_zero` (75 binders),
replacing `hD2pos` by `D2 ≠ 0` via the sign-flip branch.
Round 57 adds `D2`/`hD2nz` to `SampledG2Family` (12 fields) and removes the
`hD2ne` binder from the D2≠0 family endpoint, reaching **74 explicit binders**.
Round 58 adds `ENDPOINT_MATRIX.md`, a full table of the seven endpoints,
their binder counts and structured-interface fields (with the honesty note
that these are not unrolled-assumption reductions).
Round 59 adds `BRIDGE_TODO.md`, the concrete missing-piece list for a true
end-to-end proof; the structured-interface frontier is saturated.
Round 60 extends `scripts/verify_endpoints.ps1` with automated
`#print axioms` checks for all seven endpoint aliases.
Round 61 factors the three zero-difference family discharges into named
`SampledG2Family.hCv5`, `.heps2b`, `.hrho5` lemmas (theorem count 772→775).
Round 62 refreshes `MILESTONE.md` to the current 775-theorem / 96-85-75-74
frontier and points its remaining-work section to `BRIDGE_TODO.md`.
Round 63 adds `D2ZeroBranch.lean` with
`Ksum_eq_zero_of_hD2b_D2_zero`: for `2 ≤ M` and `D2 = 0`, `hD2b` forces
`K1s = K2s = K3s = 0` (a necessary condition for the open `D2 = 0` branch).
Round 64 adds `coeff_diff_eq_zero_of_hD2b_D2_zero`: under the same
conditions plus `hdKe6,hdD6,hdDw6`, the coefficient differences
`dKeT,dDCa,dDwW` vanish pointwise on `range M`.
Round 65 adds `l2sq_dtDiff_eq_zero_of_hD2b_D2_zero`: with `c1,c2,c3 ≠ 0`,
the three `k = 0` time-difference `l2sq` terms in `hD2b` vanish.
Round 66 adds the pointwise l2sq-zero lemma `eq_zero_of_l2sq_eq_zero` and
`dtDiff_eq_zero_of_hD2b_D2_zero`, giving `dtDiff dt (hfam 0).Tex/Caex/Wex 0 j
= 0` for all `j ≤ M` under the same `D2 = 0` hypotheses.
Round 67 parameterizes the l2sq result to any time layer and proves
`dtDiff_eq_zero_all_of_hD2b_D2_zero`: if `hD2b k` holds for all `k`, then
all time differences of the exact `Tex,Caex,Wex` vanish.
Round 68 runs the full `verify_endpoints.ps1` audit (including build and
axioms) successfully and records it in `VERIFICATION.md`.
Round 69 adds `M1Branch.lean`: for `M = 1`, `Ico 1 1 = ∅`, the `hD2b`
`Ksum` contribution vanishes (`M1_hD2b_reduce`), and the `Ico 1 M` bounds
become vacuous.
Round 70 re-runs the full endpoint audit after the M=1 additions:
786 theorems, 18686 jobs, all seven endpoints and axioms pass; `VERIFICATION.md`
is updated to this snapshot.
Round 71 packages the `D2 = 0` necessary conditions into
`D2_zero_necessary_conditions` (coefficient agreement and all-layer
time-independence together).
Round 72 adds `PROGRESS_CN.md`, a Chinese consolidated progress report
(status, endpoints, D2=0/M=1 branch findings, real missing bridge pieces).
Round 73 refreshes the full audit record to 787 theorems / 18686 jobs and
updates `ENDPOINT_MATRIX.md` with the latest D2=0 and M=1 branch findings.
Round 74 adds `ExactExistence.lean` (`exists_exactInteriorData`): any chosen
exact arrays can be extended to an `ExactInteriorData` by defining the free
residual arrays `R1,R2,R3`; so `hfam` is not an extra existence assumption.
Round 75 strengthens it to keep all 15 exact array fields equal to the given
parameters.
Round 76 adds `SampledG2Family.exists_of_sampledG2`: any `SampledG2`, with
`2 ≤ M`, `D2 ≠ 0`, `c1,c2,c3 ≥ 0` and chosen common arrays, can be completed
to a `SampledG2Family` by `exists_exactInteriorData`.
Round 77 adds the 6-field `SampledG2Core` and derives
`theorem1_endpoint_of_sampledG2Core` (75) and
`theorem1_endpoint_of_sampledG2Core_D2_ne_zero` (74); `hfam` and the five
array-identification fields are no longer structure assumptions because
`SampledG2Core.family` constructs them.
Round 78 adds an explicit honesty caveat to the docs: the constructed
`hfam` is canonical, so the remaining binder types mention this canonical
family; the core endpoints are not a direct logical weakening of the
arbitrary-`hfam` family endpoints.
Round 79 adds `DiscCoeffsExistence.nonempty_discCoeffs`: `DiscCoeffs` is a
free 18-function record, hence inhabited (all zero); the real gap is its
continuous formula/sampling identification.
Round 80 weakens `exists_exactInteriorData` from `2 ≤ M` to `1 ≤ M`
(covering the `M = 1` case); the proof never used `M ≥ 2`.
Round 81 adds `nonempty_newCoeffs`: `NewCoeffs` is a free five-function
record, hence inhabited for all `M,N`.
Round 82 re-runs the nine-endpoint audit after the new existence results
(794 theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 83 adds the reverse projection `SampledG2Family.toCore`
(`toCore_toG2`): a family forgets its exact-family fields to a six-field core.
Round 84 strengthens `exists_of_sampledG2` with the six field equalities and
proves `SampledG2Core.toCore_family`: `family` is a section of `toCore`.
Round 85 adds the extensionality theorem `SampledG2Core.ext`
(`toG2` equality suffices; all other fields are propositions).
Round 86 re-runs the nine-endpoint audit (797 theorems, all checks `OK`) and
refreshes `VERIFICATION.md`.
Round 87 clarifies the G4 status: Taylor consistency machinery exists under
`FVM.Consistency`; what remains is its instantiation into `FVMNew` residual
bounds and connection to the full continuous solution.
Round 88 adds `SampledG2Core.nonempty_of_sampledG2`.
Round 89 adds `BridgeTaylor.lean` (`abs_dtDiff_sub_deriv_le`), rewriting the
existing time-Taylor bound in FVMNew `dtDiff` form on a sampled time table.
Round 90 adds `abs_dxDiff_sub_deriv_le`, the spatial `dxDiff` Taylor
remainder bound on a sampled grid.
Round 91 adds `diffDiv_const`: for `j ≥ 1`, constant-coefficient
`diffDiv` equals `K` times the three-point central second difference over
`dx²`.
Round 92 adds `BridgeTaylor2.lean`: the second-order central-difference
Taylor bound with coefficient `M3*dx/3`, and its `diffDiv` sampled-grid
corollary.
Round 93 adds `BridgeOperators.lean`: constant-coefficient `divX`, the
`DeltaX`/`dxDiff` average identity, and constant-coefficient `fluxDiv`.
Round 94 adds `dxDiff_sample` and `DeltaX_sample` (unfolding on the sampled
grid `i ↦ ψ(i*dx)`).
Round 95 adds the central first-difference Taylor bound `M3*dx^2/6`
(`abs_centralDiff_sub_deriv_le`) and its `DeltaX` sampled-grid corollary.
Round 96 combines that corollary with `fluxDiv_const` to obtain the
constant-coefficient `fluxDiv` consistency bound
`|fluxDiv − a*φ'| ≤ |a|*M3*dx^2/6`.
Round 97 re-runs the nine-endpoint audit after the Taylor/operator additions
(811 theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 98 adds `diffDiv_variable_eq`: variable-coefficient `diffDiv` equals
the constant-coefficient central second difference plus a coefficient-
variation correction term.
Round 99 adds `abs_diffDiv_variable_sub_const_second_le`: a Taylor
decomposition bound for variable-coefficient `diffDiv` against `K_j*φ''`.
Round 100 adds its quantified form under `LK*dx` coefficient-difference and
`G*dx` value-difference bounds: the correction term is at most `LK*G`.
Round 101 adds `abs_sampled_shift_diff_le` and the smoothed variable-diffDiv
bound `abs_diffDiv_variable_sub_const_second_le_of_smooth`.
Round 102 adds `fluxDiv_variable_eq`: variable-coefficient `fluxDiv` equals
`K_j * DeltaX + (K_j-K_{j-1}) * avg v_{j-1} / dx`.
Round 103 adds `abs_fluxDiv_variable_sub_const_deriv_le`: bound against
`K_j*φ'` by `|K_j|*M3*dx²/6 + LK*|avg v_{j-1}|`.
Round 104 re-runs the nine-endpoint audit after the variable-coefficient
bridges (818 theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 105 adds `abs_avg_le` and the pointwise variable-flux bound
`abs_fluxDiv_variable_sub_const_deriv_le_pointwise`.
Round 106 adds `abs_spatial_variable_operator_sub_le`: combined
variable-coefficient advection + diffusion residual bound against
`K_j*φ' + D_j*φ''`.
Round 108 adds `abs_avg_sample_sub_point_le`: the sampled average at
`j-1` differs from `φ(j*dx)` by at most half the one-step Taylor remainder.
Round 109 adds `abs_fluxDiv_variable_sub_const_deriv_le_centered`: the
variable-coefficient flux bound rewritten around the node value `φ(j*dx)`.
Round 110 adds `abs_spatial_variable_operator_sub_le_centered`: the combined
node-centered variable-coefficient spatial residual bound.
Round 111 adds `abs_time_plus_spatial_residual_le`: the time Taylor bound
combined with the centered spatial residual into one semidiscrete prototype.
Round 112 re-runs the nine-endpoint audit after that prototype (825
theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 113 adds the discrete product rule `divX_mul_eq` for `divX`.
Round 114 adds `fluxDiv_eq_divX_avg` and the product form
`fluxDiv_divX_mul_eq`.
Round 115 adds `divX_avg_eq_DeltaX` (`divX dx (avg v) j = DeltaX dx v j`
for `j ≥ 1`).
Round 116 adds the product-rule flux estimate
`abs_fluxDiv_variable_sub_const_deriv_le_divX` (no Lipschitz assumption).
Round 117 adds `abs_spatial_variable_operator_sub_le_noLip`: the combined
spatial residual bound without Lipschitz assumptions.
Round 118 adds `abs_diffDiv_const_sub_second_le`: the constant-coefficient
diffusion Taylor bound `|d|*M3*dx/3`.
Round 119 adds `abs_spatial_const_operator_sub_le`: the constant-coefficient
advection+diffusion residual bound `|a|*M3*dx²/6 + |d|*M3*dx/3`.
Round 120 adds `abs_time_plus_spatial_const_residual_le`: the constant-
coefficient time-space semidiscrete residual prototype.
Round 121 adds `divX_eq_dxDiff_pred` and `abs_divX_sample_sub_deriv_le`
(sampled coefficient derivative Taylor bound `M2*dx/2`).
Round 122 adds `abs_divX_sample_le` and
`abs_fluxDiv_variable_sample_sub_const_deriv_le` (sampled smooth coefficient
derivative form of the flux estimate).
Round 123 adds the sampled-coefficient diffusion derivative form
`abs_diffDiv_variable_sample_sub_const_second_le` and the `dxDiff(j-1)`
coefficient-derivative corollaries.
Round 124 adds `abs_spatial_variable_sample_operator_sub_le`: the combined
continuous-coefficient spatial residual bound.
Round 125 adds `abs_time_plus_spatial_variable_sample_residual_le`: the
fully continuous-coefficient time-space semidiscrete residual prototype.
Round 126 re-runs the nine-endpoint audit after that prototype (843
theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 127 adds `abs_dtDiff_at_sub_deriv_le`: the time-Taylor bound at an
arbitrary layer `k`.
Round 128 adds the arbitrary-layer residual prototype
`abs_time_plus_spatial_variable_sample_residual_at_le`.
Round 129 adds `BRIDGE_TAYLOR.md` (Taylor consistency index) and re-runs
the nine-endpoint audit (845 theorems, all checks `OK`).
Round 130 aligns `BRIDGE_TODO.md` and `PROGRESS_CN.md` with the Taylor
bridge index (no Lean changes).
Round 131 adds boundary one-sided difference Taylor corollaries
`abs_dxDiff_sample_zero_sub_deriv_le` and `abs_dxDiff_sample_zero_le`.
Round 132 adds boundary diffusion-flux prototypes
`abs_boundary_diffusion_flux_zero_sub_deriv_le` and
`abs_boundary_diffusion_flux_pred_sub_deriv_le`.
Round 133 adds `abs_boundary_convection_diffusion_zero_sub_deriv_le`
(boundary convection+diffusion Taylor prototype).
Round 134 adds its right-boundary `dxDiff (j-1)` version
`abs_boundary_convection_diffusion_pred_sub_deriv_le`.
Round 135 adds the boundary Robin-term combined prototypes
`abs_boundary_robin_zero_sub_deriv_le` and
`abs_boundary_robin_pred_sub_deriv_le`.
Round 136 adds the right-boundary W negative diffusion-sign corollary
`abs_boundary_diffusion_flux_pred_neg_sub_deriv_le`.
Round 137 re-runs the nine-endpoint audit after the boundary prototypes
(854 theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 138 adds `abs_boundary_T_zero_residual_le`: the left-boundary
time-difference plus convection-diffusion-Robin residual prototype.
Round 139 adds `abs_boundary_T_pred_residual_le`: its right-boundary
`dxDiff (j-1)` version.
Round 140 adds the W-equation boundary time-space prototypes
`abs_boundary_W_zero_residual_le` and `abs_boundary_W_pred_residual_le`.
Round 141 re-runs the nine-endpoint audit after these prototypes (858
theorems, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 142 adds the explicit G1 diagonal-condition note to `BRIDGE_TODO.md`
(no Lean changes).
Round 143 adds `tDiag_pos` and `caDiag_pos` in
`FVM/Model/Solvability.lean` (G1 diagonal positivity; FVMNew count remains
858, all-Lean theorem count 1017).
Round 144 adds radial discrete maximum-principle local lemmas
`radLap_interior_nonpos` and `radLap_zero_nonpos` (all-Lean count 1019,
FVMNew count remains 858).
Round 145 adds `radial_step_nonpos`, `radLap_neg` and `radial_step_zero`
for the homogeneous one-step radial problem (all-Lean count 1022,
FVMNew count remains 858).
Round 146 adds `radLap_sub`, `radOp0_sub` and `radialScheme_unique_on`:
uniqueness of the radial scheme on the node range (all-Lean count 1025).
Round 147 re-runs the nine-endpoint audit after the G1 lemmas (FVMNew
858 theorems, all-Lean 1025, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 148 adds `radialScheme_exists_one`: existence of the radial scheme
in the special case `Mr = 1` (all-Lean count 1026; general `Mr` remains open).
Round 149 re-runs the nine-endpoint audit after that existence theorem
(FVMNew 858, all-Lean 1026, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 150 adds `FVM/Model/RadialExistence.lean`: the finite-dimensional
radial step linear map, its injectivity, general `radialScheme_exists`,
and `radialScheme_exists_and_unique` (all-Lean count 1037; full build
18704 jobs; FVMNew count remains 858).
Round 151 adds `nonempty_numericalSolution_of_coupled`: radial existence
constructs the radial component of `NumericalSolution`, discharging it
(all-Lean count 1038; FVMNew 858).
Round 152 adds `nonempty_numericalSolution_iff_coupled`: under the radial
positivity hypotheses, G1 is equivalent to coupled T/Ca/W scheme existence
(all-Lean count 1039; FVMNew 858).
Round 153 adds `G1_STATUS.md`, a consolidated status/readme pointer for the
radial G1 results and the remaining coupled-scheme gap (no Lean changes).
Round 154 adds `diffDiv_sub_divX_mul_DeltaX` and
`WOp_nonpos_of_local_max` (W diffusion operator as a symmetric
mean-coefficient second difference and its local maximum principle;
all-Lean count 1041; FVMNew 858).
Round 155 re-runs the nine-endpoint audit after these lemmas (FVMNew 858,
all-Lean 1041, all checks `OK`) and refreshes `VERIFICATION.md`.
Round 156 adds W boundary-flux local maximum signs
`W_boundary_left_nonpos` and `W_boundary_right_nonpos`
(all-Lean count 1043; FVMNew 858).
Round 157 adds `W_step_nonpos`, `WOp_neg` and `W_step_zero`: the
homogeneous one-step W problem has only the zero grid (all-Lean count
1046; FVMNew 858).
Round 158 adds `WOp_add` and `WOp_smul` (linearity of the W diffusion
operator; all-Lean count 1048; FVMNew 858).
Round 159 adds `FVM/Model/WExistence.lean`: finite-vector W step
`WStepFun`, its linearity and `WStepLin` linear endomorphism
(all-Lean 1052; full build 18706 jobs; FVMNew 858).
Round 160 adds `WStepLin_injective` and `WStepLin_surjective`: the W
one-step linear map has trivial kernel and is onto under
`M≥1`, `a j>0`, `K j≥0`, `dx>0`, `dt>0` (all-Lean 1054).
Round 161 adds the named existence corollary `WStep_exists_solution`
(all-Lean 1055; FVMNew 858).
Round 162 adds the unique-solvability form `WStep_existsUnique_solution`
(all-Lean 1056).
Round 163 re-runs the nine-endpoint audit (FVMNew 858, all-Lean 1056,
all checks `OK`) and refreshes `VERIFICATION.md`.
Round 164 refreshes `PROGRESS_CN.md` with the radial/W G1 progress and
the all-Lean count 1056 (documentation only).
Round 173 adds `WStep_affine_existsUnique`: affine W step with old layer
and forcing has a unique solution (all-Lean 1057).
Round 176 re-runs the nine-endpoint audit after that theorem and refreshes
`VERIFICATION.md` (FVMNew 858, all-Lean 1057, all checks `OK`).
Round 307 (new goal round 1) adds `FVM/Model/TCaExistence.lean` with the
generic finite-dimensional temperature and vapor one-step operators.
Under explicit strict diagonal and mesh-Peclet hypotheses,
`T_step_nonpos`, `T_step_zero`, `TStepLin_injective`,
`TStepLin_surjective`, `TStep_exists_solution`,
`TStep_affine_existsUnique` and the `Ca` analogues are proved
(+16 theorems; all-Lean 1073; full build 18708 jobs; FVMNew unchanged
at 858; endpoint audit `OK`). The next G1 step is the row-by-row
identification with `CoupledScheme` and the time recursion, followed by
discharging the sufficient coefficient inequalities.
Round 308 (new goal round 2) adds `FVM/Model/CoupledExistence.lean`:
actual-row identifications, recursive `tSeq/caSeq/wSeq`,
`coupledScheme_exists_of_conditions`,
`coupledScheme_unique_on_of_conditions`,
`coupledScheme_exists_and_unique_of_conditions`, and
`nonempty_numericalSolution_of_conditions` under the explicit
`CoupledStepConditions`.  All-Lean theorem count becomes 1077 (+4
theorems, plus 49 lemmas); full build reports 18710 jobs; endpoint audit
`OK`; key new theorems depend only on the three standard axioms.
The next G1 task is discharging `CoupledStepConditions` from the paper
assumptions or adding the threshold hypotheses explicitly.
Round 309 (new goal round 3) adds `FVM/Model/G1Uniform.lean`:
`CoupledUniformBounds` collects layer-independent sufficient bounds
(`C_v≥c_min>0`, `λ∂_TΓ_ce≤0`, `ε≥ε_min>0`, `ε<1`, `H≥0`,
`K_e≥K_min>0`, `|ε_H u C_va|≤B_T` with `B_T dx/2≤K_min`,
`D_half≥D_min>0` with `|ε_H u|≤B_C` and `B_C dx≤D_min`, plus endpoint
`D_node>0`, `D_w≥0`).  `CoupledUniformBounds.toStepConditions` derives
the previous per-layer conditions; wrappers give existence/uniqueness
and `NumericalSolution` nonemptiness directly (+3 theorems; all-Lean
1080; full build 18712 jobs; endpoint audit `OK`).
Round 310 (new goal round 4) replaces the external T sign assumption
`λ∂_TΓ_ce≤0` by the explicit time-step threshold
`σ := λ∂_TΓ_ce ≤ σ_max` and `dt * σ_max < c_min`, proving
`C_v/dt - σ ≥ c_min/dt - σ_max > 0`.  All wrapper statements remain
unchanged; theorem count stays 1080, full build 18712 jobs, audit `OK`.
Round 311 (new goal round 5) records an important scope correction:
`theorem1_endpoint` assumes `CoupledSchemeNew` (linearized `Γ_ce/Γ_s`),
whereas the FVM.Model G1 results concern the earlier frozen-source
`CoupledScheme`.  `FVMNew/G1NewBridge.lean` adds the exact degenerate
equivalence `coupledSchemeNew_iff_coupledScheme_of_kappa_zero` under
`kappa=0`, `dTGam=H=0`, `Gam=Gam0`, matched `GamS`, and matched nonzero
boundary `D_half=D_node`; `coupledSchemeNew_exists_and_unique_of_kappa_zero`
transfers G1 existence/uniqueness to that frozen-linearization case.
FVMNew theorem count 858→860, all-Lean 1080→1082; full build 18714 jobs;
endpoint audit `OK`.  General `CoupledSchemeNew` G1 remains open.
Round 312 (new goal round 6) adds `FVMNew/G1Nonvacuous.lean`: the
explicit `M=N=1, dx=dt=1` record `goodDiscCoeffs` is proved to satisfy
`CoupledUniformBounds` (`goodDiscCoeffs_uniformBounds`), and
`coupled_schemeNew_exists_trivial` yields a new-scheme solution for every
initial grid via the frozen-linearization bridge.  This checks
consistency/non-vacuity of the conditional G1 hypotheses (+2 FVMNew
theorems; all-Lean 1084; full build 18716 jobs; audit `OK`).
Round 313 (new goal round 7) adds `frozenOldCoeffs co nc` and proves
`coupledSchemeNew_iff_coupledScheme_frozenOldCoeffs` and
`coupledSchemeNew_exists_and_unique_frozenOldCoeffs` under only
`kappa=0`, `dTGam=H=0`, boundary `D_half=D_node≠0`; this removes the
pre-existing `Gam=Gam0` and matched-`GamS` assumptions.  FVMNew theorem
count 862→864, all-Lean 1084→1086; build and audit unchanged at 18716
jobs and `OK`.
Round 314 (new goal round 8) adds `FVMNew/G1Sampled.lean`:
`SampledG2G1Bounds G` collects the remaining explicit coefficient bounds,
`SampledG2G1Bounds.toUniformBounds` builds `CoupledUniformBounds` from
`SampledG2`'s sampled bounds, and
`coupledScheme_exists_and_unique_of_sampledG2G1` /
`nonempty_numericalSolution_of_sampledG2G1` yield conditional old-scheme
G1 results on the `SampledG2` interface.  FVMNew theorem count 864→866,
all-Lean 1086→1088; full build 18718 jobs; audit `OK`.
Round 315 (new goal round 9) adds
`coupledSchemeNew_exists_and_unique_of_sampledG2G1_frozen`, composing
`SampledG2G1Bounds` with the strengthened frozen bridge to yield
conditional `CoupledSchemeNew` existence/uniqueness on the `SampledG2`
interface in the frozen-linearization case.  FVMNew theorem count
866→867, all-Lean 1088→1089; full build 18718 jobs; audit `OK`.
Round 316 (new goal round 10) adds `FVMNew/Theorem1OneLe.lean` and alias
`theorem1_endpoint_of_eq_one`: at `M=1`, `Ico 1 M=∅` eliminates the four
vacuous bounds and `KCa=KW=KD=0` removes `hKCa,hKW,hKD`, yielding an
**89-binder** conditional endpoint.  The audit now covers ten endpoints;
FVMNew theorem count 867→868, all-Lean 1089→1090; full build 18720 jobs.
Round 317 (new goal round 11) adds `FVMNew/Theorem1OneLeD2ne.lean` and
alias `theorem1_endpoint_of_eq_one_D2_ne_zero`: the `M=1` branch with
`hD2pos` replaced by `D2≠0` (89 binders).  The audit now covers eleven
endpoints; FVMNew theorem count 868→869, all-Lean 1090→1091; full build
18722 jobs.
Round 318 (new goal round 12) adds `FVMNew/D2ZeroM1.lean` with three
theorems giving `M=1,D2=0` necessary conditions: with `c1,c2,c3≠0`, all
three exact time-difference `l2sq` terms and pointwise differences
vanish.  FVMNew theorem count 869→872, all-Lean 1091→1094; full build
18724 jobs; audit `OK`.
Round 319 (new goal round 13) adds `FVMNew/D2ZeroTimeIndependent.lean`:
`grid_time_independent_of_dtDiff_eq_zero` and the two common-array
corollaries `exact_time_independent_of_hD2b_D2_zero_M1` /
`exact_time_independent_of_hD2b_D2_zero` show `Tex/Caex/Wex` are truly
time-independent in the `D2=0` necessary-condition branch.  FVMNew
theorem count 872→875, all-Lean 1094→1097; full build 18726 jobs;
audit `OK`.
Round 320 (new goal round 14) adds `FVMNew/Theorem1OneSampledG2.lean`
and alias `theorem1_endpoint_of_eq_one_sampledG2` (79 binders): the
`M=1` branch on the `SampledG2` interface.  Audit covers twelve
endpoints; FVMNew theorem count 875→876, all-Lean 1097→1098; full
build 18728 jobs; audit `OK`.
Round 321 (new goal round 15) adds `FVMNew/Theorem1SampledG2D2ne.lean`
and alias `theorem1_endpoint_of_sampledG2_D2_ne_zero` (85 binders): the
`SampledG2` endpoint with `D2≠0`.  Audit covers thirteen endpoints;
FVMNew theorem count 876→877, all-Lean 1098→1099; full build 18730
jobs.
Round 322 (new goal round 16) adds `FVMNew/Theorem1OneSampledG2D2ne.lean`
and alias `theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero` (79
binders): the `M=1` `SampledG2` endpoint with `D2≠0`.  Audit covers
fourteen endpoints; FVMNew theorem count 877→878, all-Lean 1099→1100;
full build 18732 jobs.
Round 323 (new goal round 17) adds `FVMNew/G1NewTriangular.lean`:
`coupledSchemeNew_exists_of_kappa_zero_H_zero` constructs a
`CoupledSchemeNew` solution for arbitrary `co.dTGam` when `kappa=0`,
`H=0`, and boundary diffusivities match, assuming uniform bounds on
`frozenOldCoeffs co nc`.  It is a genuine existence extension of the
frozen bridge, not uniqueness.  FVMNew theorem count 878→879, all-Lean
1100→1101; full build 18734 jobs; audit `OK`.
Round 324 (new goal round 18) adds `FVMNew/G1NewTriangularWitness.lean`:
`triDiscCoeffs_uniformBounds` and
`coupledSchemeNew_exists_triangular_witness` give a non-vacuous
nonzero-`dTGam` witness for the triangular existence theorem.  FVMNew
theorem count 879→881, all-Lean 1101→1103; full build 18736 jobs.
Round 325 (new goal round 19) adds `exists_uniformBounds_with_nonzero_dTGam`
and `exists_coupledSchemeNew_with_nonzero_dTGam`; FVMNew theorem count
881→883, all-Lean 1103→1105.

Conditional result: `FVMNew.theorem1_endpoint_of_two_le` in
`FVMNew/Theorem1TwoLe.lean` (`M ≥ 2` version, **93 binders**) removes
`hKCa,hKW,hKD` by evaluating `hDivD3,hDivW3,hdD4` at `j=1 ∈ Ico 1 M`.
`FVMNew.theorem1_endpoint_of_two_le_D2_ne_zero` in `FVMNew/Theorem1TwoLeD2ne.lean`
(also 93 binders) additionally replaces `hD2pos : 0 < D2` by
`hD2ne : D2 ≠ 0` via the `D2 < 0` sign-flip branch (`CD := -CD, D2 := -D2`).
At the 96-binder level, `FVMNew.theorem1_endpoint_D2_ne_zero` in
`FVMNew/Theorem1Red36D2ne.lean` does the same replacement on `red36`.

## What is still an input

### A. paper premise / discretization setup (7)

`hfam, hs, hlN, hdx, hdt, hM, hTe_succ`.

These are the interface between the abstract array theorem and the paper:
`hfam` bundles one `ExactInteriorData` per layer, `hs` is the discrete scheme,
the rest are mesh/time setup.  `hdx,hdt,hM` came from real `FVM.Params`
positivity fields only at an earlier abstraction level; they are not derivable
inside the array statement alone.

### D. bookkeeping equalities still left (3)

`hTex, hCaex, hWex : ∀ k, (hfam k).Tex/Caex/Wex = Tex/Caex/Wex`.

Warning: these are **not pointwise** sequence equalities.  In this Lean model
`(hfam k).Tex : ℕ → ℕ → ℝ` is already the whole space-time array, not the
k-th time slice.  A naive substitution `Tex := fun k => (hfam k).Tex` produces
type errors and was abandoned (round 21).  They must be discharged by a
different interface design (e.g. define one common exact array and prove each
`hfam k` uses it, or weaken/replace `hfam`).

### C. proof-choice constants / smallness (16)

`hc01, heps, heps32, hΔt, hCG1, hCGt, hAC, hBC, hD2pos, hKmax0,
hsmall, hCnn, hEc, hKCa, hKW, hKD`.

Current status of attempts:

- Removed by pointwise/truncation arguments: `hc0` (from `heps,heps32`),
  `hCb` (`hRb21 0` when `S²+D² ≠ 0`; `Cb := 0` branch when `S²+D² = 0`),
  `hA0,hB0` (replace `A,B` by `max A 0,max B 0` inside the `h5` call),
  `hc1,hc2,hc3` (from `hCv5,heps2b,hrho5` at `(0,0)`), `hvT,hvC,hvW,
  hvbT0,hvbTM,hvbC0,hvbCM` (from the `hδ*1` bounds at `k=0,i=0`),
  `hA0,hB0`, and all the definition/equality reductions listed in
  `PAPER_ASSUMPTION_AUDIT.md`.
- `hKCa,hKW,hKD` still block: their bounds `hDivD3,hDivW3,hdD4,hdDw4`
  quantify over `Finset.Ico 1 M`, which is empty when `M = 1`; `hM` only
  gives `1 ≤ M`.  A separate `M = 1` branch/special proof is needed.
- `hCnn,hEc,hD2pos,hCG1,hCGt,hAC,hBC,hΔt,hKmax0,hsmall,hc01,
  heps,heps32` have no evident pointwise forcing in the current interface:
  their sign/order is either compatible with negative values and zero
  errors, or changing them changes the conclusion or the absorbing
  coefficients.  They are candidates for the H1–H3 bridge.

### E. consequences still to derive from H1–H3 (70)

See `PAPER_ASSUMPTION_AUDIT.md` §5.  These include the 7 variation bounds
`hδT1,hδC1,hδW1,hδbT01,hδbTM1,hδbC01,hδbCM1` (these were the Unicode-named
binders omitted by earlier ASCII counts), plus coefficient lower/upper bounds,
Taylor remainder bounds and the radial/Robin inputs.

## The bridge gap

`FVMNew` does not import or use `FVM.H1`, `FVM.H2`, `FVM.H3` or
`FVM.Assumptions` anywhere.  The current endpoint is a conditional weighted
energy theorem.  A complete Theorem 1 still needs:

1. a sampling map from the continuous exact solution / continuous coefficients
   to the discrete arrays used by `hfam` and `co`;
2. proofs that these satisfy the 96 inputs above (including the still-open
   70 E consequences and C constants);
3. the final norm/step-size assembly (H1 norm estimates, `E0`, `Δt0`, `κ`,
   final step-size conditions) — `MainAssembly.lean` and
   `MainTheoremScheme.lean` contain pieces of the norm assembly but are not
   connected to H1–H3 either.

## Recommended next moves

1. Attack the `M = 1` degenerate branch for `hKCa,hKW,hKD` (the `M ≥ 2`
   branch is now discharged in `theorem1_endpoint_of_two_le`).
2. Try to eliminate `hD2ne`/`hD2pos`: the `D2 < 0` sign-flip branch is now
   formalized in `theorem1_endpoint_of_two_le_D2_ne_zero` (93 binders) and
   in `theorem1_endpoint_D2_ne_zero` (96 binders), replacing `hD2pos` by
   `hD2ne`; only the `D2 = 0` case remains.
3. Begin the H1–H3 bridge at the level of definitions (sampling of `T,Ca,W`,
   and the exact discrete equations carried by `ExactInteriorData`) rather
   than adding further small hypothesis-reduction wrappers.
