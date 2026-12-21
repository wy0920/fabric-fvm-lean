# E2E audit manifest (JSC261208)

This is a proof inventory, not a claim that the paper's Theorem 1 is proved.

**Conditional end-to-end Theorem 1 assembly.** `12_Theorem1.theorem1_e2e` takes `H1H2H3`, the sampled exact-solution interfaces (`ExactInRanges`, `ExactRegularity`, `ExactCfQuad`, `ExactRadialPDEData`), the explicit macroscopic `TruncationHyp`, and the paper’s three mesh restrictions packed by `PaperMesh` with the positive explicit constants `theorem1E`, `theorem1Kappa`, `theorem1Dt0`. It produces a physical-node four-field solution satisfying initial matching and the actual scheme, proves step uniqueness from the already constructed prefix for every `l<N`, and yields the printed `H¹` bound both in the implementation’s weighted-dissipation form and in the unweighted-radial form `PaperMainH1Bound`, plus the three pointwise `L∞` bounds. Read the propagation lemmas `theorem1_step`, `theorem1_exists_trajectory`, `theorem1_paper_bound`, and `LocalTestedPrefix.actualGronwall`; no bound at a future layer is an input. Full `lake build FVMNew`: 18874 jobs; `Stage0Audit.lean` prints 53 positive declarations, all with exactly `[propext, Classical.choice, Quot.sound]`, and the same three expected unknown identifiers. No `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, or `native_decide` occurs in `FVMNew/E2E`. The caveat is material: the continuum-to-sampled truncation/regularity interfaces are still hypotheses, not derived from a continuous PDE solution, and the wrapper is per sampled exact-data object rather than a formal uniform-in-refinement-family theorem. It therefore does not assert an unconditional formal proof of the paper’s Theorem 1.

**Homogeneous kernel and actual single-step solvability.** `07b_StepSolvability.step_existsUnique` proves existence and uniqueness of a physical-node solution to the actual twelve nonhomogeneous rows, for a frozen prefix layer satisfying the induction error bound. The proof closes the homogeneous seven-term remainder with the explicit Young parameter `homEta h`, proves the uniform time threshold `stepDtSol h reg`, eliminates temperature and vapor nodes through the radial gradient, and then eliminates water through the real free-energy rows. `stepOp_eq_rhs_iff_schemeAt` connects the operator equation to the twelve rows. Full build: 18850 jobs. `Stage0Audit.lean` reports 44 positive declarations depending only on `propext`, `Classical.choice`, and `Quot.sound`, plus the same three expected unknown identifiers. No new independent theorem is asserted here.

**Actual summed master.** `TestedPrefix.masterSummed` discharges `masterRow`'s intermediate J6 premise by `abs_sum_J6_closed`. The conclusion is `MasterSummed` for the actual shifted energy, mass, and dissipation sequences on every shorter prefix. It is not a hypothesis-free solution constructor. Full build: 18830 jobs; 36 standard-only axiom reports, three expected negative checks.

**J6/J7 prefix acceptance.** Audit targets `abs_sum_J6_closed` and `abs_sum_J7_closed` concern the actual signed `J6Master` and six-channel `J7`, respectively. Inspect the history index `k<r` before checking any use of a numerical layer `k+1`. The three squared flux rates are theorems, not premises of the closed J6 bound. In J7 only the unweighted exact half-cell defect sizes and increments come from `TruncationHyp`. The terminal Neumann L² term is explicit; `E0_endpoint_pair_budget` gives an independent zero-initial absorption on the physical space/radius grid. The local four-term and J2-tested prefix lemmas are also active. Full build: 18826 jobs; 35 standard-only axiom reports and three expected unknown identifiers. This does not certify continuous truncation consistency, one-step invertibility, or Theorem 1.

**J4/J5 acceptance:** `abs_J4Master_closed` controls the actual signed master convection/diffusion split using old errors and `j2Lag HmacroNext`, including the last step `k=N-1`. `abs_J5_closed` combines the actual tangent, sampled storage-coefficient difference, and interior defects with `ε/3` budgets. Both closed coefficients are definitions in the active import graph; the only additional J5 time restriction is `j5TanCGamma hyp * dt ≤ ε`. `09c_TruncationHyp` is a conditional interface, not a proof of consistency: the three interior truncation bounds enter J5; its six endpoint sizes and six forward increments concern the unweighted, `dx/2`-scaled residuals. No conclusion for a product with time-varying numerical weights follows by projection. Checked `lake build FVMNew` (18780 jobs) and `Stage0Audit.lean` (24 positive, 3 negative). J6/J7 closed prefixes, one-step solvability, and Theorem 1 are not claimed here.

**J2 acceptance (after master assembly):** `09b_J2FrozenStep` bounds the original `J2` with weights frozen at the tested row. `09b_J2WeightShift` bounds the signed change of all three volume and four Robin weights. `09o_CleanJ2VolYoungCombine` exports the actual Young coefficient rather than merely an existential witness. `09b_EstJ2_Closed.J2_closed_step` and `sum_J2_closed` (declarations in namespace `FVMNew.E2E`) derive the time-changing step and the tested prefix through `r<N` under `IndHyp ... r`, not `r+1`. `J2ShiftCH` assigns half the dissipation budget to volume and one eighth to each endpoint. No data for a numerical layer outside the induction hypothesis, additive `C*dx`, or new consistency premise is used. The last new energy occurs as a quantity to estimate, not a premise. Full build: 18762 jobs; 17 standard-only axiom checks; three legacy negative checks unchanged. The remaining terms, solvability and Theorem 1 still require separate proofs.

**Current acceptance:** `08b_MasterAssembly` proves `storage_raw_eq_master_terms` and `master_tested_ineq`. The former is an algebraic identity of the sampled stencils; the latter assumes `H1H2H3`, `FourVarSchemeEqs` and `k < N`, not a bound on a future error, truncation rates, or a sign for `J1gam`. The face average uses both endpoint half-cells, the vapor node-minus-face corrections have opposite endpoint signs, and the six boundary defects occur exactly once in `J7`. The sampled sorption rate in `J1gam` is not asserted to equal the continuous rate. Full build: 18756 jobs. `Stage0Audit.lean`: ten declarations print only the three standard axioms; the three legacy names still fail to resolve as expected. The following notes record earlier milestones.

Stage 0 build check (2026-12-20): `lake build FVMNew` succeeds with 18732 jobs;
the retained representative theorems have only `[propext, Classical.choice,
Quot.sound]` axioms; `Stage0Audit.lean` explicitly confirms the removed
boundary-data and summed-J2 endpoints are no longer available in the active
module graph. After the Stage 1 start it contains 33 Lean files.

Stage 1 was started with `08b_MasterAssembly.lean`: E2E definitions for the
previously missing `J1` and `J5` are now present in `Jsum7`, together with the
explicit target `MasterInequalityTarget`. These are interface definitions only;
no master inequality proof is present. The exact side of `J1gam` is the sampled
`gamS m pm ex.Wex ex.Cfex`, not yet identified with a separately declared
continuous paper `Γ_s(t)`. The J5 tangent error follows `eq:Gce_err_def`
(exact-sample linearization residual, not a difference of two numerical
linearizations). Because the retained `DeltaAcoef`/`DeltaDface` definitions use
the opposite numerical-minus-exact convention, the master sum uses
`J4Master = -J4` and `J6Master = -J6`; the old `09c` local identities are
unchanged.

The first proved assembly identities are now in the same file:
`weighted_energy_interior_eq`, `weighted_vapor_interior_eq`, and
`weighted_water_interior_eq` are weighted sums of the three interior error
equations. Six further boundary identities (`weighted_energy_left_eq`,
`weighted_energy_right_eq`, `weighted_vapor_left_eq`, `weighted_vapor_right_eq`,
`weighted_water_left_eq`, `weighted_water_right_eq`) cover the endpoint error
equations. These nine identities do not yet include the radial equations or
SBP rearrangement; the radial master terms are instead covered separately by
`radial_master_terms_le_J1`. The actual `masterLHS ≤ Jsum7` theorem is still
unproved.
`storageInterior`, `storageBoundary`, and
`storageLhs_eq_interior_add_boundary` split the trapezoidal storage exactly into
its interior `Icc 1 (M-1)` sum and the two half-cell endpoint contributions.
`storageInteriorRaw`, `storageBoundaryRaw`, `storage_raw_eq`, and
`storageLhs_eq_raw` aggregate all nine weighted error equations into one exact
identity for `storageLhs`. No SBP conversion to `J1`–`J7` or master inequality
has been proved yet. Separately, `radial_master_terms_le_J1` (proved from
`lemma3_radial_dt_eng` using `range_weighted_combination`) bounds the two
radial terms of `masterLHS` by `J1flux + J1rad`.

`endpoint_weight_retain` is the corrected endpoint Young kernel: it keeps one
factor `e ^ 2` instead of replacing both endpoint errors by `deltaA*sqrt(dx)`.
`muTTimeA0`, `muTTimeAT`, `muTTimeAW`, and `bndWeight_T0_rate_le` instantiate it
for the actual left temperature `muTTimeBound` term, obtaining
`eta*Tdiss + C*errT^2` with no `C*dx` remainder. The trace-smallness premise is
explicit and not yet derived without a future-layer hypothesis. The actual
right temperature and left/right vapor endpoint estimates are
`bndWeight_TM_rate_le`, `bndWeight_C0_rate_le`, and `bndWeight_CM_rate_le`.
`bndWeightDiffBound_div_dt_le` sums the four actual endpoint terms without a
`C*dx` remainder. `HmacroNext_volume_nonneg`, `HmacroNext_ge_robin_all`,
`muT_nonneg_of_expanded`, `muC_nonneg_of_expanded`, and
`HmacroNext_ge_robin_T0/TM/C0/CM` prove nonnegativity and individual Robin
domination. Finally `endpoint_coeff_absorb`, `bndWeightEnergyCoeff`, and
`bndWeightDiffBound_div_dt_le_energy` absorb all four retained endpoint
squares into one explicit coefficient, giving
`bndWeightDiffBound / dt ≤ 4η*Tdiss + C_H*HmacroNext`. The four trace-smallness
hypotheses remain explicit and are not yet derived without a future-layer
premise. `bndWeightDiffBound_div_dt_le_energy_of_hmain` replaces those four
individual hypotheses by `MainH1Bound ... (k+1)` via `apriori_Linf_all`; this
is only a packaging corollary and explicitly retains the future-layer premise.
`bndWeightEnergyCoeff_nonneg` and `bndWeightDiffBound_nonneg` record the
nonnegativity needed when this boundary estimate is used in the induction.
The no-future-layer endpoint-smallness step is still open.
`DeltaAcoefPaper`, `DeltaBcoefPaper`, `DeltaDfacePaper`,
`DeltaDwFacePaper`, and `J4MasterDirect` give the paper-sign `J4` in terms of
`Delta = exact - numerical`; `J4Master_eq_direct` proves the corrected sign
identity, using `divX_neg_fun` and sum-negation.
`DeltaKeFacePaper`, `LxDiff_neg_fun`, `J6MasterDirect`, and
`J6Master_eq_direct` give the corresponding paper-sign `J6` identity. Thus both
`J4Master` and `J6Master` match the paper's sign convention; raw-to-`J`
SBP rearrangement is still absent.
`Jsum7Paper` is the same seven-term sum written entirely with the paper-sign
`J4MasterDirect`/`J6MasterDirect`; `Jsum7_eq_paper` proves it equals `Jsum7`.
`range_weighted_combination` splits a weighted finite sum into three weighted
sums. It is applied in `radial_master_terms_le_J1`, which proves the radial
master-term aggregation from `lemma3_radial_dt_eng` with `J1rad` written as the
`range m.Mr` residual sum.
`R4exInt_zero` and `J1rad_eq_center_form` verify that this `range m.Mr` form is
exactly the former centre term plus `Icc 1 (m.Mr-1)` interior sum, so the
redefinition did not lose the centre residual.
`masterLHS_add_J1gam_le_storage_raw_add_J1` rewrites the same master-left
reduction as `masterLHS + J1gam ≤ storageInteriorRaw + storageBoundaryRaw + J1`,
using `J1_eq_components`, so the phase-change surface part is isolated for a
future quantitative estimate.
`masterLHS_eq_storage_raw_add_radial` states the exact (not inequality)
expansion of `masterLHS` into the two raw storage aggregates plus the two
radial terms, providing the lossless starting point for the still-missing
term-by-term SBP rearrangement.
`masterLHS_le_storage_raw_add_J1_sub_J1gam` puts the same reduction in the
form with `J1 - J1gam` on the right, and
`masterLHS_le_storage_raw_add_J1_of_J1gam_nonneg` additionally assumes
`0 ≤ J1gam`. Neither proves nonnegativity of `J1gam`; the sampled `J1`
estimate below does not require that sign assumption.
`gamSErr_decomp` separates the sampled sorption error into the numerical
solid fraction times `qEta` and a porosity difference times exact-sample
`qHat`. `J1_surface_cancel` and `J1_eq_radial_add_surface_remainders` combine
`J1flux` and `J1gam`: their tangent contributions cancel, leaving `qEta*Rtan`
and a porosity defect times the macro time-difference test. This does not
require a future-layer apriori estimate or a radial trace inverse bound.
`abs_sorptionPorosityDefect_le` controls the defect by
`epsLip*Q/(1−eps0) * |errW^k|` given `|qHat(ex.Cfex)|≤Q`;
`abs_qHat_exact_le` supplies `ECradt` plus the absolute weighted radial
residual as such a bound.
`abs_J1rad_add_tangent_le` absorbs `J1rad + dx·Σ trapW·qEta·Rtan` into the
radial part of current `Tdiss` with coefficient `2ε`, the actual normalized
radial residual square `j1RadResidualSq`, and `(1/(2ε))‖Rtan‖²`.
`normL2Sq_Rtan_zero_le` bounds this last squared norm by `O(dt²)` at the
matched initial layer. `normL2Sq_Rtan_pos_le` bounds it by `O(dt²)`, current
macro error squares and the **previous** macro time-difference squares with
an `O(dx)` coefficient. None of these bounds uses a future-layer numerical
estimate or a negative power of the grid spacing.
`abs_J1porosity_le` absorbs the separate porosity term into the current macro
dissipation and the current water error squared. `abs_J1_le_tdiss` combines
both estimates for all of sampled `J1`. Given the actual pointwise bound
`|R4exInt| ≤ c4·(dr²+dt)` (including the centre),
`abs_J1_le_of_radial_consistency` gives the squared radial remainder at that
order and uses `ECradt+c4·(Rf²+Te)` for the exact sampled flux coefficient.
`TruncationBounds` itself supplies only constants. In `06b_RadialConsistency`,
`abs_R4exInt_le_of_radialPDE` proves the actual sampled truncation estimate
with `c4 = Mt2/2 + |df|·Mr4/4` from `ExactRadialPDEData`. This interface
ties the samples to smooth continuous slices, bounds the second time and
fourth radial derivatives on the physical intervals, and states the radial
PDE and vanishing first and third derivatives at the axis. In the interior,
`|∂ᵣ³Cf(r)| ≤ Mr4·r` cancels the near-axis radius denominator without a
loss of spatial order. `abs_J1_le_of_radialPDE` uses the resulting truncation
bound without assuming it separately. Under `ExactRadialSurfaceData`, which
states the PDE and continuous derivative bounds at the surface,
`abs_qHat_sub_surfaceFlux_le` proves an `O(dr²+dt)` bound for the difference
between the actual conservative `qHat` on exact samples and the continuous
normalized surface flux at `t_(k+1)`. The surface PDE cancels the first-order
spatial term against the storage in the outer half-cell.
`abs_gamS_sub_surfaceSorption_le` includes the additional `O(dt)` cost of
freezing exact porosity at `t_k`. These estimates do not identify the
unconstrained field `ExactSolutionData.qsex` with the continuous flux.
`abs_macroDefect_sub_surfaceSorption_le` isolates that source error in the
actual temperature and vapor residuals at interior nodes and both boundary
half-cells, without a `1/dx` factor. The temperature perturbation has the
negative source sign and carries the old-time latent heat; the vapor
perturbation has the positive source sign. `abs_macroDefect_le_of_surfaceSorption`
adds the source error to bounds for the residuals with the continuous source.
In the manuscript (`eq:Gs_err_split`), that same source error is kept in the
explicit sorption term. When using the raw Lean defects it is instead part of
the defects; it must not be counted in both places. Replacing only sorption
does not yet give the paper's `\hat R_m`: `eq:wucha_R1` uses exact interface
coefficients, while the Lean residuals here still use coefficients obtained
from exact grid samples by the scheme.
`06c_RadialProfile` constructs both radial data interfaces from one sampled
continuous profile. `equation_closed` extends the positive-time,
interior-radius PDE (`eq:fiber_diffusion`) to the initial time, axis and
surface. At the axis `continuous_radialPDEOp` removes the singularity using
the Neumann condition and the continuous divided difference of `∂ᵣCf′`.
`toPDEData` and `toSurfaceData` take derivative bounds by compactness on the
fixed physical box, not over a finite mesh, and `surfaceFlux_toPDEData`
identifies the normalized derivative in `eq:gamma_s`. This adapter still
requires the slice extensions used by the Taylor lemmas and joint continuity
of the listed derivatives. It does not build the full exact PDE solution or
identify the free `qsex` samples. The remaining macro bounds and the boundary
time-difference estimates are still open.
`06d_HalfCellTaylor` proves two ingredients for `eq:wucha_bdry_dt`: the
inward spatial slope has remainder bounded by `M·dx²/6` after its linear
and quadratic Taylor terms, with time increment bounded by
`M_t·dx²·dt/6` under the corresponding mixed-derivative bound. The
old-time storage Taylor defect is `O(dt)` and has a genuine `O(dt²)`
adjacent-step increment under a third time derivative bound. The module
identifies the spatial term in both actual scaled free-water boundary
residuals, including the sign on the right. `06e_WaterBoundary` uses the
sampled old-layer free-water PDE to cancel the leading terms exactly. Its
two Taylor rates are obtained from continuous derivative bounds without a
finite-prefix extremum. The pointwise and adjacent-step bounds for both
actual free-water half-cell residuals follow conditionally with one explicit
coefficient multiplying `dx²+dt` and `dt·(dx²+dt)`, respectively.
`06f_WaterBoundaryRates` supplies the actual face and mismatch rates from
the coefficient profile `Dw(W(t,x))` on the fixed physical box. Applying
the spatial mean-value bound to its time derivative gives the mixed
`O(dx·dt)` increment and avoids a mesh-dependent maximum. The module also
supplies both `W_xx` rates by applying the time mean-value estimate to the
difference function, requiring exact samples only through `r+1 ≤ N`.
Compactness gives a coefficient bound before a mesh is specified, subject
to joint continuity and the stated partial-derivative identities.
`06g_WaterBoundaryContinuous` samples the actual storage coefficient and the
two old-time phase-change sensitivities and pairs the latter with the exact
temperature and vapor increments. Together with the continuous Taylor data
this proves the conditional rates for both actual water boundary channels
without any discrete defect bounds as inputs. `06h_WaterBoundaryPDE` extends
the continuous non-divergence free-water equation from the open rectangle
to the closed rectangle, and constructs the sampled PDE/Neumann interface
on either side from global macro sampling. This uses an explicit constitutive
binding `Dw(W)=ρ(1-ε(W))d_l(W)` on the attained range, not identification
with the arithmetic face average. `06i_WaterConstitutive` formalizes the
affine porosity and wet capillary laws (with prefactor `K`), proves the
resulting diffusivity is `C²` on the positive water range, and uses the
chain/product rules and compactness to obtain the actual diffusivity and
storage rates. Local constitutive agreement on an open wet neighborhood
and continuous space/time first and mixed partials of `W` are explicit
inputs. The instantiated physical model must still supply that agreement.
`06j_WaterProfileBounds` constructs the Taylor, curvature and exact
temperature/vapor increment constants from slice regularity and joint
continuity on the physical rectangle. Its assembly theorem gives one
constant for both actual water boundary channels and every admissible
prefix, without assuming any discrete defect or derivative magnitude
bounds. `06k_PhaseSensitivity` derives both phase-change sensitivity
bounds from the material `GamCE_smooth` and partial-derivative bindings:
the positive H2 margin puts the exact continuous state range in the open
expanded box, where the sensitivities are coordinate evaluations of the
Fréchet derivative. The chain rule and compactness give the two uniform
trace bounds for the actual sensitivity maps, and the assembly now uses
these bounds internally. The exact continuous range, slice extensions,
mixed partial identities and the wet constitutive agreement remain
explicit inputs. `06l_RobinHalfCell` identifies the four actual heat and
vapor half-cell residuals and cancels their new-layer Robin transfers.
The heat face-average coefficient is corrected by the signed half-step
conductivity derivative, paired with the divergence-form `Kₑₓ Tₓ` term;
vapor uses nodal diffusion and needs no such correction. The conditional
rate theorem reduces the four unweighted residual rates to bounds on the
corrected bulk and coefficient terms and the Taylor defect. These inputs
still need to be derived from the PDE and constitutive laws (including
the discrete sorption and transport terms); no numerical weight rate or
construction of `BoundarySBPData` is supplied.
`masterLHS_le_storage_raw_add_J1flux_rad` composes that radial bound with
`masterLHS_eq` and `storageLhs_eq_raw`, giving
`masterLHS ≤ storageInteriorRaw + storageBoundaryRaw + (J1flux + J1rad)`.
This is only the exact master-left reduction; it does not yet rearrange those
raw blocks into all of `J1`–`J7`.

## Stage 0: remove invalid routes from the active proof graph

- Retired the branches `09f`–`09h`, `09p`–`09ac`, and `09ag`–`09ak`. Their previously compiled inequalities are not convergence estimates: the boundary and diffusivity wrappers introduced error-independent terms of order `dx`, finite sums of chosen coefficients did not give mesh-independent bounds, and the unweighted `J4conv` correlation lost a spatial weight.
- In particular the finite-prefix coefficient `SA/ρ + SD/(dt·ρ)` is not equivalent to a pointwise uniform truncation estimate. Even a single channel with `a k = ρ > 0` satisfies the pointwise bounds with constant one but contributes `r+1` to the ratio.
- Replaced the imports of `09_EstimateJ1_J5` and `10_EstimateJ6_J7` with `08a_SBPAndEnergy`. It retains required coefficient and energy facts, discrete SBP and decomposition identities, including `J6vol_sbp`; it does not assert a master estimate. The two legacy E2E files were removed, not renamed into the active graph.
- Retained `abs_J3_clean` and `abs_J3_clean_eps` (current-layer apriori input, no inverse grid powers in the absorbed statement), J2 weight and correction estimates, the volume-rate ingredients in `09i`–`09o`, and the analytic `DwC2Local` construction in `09ad`–`09af`. The standalone volume estimate `volWeightGradRate_young` is an ingredient, not a full inductive J2 estimate: its current signature needs `MainH1Bound ... (k+1)` for the term indexed by `k`, so its integration must check alignment with the master step and the available hypotheses.
- Retained the `09d` channel and six-channel J7 time-SBP kernels. The latter still takes its existing explicit coefficient hypotheses; neither the O(dx) endpoint replacement nor a finite-prefix construction of the coefficient package remains active.
- The existing `09c` local `J4diff` bounds with an error majorant `d0` are not final convergence estimates. The next estimate must work with the pointwise `errW` term, not feed the majorant into a new summed remainder.

## Acceptance gates following the reset

1. **Done for the sampled equations:** the signed `J4Master`/`J6Master` assembly in `08b` proves the seven-term inequality. **Next:** close J2 with explicit single-step and summed coefficients; in the telescope use weight comparisons only across already controlled layers and keep the last energy on the left.
2. Declare the paper-aligned truncation hypotheses with explicit, mesh-independent coefficients, including the half-cell boundary increments.
3. Complete the estimates with explicit grid-independent constants, no error-independent O(dx) or O(1) remainder, and no future-layer apriori premise. Keep the signed discrete product rule for J4 convection and retain the actual water error in J4 diffusion. Keep the Robin and Neumann endpoint errors in the J7 energy estimates. J1/J5 and J6 still need quantitative estimates.
4. Prove E2E single-step uniform solvability, then assemble absorption, coercivity, Gronwall, and global induction. There is no completed E2E Theorem 1.

`E2E_STATUS.md` keeps the earlier proof log for historical reference; its pre-reset entries are not the current proof graph.
