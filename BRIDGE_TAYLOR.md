# Taylor consistency bridge (rounds 89–128)

This note indexes the Taylor-consistency results built in
`FVMNew/BridgeTaylor.lean`, `FVMNew/BridgeTaylor2.lean` and
`FVMNew/BridgeOperators.lean`.

## 1. Time difference

* `abs_dtDiff_sub_deriv_le`: on the table `(k,j) ↦ ψ(t + k*dt)`,
  `|dtDiff dt (…) 0 0 − ψ'(t)| ≤ Mtt*dt/2` (requires `ContDiffAt ℝ 1`,
  `ContDiffOn ℝ 2` on `uIcc t (t+dt)`, and `|ψ''|≤Mtt`).
* `abs_dtDiff_at_sub_deriv_le`: same bound at an arbitrary layer `k`
  for the table `m ↦ ψ(m*dt)` with `t = k*dt`.

## 2. One-sided space differences

* `abs_dxDiff_sub_deriv_le`: with a one-step expansion
  `ψ(x+dx)=ψ x+dx*ψ'(x)+R`, `|R|≤M2*dx²/2`, gives
  `|dxDiff dx (i↦ψ(i*dx)) j − ψ'(j*dx)| ≤ M2*dx/2`.
* `abs_dxDiff_sample_pred_sub_deriv_le`, `abs_dxDiff_sample_pred_le`:
  the same at index `j−1` (`dxDiff(j−1) = divX j`), used for coefficient
  variation terms.
* `abs_dxDiff_sample_zero_sub_deriv_le`, `abs_dxDiff_sample_zero_le`:
  boundary (`j=0`) one-sided difference Taylor bounds `M2*dx/2` and
  `|φ'(0)|+M2*dx/2`.
* `abs_boundary_diffusion_flux_zero_sub_deriv_le`,
  `abs_boundary_diffusion_flux_pred_sub_deriv_le`: the boundary diffusion
  term `(2/dx)*D0*dxDiff` approximates `(2/dx)*D0*φ'` with error
  `|D0|*M2`.
* `abs_boundary_convection_diffusion_zero_sub_deriv_le`: boundary
  convection+diffusion combination `a*dxDiff + (2/dx)*D0*dxDiff` has
  error `|a|*M2*dx/2 + |D0|*M2`.
* `abs_boundary_convection_diffusion_pred_sub_deriv_le`: the right-boundary
  `dxDiff (j-1)` version with the same bound.
* `abs_boundary_robin_zero_sub_deriv_le`, `abs_boundary_robin_pred_sub_deriv_le`:
  boundary convection-diffusion including the Robin algebraic terms from
  `hTb0/hTbM` and `hCab0/hCabM`, with the same Taylor error.
* `abs_boundary_diffusion_flux_pred_neg_sub_deriv_le`: the negative right-
  boundary diffusion sign in `hWbM`.
* `abs_boundary_T_zero_residual_le`: left-boundary time-difference plus
  convection-diffusion-Robin residual prototype (excluding the algebraic
  coupling/source terms).
* `abs_boundary_T_pred_residual_le`: the right-boundary `dxDiff (j-1)`
  version of the same time-space prototype.
* `abs_boundary_W_zero_residual_le`, `abs_boundary_W_pred_residual_le`:
  W-equation boundary time-space prototypes (time difference plus boundary
  diffusion flux for `hWb0`/`hWbM`).

## 3. Second-order central difference

* `diffDiv_const`: for `j≥1`,
  `diffDiv dx (fun _=>K) v j = K*(v(j+1)−2v(j)+v(j−1))/dx²`.
* `abs_centralSecondDiff_sub_iteratedDeriv_two_le`: for `C³` `φ` with
  `|φ'''|≤M3`,
  `|centralSecondDiff − φ''| ≤ M3*dx/3` (two applications of
  `taylorN_bound (n:=2)`).
* `abs_diffDiv_one_sample_second_deriv_le` / `abs_diffDiv_const_sub_second_le`:
  the `diffDiv` sampled-grid forms.
* `abs_centralDiff_sub_deriv_le`, `abs_DeltaX_sample_sub_deriv_le`:
  symmetric difference quotient / `DeltaX` first-derivative bound
  `M3*dx²/6`.

## 4. Variable-coefficient decompositions

* `diffDiv_variable_eq`:
  `diffDiv dx K v j = K_j*(v(j+1)−2v_j+v(j−1))/dx²
  + (K_j−K_{j−1})*(v_j−v_{j−1})/dx²`.
* `fluxDiv_variable_eq`:
  `fluxDiv dx K v j = K_j*DeltaX v j + (K_j−K_{j−1})*avg v(j−1)/dx`.
* `fluxDiv_eq_divX_avg`, `fluxDiv_divX_mul_eq`, `divX_mul_eq`,
  `divX_avg_eq_DeltaX`, `divX_eq_dxDiff_pred`: algebraic product and
  average/`divX`/`DeltaX` identities.

## 5. Residual bounds

* `abs_diffDiv_variable_sub_const_second_le` (no coefficient Lipschitz):
  `|diffDiv − K_j φ''| ≤ |K_j|*M3*dx/3 + |(K_j−K_{j−1})(φ_j−φ_{j−1})|/dx²`.
* `abs_diffDiv_variable_sub_const_second_le_of_bounds` / `…_of_smooth`:
  quantified / smoothed versions with `LK*dx` and `G*dx` bounds.
* `abs_fluxDiv_variable_sub_const_deriv_le` / `…_pointwise` / `…_centered` /
  `…_divX`: variable-flux residual against `K_j φ'`.
* `abs_divX_sample_le`, `abs_fluxDiv_variable_sample_sub_const_deriv_le`,
  `abs_diffDiv_variable_sample_sub_const_second_le`: sampled smooth
  coefficients `κ,δ` with `κ',δ'` written explicitly.
* `abs_spatial_variable_sample_operator_sub_le`: combined continuous-
  coefficient advection+diffusion spatial residual.
* `abs_time_plus_spatial_variable_sample_residual_le` (layer 0) and
  `abs_time_plus_spatial_variable_sample_residual_at_le` (arbitrary
  `(k,j)`): combined time-space semidiscrete residual prototype bounding
  `dtDiff + fluxDiv + diffDiv` against
  `ψ' + κ φ' + δ φ''`.

## Boundary of current results

These are generic sampled-operator consistency bounds.  They are **not yet
instantiated** to `FVMNew.ExactInteriorData`'s residuals
`R1,R2,R3` nor to the hypotheses `hR1b,hR2b,hR3b,hD2b` of the conditional
endpoint; nonlinear `γ`/boundary terms and the continuous-solution bridge
remain open.  See `BRIDGE_TODO.md`.
