# Notation: manuscript symbols and their Lean names

All Lean names below live in the `FVM` (base layer) or `FVMNew` namespace.
Modules are under `fvm_new/`.

## 1. Grid and discrete operators (`FVM.Discrete`)

| Manuscript | Lean | Module |
|---|---|---|
| `v_j`, `v_j^k` | `Grid := ℕ → ℝ` (a single time level) | `FVM/Discrete/Grid` |
| `δ_x v_{j+1/2}` | `dxDiff dx v j` | `FVM/Discrete/Grid` |
| `δ_x² v_j` | `dxDiff dx (dxDiff dx v) j` (via `divX`/`diffDiv`) | `FVM/Discrete/Operators` |
| `δ_x-bar v_j` | `divX dx v j` | `FVM/Discrete/Operators` |
| `δ_t v^{k+1/2}` | `dtDiff dt v k j` (takes the whole array `v : ℕ → Grid`) | `FVM/Discrete/Grid` |
| `p-bar_j` | `avg` (arithmetic mean of adjacent nodes) | `FVM/Discrete/Grid` |

## 2. Radial discretization

| Manuscript | Lean | Module |
|---|---|---|
| `w_{r,i}` | `radW Mr dr i` — **not** the same as `wR` | `Section2` |
| `w_i` (trapezoid weight used in norms) | `wR Mr dr i` / `wMac M dx i` | `Notation`, `SobolevDisc` |
| `Σ_i w_{r,i} = R_f²/2` | `radW_sum` | `Section2` |
| `κ_r` | `kappaR` (also `kappaR_eq` for the closed form) | `Kappa` |
| `φ_i` | `phi : Grid` (a parameter, not a definition) | `Monotone2`, `PhiUpper` |
| `β_{r,i}` | `betaR` | `StaticCond` |
| `A_r` | `Ar Mr df dt dr phi` | `StaticCond` |
| `γ_r` | `betaR df dt dr (Mr - 1)` (written out; no separate definition) | `PhiUpper` |

**Scaling warning.** In `Section2` the paper's `w_{r,i}` is represented as
`wR i = 2 · radW i / R_f²`, i.e. `w_{r,i} = Δr · radW i` in the Lean coordinates.
Any identity taken from the paper that displays `Σ w_{r,i} f_i` must be read through this
factor; `SYMBOLS`-level comparisons should always start from `radW_sum`.

## 3. Thermodynamics and condensation

| Manuscript | Lean | Module |
|---|---|---|
| `ε_j` (porosity) | `eps` | `Model` |
| `λ_j` | field `lam` of `DiscCoeffs` | `FVM/Model/CoupledScheme` |
| `α_T`, `α_{C_a}` | `alphaT`, `alphaCa` | `Thermo` |
| `s_{C_a}`, `s_T`, `s_0` | `sC`, `sT`, `s0` | `Model` |
| `q-hat_{η,j}` | `qhat` | `Condensation` |
| `Γ_{ce}`, `∂_T Γ_{ce}`, `H` | fields `Gam`, `dTGam`, `H` of `DiscCoeffs` | `FVM/Model/CoupledScheme` |
| `Γ_{ce}^{k+1}` (unified tangent, final scheme) | `gamCE` | `Model` |
| `Γ_s^{k+1}` | `gamS` | `Model` |

**Name collisions to watch for.**

* `s0` is the *linearization constant* `(1-ε)(κ_r g - β_r)`; the a priori scale of
  Section 4 is called `preS0` (`Apriori.lean`) to keep them apart.
* `phi` (static-condensation weight, Greek `φ`) is unrelated to the contact angle
  `\varphi` of Section 2.
* `eps` is the porosity `ε_j`; the Young parameter of the error estimates is a bound
  variable named `eps` only inside `FVMNew/J*` files, never mixed with the porosity.

## 4. Error functionals and norms

| Manuscript | Lean | Module |
|---|---|---|
| `𝓔_0^k`, `𝓗^k`, `𝓗_mac^k`, `𝓣^{k±1/2}` | `E0`, `Tdiss`, and the per-step families in `J*` files | `ModelAndScheme` |
| `‖v‖²` (weighted `L²`) | `l2sq M dx v` | `SobolevDisc` |
| `‖δ_x v‖²` | `slopeSq M dx v` | `SobolevDisc` |
| `‖v‖_∞` | `‖v‖` in `sobolev_linf` | `SobolevDisc` |
| `E_*`, `c_y`, `κ` | `Estar`, `cY`, `kappaConst` | `MainConst`, `MainAssembly` |

## 5. Constants introduced by the formalization

The Lean statements keep the coefficients explicit rather than folding them into a single
`E_c(ε)` (the manuscript's abbreviation). In particular:

| Lean name | Meaning |
|---|---|
| `Lgap`-style constants inside `J*` files | the paper's `C_{Ji}(ε)` gathered per estimate |
| `CGT_threshold` | the phase-change threshold `C_{Γ,T} Δt <= ε` |
| `CsolV2` | the unique-solvability constant, including `C_Γ` and `max{|∂_T Γ_ce|, H}` |
| `epsLedger` | `ε = min{1/6, c_0/32}` of the `ε`-ledger |
