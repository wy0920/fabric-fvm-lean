import FVMNew.E2E.«04_ErrorEquations»

/-! Conditional macroscopic Taylor estimates. Only sampled exact data occur here.
In particular no bound on the time increment of a *numerical* weight times a
defect is part of the consistency hypothesis. The `(dx² + dt)` scale is the
literal sampled macro interface used downstream; the radial average comparison
is a separate hypothesis (`ExactCfQuad`). This structure does not claim that
its bounds are derived from a continuous PDE solution or its radial truncation
errors. -/
noncomputable section
namespace FVMNew.E2E

inductive MacroBoundary where
  | TL | TR | CL | CR | WL | WR

def MacroBoundary.residual (b : MacroBoundary) (m : MeshSpec) (pm : PhysModel)
    (ex : ExactSolutionData m pm) (k : ℕ) : ℝ :=
  m.dx / 2 * (match b with
    | .TL => R1Lex m pm ex k | .TR => R1Rex m pm ex k
    | .CL => R2Lex m pm ex k | .CR => R2Rex m pm ex k
    | .WL => R3Lex m pm ex k | .WR => R3Rex m pm ex k)

def MacroBoundary.coeff (b : MacroBoundary) (tb : TruncationBounds) : ℝ :=
  match b with
  | .TL | .TR => tb.cmT
  | .CL | .CR => tb.cmC
  | .WL | .WR => tb.cmW

/-- Macro interior rates and the six **unweighted**, scaled half-cell rates and
increments. This is an assumption on the exact samples, not a proved Taylor theorem. -/
structure TruncationHyp (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (tb : TruncationBounds) : Prop where
  interiorT : ∀ k < m.N, ∀ j ∈ Finset.Icc 1 (m.M-1),
    |R1ex m pm ex k j| ≤ tb.c1 * (m.dx^2 + m.dt)
  interiorC : ∀ k < m.N, ∀ j ∈ Finset.Icc 1 (m.M-1),
    |R2ex m pm ex k j| ≤ tb.c2 * (m.dx^2 + m.dt)
  interiorW : ∀ k < m.N, ∀ j ∈ Finset.Icc 1 (m.M-1),
    |R3ex m pm ex k j| ≤ tb.c3 * (m.dx^2 + m.dt)
  boundary : ∀ b : MacroBoundary, ∀ k < m.N,
    |b.residual m pm ex k| ≤ b.coeff tb * (m.dx^2 + m.dt)
  boundaryDiff : ∀ b : MacroBoundary, ∀ k, k+1 < m.N →
    |b.residual m pm ex (k+1) - b.residual m pm ex k| ≤ b.coeff tb * m.dt * (m.dx^2 + m.dt)

end FVMNew.E2E
