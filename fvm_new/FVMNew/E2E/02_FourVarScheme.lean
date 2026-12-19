import FVMNew.E2E.«01_ModelData»
import FVM.Discrete.SBPRadial

/-!
# E2E 02: four-variable scheme and truncation package

Blueprint module 2.  All definitions here use the fresh binary constitutive laws
of `01_ModelData.lean` and the real Darcy velocity

`uDisc k j = -(Kx_mu * Rv) * dxDiff dx (fun i => Ca k i * T k i) j`.

The radial scheme is the paper's node-centred cylindrical FVM with tangent
surface condition.  The truncation bounds are kept in one explicit structure.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Paper's cylindrical control-volume weight. -/
def e2eRadW (m : MeshSpec) (i : ℕ) : ℝ :=
  if i = 0 then m.dr ^ 2 / 8
  else if i = m.Mr then (m.Rf ^ 2 - (((m.Mr : ℝ) - 1 / 2) * m.dr) ^ 2) / 2
  else (i : ℝ) * m.dr ^ 2

/-- Discrete radial average `C_f,j^k = (2/R_f^2) Σ_i w_{r,i} C'_{f,j,i}^k`. -/
def cfAvg (m : MeshSpec) (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  (2 / m.Rf ^ 2) * ∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * Cfp k j i

/-- Discrete total moisture `W_j^k = Wtilde_j^k + C_f,j^k/rho`. -/
def wtotN (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  W k j + cfAvg m Cfp k j / pm.rho

def epsN (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.eps (W k j)

def cvN (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.Cv (W k j) (cfAvg m Cfp k j)

def keN (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.Ke (W k j) (cfAvg m Cfp k j)

def dwN (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.Dw (W k j)

def Dnode (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.Da * epsN pm W k j / pm.tau

def rhoSN (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.rho * (1 - epsN pm W k j)

def epsFace (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  avg (fun i => epsN pm W k i) j

def cvFace (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  avg (fun i => cvN m pm W Cfp k i) j

def keFace (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  avg (fun i => keN m pm W Cfp k i) j

def dwFace (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  avg (fun i => dwN pm W k i) j

def Dface (pm : PhysModel) (W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  avg (fun i => Dnode pm W k i) j

/-- Real Darcy flux at cell interfaces, computed from `(T^k,Ca^k)`. -/
def uDisc (m : MeshSpec) (pm : PhysModel) (T Ca : ℕ → ℕ → ℝ)
    (k j : ℕ) : ℝ :=
  -(pm.Kx_mu * pm.Rv) *
    dxDiff m.dx (fun i => Ca k i * T k i) j

def Acoef (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  -epsFace pm W k j * uDisc m pm T Ca k j * pm.Cva

def Bcoef (m : MeshSpec) (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ)
    (k j : ℕ) : ℝ :=
  -epsFace pm W k j * uDisc m pm T Ca k j

/-- Node phase-change rate and its two partial derivatives. -/
def gamN (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.GamCE (T k j) (Ca k j) (W k j)

def dTGamN (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.dTGamCE (T k j) (Ca k j) (W k j)

def HGamN (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  pm.HGamCE (T k j) (Ca k j) (W k j)

/-- Full tangent linearization anchored at layer `k`. -/
def gamLin (pm : PhysModel) (T Ca W : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  gamN pm T Ca W k j
    + dTGamN pm T Ca W k j * (T (k + 1) j - T k j)
    + HGamN pm T Ca W k j * (Ca (k + 1) j - Ca k j)

/-- Conservative radial flux at the surface. -/
def qHat (m : MeshSpec) (pm : PhysModel) (Cfp : ℕ → ℕ → ℕ → ℝ)
    (k j : ℕ) : ℝ :=
  (2 / m.Rf ^ 2) *
    (pm.df * (((m.Mr : ℝ) - 1 / 2) * m.dr) *
        radDiff m.dr (Cfp (k + 1) j) (m.Mr - 1)
      + e2eRadW m m.Mr * ((Cfp (k + 1) j m.Mr - Cfp k j m.Mr) / m.dt))

/-- Conservative sorption rate `Γ_{s,j}^{k+1} = (1−ε_j^k) qhat_j^{k+1}`. -/
def gamS (m : MeshSpec) (pm : PhysModel) (W : ℕ → ℕ → ℝ)
    (Cfp : ℕ → ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  (1 - epsN pm W k j) * qHat m pm Cfp k j

/-- The four-variable discrete solution: macro nodal values plus the radial
profile.  `T`, `Ca`, and `W` are indexed by `(k,j)`; `Cfp` by `(k,j,i)`. -/
structure FourVarSolution (m : MeshSpec) (pm : PhysModel) where
  T : ℕ → ℕ → ℝ
  Ca : ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  Cfp : ℕ → ℕ → ℕ → ℝ

/-- A temporary placeholder is intentionally avoided: the actual scheme
equations are stated separately below, so the structure can collect all fields
without duplicating definitions. -/
structure FourVarSchemeEqs (m : MeshSpec) (pm : PhysModel)
    (S : FourVarSolution m pm) : Prop where
  energy_interior : ∀ k j, k < m.N → 1 ≤ j → j ≤ m.M - 1 →
    cvN m pm S.W S.Cfp k j * dtDiff m.dt S.T k j =
      fluxDiv m.dx (fun i => Acoef m pm S.T S.Ca S.W S.Cfp k i) (S.T (k + 1)) j
      - S.T (k + 1) j * divX m.dx
          (fun i => Acoef m pm S.T S.Ca S.W S.Cfp k i) j
      + diffDiv m.dx (fun i => keFace m pm S.W S.Cfp k i) (S.T (k + 1)) j
      + pm.lam (j * m.dx) (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k j + gamS m pm S.W S.Cfp k j)
  vapor_interior : ∀ k j, k < m.N → 1 ≤ j → j ≤ m.M - 1 →
    epsN pm S.W k j * dtDiff m.dt S.Ca k j =
      fluxDiv m.dx (fun i => Bcoef m pm S.T S.Ca S.W k i) (S.Ca (k + 1)) j
      - S.Ca (k + 1) j * divX m.dx
          (fun i => Bcoef m pm S.T S.Ca S.W k i) j
      + diffDiv m.dx (fun i => Dface pm S.W k i) (S.Ca (k + 1)) j
      - divX m.dx (fun i => Dface pm S.W k i) j *
          DeltaX m.dx (S.Ca (k + 1)) j
      - (gamLin pm S.T S.Ca S.W k j + gamS m pm S.W S.Cfp k j)
  free_interior : ∀ k j, k < m.N → 1 ≤ j → j ≤ m.M - 1 →
    rhoSN pm S.W k j * dtDiff m.dt S.W k j =
      diffDiv m.dx (fun i => dwFace pm S.W k i) (S.W (k + 1)) j
      - divX m.dx (fun i => dwFace pm S.W k i) j *
          DeltaX m.dx (S.W (k + 1)) j
      + gamLin pm S.T S.Ca S.W k j
  energy_left : ∀ k, k < m.N →
    cvN m pm S.W S.Cfp k 0 * dtDiff m.dt S.T k 0 =
      Acoef m pm S.T S.Ca S.W S.Cfp k 0 * dxDiff m.dx (S.T (k + 1)) 0
      + (2 / m.dx) * (keFace m pm S.W S.Cfp k 0 * dxDiff m.dx (S.T (k + 1)) 0
          - (S.T (k + 1) 0 - pm.Tin (k + 1)) / pm.Rt0)
      + pm.lam 0 (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k 0 + gamS m pm S.W S.Cfp k 0)
  energy_right : ∀ k, k < m.N →
    cvN m pm S.W S.Cfp k m.M * dtDiff m.dt S.T k m.M =
      Acoef m pm S.T S.Ca S.W S.Cfp k (m.M - 1) *
          dxDiff m.dx (S.T (k + 1)) (m.M - 1)
      + (2 / m.dx) * ((pm.Tenv (k + 1) - S.T (k + 1) m.M) /
            (pm.Rt1 + 1 / pm.ht)
          - keFace m pm S.W S.Cfp k (m.M - 1) *
              dxDiff m.dx (S.T (k + 1)) (m.M - 1))
      + pm.lam (m.M * m.dx) (k * m.dt) *
          (gamLin pm S.T S.Ca S.W k m.M + gamS m pm S.W S.Cfp k m.M)
  vapor_left : ∀ k, k < m.N →
    epsN pm S.W k 0 * dtDiff m.dt S.Ca k 0 =
      Bcoef m pm S.T S.Ca S.W k 0 * dxDiff m.dx (S.Ca (k + 1)) 0
      + (2 / m.dx) * (Dnode pm S.W k 0 * dxDiff m.dx (S.Ca (k + 1)) 0
          - (S.Ca (k + 1) 0 - pm.Cain (k + 1)) / pm.Rd0)
      - (gamLin pm S.T S.Ca S.W k 0 + gamS m pm S.W S.Cfp k 0)
  vapor_right : ∀ k, k < m.N →
    epsN pm S.W k m.M * dtDiff m.dt S.Ca k m.M =
      Bcoef m pm S.T S.Ca S.W k (m.M - 1) *
          dxDiff m.dx (S.Ca (k + 1)) (m.M - 1)
      + (2 / m.dx) * ((pm.Caenv (k + 1) - S.Ca (k + 1) m.M) /
            (pm.Rd1 + 1 / pm.hc)
          - Dnode pm S.W k m.M * dxDiff m.dx (S.Ca (k + 1)) (m.M - 1))
      - (gamLin pm S.T S.Ca S.W k m.M + gamS m pm S.W S.Cfp k m.M)
  free_left : ∀ k, k < m.N →
    rhoSN pm S.W k 0 * dtDiff m.dt S.W k 0 =
      (2 / m.dx) * dwFace pm S.W k 0 * dxDiff m.dx (S.W (k + 1)) 0
      + gamLin pm S.T S.Ca S.W k 0
  free_right : ∀ k, k < m.N →
    rhoSN pm S.W k m.M * dtDiff m.dt S.W k m.M =
      -(2 / m.dx) * dwFace pm S.W k (m.M - 1) *
          dxDiff m.dx (S.W (k + 1)) (m.M - 1)
      + gamLin pm S.T S.Ca S.W k m.M
  radial_center : ∀ k j, k < m.N → j ≤ m.M →
    (S.Cfp (k + 1) j 0 - S.Cfp k j 0) / m.dt =
      radOp0 pm.df m.dr (S.Cfp (k + 1) j)
  radial_interior : ∀ k j i, k < m.N → j ≤ m.M → 1 ≤ i → i ≤ m.Mr - 1 →
    (S.Cfp (k + 1) j i - S.Cfp k j i) / m.dt =
      radLap pm.df m.dr (S.Cfp (k + 1) j) i
  radial_surface : ∀ k j, k < m.N → j ≤ m.M →
    S.Cfp (k + 1) j m.Mr =
      pm.g (S.T k j) (S.Ca k j)
        + pm.alphaCa (S.T k j) (S.Ca k j) * (S.Ca (k + 1) j - S.Ca k j)
        - pm.alphaT (S.T k j) (S.Ca k j) * (S.T (k + 1) j - S.T k j)

/-- Mesh-independent Taylor remainder constants of the new manuscript. -/
structure TruncationBounds where
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  cq : ℝ
  cavg : ℝ
  Cg2 : ℝ
  Cg3 : ℝ
  cmT : ℝ
  cmC : ℝ
  cmW : ℝ
  c1_nonneg : 0 ≤ c1
  c2_nonneg : 0 ≤ c2
  c3_nonneg : 0 ≤ c3
  c4_nonneg : 0 ≤ c4
  cq_nonneg : 0 ≤ cq
  cavg_nonneg : 0 ≤ cavg
  Cg2_nonneg : 0 ≤ Cg2
  Cg3_nonneg : 0 ≤ Cg3
  cmT_nonneg : 0 ≤ cmT
  cmC_nonneg : 0 ≤ cmC
  cmW_nonneg : 0 ≤ cmW

/-- Exact-solution samples and the conservative radial quantities they induce.
The defect fields are defined from the same formulas as the scheme in
`04_ErrorEquations.lean`. -/
structure ExactSolutionData (m : MeshSpec) (pm : PhysModel) where
  Tex : ℕ → ℕ → ℝ
  Caex : ℕ → ℕ → ℝ
  Wex : ℕ → ℕ → ℝ
  Cfex : ℕ → ℕ → ℕ → ℝ
  /-- Continuous radial average `C_f` sampled at the macro nodes. -/
  CfMeanEx : ℕ → ℕ → ℝ
  qsex : ℕ → ℕ → ℝ
  surface : ∀ k j, k ≤ m.N → j ≤ m.M →
    Cfex k j m.Mr = pm.g (Tex k j) (Caex k j)

/-- Initial-layer compatibility of a discrete solution with the exact samples. -/
def InitialMatch (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) : Prop :=
  (∀ j ≤ m.M, S.T 0 j = ex.Tex 0 j ∧ S.Ca 0 j = ex.Caex 0 j
    ∧ S.W 0 j = ex.Wex 0 j)
  ∧ (∀ j ≤ m.M, ∀ i ≤ m.Mr, S.Cfp 0 j i = ex.Cfex 0 j i)

/-- Quadrature-error hypothesis linking the continuous mean to the discrete sample mean. -/
def ExactCfQuad (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (tb : TruncationBounds) : Prop :=
  ∀ k ≤ m.N, ∀ j ≤ m.M,
    |ex.CfMeanEx k j - cfAvg m ex.Cfex k j| ≤ tb.cavg * m.dr ^ 2

end E2E
end FVMNew
