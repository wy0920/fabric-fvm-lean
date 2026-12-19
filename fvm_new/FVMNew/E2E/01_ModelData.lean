import FVM.Discrete.Norms

/-!
# E2E 01: clean model data (blueprint module 1)

This is the new Route-A working copy.  It deliberately defines fresh
four-variable model data and hypotheses instead of importing the legacy
`FVM.H1/H2/H3` wrappers or the archived experiments.

The fields follow `theorem_1_lean_4.md` section 3 module 1:
* real mesh sizes `dx,dt,dr`;
* binary constitutive laws `Cv,Ke : ℝ → ℝ → ℝ` and ternary `GamCE`;
* the real Darcy velocity will be defined in `02_FourVarScheme.lean`;
* `H1H2H3` records ranges, positivity, smoothness, Lipschitz bounds,
  partial-derivative bindings and Taylor remainder bounds on the compact
  model domains.
-/

noncomputable section

namespace FVMNew
namespace E2E

/-- A uniform finite-volume mesh. -/
structure MeshSpec where
  M : ℕ
  Mr : ℕ
  N : ℕ
  L : ℝ
  Rf : ℝ
  Te : ℝ
  hM : 2 ≤ M
  hMr : 2 ≤ Mr
  hN : 1 ≤ N
  hL : 0 < L
  hRf : 0 < Rf
  hTe : 0 < Te

def MeshSpec.dx (m : MeshSpec) : ℝ := m.L / m.M
def MeshSpec.dr (m : MeshSpec) : ℝ := m.Rf / m.Mr
def MeshSpec.dt (m : MeshSpec) : ℝ := m.Te / m.N

/-- Physical parameters and constitutive maps of the four-variable model. -/
structure PhysModel where
  eps0 : ℝ
  rho : ℝ
  rhow : ℝ
  Da : ℝ
  tau : ℝ
  df : ℝ
  Kx_mu : ℝ
  Cva : ℝ
  Rv : ℝ
  Rt0 : ℝ
  Rt1 : ℝ
  ht : ℝ
  Rd0 : ℝ
  Rd1 : ℝ
  hc : ℝ
  lam : ℝ → ℝ → ℝ
  eps : ℝ → ℝ
  Cv : ℝ → ℝ → ℝ
  Ke : ℝ → ℝ → ℝ
  Dw : ℝ → ℝ
  g : ℝ → ℝ → ℝ
  alphaCa : ℝ → ℝ → ℝ
  alphaT : ℝ → ℝ → ℝ
  GamCE : ℝ → ℝ → ℝ → ℝ
  dTGamCE : ℝ → ℝ → ℝ → ℝ
  HGamCE : ℝ → ℝ → ℝ → ℝ
  Tin : ℕ → ℝ
  Tenv : ℕ → ℝ
  Cain : ℕ → ℝ
  Caenv : ℕ → ℝ

namespace MeshSpec

theorem dx_pos (m : MeshSpec) : 0 < m.dx :=
  div_pos m.hL (by
    have hMpos : 0 < m.M := by
      have := m.hM
      omega
    exact_mod_cast hMpos)

theorem dr_pos (m : MeshSpec) : 0 < m.dr :=
  div_pos m.hRf (by
    have hMrpos : 0 < m.Mr := by
      have := m.hMr
      omega
    exact_mod_cast hMrpos)

theorem dt_pos (m : MeshSpec) : 0 < m.dt :=
  div_pos m.hTe (by
    have hNpos : 0 < m.N := by
      have := m.hN
      omega
    exact_mod_cast hNpos)

end MeshSpec

/-- Binary `(Wtilde,Cf)`-domain box and ternary `(T,Ca,Wtilde)` box. -/
def H1H2H3.wBox (m : MeshSpec) (pm : PhysModel) (Tmin Tmax Camin Camax
    Wmin Wmax Cfmin Cfmax : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc Wmin Wmax ×ˢ Set.Icc Cfmin Cfmax

def H1H2H3.tcaBox (Tmin Tmax Camin Camax : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc Tmin Tmax ×ˢ Set.Icc Camin Camax

def H1H2H3.tcwBox (Tmin Tmax Camin Camax Wmin Wmax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc Tmin Tmax ×ˢ (Set.Icc Camin Camax ×ˢ Set.Icc Wmin Wmax)

/-- The integrated assumptions (H1)--(H3) on the paper's compact domains,
with explicit coefficient bounds, Lipschitz constants, derivative bindings
and the tangent remainder bound used by Lemma 3(ii). -/
structure H1H2H3 (m : MeshSpec) (pm : PhysModel) where
  /-- Positivity of the fixed material constants. -/
  rho_pos : 0 < pm.rho
  rhow_pos : 0 < pm.rhow
  eps0_pos : 0 < pm.eps0
  eps0_lt_one : pm.eps0 < 1
  Da_pos : 0 < pm.Da
  tau_pos : 0 < pm.tau
  df_pos : 0 < pm.df
  Kx_mu_pos : 0 < pm.Kx_mu
  Cva_pos : 0 < pm.Cva
  Rv_pos : 0 < pm.Rv
  Rt0_pos : 0 < pm.Rt0
  Rt1_pos : 0 < pm.Rt1
  ht_pos : 0 < pm.ht
  Rd0_pos : 0 < pm.Rd0
  Rd1_pos : 0 < pm.Rd1
  hc_pos : 0 < pm.hc
  /-- (H1) physical ranges. -/
  Tmin : ℝ
  Tmax : ℝ
  Camin : ℝ
  Camax : ℝ
  Wmin : ℝ
  Wmax : ℝ
  Cfmin : ℝ
  Cfmax : ℝ
  Tmin_pos : 0 < Tmin
  Camin_pos : 0 < Camin
  Wmin_pos : 0 < Wmin
  Cfmin_pos : 0 < Cfmin
  Tmin_le : Tmin ≤ Tmax
  Camin_le : Camin ≤ Camax
  Wmin_le : Wmin ≤ Wmax
  Cfmin_le : Cfmin ≤ Cfmax
  Wgap : Wmax < pm.rhow * pm.eps0 / (pm.rho * (1 - pm.eps0))
  /-- (H2) coefficient two-sided bounds. -/
  CvMin : ℝ
  CvMax : ℝ
  KeMin : ℝ
  KeMax : ℝ
  DwMin : ℝ
  DwMax : ℝ
  epsMin : ℝ
  epsMax : ℝ
  CvMin_pos : 0 < CvMin
  KeMin_pos : 0 < KeMin
  DwMin_pos : 0 < DwMin
  epsMin_pos : 0 < epsMin
  CvMin_le : CvMin ≤ CvMax
  KeMin_le : KeMin ≤ KeMax
  DwMin_le : DwMin ≤ DwMax
  epsMin_le : epsMin ≤ epsMax
  Cv_ge : ∀ W Cf, Wmin ≤ W → W ≤ Wmax → Cfmin ≤ Cf → Cf ≤ Cfmax →
    CvMin ≤ pm.Cv W Cf
  Cv_le : ∀ W Cf, Wmin ≤ W → W ≤ Wmax → Cfmin ≤ Cf → Cf ≤ Cfmax →
    pm.Cv W Cf ≤ CvMax
  Ke_ge : ∀ W Cf, Wmin ≤ W → W ≤ Wmax → Cfmin ≤ Cf → Cf ≤ Cfmax →
    KeMin ≤ pm.Ke W Cf
  Ke_le : ∀ W Cf, Wmin ≤ W → W ≤ Wmax → Cfmin ≤ Cf → Cf ≤ Cfmax →
    pm.Ke W Cf ≤ KeMax
  Dw_ge : ∀ W, Wmin ≤ W → W ≤ Wmax → DwMin ≤ pm.Dw W
  Dw_le : ∀ W, Wmin ≤ W → W ≤ Wmax → pm.Dw W ≤ DwMax
  eps_ge : ∀ W, Wmin ≤ W → W ≤ Wmax → epsMin ≤ pm.eps W
  eps_le : ∀ W, Wmin ≤ W → W ≤ Wmax → pm.eps W ≤ epsMax
  /-- Latent heat bounds. -/
  lamMin : ℝ
  lamMax : ℝ
  lamMin_pos : 0 < lamMin
  lamMin_le : lamMin ≤ lamMax
  lam_ge : ∀ x t, 0 ≤ x → x ≤ m.L → 0 ≤ t → t ≤ m.Te →
    lamMin ≤ pm.lam x t
  lam_le : ∀ x t, 0 ≤ x → x ≤ m.L → 0 ≤ t → t ≤ m.Te →
    pm.lam x t ≤ lamMax
  /-- Lipschitz constants on the compact model domains. -/
  CvLip : ℝ
  KeLip : ℝ
  DwLip : ℝ
  epsLip : ℝ
  lamLip : ℝ
  gLip : ℝ
  CvLip_nonneg : 0 ≤ CvLip
  KeLip_nonneg : 0 ≤ KeLip
  DwLip_nonneg : 0 ≤ DwLip
  epsLip_nonneg : 0 ≤ epsLip
  lamLip_nonneg : 0 ≤ lamLip
  gLip_nonneg : 0 ≤ gLip
  Cv_lip : ∀ W1 Cf1 W2 Cf2, Wmin ≤ W1 → W1 ≤ Wmax → Cfmin ≤ Cf1 → Cf1 ≤ Cfmax →
    Wmin ≤ W2 → W2 ≤ Wmax → Cfmin ≤ Cf2 → Cf2 ≤ Cfmax →
      |pm.Cv W1 Cf1 - pm.Cv W2 Cf2| ≤ CvLip * (|W1 - W2| + |Cf1 - Cf2|)
  Ke_lip : ∀ W1 Cf1 W2 Cf2, Wmin ≤ W1 → W1 ≤ Wmax → Cfmin ≤ Cf1 → Cf1 ≤ Cfmax →
    Wmin ≤ W2 → W2 ≤ Wmax → Cfmin ≤ Cf2 → Cf2 ≤ Cfmax →
      |pm.Ke W1 Cf1 - pm.Ke W2 Cf2| ≤ KeLip * (|W1 - W2| + |Cf1 - Cf2|)
  Dw_lip : ∀ W1 W2, Wmin ≤ W1 → W1 ≤ Wmax → Wmin ≤ W2 → W2 ≤ Wmax →
      |pm.Dw W1 - pm.Dw W2| ≤ DwLip * |W1 - W2|
  eps_lip : ∀ W1 W2, Wmin ≤ W1 → W1 ≤ Wmax → Wmin ≤ W2 → W2 ≤ Wmax →
      |pm.eps W1 - pm.eps W2| ≤ epsLip * |W1 - W2|
  lam_lip : ∀ x1 t1 x2 t2, 0 ≤ x1 → x1 ≤ m.L → 0 ≤ x2 → x2 ≤ m.L →
      0 ≤ t1 → t1 ≤ m.Te → 0 ≤ t2 → t2 ≤ m.Te →
      |pm.lam x1 t1 - pm.lam x2 t2| ≤ lamLip * (|x1 - x2| + |t1 - t2|)
  g_lip : ∀ T1 Ca1 T2 Ca2, Tmin ≤ T1 → T1 ≤ Tmax → Camin ≤ Ca1 → Ca1 ≤ Camax →
    Tmin ≤ T2 → T2 ≤ Tmax → Camin ≤ Ca2 → Ca2 ≤ Camax →
      |pm.g T1 Ca1 - pm.g T2 Ca2| ≤ gLip * (|T1 - T2| + |Ca1 - Ca2|)
  /-- Smoothness on the compact domains. -/
  Cv_smooth : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => pm.Cv z.1 z.2)
    (Set.Icc Wmin Wmax ×ˢ Set.Icc Cfmin Cfmax)
  Ke_smooth : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => pm.Ke z.1 z.2)
    (Set.Icc Wmin Wmax ×ˢ Set.Icc Cfmin Cfmax)
  Dw_smooth : ContDiffOn ℝ 2 pm.Dw (Set.Icc Wmin Wmax)
  eps_smooth : ContDiffOn ℝ 2 pm.eps (Set.Icc Wmin Wmax)
  lam_smooth : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => pm.lam z.1 z.2)
    (Set.Icc 0 m.L ×ˢ Set.Icc 0 m.Te)
  g_smooth : ContDiffOn ℝ 3 (fun z : ℝ × ℝ => pm.g z.1 z.2)
    (Set.Icc Tmin Tmax ×ˢ Set.Icc Camin Camax)
  GamCE_smooth : ContDiffOn ℝ 2
    (fun z : ℝ × ℝ × ℝ => pm.GamCE z.1 z.2.1 z.2.2)
    (Set.Icc Tmin Tmax ×ˢ (Set.Icc Camin Camax ×ˢ Set.Icc Wmin Wmax))
  /-- First partial derivatives are bound to the corresponding data maps. -/
  HGamCE_eq : ∀ T Ca W, Tmin ≤ T → T ≤ Tmax → Camin ≤ Ca → Ca ≤ Camax →
      Wmin ≤ W → W ≤ Wmax →
      pm.HGamCE T Ca W = deriv (fun s => pm.GamCE T s W) Ca
  dTGamCE_eq : ∀ T Ca W, Tmin ≤ T → T ≤ Tmax → Camin ≤ Ca → Ca ≤ Camax →
      Wmin ≤ W → W ≤ Wmax →
      pm.dTGamCE T Ca W = deriv (fun s => pm.GamCE s Ca W) T
  alphaCa_eq : ∀ T Ca, Tmin ≤ T → T ≤ Tmax → Camin ≤ Ca → Ca ≤ Camax →
      pm.alphaCa T Ca = deriv (fun s => pm.g T s) Ca
  alphaT_eq : ∀ T Ca, Tmin ≤ T → T ≤ Tmax → Camin ≤ Ca → Ca ≤ Camax →
      pm.alphaT T Ca = - deriv (fun s => pm.g s Ca) T
  /-- Tangent remainder constant for `g` (blueprint module 1 / Lemma 3(ii)). -/
  Cg2 : ℝ
  Cg2_nonneg : 0 ≤ Cg2
  g_tan2 : ∀ T1 Ca1 T2 Ca2, Tmin ≤ T1 → T1 ≤ Tmax → Camin ≤ Ca1 → Ca1 ≤ Camax →
    Tmin ≤ T2 → T2 ≤ Tmax → Camin ≤ Ca2 → Ca2 ≤ Camax →
      |pm.g T1 Ca1 - pm.g T2 Ca2
          - pm.alphaCa T2 Ca2 * (Ca1 - Ca2)
          + pm.alphaT T2 Ca2 * (T1 - T2)|
        ≤ Cg2 * ((T1 - T2) ^ 2 + (Ca1 - Ca2) ^ 2)

end E2E
end FVMNew
