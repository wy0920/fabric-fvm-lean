import FVMNew.E2E.«09c_J1Closed»
import FVMNew.E2E.«09c_J5TanClosed»

/-! The three mesh restrictions of the paper (TeX 454–456) imply the internal
range, tangent, Gronwall and solvability step restrictions simultaneously.
Taylor bounds in the paper are positive (TeX 366); we distinguish that
convention from Lean real division by zero. -/
noncomputable section
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Literal mesh restriction, including the paper's positive upper-bound
convention on the quadrature Taylor constant. For a zero sharp bound use a
positive upper bound, e.g. `paperPositiveAvg`; do not divide by zero. -/
structure PaperMesh (h : H1H2H3 m pm) (tb : TruncationBounds) (κ dt0 : ℝ) : Prop where
  cavg_pos : 0 < tb.cavg
  dx_le : m.dx ≤ min (m.L/2) (min 1 (κ^(2/3 : ℝ)))
  dt_le : m.dt ≤ min dt0 (κ * m.dx^(1/2 : ℝ))
  dr_sq_le : m.dr^2 ≤ min (m.Rf^2/4) (min (deltaF h/(2*tb.cavg)) (κ * m.dx^(1/2 : ℝ)))

/-- A positive Taylor upper bound, preserving all other constants. -/
def paperPositiveAvg (tb : TruncationBounds) : TruncationBounds :=
  { tb with cavg := max tb.cavg 1, cavg_nonneg := zero_le_one.trans (le_max_right _ _) }

theorem paperPositiveAvg_pos (tb : TruncationBounds) : 0 < (paperPositiveAvg tb).cavg :=
  zero_lt_one.trans_le (le_max_right _ _)

def paperMeshMargin (h : H1H2H3 m pm) : ℝ :=
  min (deltaA m pm h / Real.sqrt (1+1/m.L)) (min 1 (m.Rf * deltaF h / 4))

theorem paperMeshMargin_pos (h : H1H2H3 m pm) : 0 < paperMeshMargin h := by
  unfold paperMeshMargin
  have hL := m.hL
  have hR := m.hRf
  have hd := deltaF_pos h
  exact lt_min (div_pos (deltaA_pos m pm h) (by positivity)) (lt_min zero_lt_one (by positivity))

/-- `1+sqrt E` permits zero initial budget; the tangent cap must be taken
at `ε/2` since this is the budget used in the closed master inequality. -/
def paperKappa (h : H1H2H3 m pm) (E ε : ℝ) :=
  min (1/2 : ℝ) (min (paperMeshMargin h / (3*(1+Real.sqrt E))) (j1KappaCap h (ε/2)))

theorem paperKappa_pos (h : H1H2H3 m pm) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < paperKappa h E ε := by
  unfold paperKappa
  exact lt_min (by norm_num) (lt_min (div_pos (paperMeshMargin_pos h) (by positivity)) (j1KappaCap_pos h (half_pos hε)))

/-- One uniform time cutoff, valid even when the reaction or Gronwall
coefficient vanishes. -/
def paperDt0 (h : H1H2H3 m pm) (ε M0 dtSol : ℝ) :=
  min dtSol (min (ε/(1+j5TanCGamma h)) ((1/4 : ℝ)/(1+|M0|)))

theorem paperDt0_pos (h : H1H2H3 m pm) {ε M0 dtSol : ℝ} (hε : 0 < ε) (hs : 0 < dtSol) :
    0 < paperDt0 h ε M0 dtSol := by
  have hg := j5TanCGamma_nonneg h
  unfold paperDt0
  exact lt_min hs (lt_min (div_pos hε (by positivity)) (by positivity))

/-- No inverse mesh power is needed: multiply `dx^(3/2) ≤ κ` by `sqrt dx`. -/
private theorem dx_squared_le_kappa_sqrt {κ : ℝ} (hκ : 0 ≤ κ) (hdx : m.dx ≤ κ^(2/3 : ℝ)) :
    m.dx^2 ≤ κ*Real.sqrt m.dx := by
  have hh := Real.rpow_le_rpow m.dx_pos.le hdx (by norm_num : 0 ≤ (3/2 : ℝ))
  rw [← Real.rpow_mul hκ, show (2/3:ℝ)*(3/2)=1 by norm_num, Real.rpow_one] at hh
  rw [Real.sqrt_eq_rpow]
  calc
    m.dx^2 = m.dx^(3/2 : ℝ) * m.dx^(1/2 : ℝ) := by
      rw [← Real.rpow_add m.dx_pos, show (3/2:ℝ)+1/2=2 by norm_num, Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg m.dx_pos.le _)

/-- Projectable form of all auxiliary restrictions; none is a hypothesis of
`PaperMesh`. -/
structure PaperMeshConsequences (h : H1H2H3 m pm) (tb : TruncationBounds) (E ε M0 dtSol : ℝ) : Prop where
  apriori : AprioriStepCond m pm h tb E
  dx_lt_one : m.dx < 1
  j1_small : j1TanLag h * m.dx ≤ (ε/2)^2
  j5_small : j5TanCGamma h * m.dt ≤ ε
  gronwall_small : M0 * m.dt ≤ 1/4
  solvability_small : m.dt ≤ dtSol

/-- The printed mesh restriction may use a *positive upper bound* `bt.cavg`
on `tb.cavg`, so this also applies to a sharp zero truncation bound. -/
theorem paperMesh_consequences_of_cavg_le (h : H1H2H3 m pm) (tb bt : TruncationBounds)
    {E ε M0 dtSol : ℝ} (_hE : 0 ≤ E) (hε : 0 < ε) (hcavg : tb.cavg ≤ bt.cavg)
    (H : PaperMesh h bt (paperKappa h E ε) (paperDt0 h ε M0 dtSol)) :
    PaperMeshConsequences h tb E ε M0 dtSol := by
  let κ := paperKappa h E ε
  have hκ : 0 < κ := paperKappa_pos h E hε
  have hhalf : κ ≤ 1/2 := min_le_left _ _
  have hcap : κ ≤ j1KappaCap h (ε/2) := (min_le_right _ _).trans (min_le_right _ _)
  have hmargin : κ ≤ paperMeshMargin h / (3*(1+Real.sqrt E)) := (min_le_right _ _).trans (min_le_left _ _)
  have hx : m.dx ≤ κ^(2/3 : ℝ) := H.dx_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : m.dt ≤ κ*Real.sqrt m.dx := by rw [Real.sqrt_eq_rpow]; exact H.dt_le.trans (min_le_right _ _)
  have hr : m.dr^2 ≤ κ*Real.sqrt m.dx := by rw [Real.sqrt_eq_rpow]; exact H.dr_sq_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqr := H.dr_sq_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht0 := H.dt_le.trans (min_le_left _ _)
  have hγ := j5TanCGamma_nonneg h
  have h5 : m.dt ≤ ε/(1+j5TanCGamma h) := ht0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hM : m.dt ≤ (1/4)/(1+|M0|) := ht0.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨?_,?_⟩, hx.trans_lt (Real.rpow_lt_one hκ.le (by linarith) (by norm_num)),
    j1TanLag_small_of_kappa h hκ.le hcap hx, ?_, ?_, ht0.trans (min_le_left _ _)⟩
  · change Real.sqrt E * (m.dx^2+m.dt+m.dr^2) / Real.sqrt m.dx ≤ paperMeshMargin h
    apply (div_le_iff₀ (Real.sqrt_pos.2 m.dx_pos)).2
    have h1 : m.dx^2 + m.dt + m.dr^2 ≤ (3*κ)*Real.sqrt m.dx := by linarith only [dx_squared_le_kappa_sqrt hκ.le hx, ht, hr]
    have h2 := (le_div_iff₀ (by positivity : 0 < 3*(1+Real.sqrt E))).mp hmargin
    have h3 : Real.sqrt E * (3*κ) ≤ paperMeshMargin h := by nlinarith only [h2,hκ.le]
    calc
      _ ≤ Real.sqrt E * ((3*κ)*Real.sqrt m.dx) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt E * (3*κ))*Real.sqrt m.dx := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  · have hq := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) H.cavg_pos)).mp hqr
    have hb := mul_le_mul_of_nonneg_right hcavg (sq_nonneg m.dr)
    linarith
  · have hh := (le_div_iff₀ (by positivity : 0 < 1+j5TanCGamma h)).mp h5
    linarith only [hh,m.dt_pos]
  · have hh := (le_div_iff₀ (by positivity : 0 < 1+|M0|)).mp hM
    have hb := mul_le_mul_of_nonneg_right (le_abs_self M0) m.dt_pos.le
    linarith only [hh,hb,m.dt_pos]

/-- Direct form with the positive quadrature constant of TeX 366. -/
theorem paperMesh_consequences (h : H1H2H3 m pm) (tb : TruncationBounds)
    {E ε M0 dtSol : ℝ} (hE : 0 ≤ E) (hε : 0 < ε)
    (H : PaperMesh h tb (paperKappa h E ε) (paperDt0 h ε M0 dtSol)) :
    PaperMeshConsequences h tb E ε M0 dtSol :=
  paperMesh_consequences_of_cavg_le h tb tb hE hε le_rfl H

end FVMNew.E2E
