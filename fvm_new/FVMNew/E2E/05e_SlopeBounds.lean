import FVMNew.E2E.«05d_MuT»

/-!
# E2E 05e: final `apriori_slope_bounds` conjunction

All coefficient and difference-quotient bounds obtained in 05c–05d are packaged
with one explicit geometric/model constant `slopeEc`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem node_x_succ_le (m : MeshSpec) {j : ℕ} (hj : j < m.M) :
    (((j + 1 : ℕ) : ℝ) * m.dx) ≤ m.L := by
  have hMpos : (0 : ℝ) < (m.M : ℝ) := by
    exact_mod_cast (by have := m.hM; omega : 0 < m.M)
  unfold MeshSpec.dx
  field_simp [ne_of_gt hMpos]
  have hcast : (((j + 1 : ℕ) : ℝ)) ≤ (m.M : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hj
  have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt m.hL)
  nlinarith [hmul]

theorem node_t_le (m : MeshSpec) {k : ℕ} (hk : k ≤ m.N) :
    (k : ℝ) * m.dt ≤ m.Te := by
  have hNpos : (0 : ℝ) < (m.N : ℝ) := by
    exact_mod_cast (by have := m.hN; omega : 0 < m.N)
  unfold MeshSpec.dt
  field_simp [ne_of_gt hNpos]
  have hcast : (k : ℝ) ≤ (m.N : ℝ) := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hcast (le_of_lt m.hTe), m.hTe]

/-- The backward divergence of a face average is the average of the two
adjacent forward difference quotients. -/
theorem divX_face_eq (S : FourVarSolution m pm) {k j : ℕ} (hj : 1 ≤ j)
    (f g : Grid) (hf : ∀ i, g i = avg f i) :
    divX m.dx g j
      = (dxDiff m.dx f j + dxDiff m.dx f (j - 1)) / 2 := by
  unfold divX dxDiff
  have hjsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [hf j, hf (j - 1)]
  unfold avg
  rw [hjsub]
  field_simp [ne_of_gt m.dx_pos]
  ring

/-- One explicit a-priori constant dominating all bounds in
`apriori_slope_bounds`. -/
def slopeEc (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex) : ℝ :=
  let D0 : ℝ := 1 - pm.eps0
  let U : ℝ := pm.Kx_mu * pm.Rv *
    ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
      + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1))
  let Bm : ℝ := hyp.epsMax * U
  let Am : ℝ := pm.Cva * Bm
  let muCd : ℝ := hyp.Cg3 * ((reg.ET + 1) + (reg.ECa + 1)) / D0
    + hyp.alphaCaMax * hyp.epsLip * (reg.EW + 1) / D0 ^ 2
  let muTd : ℝ := hyp.Cg3 * ((reg.ET + 1) + (reg.ECa + 1)) / (hyp.lamMin * D0)
    + hyp.alphaTMax * (hyp.lamLip + hyp.lamMax * hyp.epsLip * (reg.EW + 1))
      / (hyp.lamMin * D0) ^ 2
  let Dd : ℝ := pm.Da / pm.tau * hyp.epsLip * (reg.EW + 1)
  let Dwd : ℝ := hyp.DwLip * (reg.EW + 1)
  1 + |U| + |Am| + |Bm| + |muCd| + |muTd| + |Dd| + |Dwd| + |Dd| + |Dwd|

theorem slopeEc_nonneg (m : MeshSpec) (pm : PhysModel) (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (reg : ExactRegularity m pm ex) :
    0 ≤ slopeEc m pm hyp ex reg := by
  unfold slopeEc
  positivity


/-- **Lemma 2(4), `apriori_slope_bounds`.** All nine mesh-dependent
coefficient/difference-quotient quantities are bounded by `slopeEc`. -/
theorem apriori_slope_bounds (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {E0 : ℝ} {k : ℕ} (hE0 : 0 ≤ E0) (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdx1 : m.dx ≤ 1)
    (hk : k ≤ m.N) :
    ∀ j < m.M,
      |uDisc m pm S.T S.Ca k j| ≤ slopeEc m pm hyp ex reg
      ∧ |Acoef m pm S.T S.Ca S.W S.Cfp k j| ≤ slopeEc m pm hyp ex reg
      ∧ |Bcoef m pm S.T S.Ca S.W k j| ≤ slopeEc m pm hyp ex reg
      ∧ |dxDiff m.dx (fun i => muT m pm S k i) j| ≤ slopeEc m pm hyp ex reg
      ∧ |dxDiff m.dx (fun i => muC m pm S k i) j| ≤ slopeEc m pm hyp ex reg
      ∧ |dxDiff m.dx (fun i => Dnode pm S.W k i) j| ≤ slopeEc m pm hyp ex reg
      ∧ |dxDiff m.dx (fun i => dwN pm S.W k i) j| ≤ slopeEc m pm hyp ex reg
      ∧ |divX m.dx (fun i => Dface pm S.W k i) j| ≤ slopeEc m pm hyp ex reg
      ∧ |divX m.dx (fun i => dwFace pm S.W k i) j| ≤ slopeEc m pm hyp ex reg := by
  intro j hj
  let D0 : ℝ := 1 - pm.eps0
  let U : ℝ := pm.Kx_mu * pm.Rv *
    ((hyp.Tmax + deltaA m pm hyp) * (reg.ECa + 1)
      + (hyp.Camax + deltaA m pm hyp) * (reg.ET + 1))
  let Bm : ℝ := hyp.epsMax * U
  let Am : ℝ := pm.Cva * Bm
  let muCd : ℝ := hyp.Cg3 * ((reg.ET + 1) + (reg.ECa + 1)) / D0
    + hyp.alphaCaMax * hyp.epsLip * (reg.EW + 1) / D0 ^ 2
  let muTd : ℝ := hyp.Cg3 * ((reg.ET + 1) + (reg.ECa + 1)) / (hyp.lamMin * D0)
    + hyp.alphaTMax * (hyp.lamLip + hyp.lamMax * hyp.epsLip * (reg.EW + 1))
      / (hyp.lamMin * D0) ^ 2
  let Dd : ℝ := pm.Da / pm.tau * hyp.epsLip * (reg.EW + 1)
  let Dwd : ℝ := hyp.DwLip * (reg.EW + 1)
  have hj1 : j + 1 ≤ m.M := Nat.succ_le_of_lt hj
  have hdomTj := apriori_domain_T (n := k) (j := j) hyp tb ex S hrange hE0 hmain (by omega : j ≤ m.M) hcond hdx1 hk
  have hdomCaj := apriori_domain_Ca (n := k) (j := j) hyp tb ex S hrange hE0 hmain (by omega : j ≤ m.M) hcond hdx1 hk
  have hdomWj := apriori_domain_W (n := k) (j := j) hyp tb ex S hrange hE0 hmain (by omega : j ≤ m.M) hcond hdx1 hk
  have hdomTn := apriori_domain_T (n := k) (j := j + 1) hyp tb ex S hrange hE0 hmain hj1 hcond hdx1 hk
  have hdomCan := apriori_domain_Ca (n := k) (j := j + 1) hyp tb ex S hrange hE0 hmain hj1 hcond hdx1 hk
  have hdomWn := apriori_domain_W (n := k) (j := j + 1) hyp tb ex S hrange hE0 hmain hj1 hcond hdx1 hk
  have hTsErr := abs_dxDiff_errT_le_one hyp tb ex S hE0 hmain hcond hj
  have hCasErr := abs_dxDiff_errCa_le_one hyp tb ex S hE0 hmain hcond hj
  have hWsErr := abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hj
  have hST := abs_dxDiff_S_T_le (k := k) ex S reg hk hj hTsErr
  have hSCa := abs_dxDiff_S_Ca_le (k := k) ex S reg hk hj hCasErr
  have hSW := abs_dxDiff_S_W_le (k := k) ex S reg hk hj hWsErr
  have hWu := abs_uDisc_le (k := k) hyp ex S reg hk hj hTsErr hCasErr
    hdomTj.1 hdomTj.2 hdomTn.1 hdomTn.2 hdomCaj.1 hdomCaj.2 hdomCan.1 hdomCan.2
  have hWA := abs_Acoef_le (k := k) hyp ex S reg hk hj hTsErr hCasErr
    hdomTj.1 hdomTj.2 hdomTn.1 hdomTn.2 hdomCaj.1 hdomCaj.2 hdomCan.1 hdomCan.2
    hdomWj.1 hdomWj.2 hdomWn.1 hdomWn.2
  have hWB := abs_Bcoef_le (k := k) hyp ex S reg hk hj hTsErr hCasErr
    hdomTj.1 hdomTj.2 hdomTn.1 hdomTn.2 hdomCaj.1 hdomCaj.2 hdomCan.1 hdomCan.2
    hdomWj.1 hdomWj.2 hdomWn.1 hdomWn.2
  have hx0 : 0 ≤ (j : ℝ) * m.dx := mul_nonneg (by positivity) (le_of_lt m.dx_pos)
  have hx1 := node_x_succ_le m hj
  have ht0 : 0 ≤ (k : ℝ) * m.dt := mul_nonneg (by positivity) (le_of_lt m.dt_pos)
  have htTe := node_t_le m hk
  have hWT := abs_dxDiff_muT_le (m := m) (pm := pm) hyp S k j
    hdomTj.1 hdomTj.2 hdomCaj.1 hdomCaj.2 hdomWj.1 hdomWj.2
    hdomTn.1 hdomTn.2 hdomCan.1 hdomCan.2 hdomWn.1 hdomWn.2
    hx0 hx1 ht0 htTe hST hSCa hSW
  have hWC := abs_dxDiff_muC_le (m := m) (pm := pm) hyp S k j
    hdomTj.1 hdomTj.2 hdomCaj.1 hdomCaj.2 hdomWj.1 hdomWj.2
    hdomTn.1 hdomTn.2 hdomCan.1 hdomCan.2 hdomWn.1 hdomWn.2 hST hSCa hSW
  have hWD := abs_dxDiff_Dnode_le hyp S hdomWj.1 hdomWj.2 hdomWn.1 hdomWn.2 hSW
  have hWDw := abs_dxDiff_dwN_le hyp S hdomWj.1 hdomWj.2 hdomWn.1 hdomWn.2 hSW
  have hEc : slopeEc m pm hyp ex reg =
      1 + |U| + |Am| + |Bm| + |muCd| + |muTd| + |Dd| + |Dwd| + |Dd| + |Dwd| := by
    unfold slopeEc
    rfl
  have nonneg_rest :
      0 ≤ (1 : ℝ) + |Am| + |Bm| + |muCd| + |muTd| + |Dd| + |Dwd| + |Dd| + |Dwd| := by
    have := abs_nonneg Am; have := abs_nonneg Bm; have := abs_nonneg muCd
    have := abs_nonneg muTd; have := abs_nonneg Dd; have := abs_nonneg Dwd
    positivity
  have leU : U ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : U ≤ |U| := le_abs_self U
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have leAm : Am ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : Am ≤ |Am| := le_abs_self Am
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have leBm : Bm ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : Bm ≤ |Bm| := le_abs_self Bm
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have leMuC : muCd ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : muCd ≤ |muCd| := le_abs_self muCd
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have leMuT : muTd ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : muTd ≤ |muTd| := le_abs_self muTd
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have leDd : Dd ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : Dd ≤ |Dd| := le_abs_self Dd
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have leDwd : Dwd ≤ slopeEc m pm hyp ex reg := by
    rw [hEc]
    have : Dwd ≤ |Dwd| := le_abs_self Dwd
    linarith [abs_nonneg U, abs_nonneg Am, abs_nonneg Bm, abs_nonneg muCd,
      abs_nonneg muTd, abs_nonneg Dd, abs_nonneg Dwd]
  have hBei : |Bcoef m pm S.T S.Ca S.W k j| ≤ slopeEc m pm hyp ex reg := by
    change |Bcoef m pm S.T S.Ca S.W k j| ≤ Bm at hWB
    exact hWB.trans leBm
  have hAei : |Acoef m pm S.T S.Ca S.W S.Cfp k j| ≤ slopeEc m pm hyp ex reg := by
    change |Acoef m pm S.T S.Ca S.W S.Cfp k j| ≤ Am at hWA
    exact hWA.trans leAm
  have hUei : |uDisc m pm S.T S.Ca k j| ≤ slopeEc m pm hyp ex reg := by
    change |uDisc m pm S.T S.Ca k j| ≤ U at hWu
    exact hWu.trans leU
  have hTei : |dxDiff m.dx (fun i => muT m pm S k i) j| ≤ slopeEc m pm hyp ex reg := by
    change |dxDiff m.dx (fun i => muT m pm S k i) j| ≤ muTd at hWT
    exact hWT.trans leMuT
  have hCei : |dxDiff m.dx (fun i => muC m pm S k i) j| ≤ slopeEc m pm hyp ex reg := by
    change |dxDiff m.dx (fun i => muC m pm S k i) j| ≤ muCd at hWC
    exact hWC.trans leMuC
  have hDe : |dxDiff m.dx (fun i => Dnode pm S.W k i) j| ≤ slopeEc m pm hyp ex reg := by
    change |dxDiff m.dx (fun i => Dnode pm S.W k i) j| ≤ Dd at hWD
    exact hWD.trans leDd
  have hDwei : |dxDiff m.dx (fun i => dwN pm S.W k i) j| ≤ slopeEc m pm hyp ex reg := by
    change |dxDiff m.dx (fun i => dwN pm S.W k i) j| ≤ Dwd at hWDw
    exact hWDw.trans leDwd
  have hbarD : |divX m.dx (fun i => Dface pm S.W k i) j| ≤ slopeEc m pm hyp ex reg := by
    by_cases hj0 : j = 0
    · subst j
      have hz : divX m.dx (fun i => Dface pm S.W k i) 0 = 0 := by
        unfold divX
        simp
      rw [hz, abs_zero]
      have habs := abs_nonneg (slopeEc m pm hyp ex reg)
      -- `slopeEc` is nonnegative from its sum-of-absolute-values formula.
      rw [hEc]
      positivity
    · have hjpos : 1 ≤ j := by omega
      have hsub := divX_face_eq (m := m) (pm := pm) S (k := k) hjpos
        (fun i => Dnode pm S.W k i) (fun i => Dface pm S.W k i) (fun i => rfl)
      rw [hsub]
      have hprev : j - 1 < m.M := by omega
      have hdomWp := apriori_domain_W (n := k) (j := j - 1) hyp tb ex S hrange hE0 hmain (by omega : j - 1 ≤ m.M) hcond hdx1 hk
      have hdomWp1 := apriori_domain_W (n := k) (j := j) hyp tb ex S hrange hE0 hmain (by omega : j ≤ m.M) hcond hdx1 hk
      have hSWprev : |dxDiff m.dx (S.W k) (j - 1)| ≤ reg.EW + 1 := by
        have hs0 := abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hprev
        exact abs_dxDiff_S_W_le (k := k) ex S reg hk hprev hs0
      have hdomWp1' : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j - 1 + 1)
          ∧ S.W k (j - 1 + 1) ≤ hyp.Wmax + deltaA m pm hyp := by
        simpa [Nat.sub_add_cancel hjpos] using hdomWp1
      have hDprev := abs_dxDiff_Dnode_le hyp S hdomWp.1 hdomWp.2 hdomWp1'.1 hdomWp1'.2 hSWprev
      have hDprevE : |dxDiff m.dx (fun i => Dnode pm S.W k i) (j - 1)|
          ≤ slopeEc m pm hyp ex reg := hDprev.trans leDd
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |dxDiff m.dx (fun i => Dnode pm S.W k i) j
              + dxDiff m.dx (fun i => Dnode pm S.W k i) (j - 1)| / 2
          ≤ (|dxDiff m.dx (fun i => Dnode pm S.W k i) j|
              + |dxDiff m.dx (fun i => Dnode pm S.W k i) (j - 1)|) / 2 :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        _ ≤ (slopeEc m pm hyp ex reg + slopeEc m pm hyp ex reg) / 2 :=
            div_le_div_of_nonneg_right (add_le_add hDe hDprevE) (by norm_num)
        _ = slopeEc m pm hyp ex reg := by ring
  have hbarDw : |divX m.dx (fun i => dwFace pm S.W k i) j| ≤ slopeEc m pm hyp ex reg := by
    by_cases hj0 : j = 0
    · subst j
      have hz : divX m.dx (fun i => dwFace pm S.W k i) 0 = 0 := by
        unfold divX
        simp
      rw [hz, abs_zero]
      rw [hEc]
      positivity
    · have hjpos : 1 ≤ j := by omega
      have hsub := divX_face_eq (m := m) (pm := pm) S (k := k) hjpos
        (fun i => dwN pm S.W k i) (fun i => dwFace pm S.W k i) (fun i => rfl)
      rw [hsub]
      have hprev : j - 1 < m.M := by omega
      have hdomWp := apriori_domain_W (n := k) (j := j - 1) hyp tb ex S hrange hE0 hmain (by omega : j - 1 ≤ m.M) hcond hdx1 hk
      have hdomWp1 := apriori_domain_W (n := k) (j := j) hyp tb ex S hrange hE0 hmain (by omega : j ≤ m.M) hcond hdx1 hk
      have hSWprev : |dxDiff m.dx (S.W k) (j - 1)| ≤ reg.EW + 1 := by
        have hs0 := abs_dxDiff_errW_le_one hyp tb ex S hE0 hmain hcond hprev
        exact abs_dxDiff_S_W_le (k := k) ex S reg hk hprev hs0
      have hdomWp1' : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j - 1 + 1)
          ∧ S.W k (j - 1 + 1) ≤ hyp.Wmax + deltaA m pm hyp := by
        simpa [Nat.sub_add_cancel hjpos] using hdomWp1
      have hDprev := abs_dxDiff_dwN_le hyp S hdomWp.1 hdomWp.2 hdomWp1'.1 hdomWp1'.2 hSWprev
      have hDprevE : |dxDiff m.dx (fun i => dwN pm S.W k i) (j - 1)|
          ≤ slopeEc m pm hyp ex reg := hDprev.trans leDwd
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |dxDiff m.dx (fun i => dwN pm S.W k i) j
              + dxDiff m.dx (fun i => dwN pm S.W k i) (j - 1)| / 2
          ≤ (|dxDiff m.dx (fun i => dwN pm S.W k i) j|
              + |dxDiff m.dx (fun i => dwN pm S.W k i) (j - 1)|) / 2 :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        _ ≤ (slopeEc m pm hyp ex reg + slopeEc m pm hyp ex reg) / 2 :=
            div_le_div_of_nonneg_right (add_le_add hDwei hDprevE) (by norm_num)
        _ = slopeEc m pm hyp ex reg := by ring
  exact ⟨hUei, hAei, hBei, hTei, hCei, hDe, hDwei, hbarD, hbarDw⟩

end E2E
end FVMNew
