import FVMNew.E2E.«05c_AprioriConsequences»

/-!
# E2E 05d: difference estimates for the temperature weight `muT`

This file supplies the remaining quotient estimate needed for the final
`apriori_slope_bounds` conjunction.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}
variable (hyp : H1H2H3 m pm)

/-- Adjacent-node difference bound for the temperature weight `muT`. -/
theorem abs_muT_sub_le (S : FourVarSolution m pm) (k j : ℕ)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp)
    (hx0 : 0 ≤ (j : ℝ) * m.dx) (hx1 : (((j + 1 : ℕ) : ℝ) * m.dx) ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |muT m pm S k j - muT m pm S k (j + 1)|
      ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) / (hyp.lamMin * (1 - pm.eps0))
        + hyp.alphaTMax * (hyp.lamLip * m.dx
            + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)|)
          / (hyp.lamMin * (1 - pm.eps0)) ^ 2 := by
  let d : ℝ := 1 - epsN pm S.W k j
  let e : ℝ := 1 - epsN pm S.W k (j + 1)
  let a : ℝ := pm.alphaT (S.T k j) (S.Ca k j)
  let b : ℝ := pm.alphaT (S.T k (j + 1)) (S.Ca k (j + 1))
  let l : ℝ := pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
  let kk : ℝ := pm.lam (((j + 1 : ℕ) : ℝ) * m.dx) ((k : ℝ) * m.dt)
  let c : ℝ := l * d
  let f : ℝ := kk * e
  let D0 : ℝ := 1 - pm.eps0
  let cmin : ℝ := hyp.lamMin * D0
  have hD0 : 0 < D0 := sub_pos.mpr hyp.eps0_lt_one
  have hd : 0 < d := one_sub_epsN_pos (m := m) (pm := pm) hyp S k j hW1j hW2j
  have he : 0 < e := one_sub_epsN_pos (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n
  have hx0n : 0 ≤ (((j + 1 : ℕ) : ℝ) * m.dx) := by
    push_cast
    nlinarith [le_of_lt m.dx_pos]
  have hx1j : ((j : ℝ) * m.dx) ≤ m.L := by
    have hx1' := hx1
    push_cast at hx1'
    nlinarith [hx1', le_of_lt m.dx_pos]
  have hdD : D0 ≤ d := by
    dsimp only [d, D0]
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k j hW1j hW2j).2
    linarith [hb.trans hyp.epsMax_le_eps0]
  have heD : D0 ≤ e := by
    dsimp only [e, D0]
    have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k (j + 1) hW1n hW2n).2
    linarith [hb.trans hyp.epsMax_le_eps0]
  have hlam0 : hyp.lamMin ≤ l := by
    dsimp only [l]
    exact hyp.lam_ge ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx0 hx1j ht0 htTe
  have hlam1 : hyp.lamMin ≤ kk := by
    dsimp only [kk]
    exact hyp.lam_ge (((j + 1 : ℕ) : ℝ) * m.dx) ((k : ℝ) * m.dt) hx0n hx1 ht0 htTe
  have hlam0le : l ≤ hyp.lamMax := by
    dsimp only [l]
    exact hyp.lam_le ((j : ℝ) * m.dx) ((k : ℝ) * m.dt) hx0 hx1j ht0 htTe
  have hlam1le : kk ≤ hyp.lamMax := by
    dsimp only [kk]
    exact hyp.lam_le (((j + 1 : ℕ) : ℝ) * m.dx) ((k : ℝ) * m.dt) hx0n hx1 ht0 htTe
  have hminpos : 0 < hyp.lamMin := hyp.lamMin_pos
  have hcpos : 0 < c := by
    dsimp only [c]
    exact mul_pos (lt_of_lt_of_le hminpos hlam0) hd
  have hfpos : 0 < f := by
    dsimp only [f]
    exact mul_pos (lt_of_lt_of_le hminpos hlam1) he
  have hcc : cmin ≤ c := by
    dsimp only [c, cmin]
    exact mul_le_mul hlam0 hdD (le_of_lt hD0) (le_trans (le_of_lt hminpos) hlam0)
  have hfc : cmin ≤ f := by
    dsimp only [f, cmin]
    exact mul_le_mul hlam1 heD (le_of_lt hD0) (le_trans (le_of_lt hminpos) hlam1)
  have hcminpos : 0 < cmin := mul_pos hminpos hD0
  have ha := (alphaT_bounds (m := m) (pm := pm) hyp S k j hT1j hT2j hC1j hC2j).2
  have hb := (alphaT_bounds (m := m) (pm := pm) hyp S k (j + 1) hT1n hT2n hC1n hC2n)
  have hbnn : 0 ≤ b := le_trans (le_of_lt hyp.alphaTMin_pos) hb.1
  have habs : |b| ≤ hyp.alphaTMax := by rw [abs_of_nonneg hbnn]; exact hb.2
  have hlipal := hyp.alphaT_lip (S.T k j) (S.Ca k j)
    (S.T k (j + 1)) (S.Ca k (j + 1)) hT1j hT2j hC1j hC2j hT1n hT2n hC1n hC2n
  have hlip : |a - b| ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
      + |S.Ca k j - S.Ca k (j + 1)|) := by simpa [a, b] using hlipal
  have hlamlip0 := hyp.lam_lip ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
    (((j + 1 : ℕ) : ℝ) * m.dx) ((k : ℝ) * m.dt)
    hx0 hx1j hx0n hx1 ht0 htTe ht0 htTe
  have hxdist : |((j : ℝ) * m.dx) - (((j + 1 : ℕ) : ℝ) * m.dx)| = m.dx := by
    have hle : ((j : ℝ) * m.dx) ≤ (((j + 1 : ℕ) : ℝ) * m.dx) := by
      push_cast
      nlinarith [le_of_lt m.dx_pos]
    rw [abs_of_nonpos (by linarith)]
    push_cast
    ring
  have ht0eq : ((k : ℝ) * m.dt) - ((k : ℝ) * m.dt) = 0 := by ring
  have hlamlip : |l - kk| ≤ hyp.lamLip * m.dx := by
    dsimp only [l, kk]
    calc |pm.lam ((j : ℝ) * m.dx) ((k : ℝ) * m.dt)
          - pm.lam (((j + 1 : ℕ) : ℝ) * m.dx) ((k : ℝ) * m.dt)|
        ≤ hyp.lamLip * (|((j : ℝ) * m.dx) - (((j + 1 : ℕ) : ℝ) * m.dx)|
            + |((k : ℝ) * m.dt) - ((k : ℝ) * m.dt)|) := hlamlip0
      _ = hyp.lamLip * m.dx := by rw [hxdist, ht0eq]; ring
  have heps0 := hyp.eps_lip (S.W k j) (S.W k (j + 1)) hW1j hW2j hW1n hW2n
  have hed : |e - d| = |pm.eps (S.W k j) - pm.eps (S.W k (j + 1))| := by
    congr 1
    dsimp only [e, d, epsN]
    ring
  have hfc_bound : |f - c|
      ≤ hyp.lamLip * m.dx
          + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| := by
    have hident : f - c = (kk - l) * e + l * (e - d) := by
      dsimp only [f, c]
      ring
    rw [hident]
    calc |(kk - l) * e + l * (e - d)|
        ≤ |(kk - l) * e| + |l * (e - d)| := abs_add_le _ _
      _ = |kk - l| * e + l * |e - d| := by
        rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos (lt_of_lt_of_le hminpos hlam0)]
      _ ≤ (hyp.lamLip * m.dx) * 1
            + hyp.lamMax * (hyp.epsLip * |S.W k j - S.W k (j + 1)|) := by
        have h1 : |kk - l| ≤ hyp.lamLip * m.dx := by
          rw [abs_sub_comm]; exact hlamlip
        have h2 : e ≤ 1 := by
          dsimp only [e]
          have hb := (epsN_bounds_of_mem (m := m) (pm := pm) hyp S k (j + 1)
            hW1n hW2n).1
          linarith [hb, le_of_lt hyp.epsMin_pos]
        have h4 : |e - d| ≤ hyp.epsLip * |S.W k j - S.W k (j + 1)| := by
          rw [hed]; exact heps0
        exact add_le_add
          (mul_le_mul h1 h2 (le_of_lt he) (mul_nonneg hyp.lamLip_nonneg (le_of_lt m.dx_pos)))
          (mul_le_mul hlam0le h4 (abs_nonneg _)
            (le_trans (le_of_lt hminpos) (le_trans hlam0 hlam0le)))
      _ = hyp.lamLip * m.dx
            + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| := by ring
  have hdiv := abs_div_sub_div_le hcpos hfpos (a := a) (b := b) (c := c) (f := f)
  have hmu : muT m pm S k j - muT m pm S k (j + 1) = a / c - b / f := by
    unfold muT
    dsimp only [a, b, c, f, l, kk, d, e, epsN]
  rw [hmu]
  have hpart1 : |a - b| / c
      ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) / cmin := by
    have h1 : 1 / c ≤ 1 / cmin := one_div_le_one_div_of_le hcminpos hcc
    have hB : 0 ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
        + |S.Ca k j - S.Ca k (j + 1)|) :=
      mul_nonneg hyp.Cg3_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hm := mul_le_mul hlip h1 (one_div_nonneg.mpr (le_of_lt hcpos)) hB
    calc |a - b| / c = |a - b| * (1 / c) := by ring
      _ ≤ hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) * (1 / cmin) := hm
      _ = hyp.Cg3 * (|S.T k j - S.T k (j + 1)|
            + |S.Ca k j - S.Ca k (j + 1)|) / cmin := by ring
  have hpart2 : |b| * |f - c| / (c * f)
      ≤ hyp.alphaTMax * (hyp.lamLip * m.dx
          + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)|) / cmin ^ 2 := by
    have hcf : cmin ^ 2 ≤ c * f := by
      have hm := mul_le_mul hcc hfc (le_of_lt hcminpos) (le_trans (le_of_lt hcminpos) hcc)
      simpa [sq] using hm
    have hcfpos : 0 < cmin ^ 2 := by positivity
    have hnum : |b| * |f - c|
        ≤ hyp.alphaTMax * (hyp.lamLip * m.dx
          + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)|) := by
      have hstep1 := mul_le_mul_of_nonneg_left hfc_bound (abs_nonneg b)
      have hmaxnn : 0 ≤ hyp.alphaTMax :=
        le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le
      have hnonneg_rhs : 0 ≤ hyp.lamLip * m.dx
          + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)| := by
        have h1 : 0 ≤ hyp.lamLip * m.dx :=
          mul_nonneg hyp.lamLip_nonneg (le_of_lt m.dx_pos)
        have hlamMaxnn : 0 ≤ hyp.lamMax :=
          le_trans (le_of_lt hyp.lamMin_pos) hyp.lamMin_le
        have h2 : 0 ≤ hyp.lamMax * hyp.epsLip
            * |S.W k j - S.W k (j + 1)| :=
          mul_nonneg (mul_nonneg hlamMaxnn hyp.epsLip_nonneg) (abs_nonneg _)
        exact add_nonneg h1 h2
      have hstep2 := mul_le_mul_of_nonneg_right habs hnonneg_rhs
      exact hstep1.trans hstep2
    calc |b| * |f - c| / (c * f)
        ≤ |b| * |f - c| / cmin ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg b) (abs_nonneg _)) hcfpos hcf
      _ ≤ hyp.alphaTMax * (hyp.lamLip * m.dx
            + hyp.lamMax * hyp.epsLip * |S.W k j - S.W k (j + 1)|) / cmin ^ 2 :=
          div_le_div_of_nonneg_right hnum (le_of_lt hcfpos)
  have hbound := hdiv.trans (add_le_add hpart1 hpart2)
  dsimp only [cmin, D0] at hbound
  exact hbound

/-- Difference-quotient bound for the temperature chemical-potential weight. -/
theorem abs_dxDiff_muT_le (S : FourVarSolution m pm) (k j : ℕ)
    (hT1j : hyp.Tmin - deltaA m pm hyp ≤ S.T k j)
    (hT2j : S.T k j ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1j : hyp.Camin - deltaA m pm hyp ≤ S.Ca k j)
    (hC2j : S.Ca k j ≤ hyp.Camax + deltaA m pm hyp)
    (hW1j : hyp.Wmin - deltaA m pm hyp ≤ S.W k j)
    (hW2j : S.W k j ≤ hyp.Wmax + deltaA m pm hyp)
    (hT1n : hyp.Tmin - deltaA m pm hyp ≤ S.T k (j + 1))
    (hT2n : S.T k (j + 1) ≤ hyp.Tmax + deltaA m pm hyp)
    (hC1n : hyp.Camin - deltaA m pm hyp ≤ S.Ca k (j + 1))
    (hC2n : S.Ca k (j + 1) ≤ hyp.Camax + deltaA m pm hyp)
    (hW1n : hyp.Wmin - deltaA m pm hyp ≤ S.W k (j + 1))
    (hW2n : S.W k (j + 1) ≤ hyp.Wmax + deltaA m pm hyp)
    (hx0 : 0 ≤ (j : ℝ) * m.dx) (hx1 : (((j + 1 : ℕ) : ℝ) * m.dx) ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te)
    (hST : |dxDiff m.dx (S.T k) j| ≤ ET + 1)
    (hSCa : |dxDiff m.dx (S.Ca k) j| ≤ ECa + 1)
    (hSW : |dxDiff m.dx (S.W k) j| ≤ EW + 1) :
    |dxDiff m.dx (fun i => muT m pm S k i) j|
      ≤ hyp.Cg3 * ((ET + 1) + (ECa + 1)) / (hyp.lamMin * (1 - pm.eps0))
        + hyp.alphaTMax * (hyp.lamLip + hyp.lamMax * hyp.epsLip * (EW + 1))
          / (hyp.lamMin * (1 - pm.eps0)) ^ 2 := by
  have hdx : 0 < m.dx := m.dx_pos
  have hsub := abs_muT_sub_le (m := m) (pm := pm) hyp S k j
    hT1j hT2j hC1j hC2j hW1j hW2j hT1n hT2n hC1n hC2n hW1n hW2n
    hx0 hx1 ht0 htTe
  have hdiffT : |S.T k j - S.T k (j + 1)| = m.dx * |dxDiff m.dx (S.T k) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  have hdiffCa : |S.Ca k j - S.Ca k (j + 1)|
      = m.dx * |dxDiff m.dx (S.Ca k) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  have hdiffW : |S.W k j - S.W k (j + 1)|
      = m.dx * |dxDiff m.dx (S.W k) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
    field_simp [ne_of_gt hdx]
  rw [hdiffT, hdiffCa, hdiffW] at hsub
  let D0 : ℝ := 1 - pm.eps0
  let cmin : ℝ := hyp.lamMin * D0
  have hD0 : 0 < D0 := sub_pos.mpr hyp.eps0_lt_one
  have hcminpos : 0 < cmin := mul_pos hyp.lamMin_pos hD0
  have hsumdiff : m.dx * |dxDiff m.dx (S.T k) j|
      + m.dx * |dxDiff m.dx (S.Ca k) j|
      ≤ m.dx * ((ET + 1) + (ECa + 1)) := by
    calc m.dx * |dxDiff m.dx (S.T k) j| + m.dx * |dxDiff m.dx (S.Ca k) j|
        = m.dx * (|dxDiff m.dx (S.T k) j| + |dxDiff m.dx (S.Ca k) j|) := by ring
      _ ≤ m.dx * ((ET + 1) + (ECa + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hST hSCa) (le_of_lt hdx)
  have hpartT : hyp.Cg3 * (m.dx * |dxDiff m.dx (S.T k) j|
        + m.dx * |dxDiff m.dx (S.Ca k) j|) / cmin
      ≤ hyp.Cg3 * (m.dx * ((ET + 1) + (ECa + 1))) / cmin := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumdiff hyp.Cg3_nonneg) (le_of_lt hcminpos)
  have hpartW : hyp.alphaTMax * (hyp.lamLip * m.dx
        + hyp.lamMax * hyp.epsLip * (m.dx * |dxDiff m.dx (S.W k) j|)) / cmin ^ 2
      ≤ hyp.alphaTMax * (hyp.lamLip * m.dx
        + hyp.lamMax * hyp.epsLip * (m.dx * (EW + 1))) / cmin ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg cmin)
    apply mul_le_mul_of_nonneg_left _ (le_trans (le_of_lt hyp.alphaTMin_pos) hyp.alphaTMin_le)
    have hlamMaxnn : 0 ≤ hyp.lamMax :=
      le_trans (le_of_lt hyp.lamMin_pos) hyp.lamMin_le
    have hcoef : 0 ≤ hyp.lamMax * hyp.epsLip := mul_nonneg hlamMaxnn hyp.epsLip_nonneg
    have hcoefBound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hSW (le_of_lt hdx)) hcoef
    linarith
  have hbound := hsub.trans (add_le_add hpartT hpartW)
  have hdived := div_le_div_of_nonneg_right hbound (le_of_lt hdx)
  have hleft : |muT m pm S k j - muT m pm S k (j + 1)| / m.dx
      = |dxDiff m.dx (fun i => muT m pm S k i) j| := by
    rw [abs_sub_comm]
    unfold dxDiff
    rw [abs_div, abs_of_pos hdx]
  rw [hleft] at hdived
  have hright : (hyp.Cg3 * (m.dx * ((ET + 1) + (ECa + 1))) / cmin
        + hyp.alphaTMax * (hyp.lamLip * m.dx
          + hyp.lamMax * hyp.epsLip * (m.dx * (EW + 1))) / cmin ^ 2) / m.dx
      = hyp.Cg3 * ((ET + 1) + (ECa + 1)) / cmin
        + hyp.alphaTMax * (hyp.lamLip + hyp.lamMax * hyp.epsLip * (EW + 1))
          / cmin ^ 2 := by
    field_simp [ne_of_gt hdx, ne_of_gt hcminpos]
  rw [hright] at hdived
  dsimp only [cmin, D0] at hdived
  exact hdived

end E2E
end FVMNew
