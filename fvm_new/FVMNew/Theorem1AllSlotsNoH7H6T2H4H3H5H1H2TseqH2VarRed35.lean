import FVMNew.Theorem1FromExactFamily
import FVMNew.HCFullSlots

/-!
# Theorem 1 with all `hC` slots discharged

This wrapper feeds `hC_of_all_slots` into the `hC` argument of
`theorem1_of_exactFamily`.  The remaining inputs are exactly those of
`theorem1_of_exactFamily` (except `hC`) plus the primitive hypotheses
used by the slot bounds.
-/

namespace FVMNew

open FVM

noncomputable def Eseq35 (M : ℕ) (dx : ℝ)
    (Tex T Caex Ca Wex W : ℕ → ℕ → ℝ) (etaSq : ℕ → ℝ) : ℕ → ℝ :=
  fun k => E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
set_option maxHeartbeats 1000000

theorem theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red35 {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {l : ℕ}
    {tq tR : ℕ → ℝ}
    {dtEtaSq : ℕ → ℝ}
    {c0 eps Te D2 : ℝ}
    {etaSq : ℕ → ℝ} {CG cTm cC Ec cT C Cb S D n1 n2 : ℝ}
    {AmaxT AmaxC KCa KW KA KB KD CD : ℝ}
    {K1s K2s K3s K4s K5s ST SC SW SB0 SBM Sa Sw : ℝ} {c7 : ℝ}
    {Δt A B c1 c2 c3 : ℝ} {q Rb : ℕ → ℝ}
    {CminT muTminT epsMinT muCminT Kmax : ℝ}
    {vT vC vW vbT0 vbTM vbC0 vbCM cBT0 cBTM cBC0 cBCM : ℝ}
    (hfam : ∀ k, ExactInteriorData p M N dx dt co k)
    (hs : CoupledSchemeNew p M N dx dt co nc T Ca W)
    (hlN : l < N)
    (hTex : ∀ k, (hfam k).Tex = Tex)
    (hCaex : ∀ k, (hfam k).Caex = Caex)
    (hWex : ∀ k, (hfam k).Wex = Wex)
    (hJ7b : ∀ k ≤ l, |(fun k => FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M) (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M) (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M)) k| ≤ c7 * (dx ^ 2 + dt))
    (hEta6 : ∀ k, 0 ≤ 2 / p.Rf ^ 2 * dtEtaSq k)
    (hdKe6 : ∀ k, ∀ j ∈ Finset.range M, (dKeT (hfam k) j) ^ 2 ≤ K1s)
    (hdD6 : ∀ k, ∀ j ∈ Finset.range M, (dDCa (hfam k) j) ^ 2 ≤ K2s)
    (hdDw6 : ∀ k, ∀ j ∈ Finset.range M, (dDwW (hfam k) j) ^ 2 ≤ K3s)
    (hdD06 : ∀ k, (dDnCa (hfam k) 0 - dDCa (hfam k) 0) ^ 2 ≤ K4s)
    (hdDM6 : ∀ k, (dDnCa (hfam k) M - dDCa (hfam k) (M - 1)) ^ 2 ≤ K5s)
    (hrad : ∀ k ≤ l, (fun k => 2 / p.Rf ^ 2 * dtEtaSq k) k ≤ tq k + tR k)
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hc01 : c0 ≤ 1) (heps : 0 < eps)
    (heps32 : eps ≤ c0 / 32)
    (hTe_succ : ((l : ℝ) + 1) * dt ≤ Te)
    (hsmall : (((max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0) + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM))) + (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0)) * dt ≤ 1 / 4)
    (hdA4 : ∀ k, ∀ j ∈ Finset.range M, (dAT (hfam k) j) ^ 2 ≤ KA)
    (hdB4 : ∀ k, ∀ j ∈ Finset.range M, (dBCa (hfam k) j) ^ 2 ≤ KB)
    (hdD4 : ∀ k, ∀ j ∈ Finset.Ico 1 M, (divX dx (dDCa (hfam k)) j) ^ 2 ≤ KD)
    (hdDw4 : ∀ k, ∀ j ∈ Finset.Ico 1 M, (divX dx (dDwW (hfam k)) j) ^ 2 ≤ KW)
    (hAT3 : ∀ k, ∀ j ∈ Finset.range M,
      |-(co.epsH k j * co.u k j * p.Cva)| ≤ AmaxT)
    (hAC3 : ∀ k, ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j)| ≤ AmaxC)
    (hDivD3 : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (divX dx (fun i => co.D_half k i) j) ^ 2 ≤ KCa)
    (hDivW3 : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (divX dx (fun i => co.Dw k i) j) ^ 2 ≤ KW)
    (hΔt : 0 ≤ Δt) (hAC : A ≤ CG) (hBC : B ≤ CG)
    (hCG1 : 1 ≤ CG) (hCGt : CG * Δt ≤ eps / 3)
    (hEtaSqN : ∀ k, 0 ≤ etaSq k)
    (hG5 : ∀ k j, |dGamCE co k (fun j => (fun k => (hfam k).GamE) k j) (fun j => (fun k => (hfam k).dTGamE) k j) (fun j => (fun k => (hfam k).HE) k j) Tex T Caex Ca j|
      ≤ Ec * (|sub2 Tex T k j| + |sub2 Caex Ca k j| + |sub2 Wex W k j|)
        + Δt * (A * |dtDiff dt (sub2 Tex T) k j|
          + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam5 : ∀ k j, |co.lam k j * muT co nc k j| ≤ cT)
    (hCv5 : ∀ k j, |co.Cv k j - (fun k => (hfam k).CvE) k j| ≤ c1)
    (heps2b : ∀ k j, |co.eps k j - (fun k => (hfam k).epsE) k j| ≤ c2)
    (hrho5 : ∀ k j, |p.rho * (1 - co.eps k j) - (fun k j => p.rho * (1 - (hfam k).epsE j)) k j| ≤ c3)
    (hR1b : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      ((fun k => (hfam k).R1) k j * muT co nc k j) ^ 2 ≤ K1s)
    (hR2b : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      ((fun k => (hfam k).R2) k j * muC co nc k j) ^ 2 ≤ K2s)
    (hR3b : ∀ k, ∀ j ∈ Finset.Ico 1 M, ((fun k => (hfam k).R3) k j) ^ 2 ≤ K3s)
    (hD2b : ∀ k,
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) k) + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) k)
              + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) k))
            + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
                * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
          ≤ CD * D2)

    (hqeq1 : ∀ k ≤ l, tq k = q k * Rb k)
    (htR1 : ∀ k ≤ l, tR k ≤ 2 / p.Rf ^ 2 * (n2 * n1))
    (hq21 : ∀ k ≤ l, (q k) ^ 2 ≤ 4 / p.Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb21 : ∀ k ≤ l, (Rb k) ^ 2 ≤ Cb * (S ^ 2 + D ^ 2))
    (hGerr1 : ∀ k ≤ l,
      l2sq M dx (fun j => co.lam k j
          * dGamS p co nc k (fun j => (fun k => (hfam k).GamSExact) k j) Tex T Caex Ca j)
        + l2sq M dx (fun j => dGamS p co nc k (fun j => (fun k => (hfam k).GamSExact) k j) Tex T Caex Ca j)
      ≤ CG * (l2sq M dx (sub2 Tex T (k + 1))
          + l2sq M dx (sub2 Caex Ca (k + 1))
          + l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)))

    (hcap2 : ∀ k ≤ l,
      |∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
          * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
          * dxDiff dx (muT co nc k) j * dx|
        + |∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
          * dxDiff dx (muC co nc k) j * dx|
        + |(muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0|
        + |(muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M|
        + |(muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0|
        + |(muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M|
        + |(co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0|
        + |(co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M|
        ≤ eps * (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k)
            + C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
                + Hgrad dx co nc Tex T Caex Ca Wex W k k))
    (hCminT : 0 ≤ CminT) (hmuTminT : 0 ≤ muTminT)
    (hepsMinT : 0 ≤ epsMinT) (hmuCminT : 0 ≤ muCminT)
    (hc0cmacT : c0 ≤ cmac CminT muTminT epsMinT muCminT p.rho p.eps0)
    (hCvT : ∀ k j, CminT ≤ co.Cv k j)
    (hmuTlowT : ∀ k j, muTminT ≤ muT co nc k j)
    (hepslowT : ∀ k j, epsMinT ≤ co.eps k j)
    (hmuClowT : ∀ k j, muCminT ≤ muC co nc k j)
    (hWepsT : ∀ k j, co.eps k j ≤ p.eps0)
    (hcBT0 : 0 < cBT0) (hcBTM : 0 < cBTM) (hcBC0 : 0 < cBC0) (hcBCM : 0 < cBCM)
    (hδT1 : ∀ k i, i ∈ Finset.range M →
      |coeffT co nc k i - coeffT co nc (k + 1) i| ≤ dt * vT)
    (hδC1 : ∀ k i, i ∈ Finset.range M →
      |coeffC co nc k i - coeffC co nc (k + 1) i| ≤ dt * vC)
    (hδW1 : ∀ k i, i ∈ Finset.range M →
      |coeffW co k i - coeffW co (k + 1) i| ≤ dt * vW)
    (hδbT01 : ∀ k, |bcT0 p co nc k - bcT0 p co nc (k + 1)| ≤ dt * vbT0)
    (hδbTM1 : ∀ k, |bcTM p co nc k - bcTM p co nc (k + 1)| ≤ dt * vbTM)
    (hδbC01 : ∀ k, |bcC0 p co nc k - bcC0 p co nc (k + 1)| ≤ dt * vbC0)
    (hδbCM1 : ∀ k, |bcCM p co nc k - bcCM p co nc (k + 1)| ≤ dt * vbCM)

    (hlbT01 : ∀ k, cBT0 ≤ bcT0 p co nc k) (hlbTM1 : ∀ k, cBTM ≤ bcTM p co nc k)
    (hlbC01 : ∀ k, cBC0 ≤ bcC0 p co nc k) (hlbCM1 : ∀ k, cBCM ≤ bcCM p co nc k)
    (hD2pos : 0 < D2) (hCnn : 0 ≤ C)
    (hCb : 0 ≤ Cb)
    (hEc : 0 ≤ Ec)
    (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hKD : 0 ≤ KD)

    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hwT : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hwW : ∀ k, ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j)


    (hslopeT : ∀ k ≤ l, slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hslopeC : ∀ k ≤ l, slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hslopeW : ∀ k ≤ l, slopeSq M dx (Wex (k + 1)) ≤ SW)
    (hb0 : ∀ k ≤ l, (muC co nc k 0) ^ 2
      * (dxDiff dx (Caex (k + 1)) 0) ^ 2 ≤ SB0)
    (hbM : ∀ k ≤ l, (muC co nc k M) ^ 2
      * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2 ≤ SBM)
    (hSa : ∀ k ≤ l, dx * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2) ≤ Sa)
    (hSw : ∀ k ≤ l, dx * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (Wex (k + 1)) j) ^ 2) ≤ Sw)
    (hKmax0 : 1 ≤ Kmax)
    (h2layer : ∀ m, m ≤ l + 1 →
      (Eseq35 M dx Tex T Caex Ca Wex W etaSq) m ≤ (c0 / (16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)))) * dt
            * (∑ k ∈ Finset.range m, Tseq M dx p.Rf
                (fun i => dtDiff dt (sub2 Tex T) i)
                (fun i => dtDiff dt (sub2 Caex Ca) i)
                (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
          + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT))))))
              * (∑ k ∈ Finset.range m, ((Eseq35 M dx Tex T Caex Ca Wex W etaSq) (k + 1) + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) k))) :
    Hglob p dx co nc Tex T Caex Ca Wex W (l + 1) + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) (l + 1)
        + c0 * dt * (∑ k ∈ Finset.range (l + 1), Tseq M dx p.Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ 4 * (hCM2 D2 dt Te (C1const p.Rf Cb S D n1 n2) (C4K eps cTm cC KA KB KD KW ST SC Sa Sw) (C5K CD D2) (C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt) (C7const c7 Te dx dt)) * Real.exp (8 * (((max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0) + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM))) + (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0)) * Te) * D2 := by
  have hEnn : ∀ k, 0 ≤ (Eseq35 M dx Tex T Caex Ca Wex W etaSq) k := by
    intro k
    unfold Eseq35 E0
    have h1 := l2sq_nonneg (M := M) hdx (sub2 Tex T k)
    have h2 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca k)
    have h3 := l2sq_nonneg (M := M) hdx (sub2 Wex W k)
    exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) (hEtaSqN k)
  have hcTv0 : (0 : ℝ) < 1 := by norm_num
  have hcCv0 : (0 : ℝ) < 1 := by norm_num
  have hcWv0 : (0 : ℝ) < 1 := by norm_num
  have hlT1 : ∀ k i, i ∈ Finset.range M → (1 : ℝ) ≤ coeffT co nc k i := by
    intro k i hi
    simpa [coeffT] using hwT k i hi
  have hlC1 : ∀ k i, i ∈ Finset.range M → (1 : ℝ) ≤ coeffC co nc k i := by
    intro k i hi
    simpa [coeffC] using hwC k i hi
  have hlW1 : ∀ k i, i ∈ Finset.range M → (1 : ℝ) ≤ coeffW co k i := by
    intro k i hi
    simpa [coeffW] using hwW k i hi
  have hCvareq : (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) = (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) := rfl
  have hvT : 0 ≤ vT := by
    have hb := hδT1 0 0 (Finset.mem_range.mpr (by omega))
    have ha := abs_nonneg (coeffT co nc 0 0 - coeffT co nc (0 + 1) 0)
    nlinarith [hdt, hb, ha]
  have hvC : 0 ≤ vC := by
    have hb := hδC1 0 0 (Finset.mem_range.mpr (by omega))
    have ha := abs_nonneg (coeffC co nc 0 0 - coeffC co nc (0 + 1) 0)
    nlinarith [hdt, hb, ha]
  have hvW : 0 ≤ vW := by
    have hb := hδW1 0 0 (Finset.mem_range.mpr (by omega))
    have ha := abs_nonneg (coeffW co 0 0 - coeffW co (0 + 1) 0)
    nlinarith [hdt, hb, ha]
  have hvbT0 : 0 ≤ vbT0 := by
    have hb := hδbT01 0
    have ha := abs_nonneg (bcT0 p co nc 0 - bcT0 p co nc (0 + 1))
    nlinarith [hdt, hb, ha]
  have hvbTM : 0 ≤ vbTM := by
    have hb := hδbTM1 0
    have ha := abs_nonneg (bcTM p co nc 0 - bcTM p co nc (0 + 1))
    nlinarith [hdt, hb, ha]
  have hvbC0 : 0 ≤ vbC0 := by
    have hb := hδbC01 0
    have ha := abs_nonneg (bcC0 p co nc 0 - bcC0 p co nc (0 + 1))
    nlinarith [hdt, hb, ha]
  have hvbCM : 0 ≤ vbCM := by
    have hb := hδbCM1 0
    have ha := abs_nonneg (bcCM p co nc 0 - bcCM p co nc (0 + 1))
    nlinarith [hdt, hb, ha]
  have hvar' : ∀ j < l,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
    intro j hj
    exact hvar_of_coeff_time_bounds (M := M) (N := N) (p := p) (dx := dx)
      (dt := dt) (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex)
      (Ca := Ca) (Wex := Wex) (W := W) (l := l)
      (vT := vT) (vC := vC) (vW := vW) (vbT0 := vbT0) (vbTM := vbTM)
      (vbC0 := vbC0) (vbCM := vbCM) (cT := 1) (cC := 1) (cW := 1)
      (cB_T0 := cBT0) (cB_TM := cBTM) (cB_C0 := cBC0) (cB_CM := cBCM)
      (Cvar := (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM)) hdx hdt.le hvT hvC hvW hvbT0 hvbTM hvbC0 hvbCM
      hcTv0 hcCv0 hcWv0 hcBT0 hcBTM hcBC0 hcBCM
      hδT1 hδC1 hδW1 hδbT01 hδbTM1 hδbC01 hδbCM1
      hlT1 hlC1 hlW1 hlbT01 hlbTM1 hlbC01 hlbCM1 hCvareq j hj
  have hE0v : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k)
      (sub2 Wex W k) (etaSq k) := by
    intro k
    exact hEnn k
  have hCvar0 : 0 ≤ (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) := by
    have h1 : 0 ≤ vT / 1 := div_nonneg hvT hcTv0.le
    have h2 : 0 ≤ vC / 1 := div_nonneg hvC hcCv0.le
    have h3 : 0 ≤ vW / 1 := div_nonneg hvW hcWv0.le
    have h4 : 0 ≤ vbT0 / cBT0 := div_nonneg hvbT0 hcBT0.le
    have h5 : 0 ≤ vbTM / cBTM := div_nonneg hvbTM hcBTM.le
    have h6 : 0 ≤ vbC0 / cBC0 := div_nonneg hvbC0 hcBC0.le
    have h7 : 0 ≤ vbCM / cBCM := div_nonneg hvbCM hcBCM.le
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5) h6) h7
  have hTe_l : (l : ℝ) * dt ≤ Te := by nlinarith [hTe_succ, hdt]
  have hCG0 : 0 ≤ CG := le_trans zero_le_one hCG1
  have hc0 : 0 < c0 := by nlinarith [heps, heps32]
  have hK0 : 0 ≤ (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0) := by
    apply div_nonneg
    · have h1 : 0 ≤ Kmax * 16 := by linarith [hKmax0]
      have h2 : 0 ≤ (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 := sq_nonneg _
      exact mul_nonneg h1 h2
    · exact hc0.le
  have hST0 : 0 ≤ ST := by
    have h0 := hslopeT 0 (Nat.zero_le l)
    have hs : 0 ≤ slopeSq M dx (Tex (0 + 1)) := by
      unfold slopeSq
      exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) hdx.le)
    exact le_trans hs h0
  have hSC0 : 0 ≤ SC := by
    have h0 := hslopeC 0 (Nat.zero_le l)
    have hs : 0 ≤ slopeSq M dx (Caex (0 + 1)) := by
      unfold slopeSq
      exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) hdx.le)
    exact le_trans hs h0
  have hSW0 : 0 ≤ SW := by
    have h0 := hslopeW 0 (Nat.zero_le l)
    have hs : 0 ≤ slopeSq M dx (Wex (0 + 1)) := by
      unfold slopeSq
      exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) hdx.le)
    exact le_trans hs h0
  have hSB00 : 0 ≤ SB0 := by
    have h0 := hb0 0 (Nat.zero_le l)
    have hs : 0 ≤ (muC co nc 0 0) ^ 2 * (dxDiff dx (Caex (0 + 1)) 0) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact le_trans hs h0
  have hSBM0 : 0 ≤ SBM := by
    have h0 := hbM 0 (Nat.zero_le l)
    have hs : 0 ≤ (muC co nc 0 M) ^ 2 * (dxDiff dx (Caex (0 + 1)) (M - 1)) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact le_trans hs h0
  have hSa0 : 0 ≤ Sa := by
    have h0 := hSa 0 (Nat.zero_le l)
    have hs : 0 ≤ dx * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc 0 j) ^ 2 * (DeltaX dx (Caex (0 + 1)) j) ^ 2) := by
      apply mul_nonneg hdx.le
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact le_trans hs h0
  have hSw0 : 0 ≤ Sw := by
    have h0 := hSw 0 (Nat.zero_le l)
    have hs : 0 ≤ dx * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (Wex (0 + 1)) j) ^ 2) := by
      apply mul_nonneg hdx.le
      apply Finset.sum_nonneg
      intro j _
      exact sq_nonneg _
    exact le_trans hs h0
  have hAmaxT0 : 0 ≤ AmaxT := by
    have h0 := hAT3 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (abs_nonneg _) h0
  have hAmaxC0 : 0 ≤ AmaxC := by
    have h0 := hAC3 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (abs_nonneg _) h0
  have hKA0 : 0 ≤ KA := by
    have h0 := hdA4 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (sq_nonneg _) h0
  have hKB0 : 0 ≤ KB := by
    have h0 := hdB4 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (sq_nonneg _) h0
  have hcTm0 : 0 ≤ cTm := le_trans (abs_nonneg _) (hmuT 0 0)
  have hcC0 : 0 ≤ cC := le_trans (abs_nonneg _) (hmu 0 0)
  have hcT0 : 0 ≤ cT := le_trans (abs_nonneg _) (hlam5 0 0)
  have hK1s0 : 0 ≤ K1s := by
    have h0 := hdKe6 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (sq_nonneg _) h0
  have hK2s0 : 0 ≤ K2s := by
    have h0 := hdD6 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (sq_nonneg _) h0
  have hK3s0 : 0 ≤ K3s := by
    have h0 := hdDw6 0 0 (Finset.mem_range.mpr (by omega))
    exact le_trans (sq_nonneg _) h0
  have hK4s0 : 0 ≤ K4s := le_trans (sq_nonneg _) (hdD06 0)
  have hK5s0 : 0 ≤ K5s := le_trans (sq_nonneg _) (hdDM6 0)
  have hc70 : 0 ≤ c7 := by
    have h0 := hJ7b 0 (Nat.zero_le l)
    have hR : 0 ≤ c7 * (dx ^ 2 + dt) := le_trans (abs_nonneg _) h0
    have hpos : 0 < dx ^ 2 + dt := by nlinarith [sq_nonneg dx, hdt]
    by_contra hneg
    have hlt : c7 < 0 := lt_of_not_ge hneg
    have := mul_neg_of_neg_of_pos hlt hpos
    linarith
  have hCD0 : 0 ≤ CD := by
    have h0 := hD2b 0
    have he5 : 0 ≤ epsScale5 eps := by unfold epsScale5; positivity
    have hlT := l2sq_nonneg (M := M) hdx ((fun k => dtDiff dt (hfam k).Tex k) 0)
    have hlC := l2sq_nonneg (M := M) hdx ((fun k => dtDiff dt (hfam k).Caex k) 0)
    have hlW := l2sq_nonneg (M := M) hdx ((fun k => dtDiff dt (hfam k).Wex k) 0)
    have hs1 : 0 ≤ c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0) := mul_nonneg (sq_nonneg _) hlT
    have hs2 : 0 ≤ c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0) := mul_nonneg (sq_nonneg _) hlC
    have hs3 : 0 ≤ c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0) := mul_nonneg (sq_nonneg _) hlW
    have hsum1 : 0 ≤ c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0) + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0) := by
      linarith
    have hL1 : 0 ≤ (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0) + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0)) :=
      mul_nonneg (by linarith) hsum1
    have hKsum : 0 ≤ (K1s + K2s + K3s) / (4 * epsScale5 eps) := by
      apply div_nonneg
      · linarith [hK1s0, hK2s0, hK3s0]
      · linarith
    have hSum2 : 0 ≤ ∑ j ∈ Finset.Ico 1 M, (1 : ℝ) :=
      Finset.sum_nonneg (fun j _ => by norm_num)
    have hL2 : 0 ≤ dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
        * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) :=
      mul_nonneg hdx.le (mul_nonneg hKsum hSum2)
    have hL : 0 ≤ (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Tex k) 0)
        + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Caex k) 0) + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt (hfam k).Wex k) 0))
        + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
            * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ))) := add_nonneg hL1 hL2
    have hR : 0 ≤ CD * D2 := le_trans hL h0
    by_contra hn
    have hlt : CD < 0 := lt_of_not_ge hn
    have := mul_neg_of_neg_of_pos hlt hD2pos
    linarith
  have hT1nn0 : ∀ k, 0 ≤ Tseq M dx p.Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
    intro k
    exact Tseq_nonneg (M := M) hdx (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k (hEta6 k)
  have hT2k_nn : ∀ k, 0 ≤ (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k := hT1nn0

  have hT2pw : ∀ k, (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k ≤ Tseq M dx p.Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
    intro k
    exact le_refl _
  have hT2nn : ∀ m ≤ l, 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k) := by
    intro m hm
    apply mul_nonneg hdt.le
    apply Finset.sum_nonneg
    intro k hk
    exact hT1nn0 k
  have hgradT : ∀ k, 0 ≤ gradT dx co nc Tex T k (k + 1) := by
    intro k
    unfold gradT
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2) := by
      linarith [hwT k j hj]
    have hmul : 0 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hgradC : ∀ k, 0 ≤ gradC dx co nc Caex Ca k (k + 1) := by
    intro k
    unfold gradC
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2) := by
      linarith [hwC k j hj]
    have hmul : 0 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hgradW : ∀ k, 0 ≤ gradW dx co Wex W k (k + 1) := by
    intro k
    unfold gradW
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.Dw k j := by linarith [hwW k j hj]
    have hmul : 0 ≤ co.Dw k j * (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have heps6 : eps ≤ 1 / 6 := by linarith [heps32, hc01]
  have heps1 : eps ≤ 3 := by linarith [heps6]
  have hrhoT : 0 ≤ p.rho := p.hrho.le
  have heps0T : p.eps0 < 1 := p.heps0_lt_one
  have hRf : 0 < p.Rf := p.hRf
  have hbnd_any : ∀ k m, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k m := by
    intro k m
    unfold Bnd
    have hT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0) :=
      div_nonneg (le_trans hmuTminT (hmuTlowT k 0))
        (mul_pos (by norm_num) p.hRt0).le
    have hTM : 0 ≤ muT co nc k M / (2 * RtM p) :=
      div_nonneg (le_trans hmuTminT (hmuTlowT k M))
        (mul_pos (by norm_num) (RtM_pos p)).le
    have hC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0) :=
      div_nonneg (le_trans hmuCminT (hmuClowT k 0))
        (mul_pos (by norm_num) p.hRd0).le
    have hCM : 0 ≤ muC co nc k M / (2 * RdM p) :=
      div_nonneg (le_trans hmuCminT (hmuClowT k M))
        (mul_pos (by norm_num) (RdM_pos p)).le
    have h1 : 0 ≤ (muT co nc k 0 / (2 * p.Rt0)) * (sub2 Tex T m 0) ^ 2 :=
      mul_nonneg hT0 (sq_nonneg _)
    have h2 : 0 ≤ (muT co nc k M / (2 * RtM p)) * (sub2 Tex T m M) ^ 2 :=
      mul_nonneg hTM (sq_nonneg _)
    have h3 : 0 ≤ (muC co nc k 0 / (2 * p.Rd0)) * (sub2 Caex Ca m 0) ^ 2 :=
      mul_nonneg hC0 (sq_nonneg _)
    have h4 : 0 ≤ (muC co nc k M / (2 * RdM p)) * (sub2 Caex Ca m M) ^ 2 :=
      mul_nonneg hCM (sq_nonneg _)
    exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
  have hbnd : ∀ k, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k (k + 1) := by
    intro k
    exact hbnd_any k (k + 1)
  have hbnd0 : ∀ k, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k k := by
    intro k
    exact hbnd_any k k
  have hgradT_all : ∀ k m, 0 ≤ gradT dx co nc Tex T k m := by
    intro k m
    unfold gradT
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2) := by
      linarith [hwT k j hj]
    have hmul : 0 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Tex T m) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hgradC_all : ∀ k m, 0 ≤ gradC dx co nc Caex Ca k m := by
    intro k m
    unfold gradC
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2) := by
      linarith [hwC k j hj]
    have hmul : 0 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (sub2 Caex Ca m) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hgradW_all : ∀ k m, 0 ≤ gradW dx co Wex W k m := by
    intro k m
    unfold gradW
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.Dw k j := by linarith [hwW k j hj]
    have hmul : 0 ≤ co.Dw k j * (dxDiff dx (sub2 Wex W m) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hgrad_all : ∀ k m, 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k m := by
    intro k m
    unfold Hgrad
    have h1 := hgradT_all k m
    have h2 := hgradC_all k m
    have h3 := hgradW_all k m
    exact div_nonneg (add_nonneg (add_nonneg h1 h2) h3) (by norm_num)
  have hbdy_eq : ∀ k m, Hbdy p dx co nc Tex T Caex Ca Wex W k m
      = Hgrad dx co nc Tex T Caex Ca Wex W k m
        + Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
            (Caex := Caex) (T := T) (Ca := Ca) k m := by
    intro k m
    unfold Hbdy Bnd
    ring
  have hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k := by
    intro k
    cases k with
    | zero =>
        rw [Hglob_zero, hbdy_eq 0 0]
        exact add_nonneg (hgrad_all 0 0) (hbnd_any 0 0)
    | succ n =>
        rw [Hglob_succ n, hbdy_eq n (n + 1)]
        exact add_nonneg (hgrad_all n (n + 1)) (hbnd_any n (n + 1))
  have l2sq_zero_of_eq_zero : ∀ (v : Grid), l2sq M dx v = 0 → ∀ j ≤ M, v j = 0 := by
    intro v hv j hj
    have hmem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hnn : ∀ i ∈ Finset.range (M + 1), 0 ≤ wMac M dx i * v i ^ 2 := by
      intro i _
      have hw := wMac_ge (M := M) hdx i
      have hw0 : 0 ≤ wMac M dx i := le_trans (by linarith only [hdx]) hw
      exact mul_nonneg hw0 (sq_nonneg _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hv j hmem
    have hwpos : 0 < wMac M dx j :=
      lt_of_lt_of_le (by linarith only [hdx]) (wMac_ge (M := M) hdx j)
    have hv2 : v j ^ 2 = 0 := by
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h (ne_of_gt hwpos)
      · exact h
    exact sq_eq_zero_iff.mp hv2
  have hE0zero : (Eseq35 M dx Tex T Caex Ca Wex W etaSq) 0 = 0 := by
    have hle : (Eseq35 M dx Tex T Caex Ca Wex W etaSq) 0 ≤ 0 := by
      have h := h2layer 0 (by omega)
      simpa using h
    have hge : 0 ≤ (Eseq35 M dx Tex T Caex Ca Wex W etaSq) 0 := by
      exact hE0v 0
    exact le_antisymm hle hge
  have hE0expr : E0 M dx (sub2 Tex T 0) (sub2 Caex Ca 0)
      (sub2 Wex W 0) (etaSq 0) = 0 := by
    exact hE0zero
  have hsum0 : l2sq M dx (sub2 Tex T 0) + l2sq M dx (sub2 Caex Ca 0)
      + l2sq M dx (sub2 Wex W 0) + etaSq 0 = 0 := by
    simpa [E0] using hE0expr
  have hlT : l2sq M dx (sub2 Tex T 0) = 0 := by
    have h1 := l2sq_nonneg (M := M) hdx (sub2 Tex T 0)
    have h2 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca 0)
    have h3 := l2sq_nonneg (M := M) hdx (sub2 Wex W 0)
    have h4 := hEtaSqN 0
    linarith only [hsum0, h1, h2, h3, h4]
  have hlC : l2sq M dx (sub2 Caex Ca 0) = 0 := by
    have h1 := l2sq_nonneg (M := M) hdx (sub2 Tex T 0)
    have h2 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca 0)
    have h3 := l2sq_nonneg (M := M) hdx (sub2 Wex W 0)
    have h4 := hEtaSqN 0
    linarith only [hsum0, h1, h2, h3, h4]
  have hlW : l2sq M dx (sub2 Wex W 0) = 0 := by
    have h1 := l2sq_nonneg (M := M) hdx (sub2 Tex T 0)
    have h2 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca 0)
    have h3 := l2sq_nonneg (M := M) hdx (sub2 Wex W 0)
    have h4 := hEtaSqN 0
    linarith only [hsum0, h1, h2, h3, h4]
  have hT0j : ∀ j ≤ M, sub2 Tex T 0 j = 0 :=
    fun j hj => l2sq_zero_of_eq_zero _ hlT j hj
  have hC0j : ∀ j ≤ M, sub2 Caex Ca 0 j = 0 :=
    fun j hj => l2sq_zero_of_eq_zero _ hlC j hj
  have hW0j : ∀ j ≤ M, sub2 Wex W 0 j = 0 :=
    fun j hj => l2sq_zero_of_eq_zero _ hlW j hj
  have hgradT0 : gradT dx co nc Tex T 0 0 = 0 := by
    unfold gradT
    apply Finset.sum_eq_zero
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hdj : dxDiff dx (sub2 Tex T 0) j = 0 := by
      unfold dxDiff
      rw [hT0j j (Nat.le_of_lt hjM), hT0j (j + 1) (Nat.succ_le_of_lt hjM)]
      ring
    simp [hdj]
  have hgradC0 : gradC dx co nc Caex Ca 0 0 = 0 := by
    unfold gradC
    apply Finset.sum_eq_zero
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hdj : dxDiff dx (sub2 Caex Ca 0) j = 0 := by
      unfold dxDiff
      rw [hC0j j (Nat.le_of_lt hjM), hC0j (j + 1) (Nat.succ_le_of_lt hjM)]
      ring
    simp [hdj]
  have hgradW0 : gradW dx co Wex W 0 0 = 0 := by
    unfold gradW
    apply Finset.sum_eq_zero
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hdj : dxDiff dx (sub2 Wex W 0) j = 0 := by
      unfold dxDiff
      rw [hW0j j (Nat.le_of_lt hjM), hW0j (j + 1) (Nat.succ_le_of_lt hjM)]
      ring
    simp [hdj]
  have hHgrad0 : Hgrad dx co nc Tex T Caex Ca Wex W 0 0 = 0 := by
    unfold Hgrad
    rw [hgradT0, hgradC0, hgradW0]
    norm_num
  have hBnd0 : Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) 0 0 = 0 := by
    unfold Bnd
    rw [hT0j 0 (Nat.zero_le M), hT0j M (le_refl M),
      hC0j 0 (Nat.zero_le M), hC0j M (le_refl M)]
    simp
  have hH0' : Hglob p dx co nc Tex T Caex Ca Wex W 0 = 0 := by
    rw [Hglob_zero, hbdy_eq 0 0, hHgrad0, hBnd0]
    ring
  have hY0 : Hglob p dx co nc Tex T Caex Ca Wex W 0 + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) 0 = 0 := by
    rw [hH0', hE0zero]
    exact add_zero 0
  have hAT2 : ∀ k ≤ l, 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
      * ((muT co nc k j + muT co nc k (j + 1)) / 2)
      * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx := by
    intro k hk
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2) := by
      linarith [hwT k j hj]
    have hmul : 0 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hAC2 : ∀ k ≤ l, 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
      * ((muC co nc k j + muC co nc k (j + 1)) / 2)
      * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx := by
    intro k hk
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2) := by
      linarith [hwC k j hj]
    have hmul : 0 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hAW2 : ∀ k ≤ l, 0 ≤ ∑ j ∈ Finset.range M,
      co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx := by
    intro k hk
    apply Finset.sum_nonneg
    intro j hj
    have hw0 : 0 ≤ co.Dw k j := by linarith [hwW k j hj]
    have hmul : 0 ≤ co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 :=
      mul_nonneg hw0 (sq_nonneg _)
    exact mul_nonneg hmul hdx.le
  have hC1nn : 0 ≤ C1coef eps CG cTm cC dt :=
    C1coef_nonneg heps hdt hCG0 hcTm0 hcC0
  have hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt :=
    C5coef_nonneg heps hdt hEc hcT0 hcTm0 hcC0
  have hK3nn : 0 ≤ C3K eps cTm cC AmaxT AmaxC KCa KW :=
    C3K_nonneg heps hcTm0 hcC0 hAmaxT0 hAmaxC0 hKCa hKW
  have hTe0 : 0 ≤ Te := by
    have h : 0 ≤ (l : ℝ) * dt := mul_nonneg (Nat.cast_nonneg l) hdt.le
    linarith [hTe_l]
  have hK1nn : 0 ≤ C1const p.Rf Cb S D n1 n2 := C1const_nonneg hRf hCb
  have hK4nn : 0 ≤ C4K eps cTm cC KA KB KD KW ST SC Sa Sw :=
    C4K_nonneg heps hcTm0 hcC0 hKA0 hKB0 hKD hKW hST0 hSC0 hSa0 hSw0
  have hK5nn : 0 ≤ C5K CD D2 := C5K_nonneg hCD0 hD2pos.le
  have hK6nn : 0 ≤ C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt :=
    C6K_nonneg hdx heps hK1s0 hK2s0 hK3s0 hK4s0 hK5s0 hST0 hSC0 hSW0 hSB00 hSBM0 hTe0 hdt.le
  have hK7nn : 0 ≤ C7const c7 Te dx dt := C7const_nonneg hc70 hdt.le hTe0
  have hCsum_nn : 0 ≤ (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM)) := by
    exact hCCsum_nonneg hdt hC1nn hC5nn hCnn hK3nn hCvar0
  have hM0pos : 0 < ((max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0) + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM))) + (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0) := by
    have hCE : 0 ≤ (hCCE eps CG cTm cC dt Ec cT) := by
      exact hCCE_nonneg hdt.le hC1nn hC5nn
    have hbase : 0 < 1 / 2 + (hCCE eps CG cTm cC dt Ec cT) := add_pos_of_pos_of_nonneg (by norm_num) hCE
    have hKpos : 0 < (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0) := by
      apply div_pos
      · have h16 : 0 < Kmax * 16 := by exact mul_pos (by linarith only [hKmax0]) (by norm_num)
        exact mul_pos h16 (pow_pos hbase 2)
      · exact hc0
    have hmax : 0 ≤ max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0 := le_max_right _ _
    have hsum_nonneg : 0 ≤ max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0 + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM)) := add_nonneg hmax hCsum_nn
    exact add_pos_of_nonneg_of_pos hsum_nonneg hKpos
  have hM2_nn : 0 ≤ (hCM2 D2 dt Te (C1const p.Rf Cb S D n1 n2) (C4K eps cTm cC KA KB KD KW ST SC Sa Sw) (C5K CD D2) (C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt) (C7const c7 Te dx dt)) := by
    exact hCM2_nonneg hD2pos hTe0 hdt.le hK1nn hK4nn hK5nn hK6nn hK7nn
  have hC' : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), ((fun k => C1expr (M := M) (N := N) (dx := dx) (dt := dt)
        (Rf := p.Rf) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
        (Wex := Wex) (W := W) (eps := eps) (CG := CG) (cTm := cTm) (cC := cC)
        (Cb := Cb) (S := S) (D := D) (n1 := n1) (n2 := n2) etaSq k) k + (fun k => C2expr (p := p) (dx := dx) (dt := dt)
        (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex)
        (Ca := Ca) (Wex := Wex) (W := W) k C) k + (fun k => C3expr (dx := dx) (co := co) (nc := nc)
        (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC) (KCa := KCa)
        (KW := KW) (cTm := cTm) (cC := cC) k) k + (fun k => C4expr (dx := dx) (co := co) (nc := nc)
        (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps) (KA := KA)
        (KB := KB) (KD := KD) (KW := KW) (cTm := cTm) (cC := cC) k) k + (fun k => C5expr (M := M) (N := N) (dx := dx) (dt := dt)
        (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex)
        (Ca := Ca) (Wex := Wex) (W := W) (eps := eps) (Ec := Ec) (cT := cT)
        (cTm := cTm) (cC := cC) (CD := CD) (D2 := D2) etaSq k) k))
          + (fun m => C6seq (dx := dx) (dt := dt) (co := co)
        (nc := nc) (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps)
        (K1 := K1s) (K2 := K2s) (K3 := K3s) (K4 := K4s) (K5 := K5s)
        (cTm := cTm) (cC := cC) m) m + (fun m => C7seq c7 Te dx dt m) m
        ≤ (hCCE eps CG cTm cC dt Ec cT) * ((Eseq35 M dx Tex T Caex Ca Wex W etaSq) (m + 1) + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) m)
          + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM)) * dt * (∑ k ∈ Finset.range (m + 1),
              (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) k))
          + (hCM2 D2 dt Te (C1const p.Rf Cb S D n1 n2) (C4K eps cTm cC KA KB KD KW ST SC Sa Sw) (C5K CD D2) (C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt) (C7const c7 Te dx dt)) * D2 := by
    intro m hm
    have h := hC_of_all_slots (n1 := n1) (n2 := n2) (S := S) (D := D) hdx hdt hRf heps hM hTe_l hD2pos hCnn hCvar0
      hCG0 hCb hcTm0 hcC0 hcT0 hEc hCD0 hc70 hAmaxT0 hAmaxC0 hKCa hKW hKA0 hKB0 hKD
      hK1s0 hK2s0 hK3s0 hK4s0 hK5s0 hST0 hSC0 hSW0 hSB00 hSBM0 hSa0 hSw0
      hE0v hHnn hmuT hmu hwT hwC hwW hgradT hgradC hgradW hbnd hbnd0
      hslopeT hslopeC hslopeW hb0 hbM hSa hSw hvar' m hm
    simpa [Eseq35, hCCE, hCCsum, hCM2] using h
  have h7' : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), (fun k => FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M) (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M) (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M)) k)
        ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k)) + (fun m => C7seq c7 Te dx dt m) m := by
    intro m hm
    have hJ7eq : ∀ k, FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W)
        (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M)
        (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M)
        (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M) = (fun k => FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M) (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M) (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M)) k := by
      intro k
      simp [hTex k, hCaex k, hWex k]
    have hJ7bd : ∀ k ≤ l,
        |FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W)
            (Tex := Tex) (Caex := Caex) (Wex := Wex) k
            (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M)
            (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M)
            (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M)|
          ≤ c7 * (dx ^ 2 + dt) := by
      intro k hk
      rw [hJ7eq k]
      exact hJ7b k hk
    have hHnn' : ∀ m ≤ l, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) :=
      fun m _ => hHnn (m + 1)
    have h := h7_of_J7_le_const_l_te (M := M) (N := N) (p := p) (dx := dx)
      (dt := dt) (Rf := p.Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps) (c := c7) (Te := Te)
      (fun k => dx / 2 * (hfam k).R1 0) (fun k => dx / 2 * (hfam k).R1 M)
      (fun k => dx / 2 * (hfam k).R2 0) (fun k => dx / 2 * (hfam k).R2 M)
      (fun k => dx / 2 * (hfam k).R3 0) (fun k => dx / 2 * (hfam k).R3 M)
      (T2 := (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq)) heps.le hdt.le hc70 hTe_succ hJ7bd hHnn' hT2nn m hm
    simpa [hJ7eq] using h
  have h6' : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), (fun k => FVMNew.J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dKeT (hfam k)) (dDCa (hfam k)) (dDwW (hfam k)) (dDnCa (hfam k)) (fun _ => 0)) k)
        ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), Tseq M dx p.Rf
              (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
            + (∑ k ∈ Finset.range (m + 1), (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k)))
          + eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) + (fun m => C6seq (dx := dx) (dt := dt) (co := co)
        (nc := nc) (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps)
        (K1 := K1s) (K2 := K2s) (K3 := K3s) (K4 := K4s) (K5 := K5s)
        (cTm := cTm) (cC := cC) m) m := by
    intro m hm
    have hJ6eq : ∀ k, FVMNew.J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W)
        (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        (dKeT (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))
        (dDnCa (hfam k)) (fun _ => 0) = (fun k => FVMNew.J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dKeT (hfam k)) (dDCa (hfam k)) (dDwW (hfam k)) (dDnCa (hfam k)) (fun _ => 0)) k := by
      intro k
      simp [hTex k, hCaex k, hWex k]
    have h := h6_of_J6_le_ledger_C6seq
      (dKe := fun k => dKeT (hfam k)) (dD := fun k => dDCa (hfam k))
      (dDw := fun k => dDwW (hfam k)) (dDn := fun k => dDnCa (hfam k))
      (dDwn := fun _ _ => 0) (dtEtaSq := dtEtaSq) (T2 := (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq))
      (K1 := K1s) (K2 := K2s) (K3 := K3s) (K4 := K4s) (K5 := K5s)
      hdx hdt.le hM heps hK1s0 hK2s0 hK3s0 hK4s0 hK5s0 hcTm0 hcC0 hmuT hmu
      hEta6 hdKe6 hdD6 hdDw6 hdD06 hdDM6 hT2nn (fun m _ => hHnn (m + 1)) m hm
    simpa [hJ6eq] using h
  have hT2le' : ∀ m, m ≤ l →
      dt * (∑ k ∈ Finset.range (m + 1), (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx p.Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) :=
    hT2le_of_pointwise_le (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) hdt.le hT2pw
  have h4' : ∀ k ≤ l, (fun k => FVMNew.J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dAT (hfam k)) (dBCa (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))) k ≤ eps * Tseq M dx p.Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + (fun k => C4expr (dx := dx) (co := co) (nc := nc)
        (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps) (KA := KA)
        (KB := KB) (KD := KD) (KW := KW) (cTm := cTm) (cC := cC) k) k := by
    intro k hk
    have hJ4eq : ∀ k, FVMNew.J4 dx dt M co nc (T := T) (Ca := Ca) (W := W)
        (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        (dAT (hfam k)) (dBCa (hfam k)) (dDCa (hfam k)) (dDwW (hfam k)) = (fun k => FVMNew.J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k (dAT (hfam k)) (dBCa (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))) k := by
      intro k
      simp [hTex k, hCaex k, hWex k]
    have h := h4_of_J4_le_ledger (p := p) (dx := dx) (dt := dt) (Rf := p.Rf)
      (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
      (Caex := Caex) (Wex := Wex) (dA := fun k => dAT (hfam k))
      (dB := fun k => dBCa (hfam k)) (dD := fun k => dDCa (hfam k))
      (dDw := fun k => dDwW (hfam k)) (dtEtaSq := dtEtaSq) (KA := KA) (KB := KB)
      (KD := KD) (KW := KW) hdx heps hKA0 hKB0 hKD hKW hcTm0 hcC0 hmuT hmu
      hEta6 hdA4 hdB4 hdD4 hdDw4 k hk
    simpa [hJ4eq, C4expr] using h
  have h3' : ∀ k ≤ l,
      J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        ≤ eps * Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + (fun k => C3expr (dx := dx) (co := co) (nc := nc)
        (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC) (KCa := KCa)
        (KW := KW) (cTm := cTm) (cC := cC) k) k := by
    intro k hk
    have h := h3_of_J3_le_ledger (p := p) (dx := dx) (dt := dt) (Rf := p.Rf)
      (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
      (Caex := Caex) (Wex := Wex) (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC)
      (KCa := KCa) (KW := KW) (cTm := cTm) (cC := cC) (dtEtaSq := dtEtaSq)
      hdx heps hAmaxT0 hAmaxC0 hKCa hKW hcTm0 hcC0 hmuT hmu hEta6 hAT3 hAC3 hDivD3 hDivW3 k hk
    simpa [C3expr] using h
  have hE0h : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k)
      (sub2 Wex W k) (etaSq k) := by
    intro k
    exact hEnn k
  have hc1 : 0 ≤ c1 := le_trans (abs_nonneg _) (hCv5 0 0)
  have hc2 : 0 ≤ c2 := le_trans (abs_nonneg _) (heps2b 0 0)
  have hc3 : 0 ≤ c3 := le_trans (abs_nonneg _) (hrho5 0 0)
  have hA0' : 0 ≤ max A 0 := le_max_right _ _
  have hB0' : 0 ≤ max B 0 := le_max_right _ _
  have hAC' : max A 0 ≤ CG := max_le hAC hCG0
  have hBC' : max B 0 ≤ CG := max_le hBC hCG0
  have hG' : ∀ k j, |dGamCE co k (fun j => (fun k => (hfam k).GamE) k j) (fun j => (fun k => (hfam k).dTGamE) k j) (fun j => (fun k => (hfam k).HE) k j) Tex T Caex Ca j|
      ≤ Ec * (|sub2 Tex T k j| + |sub2 Caex Ca k j| + |sub2 Wex W k j|)
        + Δt * ((max A 0) * |dtDiff dt (sub2 Tex T) k j|
          + (max B 0) * |dtDiff dt (sub2 Caex Ca) k j|) := by
    intro k j
    have hh := hG5 k j
    have hAle : A ≤ max A 0 := le_max_left _ _
    have hBle : B ≤ max B 0 := le_max_left _ _
    have ha : 0 ≤ |dtDiff dt (sub2 Tex T) k j| := abs_nonneg _
    have hb : 0 ≤ |dtDiff dt (sub2 Caex Ca) k j| := abs_nonneg _
    have hAa : A * |dtDiff dt (sub2 Tex T) k j| ≤ (max A 0) * |dtDiff dt (sub2 Tex T) k j| :=
      mul_le_mul_of_nonneg_right hAle ha
    have hBb : B * |dtDiff dt (sub2 Caex Ca) k j| ≤ (max B 0) * |dtDiff dt (sub2 Caex Ca) k j| :=
      mul_le_mul_of_nonneg_right hBle hb
    have hstep := mul_le_mul_of_nonneg_left (add_le_add hAa hBb) hΔt
    linarith only [hh, hstep]
  have h5' : ∀ k ≤ l,
      J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (dGamCE co k (fun j => (fun k => (hfam k).GamE) k j) (fun j => (fun k => (hfam k).dTGamE) k j) (fun j => (fun k => (hfam k).HE) k j)
            Tex T Caex Ca)
          ((fun k => (hfam k).CvE) k) ((fun k => dtDiff dt (hfam k).Tex k) k) ((fun k => (hfam k).epsE) k) ((fun k => dtDiff dt (hfam k).Caex k) k) ((fun k j => p.rho * (1 - (hfam k).epsE j)) k) ((fun k => dtDiff dt (hfam k).Wex k) k)
          ((fun k => (hfam k).R1) k) ((fun k => (hfam k).R2) k) ((fun k => (hfam k).R3) k)
        ≤ 2 * eps * Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + (fun k => C5expr (M := M) (N := N) (dx := dx) (dt := dt)
        (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex)
        (Ca := Ca) (Wex := Wex) (W := W) (eps := eps) (Ec := Ec) (cT := cT)
        (cTm := cTm) (cC := cC) (CD := CD) (D2 := D2) etaSq k) k := by
    intro k hk
    have h := h5_of_J5_le_est_assembled (M := M) (N := N) (p := p) (dx := dx)
      (dt := dt) (Rf := p.Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex)
      (dGam := fun k => dGamCE co k (fun j => (fun k => (hfam k).GamE) k j) (fun j => (fun k => (hfam k).dTGamE) k j) (fun j => (fun k => (hfam k).HE) k j) Tex T Caex Ca)
      (CvEx := (fun k => (hfam k).CvE)) (dTEx := (fun k => dtDiff dt (hfam k).Tex k)) (epsEx := (fun k => (hfam k).epsE)) (dCaEx := (fun k => dtDiff dt (hfam k).Caex k))
      (rhosEx := (fun k j => p.rho * (1 - (hfam k).epsE j))) (dWEx := (fun k => dtDiff dt (hfam k).Wex k)) (R1 := (fun k => (hfam k).R1)) (R2 := (fun k => (hfam k).R2)) (R3 := (fun k => (hfam k).R3))
      (eps := eps) (Ec := Ec) (Δt := Δt) (A := max A 0) (B := max B 0) (CG := CG)
      (cT := cT) (cTm := cTm) (cC := cC) (c1 := c1) (c2 := c2) (c3 := c3)
      (K1 := K1s) (K2 := K2s) (K3 := K3s) (CD := CD)
      (dtEtaSq := dtEtaSq) (etaSq := etaSq) (D2 := D2)
      hdx hdt heps heps1 hEc hΔt hA0' hB0' hAC' hBC' hCG1 hCGt hcT0 hcTm0 hcC0
      hc1 hc2 hc3 hK1s0 hK2s0 hK3s0 hEta6 hEtaSqN (fun k => hEtaSqN (k + 1))
      hG' hlam5 hmuT hmu hCv5 heps2b hrho5 hR1b hR2b hR3b hD2b
      hE0h (fun k => hE0h (k + 1)) hT1nn0 k hk
    simpa [C5expr, C5coef, add_assoc] using h
  have h1' : ∀ k ≤ l,
      J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
          (tq k) (tR k)
          (fun j => dGamS p co nc k (fun j => (fun k => (hfam k).GamSExact) k j) Tex T Caex Ca j)
          (fun _ => 0)
        ≤ eps * (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k) + (fun k => C1expr (M := M) (N := N) (dx := dx) (dt := dt)
        (Rf := p.Rf) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
        (Wex := Wex) (W := W) (eps := eps) (CG := CG) (cTm := cTm) (cC := cC)
        (Cb := Cb) (S := S) (D := D) (n1 := n1) (n2 := n2) etaSq k) k := by
    intro k hk
    have h := h1_of_J1_le_est (M := M) (N := N) (p := p) (dx := dx)
      (dt := dt) (Rf := p.Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k) (tq k) (tR k)
      (fun j => dGamS p co nc k (fun j => (fun k => (hfam k).GamSExact) k j) Tex T Caex Ca j)
      (q := q k) (Rb := Rb k) (n1 := n1) (n2 := n2) (Cb := Cb) (S := S) (D := D)
      (eps := eps) (cTm := cTm) (cC := cC) (CG := CG)
      (etaSq := etaSq) (dtEtaSq := dtEtaSq) (T2 := (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k)
      hdx hdt heps hRf hCb hcTm0 hcC0 hCG0 (fun j => hmuT k j) (fun j => hmu k j)
      (hqeq1 k hk) (htR1 k hk) (hq21 k hk) (hRb21 k hk)
      (hGerr1 k hk) (hEtaSqN k) (hEtaSqN (k + 1)) (hT1nn0 k) (hT2k_nn k)
    simpa [Eseq35, C1expr, C1const, C1coef] using h
  have hJ2' : ∀ k ≤ l,
      J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k) ≤ (fun k => J2RHSOf (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k) k := by
    intro k hk
    exact le_rfl
  have h2' : ∀ k ≤ l, (fun k => J2RHSOf (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k) k ≤ eps * (Tseq M dx p.Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k) + (fun k => C2expr (p := p) (dx := dx) (dt := dt)
        (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex)
        (Ca := Ca) (Wex := Wex) (W := W) k C) k := by
    intro k hk
    have h := h2_of_J2_le_j2form (p := p) (dx := dx) (dt := dt)
      (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
      (Caex := Caex) (Wex := Wex) (k := k) hdx hdt hM
      (hAT2 k hk) (hAC2 k hk) (hAW2 k hk)
      (eps := eps) (C := C) (T2 := (Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i) (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq) k) dtEtaSq (hcap2 k hk)
    simpa [C2expr] using h
  have hradT : ∀ k, (fun k => 2 / p.Rf ^ 2 * dtEtaSq k) k = 2 / p.Rf ^ 2 * dtEtaSq k := fun _ => rfl
  have hTseq' : ∀ k ≤ l,
      c0 * Tseq M dx p.Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + (fun k => 2 / p.Rf ^ 2 * dtEtaSq k) k := by
    intro k hk
    exact hTseq_of_coeff_bounds_rad (M := M) (N := N) (p := p) (dx := dx)
      (dt := dt) (Rf := p.Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) (radLHS := (fun k => 2 / p.Rf ^ 2 * dtEtaSq k))
      (Cmin := CminT) (muTmin := muTminT) (epsMin := epsMinT)
      (muCmin := muCminT) (eps0 := p.eps0) (c0 := c0) (dtEtaSq := dtEtaSq)
      hdx hCminT hmuTminT hepsMinT hmuCminT hrhoT heps0T hc0.le hc0cmacT
      hc01 hEta6 hCvT hmuTlowT hepslowT hmuClowT hWepsT hradT k hk
  have hCE0 : 0 ≤ (hCCE eps CG cTm cC dt Ec cT) := by
    exact hCCE_nonneg hdt.le hC1nn hC5nn
  have hCend : 0 < 1 / 2 + (hCCE eps CG cTm cC dt Ec cT) := by linarith
  have hKeq : (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0) = (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0) := rfl
  have hH2' : H2Absorb (Eseq35 M dx Tex T Caex Ca Wex W etaSq) (fun k => Tseq M dx p.Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) c0 (hCCE eps CG cTm cC dt Ec cT) (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0) dt l :=
    hH2_of_perLayer (T := fun k => Tseq M dx p.Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      hc0 hCend hdt.le hKmax0 hT1nn0 hEnn h2layer hKeq
  have hGam : ∀ k, (hfam k).GamE = (fun k => (hfam k).GamE) k := fun _ => rfl
  have hdTGam : ∀ k, (hfam k).dTGamE = (fun k => (hfam k).dTGamE) k := fun _ => rfl
  have hHE : ∀ k, (hfam k).HE = (fun k => (hfam k).HE) k := fun _ => rfl
  have hGS : ∀ k, (hfam k).GamSExact = (fun k => (hfam k).GamSExact) k := fun _ => rfl
  have hR1 : ∀ k, (hfam k).R1 = (fun k => (hfam k).R1) k := fun _ => rfl
  have hR2 : ∀ k, (hfam k).R2 = (fun k => (hfam k).R2) k := fun _ => rfl
  have hR3 : ∀ k, (hfam k).R3 = (fun k => (hfam k).R3) k := fun _ => rfl
  have hCvE : ∀ k, (hfam k).CvE = (fun k => (hfam k).CvE) k := fun _ => rfl
  have hdTEx : ∀ k, dtDiff dt (hfam k).Tex k = (fun k => dtDiff dt (hfam k).Tex k) k := fun _ => rfl
  have hepsE : ∀ k, (hfam k).epsE = (fun k => (hfam k).epsE) k := fun _ => rfl
  have hdCaEx : ∀ k, dtDiff dt (hfam k).Caex k = (fun k => dtDiff dt (hfam k).Caex k) k := fun _ => rfl
  have hrhosEx : ∀ k, (fun j => p.rho * (1 - (hfam k).epsE j)) = (fun k j => p.rho * (1 - (hfam k).epsE j)) k := fun _ => rfl
  have hdWEx : ∀ k, dtDiff dt (hfam k).Wex k = (fun k => dtDiff dt (hfam k).Wex k) k := fun _ => rfl
  have hJ4 : ∀ k, FVMNew.J4 dx dt M co nc (T := T) (Ca := Ca) (W := W)
      (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
      (dAT (hfam k)) (dBCa (hfam k)) (dDCa (hfam k)) (dDwW (hfam k)) =
      (fun k => FVMNew.J4 dx dt M co nc (T := T) (Ca := Ca) (W := W)
      (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
      (dAT (hfam k)) (dBCa (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))) k := fun _ => rfl
  have hJ6 : ∀ k, FVMNew.J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W)
      (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
      (dKeT (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))
      (dDnCa (hfam k)) (fun _ => 0) =
      (fun k => FVMNew.J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W)
      (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
      (dKeT (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))
      (dDnCa (hfam k)) (fun _ => 0)) k := fun _ => rfl
  have hJ7 : ∀ k, FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W)
      (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
      (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M)
      (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M)
      (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M) =
      (fun k => FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W)
      (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
      (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M)
      (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M)
      (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M)) k := fun _ => rfl
  exact theorem1_of_exactFamily
    hfam hs hlN hTex hCaex hWex hGam hdTGam hHE hGS hCvE hdTEx hepsE
    hdCaEx hrhosEx hdWEx hR1 hR2 hR3 hJ4 hJ6 hJ7 hrad hdx hdt hM hc0 hc01
    heps heps6 heps32 hTe_l hCvar0 hD2pos.le hM2_nn hCsum_nn hK0 hM0pos hsmall hH0' hHnn
    hEnn hT1nn0 hY0 hTseq' hJ2' hvar' hT2le' h1' h2' h3' h4' h5' h6' h7' hC' hH2'
end FVMNew
