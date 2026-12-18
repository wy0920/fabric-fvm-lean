import FVMNew.Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36
import FVMNew.BridgeG2
import FVMNew.BridgeG2Family
import FVMNew.SampledG2Core

namespace FVMNew

open FVM

set_option maxHeartbeats 1000000

theorem theorem1_of_exactFamily_red36_sampledG2Core {M N : ℕ} {p : Params} {dx dt : ℝ}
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
    (hCore : SampledG2Core p M N dx dt co CminT epsMinT vW AmaxT AmaxC c1 c2 c3 D2)
    (hs : CoupledSchemeNew p M N dx dt co nc T Ca W)
    (hlN : l < N)
    (hJ7b : ∀ k ≤ l, |(fun k => FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := ((hCore.family Tex Caex Wex).hfam k).Tex) (Caex := ((hCore.family Tex Caex Wex).hfam k).Caex) (Wex := ((hCore.family Tex Caex Wex).hfam k).Wex) k (dx / 2 * ((hCore.family Tex Caex Wex).hfam k).R1 0) (dx / 2 * ((hCore.family Tex Caex Wex).hfam k).R1 M) (dx / 2 * ((hCore.family Tex Caex Wex).hfam k).R2 0) (dx / 2 * ((hCore.family Tex Caex Wex).hfam k).R2 M) (dx / 2 * ((hCore.family Tex Caex Wex).hfam k).R3 0) (dx / 2 * ((hCore.family Tex Caex Wex).hfam k).R3 M)) k| ≤ c7 * (dx ^ 2 + dt))
    (hEta6 : ∀ k, 0 ≤ 2 / p.Rf ^ 2 * dtEtaSq k)
    (hdKe6 : ∀ k, ∀ j ∈ Finset.range M, (dKeT ((hCore.family Tex Caex Wex).hfam k) j) ^ 2 ≤ K1s)
    (hdD6 : ∀ k, ∀ j ∈ Finset.range M, (dDCa ((hCore.family Tex Caex Wex).hfam k) j) ^ 2 ≤ K2s)
    (hdDw6 : ∀ k, ∀ j ∈ Finset.range M, (dDwW ((hCore.family Tex Caex Wex).hfam k) j) ^ 2 ≤ K3s)
    (hdD06 : ∀ k, (dDnCa ((hCore.family Tex Caex Wex).hfam k) 0 - dDCa ((hCore.family Tex Caex Wex).hfam k) 0) ^ 2 ≤ K4s)
    (hdDM6 : ∀ k, (dDnCa ((hCore.family Tex Caex Wex).hfam k) M - dDCa ((hCore.family Tex Caex Wex).hfam k) (M - 1)) ^ 2 ≤ K5s)
    (hrad : ∀ k ≤ l, (fun k => 2 / p.Rf ^ 2 * dtEtaSq k) k ≤ tq k + tR k)
    (hc01 : c0 ≤ 1) (heps : 0 < eps)
    (heps32 : eps ≤ c0 / 32)
    (hsmall : (((max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0) + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM))) + (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0)) * dt ≤ 1 / 4)
    (hdA4 : ∀ k, ∀ j ∈ Finset.range M, (dAT ((hCore.family Tex Caex Wex).hfam k) j) ^ 2 ≤ KA)
    (hdB4 : ∀ k, ∀ j ∈ Finset.range M, (dBCa ((hCore.family Tex Caex Wex).hfam k) j) ^ 2 ≤ KB)
    (hdD4 : ∀ k, ∀ j ∈ Finset.Ico 1 M, (divX dx (dDCa ((hCore.family Tex Caex Wex).hfam k)) j) ^ 2 ≤ KD)
    (hdDw4 : ∀ k, ∀ j ∈ Finset.Ico 1 M, (divX dx (dDwW ((hCore.family Tex Caex Wex).hfam k)) j) ^ 2 ≤ KW)
    (hDivD3 : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (divX dx (fun i => co.D_half k i) j) ^ 2 ≤ KCa)
    (hDivW3 : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (divX dx (fun i => co.Dw k i) j) ^ 2 ≤ KW)
    (hΔt : 0 ≤ Δt) (hAC : A ≤ CG) (hBC : B ≤ CG)
    (hCG1 : 1 ≤ CG) (hCGt : CG * Δt ≤ eps / 3)
    (hEtaSqN : ∀ k, 0 ≤ etaSq k)
    (hG5 : ∀ k j, |dGamCE co k (fun j => (fun k => ((hCore.family Tex Caex Wex).hfam k).GamE) k j) (fun j => (fun k => ((hCore.family Tex Caex Wex).hfam k).dTGamE) k j) (fun j => (fun k => ((hCore.family Tex Caex Wex).hfam k).HE) k j) Tex T Caex Ca j|
      ≤ Ec * (|sub2 Tex T k j| + |sub2 Caex Ca k j| + |sub2 Wex W k j|)
        + Δt * (A * |dtDiff dt (sub2 Tex T) k j|
          + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam5 : ∀ k j, |co.lam k j * muT co nc k j| ≤ cT)
    (hR1b : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      ((fun k => ((hCore.family Tex Caex Wex).hfam k).R1) k j * muT co nc k j) ^ 2 ≤ K1s)
    (hR2b : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      ((fun k => ((hCore.family Tex Caex Wex).hfam k).R2) k j * muC co nc k j) ^ 2 ≤ K2s)
    (hR3b : ∀ k, ∀ j ∈ Finset.Ico 1 M, ((fun k => ((hCore.family Tex Caex Wex).hfam k).R3) k j) ^ 2 ≤ K3s)
    (hD2b : ∀ k,
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx ((fun k => dtDiff dt ((hCore.family Tex Caex Wex).hfam k).Tex k) k) + c2 ^ 2 * l2sq M dx ((fun k => dtDiff dt ((hCore.family Tex Caex Wex).hfam k).Caex k) k)
              + c3 ^ 2 * l2sq M dx ((fun k => dtDiff dt ((hCore.family Tex Caex Wex).hfam k).Wex k) k))
            + dx * ((K1s + K2s + K3s) / (4 * epsScale5 eps)
                * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
          ≤ CD * D2)

    (hqeq1 : ∀ k ≤ l, tq k = q k * Rb k)
    (htR1 : ∀ k ≤ l, tR k ≤ 2 / p.Rf ^ 2 * (n2 * n1))
    (hq21 : ∀ k ≤ l, (q k) ^ 2 ≤ 4 / p.Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb21 : ∀ k ≤ l, (Rb k) ^ 2 ≤ Cb * (S ^ 2 + D ^ 2))
    (hGerr1 : ∀ k ≤ l,
      l2sq M dx (fun j => co.lam k j
          * dGamS p co nc k (fun j => (fun k => ((hCore.family Tex Caex Wex).hfam k).GamSExact) k j) Tex T Caex Ca j)
        + l2sq M dx (fun j => dGamS p co nc k (fun j => (fun k => ((hCore.family Tex Caex Wex).hfam k).GamSExact) k j) Tex T Caex Ca j)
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
    (hmuTminT : 0 ≤ muTminT)
    (hmuCminT : 0 ≤ muCminT)
    (hc0cmacT : c0 ≤ cmac CminT muTminT epsMinT muCminT p.rho p.eps0)
    (hmuTlowT : ∀ k j, muTminT ≤ muT co nc k j)
    (hmuClowT : ∀ k j, muCminT ≤ muC co nc k j)
    (hcBT0 : 0 < cBT0) (hcBTM : 0 < cBTM) (hcBC0 : 0 < cBC0) (hcBCM : 0 < cBCM)
    (hδT1 : ∀ k i, i ∈ Finset.range M →
      |coeffT co nc k i - coeffT co nc (k + 1) i| ≤ dt * vT)
    (hδC1 : ∀ k i, i ∈ Finset.range M →
      |coeffC co nc k i - coeffC co nc (k + 1) i| ≤ dt * vC)
    (hδbT01 : ∀ k, |bcT0 p co nc k - bcT0 p co nc (k + 1)| ≤ dt * vbT0)
    (hδbTM1 : ∀ k, |bcTM p co nc k - bcTM p co nc (k + 1)| ≤ dt * vbTM)
    (hδbC01 : ∀ k, |bcC0 p co nc k - bcC0 p co nc (k + 1)| ≤ dt * vbC0)
    (hδbCM1 : ∀ k, |bcCM p co nc k - bcCM p co nc (k + 1)| ≤ dt * vbCM)

    (hlbT01 : ∀ k, cBT0 ≤ bcT0 p co nc k) (hlbTM1 : ∀ k, cBTM ≤ bcTM p co nc k)
    (hlbC01 : ∀ k, cBC0 ≤ bcC0 p co nc k) (hlbCM1 : ∀ k, cBCM ≤ bcCM p co nc k)
    (hD2pos : 0 < D2) (hCnn : 0 ≤ C)
    (hEc : 0 ≤ Ec)

    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hwT : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))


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
              * (∑ k ∈ Finset.range m, ((Eseq35 M dx Tex T Caex Ca Wex W etaSq) (k + 1) + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) k)))
    (hTe_succ : ((l : ℝ) + 1) * dt ≤ Te)
    :
    Hglob p dx co nc Tex T Caex Ca Wex W (l + 1) + (Eseq35 M dx Tex T Caex Ca Wex W etaSq) (l + 1)
        + c0 * dt * (∑ k ∈ Finset.range (l + 1), Tseq M dx p.Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ 4 * (hCM2 D2 dt Te (C1const p.Rf Cb S D n1 n2) (C4K eps cTm cC KA KB KD KW ST SC Sa Sw) (C5K CD D2) (C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt) (C7const c7 Te dx dt)) * Real.exp (8 * (((max (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM) 0) + (hCCsum eps CG cTm cC dt Ec cT (C3K eps cTm cC AmaxT AmaxC KCa KW) C (vT / 1 + vC / 1 + vW / 1 + vbT0 / cBT0 + vbTM / cBTM + vbC0 / cBC0 + vbCM / cBCM))) + (Kmax * 16 * (1 / 2 + (hCCE eps CG cTm cC dt Ec cT)) ^ 2 / c0)) * Te) * D2 := by
  let hG2F := hCore.family Tex Caex Wex
  let hfam := hG2F.hfam
  have hjIco : 1 ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨le_refl 1, by have := hG2F.hM2; omega⟩
  have hKCa : 0 ≤ KCa := le_trans (sq_nonneg _) (hDivD3 0 1 hjIco)
  have hKW : 0 ≤ KW := le_trans (sq_nonneg _) (hDivW3 0 1 hjIco)
  have hKD : 0 ≤ KD := le_trans (sq_nonneg _) (hdD4 0 1 hjIco)
  let hG2 := hG2F.toG2
  have hTex := hG2F.hTex
  have hCaex := hG2F.hCaex
  have hWex := hG2F.hWex
  have hCv5 : ∀ k j, |co.Cv k j - (fun k => (hfam k).CvE) k j| ≤ c1 := by
    intro k j
    have hq := congrFun (congrFun hG2.hcoCv k) j
    have hf := hG2F.hfamCv k j
    simp only at hq hf ⊢
    rw [hq, hf, sub_self, abs_zero]
    exact hG2F.hc1
  have heps2b : ∀ k j, |co.eps k j - (fun k => (hfam k).epsE) k j| ≤ c2 := by
    intro k j
    have hq := congrFun (congrFun hG2.hcoEps k) j
    have hf := hG2F.hfamEps k j
    simp only at hq hf ⊢
    rw [hq, hf, sub_self, abs_zero]
    exact hG2F.hc2
  have hrho5 : ∀ k j, |p.rho * (1 - co.eps k j) - (fun k j => p.rho * (1 - (hfam k).epsE j)) k j| ≤ c3 := by
    intro k j
    have hq := congrFun (congrFun hG2.hcoEps k) j
    have hf := hG2F.hfamEps k j
    simp only at hq hf ⊢
    rw [hq, hf]
    change |p.rho * (1 - sampledEps p hG2.Wtilde dx dt k j)
        - p.rho * (1 - sampledEps p hG2.Wtilde dx dt k j)| ≤ c3
    simpa using hG2F.hc3
  have hdx : 0 < dx := hG2.hdx
  have hdt : 0 < dt := hG2.hdt
  have hM : 1 ≤ M := hG2.hM
  have hCminT : 0 ≤ CminT := by rw [hG2.hCminT]; exact hG2.h2.Cmin_pos.le
  have hepsMinT : 0 ≤ epsMinT := by rw [hG2.hepsMinT]; exact hG2.h2.epsmin_pos.le
  have hCvT := SampledG2.CvT hG2
  have hepslowT := SampledG2.epsLowT hG2
  have hWepsT := SampledG2.epsUpperT hG2
  have hδW1 := SampledG2.δW1 hG2 hdt
  have hwW := SampledG2.WW hG2
  have hAT3 := SampledG2.AT3 hG2 hdt
  have hAC3 := SampledG2.AC3 hG2 hdt
  exact theorem1_of_exactFamily_allSlots_no_h7_h6_t2_h4_h3_h5_h1_h2_tseq_h2_var_red36 hfam hs hlN hTex hCaex hWex hJ7b hEta6 hdKe6 hdD6 hdDw6 hdD06 hdDM6 hrad hdx hdt hM hc01 heps heps32 hTe_succ hsmall hdA4 hdB4 hdD4 hdDw4 hAT3 hAC3 hDivD3 hDivW3 hΔt hAC hBC hCG1 hCGt hEtaSqN hG5 hlam5 hCv5 heps2b hrho5 hR1b hR2b hR3b hD2b hqeq1 htR1 hq21 hRb21 hGerr1 hcap2 hCminT hmuTminT hepsMinT hmuCminT hc0cmacT hCvT hmuTlowT hepslowT hmuClowT hWepsT hcBT0 hcBTM hcBC0 hcBCM hδT1 hδC1 hδW1 hδbT01 hδbTM1 hδbC01 hδbCM1 hlbT01 hlbTM1 hlbC01 hlbCM1 hD2pos hCnn hEc hKCa hKW hKD hmuT hmu hwT hwC hwW hslopeT hslopeC hslopeW hb0 hbM hSa hSw hKmax0 h2layer

alias theorem1_endpoint_of_sampledG2Core := theorem1_of_exactFamily_red36_sampledG2Core

end FVMNew
