import FVMNew.Theorem1FromBudgetFull
import FVMNew.ExactFamily

/-!
# 由精确数据族与论文估计前提推出 Theorem 1

`theorem1_of_exactFamily` 是 `theorem1_of_budget_Full` 的直接 wrapper：
`hE` 和 `hbudget` 由 `ExactFamily` 中的
`masterErrorEqsFull_all_of_exactFamily` / `hbudget_all_of_exactFamily`
从精确数据族 + `CoupledSchemeNew` + 兼容性 + `radLHS ≤ tq+tR` 自动得到；
其余论文估计前提保持原样作为假设。
-/

noncomputable section

open FVM

namespace FVMNew

theorem theorem1_of_exactFamily {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {l : ℕ}
    {radLHS tq tR J4 J6 J7 J2RHS : ℕ → ℝ}
    {CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ}
    {GamEx dTGamEx HEx : ℕ → ℕ → ℝ}
    {GamSExact : ℕ → ℕ → ℝ}
    {dtEtaSq E T2 C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {c0 Cvar eps Te K CE' Csum' M2' D2 : ℝ}
    (hfam : ∀ k, ExactInteriorData p M N dx dt co k)
    (hs : CoupledSchemeNew p M N dx dt co nc T Ca W)
    (hlN : l < N)
    (hTex : ∀ k, (hfam k).Tex = Tex)
    (hCaex : ∀ k, (hfam k).Caex = Caex)
    (hWex : ∀ k, (hfam k).Wex = Wex)
    (hGam : ∀ k, (hfam k).GamE = GamEx k)
    (hdTGam : ∀ k, (hfam k).dTGamE = dTGamEx k)
    (hHE : ∀ k, (hfam k).HE = HEx k)
    (hGS : ∀ k, (hfam k).GamSExact = GamSExact k)
    (hCvE : ∀ k, (hfam k).CvE = CvEx k)
    (hdTEx : ∀ k, dtDiff dt (hfam k).Tex k = dTEx k)
    (hepsE : ∀ k, (hfam k).epsE = epsEx k)
    (hdCaEx : ∀ k, dtDiff dt (hfam k).Caex k = dCaEx k)
    (hrhosEx : ∀ k, (fun j => p.rho * (1 - (hfam k).epsE j)) = rhosEx k)
    (hdWEx : ∀ k, dtDiff dt (hfam k).Wex k = dWEx k)
    (hR1 : ∀ k, (hfam k).R1 = R1 k)
    (hR2 : ∀ k, (hfam k).R2 = R2 k)
    (hR3 : ∀ k, (hfam k).R3 = R3 k)
    (hJ4 : ∀ k, FVMNew.J4 dx dt M co nc (T := T) (Ca := Ca) (W := W)
        (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
        (dAT (hfam k)) (dBCa (hfam k)) (dDCa (hfam k)) (dDwW (hfam k)) = J4 k)
    (hJ6 : ∀ k, FVMNew.J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W)
        (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
        (dKeT (hfam k)) (dDCa (hfam k)) (dDwW (hfam k))
        (dDnCa (hfam k)) (fun _ => 0) = J6 k)
    (hJ7 : ∀ k, FVMNew.J7 dt M co nc (T := T) (Ca := Ca) (W := W)
        (Tex := (hfam k).Tex) (Caex := (hfam k).Caex) (Wex := (hfam k).Wex) k
        (dx / 2 * (hfam k).R1 0) (dx / 2 * (hfam k).R1 M)
        (dx / 2 * (hfam k).R2 0) (dx / 2 * (hfam k).R2 M)
        (dx / 2 * (hfam k).R3 0) (dx / 2 * (hfam k).R3 M) = J7 k)
    (hrad : ∀ k ≤ l, radLHS k ≤ tq k + tR k)
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (heps : 0 < eps) (heps6 : eps ≤ 1 / 6)
    (heps32 : eps ≤ c0 / 32)
    (hTe : (l : ℝ) * dt ≤ Te)
    (hCvar : 0 ≤ Cvar) (hD2 : 0 ≤ D2) (hM2' : 0 ≤ M2')
    (hCsum' : 0 ≤ Csum') (hK : 0 ≤ K)
    (hM0pos : 0 < ((max Cvar 0) + Csum') + K)
    (hsmall : (((max Cvar 0) + Csum') + K) * dt ≤ 1 / 4)
    (hH0 : Hglob p dx co nc Tex T Caex Ca Wex W 0 = 0)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hEnn : ∀ k, 0 ≤ E k)
    (hT1nn : ∀ k, 0 ≤ Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hY0 : Hglob p dx co nc Tex T Caex Ca Wex W 0 + E 0 = 0)
    (hTseq : ∀ k ≤ l,
      c0 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k)
    (hJ2 : ∀ k ≤ l,
      J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k) ≤ J2RHS k)
    (hvar : ∀ j < l,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
    (hT2le : ∀ m, m ≤ l →
      dt * (∑ k ∈ Finset.range (m + 1), T2 k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k))
    (h1 : ∀ k ≤ l,
      J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
          (tq k) (tR k)
          (fun j => dGamS p co nc k (fun j => GamSExact k j) Tex T Caex Ca j)
          (fun _ => 0)
        ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2 k) + C1 k)
    (h2 : ∀ k ≤ l, J2RHS k ≤ eps * (Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2 k) + C2 k)
    (h3 : ∀ k ≤ l,
      J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        ≤ eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C3 k)
    (h4 : ∀ k ≤ l, J4 k ≤ eps * Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C4 k)
    (h5 : ∀ k ≤ l,
      J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (dGamCE co k (fun j => GamEx k j) (fun j => dTGamEx k j)
            (fun j => HEx k j) Tex T Caex Ca)
          (fun j => CvEx k j) (fun j => dTEx k j) (fun j => epsEx k j)
          (fun j => dCaEx k j) (fun j => rhosEx k j) (fun j => dWEx k j)
          (fun j => R1 k j) (fun j => R2 k j) (fun j => R3 k j)
        ≤ 2 * eps * Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + C5 k)
    (h6 : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), J6 k)
        ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
              (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
            + (∑ k ∈ Finset.range (m + 1), T2 k)))
          + eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) + C6 m)
    (h7 : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), J7 k)
        ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + C7 m)
    (hC : ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), (C1 k + C2 k + C3 k + C4 k + C5 k))
          + C6 m + C7 m
        ≤ CE' * (E (m + 1) + E m)
          + Csum' * dt * (∑ k ∈ Finset.range (m + 1),
              (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k + E k))
          + M2' * D2)
    (hH2 : H2Absorb E (fun k => Tseq M dx Rf
        (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) c0 CE' K dt l) :
    Hglob p dx co nc Tex T Caex Ca Wex W (l + 1) + E (l + 1)
        + c0 * dt * (∑ k ∈ Finset.range (l + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ 4 * M2' * Real.exp (8 * (((max Cvar 0) + Csum') + K) * Te) * D2 := by
  have hEall := masterErrorEqsFull_all_of_exactFamily (T := T) (Ca := Ca) (W := W)
    (GamEx := GamEx) (dTGamEx := dTGamEx) (HEx := HEx) (GamSExact := GamSExact)
    hfam hs hlN hTex hCaex hWex hGam hdTGam hHE hGS
  have hball := hbudget_all_of_exactFamily (T := T) (Ca := Ca) (W := W) (nc := nc)
    hfam hdx.ne' hM hrad
  have hE' : ∀ k ≤ l,
      MasterErrorEqsFull p M N dx dt co nc T Ca W Tex Caex Wex k
        (fun j => GamEx k j) (fun j => dTGamEx k j) (fun j => HEx k j)
        (fun j => GamSExact k j)
        (fun j => exactRT_T (hfam k) j) (fun j => exactRT_C (hfam k) j)
        (fun j => exactRT_W (hfam k) j)
        (exactRT0_T (hfam k)) (exactRTM_T (hfam k))
        (exactRT0_C (hfam k)) (exactRTM_C (hfam k))
        (exactRT0_W (hfam k)) (exactRTM_W (hfam k)) := hEall
  have hbudget' : ∀ k ≤ l,
      TrtComp (M := M) (dx := dx) dt co nc (RT := fun j => exactRT_T (hfam k) j)
          (exactRT0_T (hfam k)) (exactRTM_T (hfam k)) (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := fun j => exactRT_C (hfam k) j)
          (exactRT0_C (hfam k)) (exactRTM_C (hfam k)) (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := fun j => exactRT_W (hfam k) j)
          (exactRT0_W (hfam k)) (exactRTM_W (hfam k)) (W := W) (Wex := Wex) k
        + radLHS k
        ≤ (tq k + tR k) + J4 k
          + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (fun j => CvEx k j)
              (fun j => dTEx k j) (fun j => epsEx k j) (fun j => dCaEx k j)
              (fun j => rhosEx k j) (fun j => dWEx k j)
              (fun j => R1 k j) (fun j => R2 k j) (fun j => R3 k j)
          + J6 k + J7 k := by
    intro k hk
    have hb := hball k hk
    rw [hJ4 k, hJ6 k, hJ7 k] at hb
    rw [hrhosEx k] at hb
    rw [hCvE k, hdTEx k, hepsE k, hdCaEx k, hdWEx k, hR1 k, hR2 k, hR3 k,
      hTex k, hCaex k, hWex k] at hb
    exact hb
  exact theorem1_of_budget_Full (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (l := l)
    (RT_T := fun k j => exactRT_T (hfam k) j)
    (RT_C := fun k j => exactRT_C (hfam k) j)
    (RT_W := fun k j => exactRT_W (hfam k) j)
    (RT0_T := fun k => exactRT0_T (hfam k))
    (RTM_T := fun k => exactRTM_T (hfam k))
    (RT0_C := fun k => exactRT0_C (hfam k))
    (RTM_C := fun k => exactRTM_C (hfam k))
    (RT0_W := fun k => exactRT0_W (hfam k))
    (RTM_W := fun k => exactRTM_W (hfam k))
    (radLHS := radLHS) (tq := tq) (tR := tR)
    (J4 := J4) (J6 := J6) (J7 := J7) (J2RHS := J2RHS)
    (CvEx := CvEx) (dTEx := dTEx) (epsEx := epsEx) (dCaEx := dCaEx)
    (rhosEx := rhosEx) (dWEx := dWEx) (R1 := R1) (R2 := R2) (R3 := R3)
    (GamEx := GamEx) (dTGamEx := dTGamEx) (HEx := HEx)
    (GamSExact := GamSExact)
    (dtEtaSq := dtEtaSq) (E := E) (T2 := T2)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5) (C6 := C6) (C7 := C7)
    (c0 := c0) (Cvar := Cvar) (eps := eps) (Te := Te) (K := K)
    (CE' := CE') (Csum' := Csum') (M2' := M2') (D2 := D2)
    hdx hdt hM hc0 hc01 heps heps6 heps32 hTe hCvar hD2 hM2' hCsum' hK
    hM0pos hsmall hH0 hHnn hEnn hT1nn hY0 hE' hbudget' hTseq hJ2 hvar hT2le
    h1 h2 h3 h4 h5 h6 h7 hC hH2

end FVMNew
