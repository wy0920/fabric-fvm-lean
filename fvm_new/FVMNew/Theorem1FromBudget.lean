import FVMNew.RawMasterAssembly
import FVMNew.MasterRows

/-!
# 由 master 预算（`MasterErrorEqs` + `hbudget`）推出 Theorem 1

`theorem1_of_budget_and_J2` 调用 `master_tested_summed_of_budget` 消去 `hsum`，
再调用 `theorem1_of_master_and_J2` 完成 Theorem 1 的闭合。
剩余的假设是：误差方程、RT/径向预算、`hTseq`、`hJ2`、`hvar`、各 `J` 的账本估计、
`hC` 与 `H2Absorb`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **由 master 预算与 `J₂` 账本界得到 Theorem 1**。 -/
theorem theorem1_of_budget_and_J2 {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {l : ℕ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    {radLHS tq tR J4 J5 J6 J7 J2RHS : ℕ → ℝ}
    {dtEtaSq E T2 C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {c0 Cvar eps Te K CE' Csum' M2' D2 : ℝ}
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
    (hE : ∀ k ≤ l, MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      (RT_T k) (RT_C k) (RT_W k) (RT0_T k) (RTM_T k) (RT0_C k) (RTM_C k)
      (RT0_W k) (RTM_W k))
    (hbudget : ∀ k ≤ l,
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T k) (RT0_T k) (RTM_T k)
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C k) (RT0_C k) (RTM_C k)
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W k) (RT0_W k) (RTM_W k)
          (W := W) (Wex := Wex) k
        + ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j)
        + radLHS k
        ≤ (tq k + tR k) + J4 k + J5 k + J6 k + J7 k
          + ((co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
                * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
            - (co.D_node k M - co.D_half k (M - 1))
                * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
                * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M))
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
          (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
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
    (h5 : ∀ k ≤ l, J5 k ≤ 2 * eps * Tseq M dx Rf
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
  have hsum : ∀ m ≤ l,
      (∑ k ∈ Finset.range (m + 1),
          (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
              (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
            + radLHS k))
        ≤ ∑ k ∈ Finset.range (m + 1),
            ((fun k => J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex)
                (Caex := Caex) k (tq k) (tR k)
                (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)) k
              + (fun k => J2 p dx dt co nc (T := T) (Ca := Ca) (W := W)
                  (Tex := Tex) (Caex := Caex) (Wex := Wex) k) k
              + (fun k => J3 p dx dt co nc (T := T) (Ca := Ca) (W := W)
                  (Tex := Tex) (Caex := Caex) (Wex := Wex) k) k
              + J4 k + J5 k + J6 k + J7 k) := by
    intro m hm
    exact master_tested_summed_of_budget (p := p) (M := M) (N := N) (dx := dx)
      (dt := dt) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) (m := m)
      (RT_T := RT_T) (RT_C := RT_C) (RT_W := RT_W)
      (RT0_T := RT0_T) (RTM_T := RTM_T) (RT0_C := RT0_C) (RTM_C := RTM_C)
      (RT0_W := RT0_W) (RTM_W := RTM_W) hdx hdt hM
      (fun k hk => hE k (le_trans hk hm))
      (radLHS := radLHS) (tq := tq) (tR := tR) (J4 := J4) (J5 := J5)
      (J6 := J6) (J7 := J7)
      (fun k hk => hbudget k (le_trans hk hm))
  exact theorem1_of_master_and_J2 (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (l := l) (radLHS := radLHS) (dtEtaSq := dtEtaSq)
    (E := E) (T2 := T2)
    (J1 := fun k => J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex)
      (Caex := Caex) k (tq k) (tR k)
      (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0))
    (J2 := fun k => J2 p dx dt co nc (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) k)
    (J2RHS := J2RHS)
    (J3 := fun k => J3 p dx dt co nc (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) k)
    (J4 := J4) (J5 := J5) (J6 := J6) (J7 := J7)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5) (C6 := C6) (C7 := C7)
    (c0 := c0) (Cvar := Cvar) (eps := eps) (Te := Te) (K := K)
    (CE' := CE') (Csum' := Csum') (M2' := M2') (D2 := D2)
    hc0 hc01 heps heps6 heps32 hdt hTe hCvar hD2 hM2' hCsum' hK
    hM0pos hsmall hH0 hHnn hEnn hT1nn hY0 hsum hTseq hJ2 hvar hT2le
    h1 h2 h3 h4 h5 h6 h7 hC hH2

end FVMNew
