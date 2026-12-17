import FVMNew.GammaSLag
import FVMNew.J5LagBudget

/-!
# 完整 `ΔΓ_ce` + 完整 `Γ_s` 误差的 master 预算

`MasterErrorEqsFull` 同时使用完整 `dGamCE` 与完整 `dGamS`。把 `Γ_s` lag
移入 RT 后得到 `MasterErrorEqsDGam`；`J₁(dGamS) − J₁(gamSerr)` 恰等于该
RT 平移的 tested 贡献。因此，无 lag 的 `J5rest` 预算直接给出
`J₁(dGamS)` 的 master 不等式。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **完整 `ΔΓ_ce` + 完整 `Γ_s` 误差的逐层 master 预算**。 -/
theorem master_tested_of_budget_Full {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {GamEx dTGamEx HEx GamSExact CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqsFull p M N dx dt co nc T Ca W Tex Caex Wex k
      GamEx dTGamEx HEx GamSExact RT_T RT_C RT_W
      RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
    {radLHS tq tR J4 J6 J7 : ℝ}
    (hbudget : TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
          (W := W) (Wex := Wex) k
        + radLHS
        ≤ (tq + tR) + J4
          + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
          + J6 + J7) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      + radLHS
      ≤ J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
            (fun j => dGamS p co nc k GamSExact Tex T Caex Ca j) (fun _ => 0)
        + J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J4
        + J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k (dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca)
            CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
        + J6 + J7 := by
  let lagS : ℕ → ℝ := gamSlag p co nc k GamSExact Tex Caex
  let RT_T' : ℕ → ℝ := fun j => RT_T j + co.lam k j * lagS j
  let RT_C' : ℕ → ℝ := fun j => RT_C j - lagS j
  let RT0_T' : ℝ := RT0_T + co.lam k 0 * lagS 0
  let RTM_T' : ℝ := RTM_T + co.lam k M * lagS M
  let RT0_C' : ℝ := RT0_C - lagS 0
  let RTM_C' : ℝ := RTM_C - lagS M
  let shiftS : ℝ :=
    ip M dx (fun j => co.lam k j * lagS j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      - ip M dx lagS (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
  have hE' : MasterErrorEqsDGam p M N dx dt co nc T Ca W Tex Caex Wex k
      GamEx dTGamEx HEx RT_T' RT_C' RT_W RT0_T' RTM_T' RT0_C' RTM_C' RT0_W RTM_W := by
    simpa only [RT_T', RT_C', RT0_T', RTM_T', RT0_C', RTM_C', lagS] using
      hE.toMasterErrorEqsDGam
  have hTsh := TrtComp_shift (M := M) (p := p) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Tex := Tex) (k := k) hM RT_T RT0_T RTM_T
    lagS
  have hCsh := CartComp_shift (M := M) (p := p) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (Ca := Ca) (Caex := Caex) (k := k) hM RT_C RT0_C RTM_C lagS
  have hshift :
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T') RT0_T' RTM_T'
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C') RT0_C' RTM_C'
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
          (W := W) (Wex := Wex) k
        = TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
            (T := T) (Tex := Tex) k
          + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
            (Ca := Ca) (Caex := Caex) k
          + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
            (W := W) (Wex := Wex) k
          + shiftS := by
    dsimp only [RT_T', RT_C', RT0_T', RTM_T', RT0_C', RTM_C', shiftS]
    rw [hTsh, hCsh]
    ring
  have hbudget' :
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T') RT0_T' RTM_T'
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C') RT0_C' RTM_C'
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
          (W := W) (Wex := Wex) k
        + radLHS
        ≤ (tq + tR) + (J4 + shiftS)
          + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
          + J6 + J7 := by
    rw [hshift]
    linarith [hbudget]
  have hJ1diff := J1_dGamS_sub_gamSerr (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k)
    (GamSExact := GamSExact) tq tR
  have hJ1diff' :
      J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
          (fun j => dGamS p co nc k GamSExact Tex T Caex Ca j) (fun _ => 0)
        - J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
          (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
        = shiftS := by
    simpa only [shiftS, lagS] using hJ1diff
  have h := master_tested_of_budget_J5lag (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T') (RT_C := RT_C') (RT_W := RT_W)
    (RT0_T := RT0_T') (RTM_T := RTM_T') (RT0_C := RT0_C') (RTM_C := RTM_C')
    (RT0_W := RT0_W) (RTM_W := RTM_W)
    (radLHS := radLHS) (tq := tq) (tR := tR) (J4 := J4 + shiftS)
    (J6 := J6) (J7 := J7)
    (GamEx := GamEx) (dTGamEx := dTGamEx) (HEx := HEx)
    (CvEx := CvEx) (dTEx := dTEx) (epsEx := epsEx) (dCaEx := dCaEx)
    (rhosEx := rhosEx) (dWEx := dWEx) (R1 := R1) (R2 := R2) (R3 := R3)
    hdx hdt hM hE' hbudget'
  linarith [h, hJ1diff']

/-- **求和版**：完整 `ΔΓ_ce` + 完整 `Γ_s` 误差的 master 预算。 -/
theorem master_tested_summed_of_budget_Full {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ}
    {GamEx dTGamEx HEx GamSExact CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : ∀ k ≤ m, MasterErrorEqsFull p M N dx dt co nc T Ca W Tex Caex Wex k
      (fun j => GamEx k j) (fun j => dTGamEx k j) (fun j => HEx k j)
      (fun j => GamSExact k j)
      (RT_T k) (RT_C k) (RT_W k) (RT0_T k) (RTM_T k) (RT0_C k) (RTM_C k)
      (RT0_W k) (RTM_W k))
    {radLHS tq tR J4 J6 J7 : ℕ → ℝ}
    (hbudget : ∀ k ≤ m,
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T k) (RT0_T k) (RTM_T k)
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C k) (RT0_C k) (RTM_C k)
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W k) (RT0_W k) (RTM_W k)
          (W := W) (Wex := Wex) k
        + radLHS k
        ≤ (tq k + tR k) + J4 k
          + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (fun j => CvEx k j)
              (fun j => dTEx k j) (fun j => epsEx k j) (fun j => dCaEx k j)
              (fun j => rhosEx k j) (fun j => dWEx k j)
              (fun j => R1 k j) (fun j => R2 k j) (fun j => R3 k j)
          + J6 k + J7 k) :
    (∑ k ∈ Finset.range (m + 1),
        (storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k))
      ≤ ∑ k ∈ Finset.range (m + 1),
          (J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
              (tq k) (tR k)
              (fun j => dGamS p co nc k (fun j => GamSExact k j) Tex T Caex Ca j)
              (fun _ => 0)
            + J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
                (Caex := Caex) (Wex := Wex) k
            + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
                (Caex := Caex) (Wex := Wex) k
            + J4 k
            + J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
                (Caex := Caex) (Wex := Wex) k
                (dGamCE co k (fun j => GamEx k j) (fun j => dTGamEx k j)
                  (fun j => HEx k j) Tex T Caex Ca)
                (fun j => CvEx k j) (fun j => dTEx k j) (fun j => epsEx k j)
                (fun j => dCaEx k j) (fun j => rhosEx k j) (fun j => dWEx k j)
                (fun j => R1 k j) (fun j => R2 k j) (fun j => R3 k j)
            + J6 k + J7 k) := by
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  exact master_tested_of_budget_Full (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T k) (RT_C := RT_C k) (RT_W := RT_W k)
    (RT0_T := RT0_T k) (RTM_T := RTM_T k) (RT0_C := RT0_C k) (RTM_C := RTM_C k)
    (RT0_W := RT0_W k) (RTM_W := RTM_W k)
    (radLHS := radLHS k) (tq := tq k) (tR := tR k) (J4 := J4 k)
    (J6 := J6 k) (J7 := J7 k)
    (GamEx := fun j => GamEx k j) (dTGamEx := fun j => dTGamEx k j)
    (HEx := fun j => HEx k j) (GamSExact := fun j => GamSExact k j)
    (CvEx := fun j => CvEx k j) (dTEx := fun j => dTEx k j)
    (epsEx := fun j => epsEx k j) (dCaEx := fun j => dCaEx k j)
    (rhosEx := fun j => rhosEx k j) (dWEx := fun j => dWEx k j)
    (R1 := fun j => R1 k j) (R2 := fun j => R2 k j) (R3 := fun j => R3 k j)
    hdx hdt hM (hE k hk') (hbudget k hk')

end FVMNew
