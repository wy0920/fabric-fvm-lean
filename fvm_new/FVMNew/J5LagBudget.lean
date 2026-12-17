import FVMNew.J5Lag

/-!
# 论文原样误差方程 + 无 lag 预算 ⇒ 完整 `ΔΓ_ce` 的 master 不等式

`MasterErrorEqsDGam` 用完整 `dGamCE = gamCEerr + gamCElag`；
把 `gamCElag` 移入 RT（T/W 加，Ca 减）后可用 `MasterErrorEqs`。
本文件给出三个 RT 分量的平移恒等式，并把这一转换接到
`master_tested_of_budget_J5restDelta`。
-/

noncomputable section

open FVM

namespace FVMNew

theorem TrtComp_shift {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Tex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M)
    (RT : ℕ → ℝ) (RT0 RTM : ℝ) (lag : ℕ → ℝ) :
    TrtComp (M := M) (dx := dx) dt co nc
        (fun j => RT j + co.lam k j * lag j)
        (RT0 + co.lam k 0 * lag 0) (RTM + co.lam k M * lag M)
        (T := T) (Tex := Tex) k
      = TrtComp (M := M) (dx := dx) dt co nc RT RT0 RTM (T := T) (Tex := Tex) k
        + ip M dx (fun j => co.lam k j * lag j)
            (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j) := by
  unfold TrtComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j * (co.lam k j * lag j)
      * (muT co nc k j * dtDiff dt (sub2 Tex T) k j))]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem CartComp_shift {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M)
    (RT : ℕ → ℝ) (RT0 RTM : ℝ) (lag : ℕ → ℝ) :
    CartComp (M := M) (dx := dx) dt co nc
        (fun j => RT j - lag j) (RT0 - lag 0) (RTM - lag M)
        (Ca := Ca) (Caex := Caex) k
      = CartComp (M := M) (dx := dx) dt co nc RT RT0 RTM (Ca := Ca) (Caex := Caex) k
        - ip M dx lag (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  unfold CartComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j * lag j
      * (muC co nc k j * dtDiff dt (sub2 Caex Ca) k j))]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

theorem WrtComp_shift {M : ℕ} {dx dt : ℝ}
    {W Wex : ℕ → ℕ → ℝ} {k : ℕ} (hM : 1 ≤ M)
    (RT : ℕ → ℝ) (RT0 RTM : ℝ) (lag : ℕ → ℝ) :
    WrtComp (M := M) (dx := dx) dt
        (fun j => RT j + lag j) (RT0 + lag 0) (RTM + lag M)
        (W := W) (Wex := Wex) k
      = WrtComp (M := M) (dx := dx) dt RT RT0 RTM (W := W) (Wex := Wex) k
        + ip M dx lag (fun j => dtDiff dt (sub2 Wex W) k j) := by
  unfold WrtComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j * lag j
      * dtDiff dt (sub2 Wex W) k j)]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- 把三项 RT 平移的 `ip` 修正合并成 `ip lag (λ μ_T δ_t e − μ_C δ_t ξ + δ_t ζ)`。 -/
theorem ip_lag_combine {M : ℕ} {dx : ℝ} (lag testT testC testW lam : Grid) :
    ip M dx (fun j => lam j * lag j) testT
        - ip M dx lag testC
        + ip M dx lag testW
      = ip M dx lag (fun j => lam j * testT j - testC j + testW j) := by
  unfold ip
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **论文原样误差方程 + 无 lag 的 `J5rest` 预算 ⇒ 完整 `ΔΓ_ce` 的 master 不等式**。 -/
theorem master_tested_of_budget_J5lag {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {GamEx dTGamEx HEx CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqsDGam p M N dx dt co nc T Ca W Tex Caex Wex k
      GamEx dTGamEx HEx RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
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
            (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
        + J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J4
        + J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k (dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca)
            CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
        + J6 + J7 := by
  let lag : ℕ → ℝ := gamCElag co k GamEx dTGamEx HEx Tex Caex
  let RT_T' : ℕ → ℝ := fun j => RT_T j + co.lam k j * lag j
  let RT_C' : ℕ → ℝ := fun j => RT_C j - lag j
  let RT_W' : ℕ → ℝ := fun j => RT_W j + lag j
  let RT0_T' : ℝ := RT0_T + co.lam k 0 * lag 0
  let RTM_T' : ℝ := RTM_T + co.lam k M * lag M
  let RT0_C' : ℝ := RT0_C - lag 0
  let RTM_C' : ℝ := RTM_C - lag M
  let RT0_W' : ℝ := RT0_W + lag 0
  let RTM_W' : ℝ := RTM_W + lag M
  have hEcur : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T' RT_C' RT_W' RT0_T' RTM_T' RT0_C' RTM_C' RT0_W' RTM_W' := by
    simpa only [RT_T', RT_C', RT_W', RT0_T', RTM_T', RT0_C', RTM_C',
      RT0_W', RTM_W', lag] using hE.toMasterErrorEqs
  have hTsh := TrtComp_shift (M := M) (p := p) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (T := T) (Tex := Tex) (k := k) hM RT_T RT0_T RTM_T lag
  have hCsh := CartComp_shift (M := M) (p := p) (dx := dx) (dt := dt) (co := co)
    (nc := nc) (Ca := Ca) (Caex := Caex) (k := k) hM RT_C RT0_C RTM_C lag
  have hWsh := WrtComp_shift (M := M) (dx := dx) (dt := dt) (W := W) (Wex := Wex)
    (k := k) hM RT_W RT0_W RTM_W lag
  have hcomb :
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T') RT0_T' RTM_T'
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C') RT0_C' RTM_C'
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W') RT0_W' RTM_W'
          (W := W) (Wex := Wex) k
        = TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
            (T := T) (Tex := Tex) k
          + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
            (Ca := Ca) (Caex := Caex) k
          + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
            (W := W) (Wex := Wex) k
          + ip M dx lag
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
                - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
                + dtDiff dt (sub2 Wex W) k j) := by
    dsimp only [RT_T', RT_C', RT_W', RT0_T', RTM_T', RT0_C', RTM_C',
      RT0_W', RTM_W']
    rw [hTsh, hCsh, hWsh]
    have hc := ip_lag_combine (M := M) (dx := dx) (lag := lag)
      (testT := fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      (testC := fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      (testW := fun j => dtDiff dt (sub2 Wex W) k j)
      (lam := fun j => co.lam k j)
    have hc' : ip M dx (fun j => co.lam k j * lag j)
          (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        - ip M dx lag (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
        + ip M dx lag (fun j => dtDiff dt (sub2 Wex W) k j)
        = ip M dx lag
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j) := by
      simpa only [mul_assoc] using hc
    linarith [hc']
  have hbudget' :
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T') RT0_T' RTM_T'
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C') RT0_C' RTM_C'
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W') RT0_W' RTM_W'
          (W := W) (Wex := Wex) k
        + radLHS
        ≤ (tq + tR) + J4
          + J5restDelta p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k GamEx dTGamEx HEx
              CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
          + J6 + J7 := by
    rw [hcomb]
    dsimp only [lag]
    unfold J5restDelta
    linarith [hbudget]
  exact master_tested_of_budget_J5restDelta (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T') (RT_C := RT_C') (RT_W := RT_W')
    (RT0_T := RT0_T') (RTM_T := RTM_T') (RT0_C := RT0_C') (RTM_C := RTM_C')
    (RT0_W := RT0_W') (RTM_W := RTM_W')
    (radLHS := radLHS) (tq := tq) (tR := tR) (J4 := J4) (J6 := J6) (J7 := J7)
    (GamEx := GamEx) (dTGamEx := dTGamEx) (HEx := HEx)
    (CvEx := CvEx) (dTEx := dTEx) (epsEx := epsEx) (dCaEx := dCaEx)
    (rhosEx := rhosEx) (dWEx := dWEx) (R1 := R1) (R2 := R2) (R3 := R3)
    hdx hdt hM hEcur hbudget'

/-- **求和版**：论文原样 `MasterErrorEqsDGam` + 无 lag 的 `J5rest` 预算。 -/
theorem master_tested_summed_of_budget_J5lag {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ}
    {GamEx dTGamEx HEx CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : ∀ k ≤ m, MasterErrorEqsDGam p M N dx dt co nc T Ca W Tex Caex Wex k
      (fun j => GamEx k j) (fun j => dTGamEx k j) (fun j => HEx k j)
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
              (tq k) (tR k) (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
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
  exact master_tested_of_budget_J5lag (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T k) (RT_C := RT_C k) (RT_W := RT_W k)
    (RT0_T := RT0_T k) (RTM_T := RTM_T k) (RT0_C := RT0_C k) (RTM_C := RTM_C k)
    (RT0_W := RT0_W k) (RTM_W := RTM_W k)
    (radLHS := radLHS k) (tq := tq k) (tR := tR k) (J4 := J4 k)
    (J6 := J6 k) (J7 := J7 k)
    (GamEx := fun j => GamEx k j) (dTGamEx := fun j => dTGamEx k j)
    (HEx := fun j => HEx k j) (CvEx := fun j => CvEx k j)
    (dTEx := fun j => dTEx k j) (epsEx := fun j => epsEx k j)
    (dCaEx := fun j => dCaEx k j) (rhosEx := fun j => rhosEx k j)
    (dWEx := fun j => dWEx k j) (R1 := fun j => R1 k j)
    (R2 := fun j => R2 k j) (R3 := fun j => R3 k j)
    hdx hdt hM (hE k hk') (hbudget k hk')

end FVMNew
