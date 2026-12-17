import FVMNew.MasterRows

/-!
# 完整相变线性化误差 `ΔΓ_ce` 的滞后项扩展

论文 (494)–(500) 的 `ΔΓ_ce` 包含切线项和滞后项：

`ΔΓ_ce = gamCEerr + gamCElag`

其中 Lean 的 `gamCEerr` 只对应 `dTGam·(e^{k+1}−e^k)+H·(ξ^{k+1}−ξ^k)`，
而滞后项为
`[Γ_ce(x_j,t_k)−Γ_ce,j^k] + [∂_TΓ_ce(x_j,t_k)−∂_TΓ_ce|_j^k]·ΔT_ex
  + [H(x_j,t_k)−H_j^k]·ΔC_a,ex`。

我们把滞后项加入 `J5rest` 得到 `J5restDelta`，并证明：
`J5`（取 `dGam := ΔΓ_ce`）= `ip gamCEerr` 的切线项 + `J5restDelta`。
-/

noncomputable section

open FVM

namespace FVMNew

theorem ip_add_left {M : ℕ} {dx : ℝ} (f g h : Grid) :
    ip M dx (fun j => f j + g j) h = ip M dx f h + ip M dx g h := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- 论文 `ΔΓ_ce` 的滞后项（连续精确值与离散节点系数之差）。 -/
def gamCElag {M N : ℕ} (co : DiscCoeffs M N) (k : ℕ)
    (GamEx dTGamEx HEx : ℕ → ℝ) (Tex Caex : ℕ → ℕ → ℝ) : ℕ → ℝ :=
  fun j =>
    (GamEx j - co.Gam k j)
      + (dTGamEx j - co.dTGam k j) * (Tex (k + 1) j - Tex k j)
      + (HEx j - co.H k j) * (Caex (k + 1) j - Caex k j)

/-- 论文 (494)–(500) 的完整 `ΔΓ_ce`：切线项 + 滞后项。 -/
def dGamCE {M N : ℕ} (co : DiscCoeffs M N) (k : ℕ)
    (GamEx dTGamEx HEx : ℕ → ℝ) (Tex T Caex Ca : ℕ → ℕ → ℝ) : ℕ → ℝ :=
  fun j =>
    (GamEx j - co.Gam k j)
      + co.dTGam k j * ((Tex (k + 1) j - T (k + 1) j) - (Tex k j - T k j))
      + co.H k j * ((Caex (k + 1) j - Ca (k + 1) j) - (Caex k j - Ca k j))
      + (dTGamEx j - co.dTGam k j) * (Tex (k + 1) j - Tex k j)
      + (HEx j - co.H k j) * (Caex (k + 1) j - Caex k j)

theorem dGamCE_eq_gamCEerr_add_lag {M N : ℕ} {co : DiscCoeffs M N} {k : ℕ}
    {GamEx dTGamEx HEx : ℕ → ℝ} {Tex T Caex Ca : ℕ → ℕ → ℝ} :
    dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca
      = fun j => gamCEerr co k j Tex T Caex Ca
          + gamCElag co k GamEx dTGamEx HEx Tex Caex j := by
  funext j
  unfold dGamCE gamCEerr gamCElag sub2
  ring

/-- `J₅` 的其余项再并入 `ΔΓ_ce` 的滞后加权项。 -/
def J5restDelta (p : Params) (dx dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ)
    (GamEx dTGamEx HEx : ℕ → ℝ)
    (CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ) : ℝ :=
  J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
      (Wex := Wex) k CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
    + ip M dx (gamCElag co k GamEx dTGamEx HEx Tex Caex)
        (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
          - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
          + dtDiff dt (sub2 Wex W) k j)

/-- 用完整 `ΔΓ_ce` 的 `J₅` 分解为切线 `ip` 项与 `J5restDelta`。 -/
theorem J5_eq_tangent_add_rest_delta {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (GamEx dTGamEx HEx CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ) :
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) k (dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca)
        CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
      = ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
            - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
            + dtDiff dt (sub2 Wex W) k j)
        + J5restDelta p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k GamEx dTGamEx HEx
            CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 := by
  unfold J5
  rw [dGamCE_eq_gamCEerr_add_lag, ip_add_left]
  unfold J5restDelta J5rest
  ring

/-- **完整 `ΔΓ_ce` 的逐层 master 预算**：预算右端取 `J5restDelta`。 -/
theorem master_tested_of_budget_J5restDelta {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
    {radLHS tq tR J4 J6 J7 : ℝ}
    (GamEx dTGamEx HEx CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
    (hbudget : TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
          (W := W) (Wex := Wex) k
        + radLHS
        ≤ (tq + tR) + J4
          + J5restDelta p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k GamEx dTGamEx HEx
              CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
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
  let J5full : ℝ :=
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
      (Wex := Wex) k (dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca)
      CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
  have hJ5 : J5full
      = ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
            - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
            + dtDiff dt (sub2 Wex W) k j)
        + J5restDelta p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k GamEx dTGamEx HEx
            CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 :=
    J5_eq_tangent_add_rest_delta (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
      (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
      (Wex := Wex) (k := k) GamEx dTGamEx HEx CvEx dTEx epsEx dCaEx rhosEx dWEx
      R1 R2 R3
  have hbudget' :
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
            (T := T) (Tex := Tex) k
          + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
            (Ca := Ca) (Caex := Caex) k
          + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
            (W := W) (Wex := Wex) k
          + ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
              (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
                - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
                + dtDiff dt (sub2 Wex W) k j)
          + radLHS
          ≤ (tq + tR) + J4 + J5full + J6 + J7 := by
    rw [hJ5]
    linarith [hbudget]
  have h := master_tested_of_budget (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T) (RT_C := RT_C) (RT_W := RT_W)
    (RT0_T := RT0_T) (RTM_T := RTM_T) (RT0_C := RT0_C) (RTM_C := RTM_C)
    (RT0_W := RT0_W) (RTM_W := RTM_W)
    (radLHS := radLHS) (tq := tq) (tR := tR) (J4 := J4) (J5 := J5full)
    (J6 := J6) (J7 := J7) hdx hdt hM hE hbudget'
  simpa [J5full] using h

/-- **完整 `ΔΓ_ce` 的求和 master 预算**。 -/
theorem master_tested_summed_of_budget_J5restDelta {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : ∀ k ≤ m, MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      (RT_T k) (RT_C k) (RT_W k) (RT0_T k) (RTM_T k) (RT0_C k) (RTM_C k)
      (RT0_W k) (RTM_W k))
    {radLHS tq tR J4 J6 J7 : ℕ → ℝ}
    (GamEx dTGamEx HEx CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ)
    (hbudget : ∀ k ≤ m,
      TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T k) (RT0_T k) (RTM_T k)
          (T := T) (Tex := Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C k) (RT0_C k) (RTM_C k)
          (Ca := Ca) (Caex := Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := RT_W k) (RT0_W k) (RTM_W k)
          (W := W) (Wex := Wex) k
        + radLHS k
        ≤ (tq k + tR k) + J4 k
          + J5restDelta p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (fun j => GamEx k j)
              (fun j => dTGamEx k j) (fun j => HEx k j)
              (fun j => CvEx k j) (fun j => dTEx k j) (fun j => epsEx k j)
              (fun j => dCaEx k j) (fun j => rhosEx k j) (fun j => dWEx k j)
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
  exact master_tested_of_budget_J5restDelta (p := p) (M := M) (dx := dx) (dt := dt)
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
