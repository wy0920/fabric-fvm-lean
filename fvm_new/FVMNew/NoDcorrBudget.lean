import FVMNew.MasterRows

/-!
# `D_node = D_half` 时的无 `Dcorr` 分支

若两端点满足 `D_node = D_half`，则 `Dcorr = 0`，宏观恒等式与 master 预算中的
`D_node − D_half` 修正项消失。本文件给出该分支的无 `Dcorr` 版本，便于在论文边界
模型（或修正后的边界模型）确定后直接接入主链。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `J₁` 的网格部分与径向部分拆分：`J₁(tq,tR) = (tq+tR) + J₁(0,0)`。 -/
theorem J1_eq_grid_add_radial {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (GamSEx GamS : ℕ → ℝ) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex)
        k tq tR GamSEx GamS
      = (tq + tR)
        + J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex)
            k 0 0 GamSEx GamS := by
  unfold J1
  ring

/-- 两端 `D_node = D_half` 时 `Dcorr = 0`。 -/
theorem Dcorr_eq_zero_of_dnode {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {dx dt : ℝ} {k : ℕ}
    (hD0 : co.D_node k 0 = co.D_half k 0)
    (hDM : co.D_node k M = co.D_half k (M - 1)) :
    Dcorr co nc (Ca := Ca) (Caex := Caex) dx dt k = 0 := by
  unfold Dcorr
  rw [hD0, hDM]
  ring

/-- **无 `Dcorr` 的宏观恒等式**（`D_node = D_half`）。 -/
theorem master_macro_identity_noDcorr {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
    (hD0 : co.D_node k 0 = co.D_half k 0)
    (hDM : co.D_node k M = co.D_half k (M - 1)) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
            (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
              - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
              + dtDiff dt (sub2 Wex W) k j)
        + J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k 0 0
            (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
        + (TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
              (T := T) (Tex := Tex) k
          + CartComp (M := M) (dx := dx) dt co nc (RT := RT_C) RT0_C RTM_C
              (Ca := Ca) (Caex := Caex) k
          + WrtComp (M := M) (dx := dx) dt (RT := RT_W) RT0_W RTM_W
              (W := W) (Wex := Wex) k) := by
  have h := master_macro_identity (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) (RT_T := RT_T) (RT_C := RT_C)
    (RT_W := RT_W) (RT0_T := RT0_T) (RTM_T := RTM_T) (RT0_C := RT0_C)
    (RTM_C := RTM_C) (RT0_W := RT0_W) (RTM_W := RTM_W) hdx hdt hM hE
  rw [hD0, hDM] at h
  simpa using h

/-- **无 `Dcorr` 的 `master_tested_of_budget`**：预算中不再出现 `D_node − D_half` 项。 -/
theorem master_tested_of_budget_noDcorr {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
    (hD0 : co.D_node k 0 = co.D_half k 0)
    (hDM : co.D_node k M = co.D_half k (M - 1))
    {radLHS tq tR J4 J5 J6 J7 : ℝ}
    (hbudget : TrtComp (M := M) (dx := dx) dt co nc (RT := RT_T) RT0_T RTM_T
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
        ≤ (tq + tR) + J4 + J5 + J6 + J7) :
    storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      + radLHS
      ≤ J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
            (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
        + J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k
        + J4 + J5 + J6 + J7 := by
  refine master_tested_of_budget (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) (RT_T := RT_T) (RT_C := RT_C)
    (RT_W := RT_W) (RT0_T := RT0_T) (RTM_T := RTM_T) (RT0_C := RT0_C)
    (RTM_C := RTM_C) (RT0_W := RT0_W) (RTM_W := RTM_W)
    (radLHS := radLHS) (tq := tq) (tR := tR) (J4 := J4) (J5 := J5)
    (J6 := J6) (J7 := J7) hdx hdt hM hE ?_
  simpa [hD0, hDM] using hbudget

/-- **无 `Dcorr` 的求和 `master_tested_summed_of_budget`**。 -/
theorem master_tested_summed_of_budget_noDcorr {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : ∀ k ≤ m, MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      (RT_T k) (RT_C k) (RT_W k) (RT0_T k) (RTM_T k) (RT0_C k) (RTM_C k)
      (RT0_W k) (RTM_W k))
    (hD0 : ∀ k ≤ m, co.D_node k 0 = co.D_half k 0)
    (hDM : ∀ k ≤ m, co.D_node k M = co.D_half k (M - 1))
    {radLHS tq tR J4 J5 J6 J7 : ℕ → ℝ}
    (hbudget : ∀ k ≤ m,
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
        ≤ (tq k + tR k) + J4 k + J5 k + J6 k + J7 k) :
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
            + J4 k + J5 k + J6 k + J7 k) := by
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  exact master_tested_of_budget_noDcorr (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T k) (RT_C := RT_C k) (RT_W := RT_W k)
    (RT0_T := RT0_T k) (RTM_T := RTM_T k) (RT0_C := RT0_C k) (RTM_C := RTM_C k)
    (RT0_W := RT0_W k) (RTM_W := RTM_W k)
    (radLHS := radLHS k) (tq := tq k) (tR := tR k) (J4 := J4 k) (J5 := J5 k)
    (J6 := J6 k) (J7 := J7 k)
    hdx hdt hM (hE k hk') (hD0 k hk') (hDM k hk') (hbudget k hk')

end FVMNew
