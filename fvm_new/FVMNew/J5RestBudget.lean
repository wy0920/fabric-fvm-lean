import FVMNew.MasterRows

/-!
# 消去 `Γ_ce` 切线项的 master 预算

论文的 `J₅` 包含切线项 `ip(ΔΓ_ce, λμ_Tδ_te−μ_Cδ_tξ+δ_tζ)` 和其余项 `J5rest`。
把切线项与宏观恒等式中的 `ip(Γ_ce err, …)` 相消后，`hbudget` 可等价地写成
不含 `ip` 的形式：

`RTsum + radLHS ≤ (tq+tR) + J4 + J5rest + J6 + J7`.

本文件给出该预算到 `J₁+⋯+J₇` 不等式的逐层与求和版本。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **消去 `Γ_ce` 切线项的逐层 master 预算**。 -/
theorem master_tested_of_budget_J5rest {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W)
    {radLHS tq tR J4 J6 J7 : ℝ}
    (CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ)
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
            (Wex := Wex) k (fun j => gamCEerr co k j Tex T Caex Ca)
            CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
        + J6 + J7 := by
  let J5full : ℝ :=
    J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
      (Wex := Wex) k (fun j => gamCEerr co k j Tex T Caex Ca)
      CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
  have hJ5 : J5full
      = ip M dx (fun j => gamCEerr co k j Tex T Caex Ca)
          (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
            - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
            + dtDiff dt (sub2 Wex W) k j)
        + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 :=
    J5_eq_tangent_add_rest (p := p) (M := M) (dx := dx) (dt := dt) (co := co)
      (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
      (Wex := Wex) (k := k) (fun j => gamCEerr co k j Tex T Caex Ca)
      CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3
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

/-- 把不含 `ip` 的 `J5rest` 预算转回 `master_tested_of_budget` 所需的含 `ip` 预算
（`J₅` 取切线项 `+ J5rest`）。 -/
theorem hbudget_with_ip_of_J5rest {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {l : ℕ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    {radLHS tq tR J4 J6 J7 : ℕ → ℝ}
    (CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ)
    (hbudget : ∀ k ≤ l,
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
    ∀ k ≤ l,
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
        ≤ (tq k + tR k) + J4 k
          + J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (fun j => gamCEerr co k j Tex T Caex Ca)
              (fun j => CvEx k j) (fun j => dTEx k j) (fun j => epsEx k j)
              (fun j => dCaEx k j) (fun j => rhosEx k j) (fun j => dWEx k j)
              (fun j => R1 k j) (fun j => R2 k j) (fun j => R3 k j)
          + J6 k + J7 k := by
  intro k hk
  have hJ5 := J5_eq_tangent_add_rest (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (fun j => gamCEerr co k j Tex T Caex Ca) (fun j => CvEx k j)
    (fun j => dTEx k j) (fun j => epsEx k j) (fun j => dCaEx k j)
    (fun j => rhosEx k j) (fun j => dWEx k j) (fun j => R1 k j)
    (fun j => R2 k j) (fun j => R3 k j)
  rw [hJ5]
  linarith [hbudget k hk]

/-- **消去 `Γ_ce` 切线项的求和 master 预算**。 -/
theorem master_tested_summed_of_budget_J5rest {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {m : ℕ}
    {RT_T RT_C RT_W : ℕ → ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hE : ∀ k ≤ m, MasterErrorEqs p M N dx dt co nc T Ca W Tex Caex Wex k
      (RT_T k) (RT_C k) (RT_W k) (RT0_T k) (RTM_T k) (RT0_C k) (RTM_C k)
      (RT0_W k) (RTM_W k))
    {radLHS tq tR J4 J6 J7 : ℕ → ℝ}
    (CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ)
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
                (fun j => gamCEerr co k j Tex T Caex Ca)
                (fun j => CvEx k j) (fun j => dTEx k j) (fun j => epsEx k j)
                (fun j => dCaEx k j) (fun j => rhosEx k j) (fun j => dWEx k j)
                (fun j => R1 k j) (fun j => R2 k j) (fun j => R3 k j)
            + J6 k + J7 k) := by
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  exact master_tested_of_budget_J5rest (p := p) (M := M) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (RT_T := RT_T k) (RT_C := RT_C k) (RT_W := RT_W k)
    (RT0_T := RT0_T k) (RTM_T := RTM_T k) (RT0_C := RT0_C k) (RTM_C := RTM_C k)
    (RT0_W := RT0_W k) (RTM_W := RTM_W k)
    (radLHS := radLHS k) (tq := tq k) (tR := tR k) (J4 := J4 k)
    (J6 := J6 k) (J7 := J7 k)
    (CvEx := fun j => CvEx k j) (dTEx := fun j => dTEx k j)
    (epsEx := fun j => epsEx k j) (dCaEx := fun j => dCaEx k j)
    (rhosEx := fun j => rhosEx k j) (dWEx := fun j => dWEx k j)
    (R1 := fun j => R1 k j) (R2 := fun j => R2 k j) (R3 := fun j => R3 k j)
    hdx hdt hM (hE k hk') (hbudget k hk')

end FVMNew
