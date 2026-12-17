import FVMNew.J5Lag

/-!
# 完整 `Γ_s` 误差：`dGamS = gamSerr + gamSlag`

论文 (508)/(519) 使用精确 `Γ_s(x_j,t_{k+1}) − Γ_{s,j}^{k+1}`，而 Lean 的
`gamSerr` 是线性化 `gamS` 在数值状态与精确状态之差。把精确值
`GamSExact j := Γ_s(x_j,t_{k+1})` 作为参数，可分解为

`Γ_s − Γ_s^{k+1} = (Γ_s − gamS(Tex,Caex)) + (gamS(Tex,Caex) − gamS(T,Ca))
  = gamSlag + gamSerr`.

本文件定义 `gamSlag`、`dGamS`，并把完整 `Γ_s` 误差写进
`MasterErrorEqsFull`；通过把 `gamSlag` 移入 RT（T 行乘 `λ`，Ca 行不乘）
可转换到已有 `MasterErrorEqsDGam`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `Γ_s` 精确值与线性化精确状态之差（线性化 lag 项）。 -/
def gamSlag {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k : ℕ)
    (GamSExact : ℕ → ℝ) (Tex Caex : ℕ → ℕ → ℝ) : ℕ → ℝ :=
  fun j => GamSExact j - gamS p nc co k j Tex Caex

/-- 论文完整 `Γ_s` 误差：`gamSerr + gamSlag`。 -/
def dGamS {M N : ℕ} (p : Params) (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k : ℕ)
    (GamSExact : ℕ → ℝ) (Tex T Caex Ca : ℕ → ℕ → ℝ) : ℕ → ℝ :=
  fun j => gamSerr p nc co k j Tex T Caex Ca
    + gamSlag p co nc k GamSExact Tex Caex j

theorem dGamS_eq_gamSerr_add_lag {M N : ℕ} {p : Params} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {k : ℕ} {GamSExact : ℕ → ℝ}
    {Tex T Caex Ca : ℕ → ℕ → ℝ} :
    dGamS p co nc k GamSExact Tex T Caex Ca
      = fun j => gamSerr p nc co k j Tex T Caex Ca
          + gamSlag p co nc k GamSExact Tex Caex j := by
  funext j
  rfl

/-- 论文原样误差方程包：完整 `ΔΓ_ce`（`dGamCE`）与完整 `Γ_s` 误差（`dGamS`）。 -/
structure MasterErrorEqsFull (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    (T Ca W Tex Caex Wex : ℕ → ℕ → ℝ) (k : ℕ)
    (GamEx dTGamEx HEx GamSExact : ℕ → ℝ)
    (RT_T RT_C RT_W : ℕ → ℝ)
    (RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ) : Prop where
  T_int : ∀ j, 1 ≤ j → j ≤ M - 1 →
    co.Cv k j * dtDiff dt (sub2 Tex T) k j
      = fluxDiv dx (fun i => -(p.Cva * co.epsH k i * co.u k i)) (sub2 Tex T (k + 1)) j
        + sub2 Tex T (k + 1) j * divX dx (fun i => p.Cva * co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)) j
        + co.lam k j * dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca j
        + co.lam k j * dGamS p co nc k GamSExact Tex T Caex Ca j
        + RT_T j
  T_b0 : co.Cv k 0 * dtDiff dt (sub2 Tex T) k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (sub2 Tex T (k + 1)) 0
            - sub2 Tex T (k + 1) 0 / p.Rt0)
        + co.lam k 0 * dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca 0
        + co.lam k 0 * dGamS p co nc k GamSExact Tex T Caex Ca 0
        + RT0_T
  T_bM : co.Cv k M * dtDiff dt (sub2 Tex T) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (sub2 Tex T (k + 1)) (M - 1)
        + (2 / dx) * ((-sub2 Tex T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (sub2 Tex T (k + 1)) (M - 1))
        + co.lam k M * dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca M
        + co.lam k M * dGamS p co nc k GamSExact Tex T Caex Ca M
        + RTM_T
  Ca_int : ∀ j, 1 ≤ j → j ≤ M - 1 →
    co.eps k j * dtDiff dt (sub2 Caex Ca) k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (sub2 Caex Ca (k + 1)) j
        + sub2 Caex Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
        - dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca j
        - dGamS p co nc k GamSExact Tex T Caex Ca j
        + RT_C j
  Ca_b0 : co.eps k 0 * dtDiff dt (sub2 Caex Ca) k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        - dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca 0
        - dGamS p co nc k GamSExact Tex T Caex Ca 0
        + (2 / dx) * (co.D_node k 0 * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            - sub2 Caex Ca (k + 1) 0 / p.Rd0)
        + RT0_C
  Ca_bM : co.eps k M * dtDiff dt (sub2 Caex Ca) k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        - dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca M
        - dGamS p co nc k GamSExact Tex T Caex Ca M
        + (2 / dx) * ((-sub2 Caex Ca (k + 1) M) / RdM p
            - co.D_node k M * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1))
        + RTM_C
  W_int : ∀ j, 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
      = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
        + dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca j + RT_W j
  W_b0 : p.rho * (1 - co.eps k 0) * dtDiff dt (sub2 Wex W) k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (sub2 Wex W (k + 1)) 0
        + dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca 0 + RT0_W
  W_bM : p.rho * (1 - co.eps k M) * dtDiff dt (sub2 Wex W) k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (sub2 Wex W (k + 1)) (M - 1)
        + dGamCE co k GamEx dTGamEx HEx Tex T Caex Ca M + RTM_W

/-- 把 `Γ_s` lag 项移入 RT：T 行加 `λ·gamSlag`，Ca 行减 `gamSlag`。 -/
theorem MasterErrorEqsFull.toMasterErrorEqsDGam {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {GamEx dTGamEx HEx GamSExact : ℕ → ℝ}
    {RT_T RT_C RT_W : ℕ → ℝ}
    {RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W : ℝ}
    (h : MasterErrorEqsFull p M N dx dt co nc T Ca W Tex Caex Wex k
      GamEx dTGamEx HEx GamSExact RT_T RT_C RT_W RT0_T RTM_T RT0_C RTM_C RT0_W RTM_W) :
    MasterErrorEqsDGam p M N dx dt co nc T Ca W Tex Caex Wex k
      GamEx dTGamEx HEx
      (fun j => RT_T j + co.lam k j * gamSlag p co nc k GamSExact Tex Caex j)
      (fun j => RT_C j - gamSlag p co nc k GamSExact Tex Caex j)
      RT_W
      (RT0_T + co.lam k 0 * gamSlag p co nc k GamSExact Tex Caex 0)
      (RTM_T + co.lam k M * gamSlag p co nc k GamSExact Tex Caex M)
      (RT0_C - gamSlag p co nc k GamSExact Tex Caex 0)
      (RTM_C - gamSlag p co nc k GamSExact Tex Caex M)
      RT0_W RTM_W := by
  have hd : ∀ j, dGamS p co nc k GamSExact Tex T Caex Ca j
      = gamSerr p nc co k j Tex T Caex Ca
        + gamSlag p co nc k GamSExact Tex Caex j :=
    fun j => congrFun dGamS_eq_gamSerr_add_lag j
  refine
    { T_int := ?_
      T_b0 := ?_
      T_bM := ?_
      Ca_int := ?_
      Ca_b0 := ?_
      Ca_bM := ?_
      W_int := h.W_int
      W_b0 := h.W_b0
      W_bM := h.W_bM }
  · intro j hj0 hjM
    rw [h.T_int j hj0 hjM]
    simp only [hd]
    unfold gamSlag gamSerr
    ring_nf
  · rw [h.T_b0]
    simp only [hd]
    unfold gamSlag gamSerr
    ring_nf
  · rw [h.T_bM]
    simp only [hd]
    unfold gamSlag gamSerr
    ring_nf
  · intro j hj0 hjM
    rw [h.Ca_int j hj0 hjM]
    simp only [hd]
    unfold gamSlag gamSerr
    ring_nf
  · rw [h.Ca_b0]
    simp only [hd]
    unfold gamSlag gamSerr
    ring_nf
  · rw [h.Ca_bM]
    simp only [hd]
    unfold gamSlag gamSerr
    ring_nf

/-- `J₁` 取完整 `dGamS` 与取 `gamSerr` 的差，恰为 `Γ_s` lag 的加权 `ip`。 -/
theorem J1_dGamS_sub_gamSerr {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca Tex Caex : ℕ → ℕ → ℝ} {k : ℕ}
    {GamSExact : ℕ → ℝ} (tq tR : ℝ) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
        (fun j => dGamS p co nc k GamSExact Tex T Caex Ca j) (fun _ => 0)
      - J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k tq tR
        (fun j => gamSerr p nc co k j Tex T Caex Ca) (fun _ => 0)
      = ip M dx (fun j => co.lam k j * gamSlag p co nc k GamSExact Tex Caex j)
          (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
        - ip M dx (gamSlag p co nc k GamSExact Tex Caex)
          (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j) := by
  unfold J1
  rw [dGamS_eq_gamSerr_add_lag]
  dsimp only
  simp only [sub_zero]
  have hT : (fun j => co.lam k j
        * (gamSerr p nc co k j Tex T Caex Ca
          + gamSlag p co nc k GamSExact Tex Caex j))
      = fun j => co.lam k j * gamSerr p nc co k j Tex T Caex Ca
          + co.lam k j * gamSlag p co nc k GamSExact Tex Caex j := by
    funext j
    ring
  rw [hT, ip_add_left, ip_add_left]
  ring

end FVMNew
