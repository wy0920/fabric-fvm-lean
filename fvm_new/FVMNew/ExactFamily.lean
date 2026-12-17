import FVMNew.ExactBudgetFull

/-!
# 精确数据族 ⇒ `theorem1_of_budget_Full` 所需的 `hE` 与 `hbudget`

本文件把一个跨层的精确数据族 `h : ∀ k, ExactInteriorData ... k` 与
`CoupledSchemeNew` 组装为逐层 `MasterErrorEqsFull`，并给出带具体
J 参数实例的逐层 budget 界，形式上正好对应 `theorem1_of_budget_Full`
的 `hE` 和 `hbudget` 前提。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 精确数据族 + 数值格式 ⇒ 所有层的 `MasterErrorEqsFull`（RT 为显式 `exactRT_*`）。 -/
theorem masterErrorEqsFull_all_of_exactFamily {M N l : ℕ} {p : Params}
    {dx dt : ℝ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {GamEx dTGamEx HEx GamSExact : ℕ → ℕ → ℝ}
    (h : ∀ k, ExactInteriorData p M N dx dt co k)
    (hs : CoupledSchemeNew p M N dx dt co nc T Ca W)
    (hlN : l < N)
    (hTex : ∀ k, (h k).Tex = Tex) (hCaex : ∀ k, (h k).Caex = Caex)
    (hWex : ∀ k, (h k).Wex = Wex)
    (hGam : ∀ k, (h k).GamE = GamEx k)
    (hdTGam : ∀ k, (h k).dTGamE = dTGamEx k)
    (hHE : ∀ k, (h k).HE = HEx k)
    (hGS : ∀ k, (h k).GamSExact = GamSExact k) :
    ∀ k ≤ l,
      MasterErrorEqsFull p M N dx dt co nc T Ca W Tex Caex Wex k
        (fun j => GamEx k j) (fun j => dTGamEx k j) (fun j => HEx k j)
        (fun j => GamSExact k j)
        (exactRT_T (h k)) (exactRT_C (h k)) (exactRT_W (h k))
        (exactRT0_T (h k)) (exactRTM_T (h k))
        (exactRT0_C (h k)) (exactRTM_C (h k))
        (exactRT0_W (h k)) (exactRTM_W (h k)) := by
  intro k hk
  have hkN : k < N := lt_of_le_of_lt hk hlN
  have hE := masterErrorEqsFull_of_exactInterior (T := T) (Ca := Ca) (W := W)
    (h k) hs hkN
  simpa [hTex k, hCaex k, hWex k, hGam k, hdTGam k, hHE k, hGS k] using hE

/-- 精确数据族 + `radLHS ≤ tq+tR` ⇒ 所有层的具体 `hbudget` 不等式。 -/
theorem hbudget_all_of_exactFamily {M N l : ℕ} {p : Params}
    {dx dt : ℝ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W : ℕ → ℕ → ℝ}
    (h : ∀ k, ExactInteriorData p M N dx dt co k)
    (hdx : dx ≠ 0) (hM : 1 ≤ M)
    {radLHS tq tR : ℕ → ℝ}
    (hrad : ∀ k ≤ l, radLHS k ≤ tq k + tR k) :
    ∀ k ≤ l,
      TrtComp (M := M) (dx := dx) dt co nc (RT := exactRT_T (h k))
          (exactRT0_T (h k)) (exactRTM_T (h k)) (T := T) (Tex := (h k).Tex) k
        + CartComp (M := M) (dx := dx) dt co nc (RT := exactRT_C (h k))
            (exactRT0_C (h k)) (exactRTM_C (h k))
            (Ca := Ca) (Caex := (h k).Caex) k
        + WrtComp (M := M) (dx := dx) dt (RT := exactRT_W (h k))
            (exactRT0_W (h k)) (exactRTM_W (h k))
            (W := W) (Wex := (h k).Wex) k
        + radLHS k
        ≤ (tq k + tR k)
          + J4 dx dt M co nc (T := T) (Ca := Ca) (W := W)
              (Tex := (h k).Tex) (Caex := (h k).Caex) (Wex := (h k).Wex) k
              (dAT (h k)) (dBCa (h k)) (dDCa (h k)) (dDwW (h k))
          + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W)
              (Tex := (h k).Tex) (Caex := (h k).Caex) (Wex := (h k).Wex) k
              (h k).CvE (dtDiff dt (h k).Tex k) (h k).epsE
              (dtDiff dt (h k).Caex k)
              (fun j => p.rho * (1 - (h k).epsE j))
              (dtDiff dt (h k).Wex k) (h k).R1 (h k).R2 (h k).R3
          + J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W)
              (Tex := (h k).Tex) (Caex := (h k).Caex) (Wex := (h k).Wex) k
              (dKeT (h k)) (dDCa (h k)) (dDwW (h k))
              (dDnCa (h k)) (fun _ => 0)
          + J7 dt M co nc (T := T) (Ca := Ca) (W := W)
              (Tex := (h k).Tex) (Caex := (h k).Caex) (Wex := (h k).Wex) k
              (dx / 2 * (h k).R1 0) (dx / 2 * (h k).R1 M)
              (dx / 2 * (h k).R2 0) (dx / 2 * (h k).R2 M)
              (dx / 2 * (h k).R3 0) (dx / 2 * (h k).R3 M) := by
  intro k hk
  exact hbudget_of_exactInterior (T := T) (Ca := Ca) (W := W) (nc := nc)
    (h k) hdx hM (hrad k hk)

end FVMNew
