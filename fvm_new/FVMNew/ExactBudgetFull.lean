import FVMNew.ExactBudgetCW

/-!
# 三行显式 RT 合并为完整 budget 等式

把 `TrtComp(exactRT_T) + CartComp(exactRT_C) + WrtComp(exactRT_W)` 按
T/Ca/W 三个 budget 恒等式展开，并定义具体的系数误差与余项参数，得到

`TrtComp + CartComp + WrtComp = J₄ + J₅rest + J₆ + J₇`

（左端三个 tested 项取 `exactRT_*`，右端 J 项使用精确系数误差实例化）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 边界节点扩散系数误差（只取 `j=0,M`，其余为 0）。 -/
def dDnCa {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => if j = 0 then h.DnodeE 0 - co.D_node k 0
    else if j = M then h.DnodeE M - co.D_node k M else 0

/-- 三行显式 RT 的完整 budget 等式。 -/
theorem budget_eq_of_exactInterior {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := exactRT_T h)
        (exactRT0_T h) (exactRTM_T h) (T := T) (Tex := h.Tex) k
      + CartComp (M := M) (dx := dx) dt co nc (RT := exactRT_C h)
          (exactRT0_C h) (exactRTM_C h) (Ca := Ca) (Caex := h.Caex) k
      + WrtComp (M := M) (dx := dx) dt (RT := exactRT_W h)
          (exactRT0_W h) (exactRTM_W h) (W := W) (Wex := h.Wex) k
      = J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k (dAT h) (dBCa h) (dDCa h) (dDwW h)
        + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k h.CvE (dtDiff dt h.Tex k)
            h.epsE (dtDiff dt h.Caex k) (fun j => p.rho * (1 - h.epsE j))
            (dtDiff dt h.Wex k) h.R1 h.R2 h.R3
        + J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k (dKeT h) (dDCa h) (dDwW h)
            (dDnCa h) (fun _ => 0)
        + J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k
            (dx / 2 * h.R1 0) (dx / 2 * h.R1 M)
            (dx / 2 * h.R2 0) (dx / 2 * h.R2 M)
            (dx / 2 * h.R3 0) (dx / 2 * h.R3 M) := by
  rw [TrtComp_exactRT_T_eq_budget h hdx hM,
    CartComp_exactRT_C_eq_budget h hdx hM,
    WrtComp_exactRT_W_eq_budget h hM]
  unfold J4 J5rest J6 J7
  have hrho : (fun j => (p.rho * (1 - co.eps k j) - p.rho * (1 - h.epsE j))
        * dtDiff dt h.Wex k j)
      = fun j => p.rho * (h.epsE j - co.eps k j) * dtDiff dt h.Wex k j := by
    funext j
    ring
  simp only [hrho, dDnCa, dDnodeCa, Finset.sum_add_distrib]
  have hM0 : M ≠ 0 := by omega
  simp [hM0, Ne.symm hM0]
  ring

/-- 结合 `radLHS ≤ tq+tR`，由精确关系得到 `theorem1_of_budget_Full` 所需 `hbudget`。 -/
theorem hbudget_of_exactInterior {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hdx : dx ≠ 0) (hM : 1 ≤ M)
    {radLHS tq tR : ℝ} (hrad : radLHS ≤ tq + tR) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := exactRT_T h)
        (exactRT0_T h) (exactRTM_T h) (T := T) (Tex := h.Tex) k
      + CartComp (M := M) (dx := dx) dt co nc (RT := exactRT_C h)
          (exactRT0_C h) (exactRTM_C h) (Ca := Ca) (Caex := h.Caex) k
      + WrtComp (M := M) (dx := dx) dt (RT := exactRT_W h)
          (exactRT0_W h) (exactRTM_W h) (W := W) (Wex := h.Wex) k
      + radLHS
      ≤ (tq + tR)
        + J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k (dAT h) (dBCa h) (dDCa h) (dDwW h)
        + J5rest p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k h.CvE (dtDiff dt h.Tex k)
            h.epsE (dtDiff dt h.Caex k) (fun j => p.rho * (1 - h.epsE j))
            (dtDiff dt h.Wex k) h.R1 h.R2 h.R3
        + J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k (dKeT h) (dDCa h) (dDwW h)
            (dDnCa h) (fun _ => 0)
        + J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := h.Tex)
            (Caex := h.Caex) (Wex := h.Wex) k
            (dx / 2 * h.R1 0) (dx / 2 * h.R1 M)
            (dx / 2 * h.R2 0) (dx / 2 * h.R2 M)
            (dx / 2 * h.R3 0) (dx / 2 * h.R3 M) := by
  have hb := budget_eq_of_exactInterior (T := T) (Ca := Ca) (W := W) (nc := nc)
    h hdx hM
  linarith [hb, hrad]

end FVMNew
