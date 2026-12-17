import FVMNew.MasterRows

/-!
# 论文边界格式与 `Dcorr` 退化情形

当前主模型已按论文边界方程采用边界节点 `D_node`（`Ca_b0/Ca_bM`），
`master_macro_identity` 中不再出现 `Dcorr` 修正项；`J₂` 的边界分裂项
`(D_node - D_half)` 仍保留在 `J₂` 定义中，并在宏观恒等式中与
`CagradComp + CarobComp` 的 `J₂ - Dcorr` 分解相消。

本文件保留两条辅助恒等式：`J₁` 的网格/径向拆分，以及 `D_node = D_half` 时
`Dcorr = 0`（用于核对边界项退化情形）。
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

/-- 两端 `D_node = D_half` 时 `Dcorr = 0`（退化边界情形）。 -/
theorem Dcorr_eq_zero_of_dnode {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca Caex : ℕ → ℕ → ℝ} {dx dt : ℝ} {k : ℕ}
    (hD0 : co.D_node k 0 = co.D_half k 0)
    (hDM : co.D_node k M = co.D_half k (M - 1)) :
    Dcorr co nc (Ca := Ca) (Caex := Caex) dx dt k = 0 := by
  unfold Dcorr
  rw [hD0, hDM]
  ring

end FVMNew
