import FVMNew.J2Shape
import FVMNew.EnergyTelescope

/-!
# `J₂` 账本界的系数界包装

`J2_le_ledger_of_bounds` 把 `J2_le_ledger` 中可自动推出的非负性/梯度和条件
（`hAT`, `hAC`, `hAW`, `hgT`, `hgC`, `hgW`, `hHk`）从系数下界与边界非负性导出，
从而把 `hJ2` 的实例化简化为：系数上下界、`D_node` 边界差界、`J₂` 的 `L∞` 斜率界等。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `J₂` 账本界的显式右端。 -/
def J2LedgerRHS {M N : ℕ} (p : Params) (dx dt Rf : ℝ)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (dtEtaSq : ℕ → ℝ)
    (eps cT cC AmaxT AmaxC K1 K2 : ℝ) (k : ℕ) : ℝ :=
  eps * ((2 + 4 / dx) *
      Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    + (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
        + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
        + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
            / (4 * eps * cC * dx)))
      * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hbdy p dx co nc Tex T Caex Ca Wex W k k)

/-- **`J₂` 账本界（系数界版）**。 -/
theorem J2_le_ledger_of_bounds {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {eps cT cC cW AmaxT AmaxC K1 K2 : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (heps : 0 < eps) (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC)
    (hD1 : (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (hD2 : (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2)
    (hwT : ∀ j ∈ Finset.range M, cT ≤ coeffT co nc k j)
    (hwC : ∀ j ∈ Finset.range M, cC ≤ coeffC co nc k j)
    (hwW : ∀ j ∈ Finset.range M, cW ≤ coeffW co k j)
    (hbT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : 0 ≤ muC co nc k M / (2 * RdM p))
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k)
      ≤ J2LedgerRHS p dx dt Rf co nc (T := T) (Ca := Ca) (W := W)
          (Tex := Tex) (Caex := Caex) (Wex := Wex) dtEtaSq
          eps cT cC AmaxT AmaxC K1 K2 k := by
  have hcoeffT_nn : ∀ j ∈ Finset.range M, 0 ≤ coeffT co nc k j := by
    intro j hj
    exact le_trans (le_of_lt hcT) (hwT j hj)
  have hcoeffC_nn : ∀ j ∈ Finset.range M, 0 ≤ coeffC co nc k j := by
    intro j hj
    exact le_trans (le_of_lt hcC) (hwC j hj)
  have hcoeffW_nn : ∀ j ∈ Finset.range M, 0 ≤ coeffW co k j := by
    intro j hj
    exact le_trans (le_of_lt hcW) (hwW j hj)
  have hAT : 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
      * ((muT co nc k j + muT co nc k (j + 1)) / 2)
      * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hcoeffT_nn j hj) (sq_nonneg _)) (le_of_lt hdx)
  have hAC : 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
      * ((muC co nc k j + muC co nc k (j + 1)) / 2)
      * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hcoeffC_nn j hj) (sq_nonneg _)) (le_of_lt hdx)
  have hAW : 0 ≤ ∑ j ∈ Finset.range M,
      co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hcoeffW_nn j hj) (sq_nonneg _)) (le_of_lt hdx)
  have hgT : 0 ≤ gradT dx co nc Tex T k (k + 1) := by
    rw [gradT_eq_sum]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hcoeffT_nn j hj) (sq_nonneg _)) (le_of_lt hdx)
  have hgC : 0 ≤ gradC dx co nc Caex Ca k (k + 1) := by
    rw [gradC_eq_sum]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hcoeffC_nn j hj) (sq_nonneg _)) (le_of_lt hdx)
  have hgW : 0 ≤ gradW dx co Wex W k (k + 1) := by
    rw [gradW_eq_sum]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hcoeffW_nn j hj) (sq_nonneg _)) (le_of_lt hdx)
  have hbT0' : 0 ≤ bcT0 p co nc k := by simpa [bcT0] using hbT0
  have hbTM' : 0 ≤ bcTM p co nc k := by simpa [bcTM] using hbTM
  have hbC0' : 0 ≤ bcC0 p co nc k := by simpa [bcC0] using hbC0
  have hbCM' : 0 ≤ bcCM p co nc k := by simpa [bcCM] using hbCM
  have hHk : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k k :=
    Hbdy_nonneg (M := M) (p := p) (dx := dx) (co := co) (nc := nc)
      (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
      (k := k) (m := k) hdx hcoeffT_nn hcoeffC_nn hcoeffW_nn
      hbT0' hbTM' hbC0' hbCM'
  exact J2_le_ledger (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (eps := eps) (cT := cT) (cC := cC) (AmaxT := AmaxT) (AmaxC := AmaxC)
    (K1 := K1) (K2 := K2) dtEtaSq hdx hdt hM hAT hAC hAW hbT0 hbTM hbC0 hbCM
    heps hcT hcC hAmaxT hAmaxC hK1 hK2 hA hB hD1 hD2 hwT hwC hgT hgC hgW hHk hEta

/-- **全局系数界下的 `hJ2`**：对 `k ≤ l` 一致成立。 -/
theorem J2_ledger_of_global_bounds {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {l : ℕ}
    {eps cT cC cW AmaxT AmaxC K1 K2 : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (heps : 0 < eps) (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hA : ∀ k ≤ l, ∀ j ∈ Finset.range M,
      |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ k ≤ l, ∀ j ∈ Finset.range M,
      |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC)
    (hD1 : ∀ k ≤ l, (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (hD2 : ∀ k ≤ l, (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2)
    (hwT : ∀ k ≤ l, ∀ j ∈ Finset.range M, cT ≤ coeffT co nc k j)
    (hwC : ∀ k ≤ l, ∀ j ∈ Finset.range M, cC ≤ coeffC co nc k j)
    (hwW : ∀ k ≤ l, ∀ j ∈ Finset.range M, cW ≤ coeffW co k j)
    (hbT0 : ∀ k ≤ l, 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : ∀ k ≤ l, 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : ∀ k ≤ l, 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : ∀ k ≤ l, 0 ≤ muC co nc k M / (2 * RdM p))
    (hEta : ∀ k ≤ l, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    ∀ k ≤ l,
      J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k)
      ≤ J2LedgerRHS p dx dt Rf co nc (T := T) (Ca := Ca) (W := W)
          (Tex := Tex) (Caex := Caex) (Wex := Wex) dtEtaSq
          eps cT cC AmaxT AmaxC K1 K2 k := by
  intro k hk
  exact J2_le_ledger_of_bounds (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) (eps := eps) (cT := cT) (cC := cC)
    (cW := cW) (AmaxT := AmaxT) (AmaxC := AmaxC) (K1 := K1) (K2 := K2)
    dtEtaSq hdx hdt hM heps hcT hcC hcW hAmaxT hAmaxC hK1 hK2
    (hA k hk) (hB k hk) (hD1 k hk) (hD2 k hk)
    (hwT k hk) (hwC k hk) (hwW k hk)
    (hbT0 k hk) (hbTM k hk) (hbC0 k hk) (hbCM k hk) (hEta k hk)

end FVMNew
