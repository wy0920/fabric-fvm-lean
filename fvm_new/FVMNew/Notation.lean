import FVMNew.MassConservation

/-!
# 符号对齐（论文 `JSC261208_NEW (1).tex` ↔ 本工程）

论文第 279–283 行的径向权重是

`w_{r,0} = Δr²/8`、`w_{r,i} = r_i Δr`（`1≤i≤M_r−1`）、`w_{r,M_r} = (R_f² − r_{M_r−1/2}²)/2`，

并称 `Σ_{i=0}^{M_r} w_{r,i} = R_f²/2`。

本工程早期为与旧 `fvm` 工程保持兼容，把权重**除以 `Δr`** 存为 `radW`：

`radW 0 = Δr/8`、`radW i = iΔr`、`radW M_r = (M_r−1/4)Δr/2`，

因此恒有 `w_{r,i} = Δr · radW_i`。本文件把论文符号 `wR`（即 `w_{r,i}`）显式引入并给出桥接定理，
使得后续所有定理都能以论文原样陈述。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 论文的径向控制体权重 `w_{r,i}`（**含** `Δr` 因子）。 -/
def wR (Mr : ℕ) (dr : ℝ) (i : ℕ) : ℝ := dr * radW Mr dr i

/-- `w_{r,0} = Δr²/8`（论文第 279 行）。 -/
theorem wR_zero (Mr : ℕ) (dr : ℝ) : wR Mr dr 0 = dr ^ 2 / 8 := by
  unfold wR radW
  norm_num
  ring

/-- `w_{r,i} = r_iΔr`（论文第 280 行）。 -/
theorem wR_mid {Mr i : ℕ} {dr : ℝ} (hi : 1 ≤ i) (hiM : i ≤ Mr - 1) :
    wR Mr dr i = (i : ℝ) * dr ^ 2 := by
  unfold wR radW
  rw [if_neg (by omega : ¬i = 0), if_neg (by omega : ¬i = Mr)]
  ring

/-- `w_{r,M_r} = (R_f² − r_{M_r−1/2}²)/2`（论文第 281 行）。 -/
theorem wR_last {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) :
    wR Mr dr Mr = (((Mr : ℝ) * dr) ^ 2 - (((Mr : ℝ) - 1 / 2) * dr) ^ 2) / 2 := by
  unfold wR
  rw [radW_last hMr]
  ring

/-- **Lemma 1.1（论文原样）**：`Σ_{i=0}^{M_r} w_{r,i} = R_f²/2`。 -/
theorem wR_sum {Mr : ℕ} {dr : ℝ} (hMr : 2 ≤ Mr) :
    (∑ i ∈ Finset.range (Mr + 1), wR Mr dr i) = ((Mr : ℝ) * dr) ^ 2 / 2 := by
  unfold wR
  rw [← Finset.mul_sum]
  exact radW_sum hMr

/-- 论文的束缚水径向平均 `C_{f,j}^k = (2/R_f²)Σ w_{r,i}C'^{,k}_{f,j,i}`（第 285 行）。 -/
def Cbar (Mr : ℕ) (dr : ℝ) (C' : Grid) : ℝ :=
  (2 / ((Mr : ℝ) * dr) ^ 2) * ∑ i ∈ Finset.range (Mr + 1), wR Mr dr i * C' i

end FVMNew
