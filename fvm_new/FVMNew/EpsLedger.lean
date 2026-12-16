import FVMNew.SBP

/-!
# `section_4_lean_4.md` · §4.3 第 1–2 步：`ε` 系数账本（供 `linarith` 直接核验）

md 第 319–338 行：取 `c_0 := min{c_mac, 3/4} ∈ (0, 3/4]`（终稿版；本文档先用 `min{c_mac,1}` 的更强形式，因下述估计只用到 `c_0 ≤ 3/4`）、`ε := min{1/6, c_0/32}`，
则三条扣除不等式成立：

* `1 − 3ε ≥ 1/2`（`𝓗` 前系数保持 `1 − 3ε`）；
* `c_mac − 11ε ≥ (21/32)c_0 > (3/8)c_0`（`𝓣` 前系数）；
* `3/4 − 11ε ≥ 13/32 > (3/8)c_0`（径向耗散专用项）。

这里把三条都写成独立可核验的实数不等式，并给出 `ε` 的 `min` 定义形式。
-/

noncomputable section

namespace FVMNew

/-- `ε := min{1/6, c_0/32}`（md 第 334 行）。 -/
def epsLedger (c0 : ℝ) : ℝ := min (1 / 6) (c0 / 32)

theorem epsLedger_pos {c0 : ℝ} (hc0 : 0 < c0) : 0 < epsLedger c0 := by
  unfold epsLedger
  exact lt_min (by norm_num) (by positivity)

theorem epsLedger_le_sixth (c0 : ℝ) : epsLedger c0 ≤ 1 / 6 := by
  unfold epsLedger
  exact min_le_left _ _

theorem epsLedger_le_c0 (c0 : ℝ) : epsLedger c0 ≤ c0 / 32 := by
  unfold epsLedger
  exact min_le_right _ _

/-- **§4.3 第 1 步（`ε` 账本）**：三条扣除不等式同时成立。 -/
theorem eps_ledger {c0 eps : ℝ} (hc0 : 0 < c0) (hc1 : c0 ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 6) (heps2 : eps ≤ c0 / 32) :
    1 - 3 * eps ≥ 1 / 2
      ∧ c0 - 11 * eps ≥ 21 / 32 * c0
      ∧ 3 / 4 - 11 * eps ≥ 13 / 32
      ∧ (3 : ℝ) / 8 * c0 ≤ 13 / 32 := by
  have h1 : 3 * eps ≤ 1 / 2 := by linarith
  have h2 : 11 * eps ≤ 11 / 32 * c0 := by
    have : 11 * eps ≤ 11 * (c0 / 32) := by linarith
    linarith
  have h3 : 11 * eps ≤ 11 / 32 := by linarith
  have h4 : (3 : ℝ) / 8 * c0 ≤ 3 / 8 := by
    nlinarith [hc0, hc1]
  have h5 : (3 : ℝ) / 8 ≤ 13 / 32 := by norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **§4.3 第 1 步（`min` 形式）**：`ε := min{1/6, c_0/32}` 满足账本条件。 -/
theorem eps_ledger_min {c0 : ℝ} (hc0 : 0 < c0) (hc1 : c0 ≤ 1) :
    1 - 3 * epsLedger c0 ≥ 1 / 2
      ∧ c0 - 11 * epsLedger c0 ≥ 21 / 32 * c0
      ∧ 3 / 4 - 11 * epsLedger c0 ≥ 13 / 32
      ∧ (3 : ℝ) / 8 * c0 ≤ 13 / 32 :=
  eps_ledger hc0 hc1 (epsLedger_pos hc0) (epsLedger_le_sixth c0) (epsLedger_le_c0 c0)

/-- 论文 §4.3 的 `c₀ := min{c_mac, 3/4}`。 -/
def c0Ledger (cMac : ℝ) : ℝ := min cMac (3 / 4)

theorem c0Ledger_pos {cMac : ℝ} (h : 0 < cMac) : 0 < c0Ledger cMac :=
  lt_min h (by norm_num)

theorem c0Ledger_le_cmac (cMac : ℝ) : c0Ledger cMac ≤ cMac :=
  min_le_left _ _

theorem c0Ledger_le_three_quarters (cMac : ℝ) : c0Ledger cMac ≤ 3 / 4 :=
  min_le_right _ _

theorem c0Ledger_le_one (cMac : ℝ) : c0Ledger cMac ≤ 1 :=
  le_trans (c0Ledger_le_three_quarters cMac) (by norm_num)

end FVMNew
