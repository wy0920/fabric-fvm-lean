import FVMNew.PhiUpper
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `section_4_lean_4.md` · Module 2.2（Lemma 1(a)）：离散 Gronwall 不等式

Lean 声明顺序的第一块（md §5 的 `BasicDefs`）：

`F^{k+1} ≤ (1+cΔt)F^k + Δtg`（`F ≥ 0`，`c>0`，`g≥0`）⟹ `F^k ≤ e^{ckΔt}(F^0 + g/c)`。

证明：令 `G^k := F^k + g/c`，则 `G^{k+1} ≤ (1+cΔt)G^k`，故 `G^k ≤ (1+cΔt)^k G^0`；
再用 `1+x ≤ e^x` 与 `(e^x)^k = e^{kx}` 换到指数形式。
-/

noncomputable section

namespace FVMNew

/-- **Lemma 1(a)（离散 Gronwall）**。 -/
theorem discrete_gronwall {F : ℕ → ℝ} {c g dt : ℝ} (hc : 0 < c) (hg : 0 ≤ g)
    (hdt : 0 ≤ dt) (hF : ∀ k, 0 ≤ F k)
    {l : ℕ} (hrec : ∀ k, k ≤ l → F (k + 1) ≤ (1 + c * dt) * F k + dt * g) :
    ∀ k, 1 ≤ k → k ≤ l + 1 → F k ≤ Real.exp (c * (k : ℝ) * dt) * (F 0 + g / c) := by
  have hgc : 0 ≤ g / c := div_nonneg hg (le_of_lt hc)
  have hx : 0 ≤ 1 + c * dt := by positivity
  -- 一次递推：`G^{k+1} ≤ (1+cΔt)G^k`
  have hGrec : ∀ k, k ≤ l → F (k + 1) + g / c ≤ (1 + c * dt) * (F k + g / c) := by
    intro k hk
    have h1 := hrec k hk
    have hkey : dt * g = c * dt * (g / c) := by
      field_simp
    calc F (k + 1) + g / c
        ≤ ((1 + c * dt) * F k + dt * g) + g / c := by linarith [h1]
      _ = (1 + c * dt) * (F k + g / c) := by rw [hkey]; ring
  -- 归纳：`G^k ≤ (1+cΔt)^k G^0`
  have hind : ∀ k, k ≤ l + 1 → F k + g / c ≤ (1 + c * dt) ^ k * (F 0 + g / c) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        have hn' : n ≤ l := by omega
        have hprev := ih (by omega : n ≤ l + 1)
        have hstep := hGrec n hn'
        have hGn : 0 ≤ F n + g / c := by
          have := hF n
          linarith
        calc F (n + 1) + g / c
            ≤ (1 + c * dt) * (F n + g / c) := hstep
          _ ≤ (1 + c * dt) * ((1 + c * dt) ^ n * (F 0 + g / c)) :=
              mul_le_mul_of_nonneg_left hprev hx
          _ = (1 + c * dt) ^ (n + 1) * (F 0 + g / c) := by ring
  intro k hk1 hk2
  have hb := hind k hk2
  have hG0 : 0 ≤ F 0 + g / c := by
    have := hF 0
    linarith
  have hpow : (1 + c * dt) ^ k ≤ Real.exp (c * (k : ℝ) * dt) := by
    have h1 : (1 + c * dt) ^ k ≤ (Real.exp (c * dt)) ^ k := by
      exact pow_le_pow_left₀ hx (by simpa [add_comm] using Real.add_one_le_exp (c * dt)) k
    have h2 : (Real.exp (c * dt)) ^ k = Real.exp (c * (k : ℝ) * dt) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [h2] at h1
  calc F k ≤ (1 + c * dt) ^ k * (F 0 + g / c) := by linarith
    _ ≤ Real.exp (c * (k : ℝ) * dt) * (F 0 + g / c) :=
        mul_le_mul_of_nonneg_right hpow hG0

end FVMNew
