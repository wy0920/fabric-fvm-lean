import FVMNew.Errata

/-!
# 论文（方案 2）§3 的 2×2 凝聚块：rank-1 PSD 的重实例化

论文（`JSC261208_NEW.tex` 335–336 行）采用统一全切线 `Γ_ce^{k+1}` 后，局部耦合块变为

`[[λ(s_T − ∂_TΓ_ce), −λ(s_Ca + H)], [−(s_T − ∂_TΓ_ce), s_Ca + H]]`，

即把 v1 的 `s_T ↦ s_T − ∂_TΓ_ce`、`s_Ca ↦ s_Ca + H`。

`coupling_psd` 的陈述对 `sT, sC` 是符号化的（只要求 `sT = (1−ε)κ aT`、`sC = (1−ε)κ aC`），
故取"有效灵敏度" `aT := (s_T − ∂_TΓ_ce)/((1−ε)κ_r)`、`aC := (s_Ca + H)/((1−ε)κ_r)`
即可直接复用。
-/

noncomputable section

namespace FVMNew

/-- **方案 2 的 2×2 块仍是 rank-1 PSD**（`coupling_psd` 的重实例化）。 -/
theorem coupling_psd_v2 {lam sT sC dTG H eps kappa x y : ℝ}
    (hlam : lam ≠ 0) (heps : 1 - eps ≠ 0) (hk : kappa ≠ 0) :
    (((sT - dTG) / ((1 - eps) * kappa)) / (lam * (1 - eps)))
        * (x * (lam * (sT - dTG) * x - lam * (sC + H) * y))
      + (((sC + H) / ((1 - eps) * kappa)) / (1 - eps))
        * (y * (-(sT - dTG) * x + (sC + H) * y))
      = kappa * (((sT - dTG) / ((1 - eps) * kappa)) * x
          - ((sC + H) / ((1 - eps) * kappa)) * y) ^ 2 := by
  have h1 : (sT - dTG) = (1 - eps) * kappa * ((sT - dTG) / ((1 - eps) * kappa)) := by
    field_simp
  have h2 : (sC + H) = (1 - eps) * kappa * ((sC + H) / ((1 - eps) * kappa)) := by
    field_simp
  exact coupling_psd (sT := sT - dTG) (sC := sC + H)
    (aT := (sT - dTG) / ((1 - eps) * kappa)) (aC := (sC + H) / ((1 - eps) * kappa))
    h1 h2 hlam heps

end FVMNew
