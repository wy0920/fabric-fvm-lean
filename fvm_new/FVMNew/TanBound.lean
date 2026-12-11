import FVMNew.RadialEnergyIneq

/-!
# `section_4_lean_4.md` · Module 2.4 / Lemma 3(ii)：切线边界分解的显式常数

md 第 151–165 行：`δ_tη_{M_r} = α_{C_a}δ_tξ − α_Tδ_te + R_b`，且

`|R_b| ≤ C_{b1}(|e^k|+|e^{k−1}|+|ξ^k|+|ξ^{k−1}|+Δt)
        + C_{b2}(Δt+s_0)(|δ_te^{k−1/2}|+|δ_tξ^{k−1/2}|)`

其中 `C_{b1} := max{M_{g,2}M_{U,t} + ½M_{g,3}M_{U,t}²T_e, C_{g,3}}`、`C_{b2} := ½M_{g,2}C_inc`。

本文件把"四项分别有界 ⟹ 合并成上面的形式"这一步做成定理；四项的来源
（`M_{g,2}, M_{g,3}, C_{g,3}` 的 Taylor 界）仍是假设层。
-/

noncomputable section

namespace FVMNew

/-- **Lemma 3(ii)（切线边界的显式常数）**。 -/
theorem lemma3_tan_bound {Mg2 Mg3 MUt Cg3 Te Cinc dt s0 S D Rb : ℝ}
    (hdt : 0 ≤ dt) (hTe : dt ≤ Te) (hs0 : 0 ≤ s0)
    (hMg2 : 0 ≤ Mg2) (hMg3 : 0 ≤ Mg3) (hMUt : 0 ≤ MUt)
    (hCg3 : 0 ≤ Cg3) (hCinc : 0 ≤ Cinc) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hRb : |Rb| ≤ Mg2 * MUt * S + Cg3 * dt
      + 1 / 2 * Mg3 * MUt ^ 2 * dt * S
      + 1 / 2 * Mg2 * Cinc * (dt + s0) * D) :
    |Rb| ≤ max (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) Cg3 * (S + dt)
      + (1 / 2 * Mg2 * Cinc) * (dt + s0) * D := by
  have hmaxge : Cg3 ≤ max (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) Cg3 := le_max_right _ _
  have hmaxge2 : Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te
      ≤ max (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) Cg3 := le_max_left _ _
  have hkey : Mg2 * MUt * S + 1 / 2 * Mg3 * MUt ^ 2 * dt * S
      ≤ (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) * S := by
    have h1 : 1 / 2 * Mg3 * MUt ^ 2 * dt * S ≤ 1 / 2 * Mg3 * MUt ^ 2 * Te * S := by
      have hnn : 0 ≤ 1 / 2 * Mg3 * MUt ^ 2 * S := by positivity
      nlinarith [hdt, hTe, hnn]
    nlinarith [h1]
  have hb1 : Mg2 * MUt * S + 1 / 2 * Mg3 * MUt ^ 2 * dt * S + Cg3 * dt
      ≤ max (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) Cg3 * (S + dt) := by
    have h1 : (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) * S
        ≤ max (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) Cg3 * S := by
      have := mul_le_mul_of_nonneg_right hmaxge2 hS
      linarith
    have h2 : Cg3 * dt ≤ max (Mg2 * MUt + 1 / 2 * Mg3 * MUt ^ 2 * Te) Cg3 * dt :=
      mul_le_mul_of_nonneg_right hmaxge hdt
    nlinarith [hkey, h1, h2]
  have hfinal : Mg2 * MUt * S + Cg3 * dt + 1 / 2 * Mg3 * MUt ^ 2 * dt * S
      = Mg2 * MUt * S + 1 / 2 * Mg3 * MUt ^ 2 * dt * S + Cg3 * dt := by ring
  have hR : 1 / 2 * Mg2 * Cinc * (dt + s0) * D = (1 / 2 * Mg2 * Cinc) * (dt + s0) * D := by
    ring
  linarith [hRb, hb1, hfinal.le, hfinal.ge, hR.le, hR.ge]

end FVMNew
