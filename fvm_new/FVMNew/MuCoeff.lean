import FVMNew.Model

/-!
# 缺项补齐：`μ_T`、`μ_C`（论文 tex 425 的定义）

论文 (H3) 定义（`JSC261208_NEW.tex` 第 425 行）：

`μ_T := α_T / (λ(1−ε))`，`μ_C := α_{C_a} / (1−ε)`，

并给出 `0 < μ_{T,min} ≤ μ_T ≤ μ_{T,max}`、`0 < μ_{C,min} ≤ μ_C ≤ μ_{C,max}`。

这两者是 master tested inequality（tex 748–757）的**测试函数**里的权：

`⟨C_v^k δ_t e, μ_T^k δ_t e⟩ + ⟨ε^k δ_t ξ, μ_C^k δ_t ξ⟩ + ⟨ρ_s^k δ_t ζ, δ_t ζ⟩ ≤ Σ_r J_r^k`。

它们此前在 Lean 模型中缺失（`DiscCoeffs` / `NewCoeffs` / `Params` 都没有对应字段）。
本文件补上定义与连接恒等式 `λ(1−ε)μ_T = α_T`、`(1−ε)μ_C = α_{C_a}`（tex 第 814 行用到）。

记号对照（已核对）：`nc.aT ↔ α_T`、`nc.aCa ↔ α_{C_a}`、`nc.kappa ↔ κ_r`（tex 第 321–324 行
`s_T = (1−ε)κ_r α_T` 与 Lean `sT eps kappa aT = (1−eps)κ aT` 一致）。
-/

noncomputable section

namespace FVMNew

open FVM

/-- 论文 tex 425：`μ_T := α_T/(λ(1−ε))`（节点量）。 -/
def muT {M N : ℕ} (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k j : ℕ) : ℝ :=
  nc.aT k j / (co.lam k j * (1 - co.eps k j))

/-- 论文 tex 425：`μ_C := α_{C_a}/(1−ε)`（节点量）。 -/
def muC {M N : ℕ} (co : DiscCoeffs M N) (nc : NewCoeffs M N) (k j : ℕ) : ℝ :=
  nc.aCa k j / (1 - co.eps k j)

/-- **`λ(1−ε)μ_T = α_T`**（tex 第 814 行）。 -/
theorem lam_mul_muT {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k j : ℕ}
    (hlam : co.lam k j ≠ 0) (heps : 1 - co.eps k j ≠ 0) :
    co.lam k j * (1 - co.eps k j) * muT co nc k j = nc.aT k j := by
  unfold muT
  field_simp

/-- **`(1−ε)μ_C = α_{C_a}`**（tex 第 814 行）。 -/
theorem one_sub_eps_muC {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k j : ℕ}
    (heps : 1 - co.eps k j ≠ 0) :
    (1 - co.eps k j) * muC co nc k j = nc.aCa k j := by
  unfold muC
  field_simp

/-- `μ_T` 的正性（由 `α_T > 0`、`λ > 0`、`ε < 1`）。 -/
theorem muT_pos {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k j : ℕ}
    (ha : 0 < nc.aT k j) (hlam : 0 < co.lam k j) (heps : co.eps k j < 1) :
    0 < muT co nc k j := by
  unfold muT
  exact div_pos ha (mul_pos hlam (by linarith))

/-- `μ_C` 的正性（由 `α_{C_a} > 0`、`ε < 1`）。 -/
theorem muC_pos {M N : ℕ} {co : DiscCoeffs M N} {nc : NewCoeffs M N} {k j : ℕ}
    (ha : 0 < nc.aCa k j) (heps : co.eps k j < 1) :
    0 < muC co nc k j := by
  unfold muC
  exact div_pos ha (by linarith)

end FVMNew
