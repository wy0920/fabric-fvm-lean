import FVM.Model.CoupledScheme
import FVMNew.Condensation

/-!
# 新格式的宏观方程（模型层）

由静态凝聚（E）得吸湿/解吸速率
`Γ_s^{k+1} = s_{C_a}C_a^{k+1} − s_T T^{k+1} + s_0`，
其中 `s_{C_a} = (1−ε)κ_rα_{C_a}`、`s_T = (1−ε)κ_rα_T`、
`s_0 = (1−ε)(κ_r(g − α_{C_a}C_a^k + α_T T^k) − β_r)`。

本文件给出：
* `sC/sT/s0` 的定义与 `gammas_affine`（与 `(1−ε)q̂` 的等价）；
* `NewCoeffs`（新格式额外系数）与 `CoupledSchemeNew`（新格式的 T/Ca/W 方程）。
-/

noncomputable section

namespace FVMNew

open FVM

/-- `s_{C_a} = (1−ε)κ_rα_{C_a}`。 -/
def sC (eps kappa aC : ℝ) : ℝ := (1 - eps) * kappa * aC

/-- `s_T = (1−ε)κ_rα_T`。 -/
def sT (eps kappa aT : ℝ) : ℝ := (1 - eps) * kappa * aT

/-- `s_0 = (1−ε)(κ_r(g − α_{C_a}C_a^k + α_T T^k) − β_r)`。 -/
def s0 (eps kappa g aC aT CaOld TOld beta : ℝ) : ℝ :=
  (1 - eps) * (kappa * (g - aC * CaOld + aT * TOld) - beta)

/-- **E.1（等价性）**：`s_{C_a}C_a − s_T T + s_0 = (1−ε)q̂`（线性化形式）。 -/
theorem gammas_affine {eps kappa aC aT g CaOld TOld beta Ca T : ℝ} :
    sC eps kappa aC * Ca - sT eps kappa aT * T
        + s0 eps kappa g aC aT CaOld TOld beta
      = (1 - eps) * (kappa * (g + aC * (Ca - CaOld) - aT * (T - TOld)) - beta) := by
  unfold sC sT s0
  ring

/-- 新格式的额外节点系数（静态凝聚产生）。 -/
structure NewCoeffs (M N : ℕ) where
  /-- `κ_{r,j}^k`。 -/
  kappa : ℕ → ℕ → ℝ
  /-- `α_{T,j}^k`。 -/
  aT : ℕ → ℕ → ℝ
  /-- `α_{C_a,j}^k`。 -/
  aCa : ℕ → ℕ → ℝ
  /-- `g_j^k = ρW_eq(RH)|^k`。 -/
  g : ℕ → ℕ → ℝ
  /-- `β_{r,j}^k`（静态凝聚显式部分）。 -/
  beta : ℕ → ℕ → ℝ

/-- `Γ_s` 在 `(k,j)` 的线性化系数（`k+1` 层未知量 `T, C_a` 的系数）。 -/
def gamS (p : Params) (nc : NewCoeffs M N) (co : DiscCoeffs M N) (k j : ℕ)
    (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  sC (co.eps k j) (nc.kappa k j) (nc.aCa k j) * Ca (k + 1) j
    - sT (co.eps k j) (nc.kappa k j) (nc.aT k j) * T (k + 1) j
    + s0 (co.eps k j) (nc.kappa k j) (nc.g k j) (nc.aCa k j) (nc.aT k j)
        (Ca k j) (T k j) (nc.beta k j)

/-- **统一全切线相变率 `Γ_{ce,j}^{k+1}`**（论文 `eq:Gamma_ce_tan`，方案 2）：

`Γ_ce^{k+1} = Γ_ce^k + ∂_TΓ_ce|^k (T^{k+1} − T^k) + H^k (C_a^{k+1} − C_a^k)`。

三个宏观方程共享此定义，保证精确气液抵消。 -/
def gamCE (co : DiscCoeffs M N) (k j : ℕ) (T Ca : ℕ → ℕ → ℝ) : ℝ :=
  co.Gam k j + co.dTGam k j * (T (k + 1) j - T k j) + co.H k j * (Ca (k + 1) j - Ca k j)

/-- **新格式宏观方程**（T/Ca/W，内部节点；`Γ_s` 用 `k+1` 层线性化）。 -/
structure CoupledSchemeNew (p : Params) (M N : ℕ) (dx dt : ℝ)
    (co : DiscCoeffs M N) (nc : NewCoeffs M N) (T Ca W : ℕ → ℕ → ℝ) : Prop where
  T_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    co.Cv k j * dtDiff dt T k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva)) (T (k + 1)) j
        + T (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j
        + diffDiv dx (fun i => co.Ke k i) (T (k + 1)) j
        + co.lam k j * gamCE co k j T Ca
        + co.lam k j * gamS p nc co k j T Ca
  Ca_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    co.eps k j * dtDiff dt Ca k j
      = fluxDiv dx (fun i => -(co.epsH k i * co.u k i)) (Ca (k + 1)) j
        + Ca (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i) j
        + diffDiv dx (fun i => co.D_half k i) (Ca (k + 1)) j
        - divX dx (fun i => co.D_half k i) j * DeltaX dx (Ca (k + 1)) j
        - gamCE co k j T Ca
        - gamS p nc co k j T Ca
  W_int : ∀ k j, k < N → 1 ≤ j → j ≤ M - 1 →
    p.rho * (1 - co.eps k j) * dtDiff dt W k j
      = diffDiv dx (fun i => co.Dw k i) (W (k + 1)) j
        - divX dx (fun i => co.Dw k i) j * DeltaX dx (W (k + 1)) j
        + gamCE co k j T Ca
  -- 左边界：温度（Robin `R_{t0}`）
  T_b0 : ∀ k, k < N →
    co.Cv k 0 * dtDiff dt T k 0
      = (-(co.epsH k 0 * co.u k 0 * p.Cva)) * dxDiff dx (T (k + 1)) 0
        + (2 / dx) * (co.Ke k 0 * dxDiff dx (T (k + 1)) 0
            - (T (k + 1) 0 - co.Tin (k + 1)) / p.Rt0)
        + co.lam k 0 * gamCE co k 0 T Ca
        + co.lam k 0 * gamS p nc co k 0 T Ca
  -- 右边界：温度（Robin `R_{t1}+1/h_t`）
  T_bM : ∀ k, k < N →
    co.Cv k M * dtDiff dt T k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1) * p.Cva))
          * dxDiff dx (T (k + 1)) (M - 1)
        + (2 / dx) * ((co.Tenv (k + 1) - T (k + 1) M) / RtM p
            - co.Ke k (M - 1) * dxDiff dx (T (k + 1)) (M - 1))
        + co.lam k M * gamCE co k M T Ca
        + co.lam k M * gamS p nc co k M T Ca
  -- 左边界：水蒸气
  Ca_b0 : ∀ k, k < N →
    co.eps k 0 * dtDiff dt Ca k 0
      = (-(co.epsH k 0 * co.u k 0)) * dxDiff dx (Ca (k + 1)) 0
        - gamCE co k 0 T Ca
        - gamS p nc co k 0 T Ca
        + (2 / dx) * (co.D_half k 0 * dxDiff dx (Ca (k + 1)) 0
            - (Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0)
  -- 右边界：水蒸气
  Ca_bM : ∀ k, k < N →
    co.eps k M * dtDiff dt Ca k M
      = (-(co.epsH k (M - 1) * co.u k (M - 1)))
          * dxDiff dx (Ca (k + 1)) (M - 1)
        - gamCE co k M T Ca
        - gamS p nc co k M T Ca
        + (2 / dx) * ((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p
            - co.D_half k (M - 1) * dxDiff dx (Ca (k + 1)) (M - 1))
  -- 左边界：自由液态水
  W_b0 : ∀ k, k < N →
    p.rho * (1 - co.eps k 0) * dtDiff dt W k 0
      = (2 / dx) * co.Dw k 0 * dxDiff dx (W (k + 1)) 0 + gamCE co k 0 T Ca
  -- 右边界：自由液态水
  W_bM : ∀ k, k < N →
    p.rho * (1 - co.eps k M) * dtDiff dt W k M
      = -(2 / dx) * co.Dw k (M - 1) * dxDiff dx (W (k + 1)) (M - 1)
        + gamCE co k M T Ca

/-- **F.1（模型形式）**：耦合块经热力学权重对称化后二次型为完全平方
（用新定义的 `sC/sT`，与 `Section2.coupling_psd` 对接）。 -/
theorem coupling_psd_model {eps kappa lam aT aC x y : ℝ}
    (hlam : lam ≠ 0) (heps : 1 - eps ≠ 0) :
    (aT / (lam * (1 - eps)))
        * (x * (lam * sT eps kappa aT * x - lam * sC eps kappa aC * y))
      + (aC / (1 - eps)) * (y * (-sT eps kappa aT * x + sC eps kappa aC * y))
      = kappa * (aT * x - aC * y) ^ 2 :=
  coupling_psd (sT := sT eps kappa aT) (sC := sC eps kappa aC) rfl rfl hlam heps

/-- **E.1（旧状态处精确还原）**：在 `(C_a^k, T^k)` 处线性化 `Γ_s` 给出 `(1−ε)(κ_r g − β)`，
即切线线性化在旧状态处无高阶误差。 -/
theorem gammas_affine_old {eps kappa aC aT g CaOld TOld beta : ℝ} :
    sC eps kappa aC * CaOld - sT eps kappa aT * TOld
        + s0 eps kappa g aC aT CaOld TOld beta
      = (1 - eps) * (kappa * g - beta) := by
  rw [gammas_affine]
  ring

end FVMNew
