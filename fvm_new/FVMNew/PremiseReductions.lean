import FVMNew.DissipationLink
import FVMNew.EnergyTelescope
import FVMNew.H2Absorb
import FVMNew.JInst

/-!
# 论文估计前提的归约接口

把 `theorem1_of_exactFamily` / `theorem1_of_budget_Full` 中若干“成品形态”
前提（`hTseq`,`hvar`,`hH2`）接到已有估计引理上：

* `hTseq_of_coeff_bounds_rad`：由系数下界 + `radLHS = (2/R_f²)ΔtEtaSq` 给出 `hTseq`；
* `hvar_of_coeff_time_bounds`：由系数时间变化界与正下界给出 `hvar`；
* `hH2_of_perLayer`：由逐层 H2 估计给出 `H2Absorb`（带 `K = Kmax·16C_end²/c₀`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 由全局系数下界证明 `hTseq`（预算中的径向项取 `radLHS = 2/R_f²·dtEtaSq`）。 -/
theorem hTseq_of_coeff_bounds_rad {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {radLHS : ℕ → ℝ}
    {Cmin muTmin epsMin muCmin eps0 c0 : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx)
    (hCmin : 0 ≤ Cmin) (hmuTmin : 0 ≤ muTmin)
    (hepsMin : 0 ≤ epsMin) (hmuCmin : 0 ≤ muCmin)
    (hrho : 0 ≤ p.rho) (heps0 : eps0 < 1)
    (hc0 : 0 ≤ c0)
    (hc0cmac : c0 ≤ cmac Cmin muTmin epsMin muCmin p.rho eps0)
    (hc01 : c0 ≤ 1)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hCv : ∀ k j, Cmin ≤ co.Cv k j)
    (hmuT : ∀ k j, muTmin ≤ muT co nc k j)
    (heps : ∀ k j, epsMin ≤ co.eps k j)
    (hmuC : ∀ k j, muCmin ≤ muC co nc k j)
    (hWeps : ∀ k j, co.eps k j ≤ eps0)
    (hrad : ∀ k, radLHS k = 2 / Rf ^ 2 * dtEtaSq k) :
    ∀ k ≤ l,
      c0 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + radLHS k := by
  intro k _
  have h := hTseq_of_layer_bounds (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (Cmin := Cmin) (muTmin := muTmin) (epsMin := epsMin) (muCmin := muCmin)
    (eps0 := eps0) (c0 := c0) dtEtaSq hdx hCmin hmuTmin hepsMin hmuCmin
    hrho heps0 hc0 hc0cmac hc01 hEta hCv hmuT heps hmuC hWeps k
  simpa [hrad k] using h

/-- 由系数时间变化界与正下界证明 `hvar`（`Cvar` 取各系数的相对变化和）。 -/
theorem hvar_of_coeff_time_bounds {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ}
    {vT vC vW vbT0 vbTM vbC0 vbCM cT cC cW cB_T0 cB_TM cB_C0 cB_CM Cvar : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hvT : 0 ≤ vT) (hvC : 0 ≤ vC) (hvW : 0 ≤ vW)
    (hvbT0 : 0 ≤ vbT0) (hvbTM : 0 ≤ vbTM)
    (hvbC0 : 0 ≤ vbC0) (hvbCM : 0 ≤ vbCM)
    (hcT : 0 < cT) (hcC : 0 < cC) (hcW : 0 < cW)
    (hcB_T0 : 0 < cB_T0) (hcB_TM : 0 < cB_TM)
    (hcB_C0 : 0 < cB_C0) (hcB_CM : 0 < cB_CM)
    (hδT : ∀ k i, i ∈ Finset.range M →
      |coeffT co nc k i - coeffT co nc (k + 1) i| ≤ dt * vT)
    (hδC : ∀ k i, i ∈ Finset.range M →
      |coeffC co nc k i - coeffC co nc (k + 1) i| ≤ dt * vC)
    (hδW : ∀ k i, i ∈ Finset.range M →
      |coeffW co k i - coeffW co (k + 1) i| ≤ dt * vW)
    (hδbT0 : ∀ k, |bcT0 p co nc k - bcT0 p co nc (k + 1)| ≤ dt * vbT0)
    (hδbTM : ∀ k, |bcTM p co nc k - bcTM p co nc (k + 1)| ≤ dt * vbTM)
    (hδbC0 : ∀ k, |bcC0 p co nc k - bcC0 p co nc (k + 1)| ≤ dt * vbC0)
    (hδbCM : ∀ k, |bcCM p co nc k - bcCM p co nc (k + 1)| ≤ dt * vbCM)
    (hlT : ∀ k i, i ∈ Finset.range M → cT ≤ coeffT co nc k i)
    (hlC : ∀ k i, i ∈ Finset.range M → cC ≤ coeffC co nc k i)
    (hlW : ∀ k i, i ∈ Finset.range M → cW ≤ coeffW co k i)
    (hlbT0 : ∀ k, cB_T0 ≤ bcT0 p co nc k) (hlbTM : ∀ k, cB_TM ≤ bcTM p co nc k)
    (hlbC0 : ∀ k, cB_C0 ≤ bcC0 p co nc k) (hlbCM : ∀ k, cB_CM ≤ bcCM p co nc k)
    (hCvar : Cvar = vT / cT + vC / cC + vW / cW
      + vbT0 / cB_T0 + vbTM / cB_TM + vbC0 / cB_C0 + vbCM / cB_CM) :
    ∀ j < l,
      |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
          - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
        ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
  intro j hj
  have h := hvar_of_layer_bounds (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (l := l)
    (vT := vT) (vC := vC) (vW := vW) (vbT0 := vbT0) (vbTM := vbTM)
    (vbC0 := vbC0) (vbCM := vbCM) (cT := cT) (cC := cC) (cW := cW)
    (cB_T0 := cB_T0) (cB_TM := cB_TM) (cB_C0 := cB_C0) (cB_CM := cB_CM)
    hdx hdt hvT hvC hvW hvbT0 hvbTM hvbC0 hvbCM hcT hcC hcW
    hcB_T0 hcB_TM hcB_C0 hcB_CM hδT hδC hδW hδbT0 hδbTM hδbC0 hδbCM
    hlT hlC hlW hlbT0 hlbTM hlbC0 hlbCM j hj
  rw [hCvar]
  exact h

/-- 逐层 H2 估计 ⇒ `H2Absorb`，并把 `K` 实例化为 `Kmax·16C_end²/c₀`。 -/
theorem hH2_of_perLayer {E T : ℕ → ℝ} {c0 CE dt Kmax K : ℝ} {l : ℕ}
    (hc0 : 0 < c0) (hCend : 0 < 1 / 2 + CE) (hdt : 0 ≤ dt) (hKmax : 1 ≤ Kmax)
    (hTnn : ∀ k, 0 ≤ T k) (hEnn : ∀ k, 0 ≤ E k)
    (h2 : ∀ m, m ≤ l + 1 →
      E m ≤ (c0 / (16 * (1 / 2 + CE))) * dt * (∑ k ∈ Finset.range m, T k)
        + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
            * (∑ k ∈ Finset.range m, (E (k + 1) + E k)))
    (hK : K = Kmax * 16 * (1 / 2 + CE) ^ 2 / c0) :
    H2Absorb E T c0 CE K dt l := by
  rw [hK]
  exact h2Absorb_of_h2 hc0 hCend hdt hKmax hTnn hEnn h2

/-- 若 `T2` 逐层不超过 `Tseq`，则定理 1 中的 `hT2le` 成立。 -/
theorem hT2le_of_pointwise_le {M l : ℕ} {dx dt Rf : ℝ}
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq T2 : ℕ → ℝ)
    (hdt : 0 ≤ dt)
    (hT2 : ∀ k, T2 k ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), T2 k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1),
            Tseq M dx Rf dte dtxi dtze dtEtaSq k) := by
  intro m _
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun k _ => hT2 k)) hdt

/-- `T2 = Tseq` 的特例：`hT2le` 自动成立。 -/
theorem hT2le_of_eq {M l : ℕ} {dx dt Rf : ℝ}
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq T2 : ℕ → ℝ)
    (hdt : 0 ≤ dt)
    (hT2 : ∀ k, T2 k = Tseq M dx Rf dte dtxi dtze dtEtaSq k) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), T2 k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1),
            Tseq M dx Rf dte dtxi dtze dtEtaSq k) := by
  apply hT2le_of_pointwise_le dte dtxi dtze dtEtaSq T2 hdt
  intro k
  exact le_of_eq (hT2 k)

/-- `T2 = 0` 的特例：若 `Tseq ≥ 0` 且 `dt ≥ 0`，则 `hT2le` 成立。 -/
theorem hT2le_of_zero {M l : ℕ} {dx dt Rf : ℝ}
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq T2 : ℕ → ℝ)
    (hdt : 0 ≤ dt)
    (hT2 : ∀ k, T2 k = 0)
    (hTseqnn : ∀ k, 0 ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1), T2 k)
        ≤ dt * (∑ k ∈ Finset.range (m + 1),
            Tseq M dx Rf dte dtxi dtze dtEtaSq k) := by
  apply hT2le_of_pointwise_le dte dtxi dtze dtEtaSq T2 hdt
  intro k
  rw [hT2 k]
  exact hTseqnn k

/-- `hTseq` 的默认径向项版本：直接取 `radLHS k = (2/R_f²)·dtEtaSq k`。 -/
theorem hTseq_of_coeff_bounds {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {Cmin muTmin epsMin muCmin eps0 c0 : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx)
    (hCmin : 0 ≤ Cmin) (hmuTmin : 0 ≤ muTmin)
    (hepsMin : 0 ≤ epsMin) (hmuCmin : 0 ≤ muCmin)
    (hrho : 0 ≤ p.rho) (heps0 : eps0 < 1)
    (hc0 : 0 ≤ c0)
    (hc0cmac : c0 ≤ cmac Cmin muTmin epsMin muCmin p.rho eps0)
    (hc01 : c0 ≤ 1)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hCv : ∀ k j, Cmin ≤ co.Cv k j)
    (hmuT : ∀ k j, muTmin ≤ muT co nc k j)
    (heps : ∀ k j, epsMin ≤ co.eps k j)
    (hmuC : ∀ k j, muCmin ≤ muC co nc k j)
    (hWeps : ∀ k j, co.eps k j ≤ eps0) :
    ∀ k ≤ l,
      c0 * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
        ≤ storageMac (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
          + 2 / Rf ^ 2 * dtEtaSq k := by
  intro k _
  exact hTseq_of_layer_bounds (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (Cmin := Cmin) (muTmin := muTmin) (epsMin := epsMin) (muCmin := muCmin)
    (eps0 := eps0) (c0 := c0) dtEtaSq hdx hCmin hmuTmin hepsMin hmuCmin
    hrho heps0 hc0 hc0cmac hc01 hEta hCv hmuT heps hmuC hWeps k

/-- 逐层 H2 估计 ⇒ `H2Absorb`（显式 `T := Tseq` 形态）。 -/
theorem hH2_of_perLayer_Tseq {M l : ℕ} {dx Rf : ℝ}
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) {E : ℕ → ℝ}
    {c0 CE dt Kmax K : ℝ}
    (hc0 : 0 < c0) (hCend : 0 < 1 / 2 + CE) (hdt : 0 ≤ dt) (hKmax : 1 ≤ Kmax)
    (hTnn : ∀ k, 0 ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k)
    (hEnn : ∀ k, 0 ≤ E k)
    (h2 : ∀ m, m ≤ l + 1 →
      E m ≤ (c0 / (16 * (1 / 2 + CE))) * dt
          * (∑ k ∈ Finset.range m, Tseq M dx Rf dte dtxi dtze dtEtaSq k)
        + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
            * (∑ k ∈ Finset.range m, (E (k + 1) + E k)))
    (hK : K = Kmax * 16 * (1 / 2 + CE) ^ 2 / c0) :
    H2Absorb E (fun k => Tseq M dx Rf dte dtxi dtze dtEtaSq k) c0 CE K dt l := by
  exact hH2_of_perLayer hc0 hCend hdt hKmax hTnn hEnn h2 hK

/-- theorem1 中 `hH2` 的直接形态：`T` 取默认 `Tseq`（含三类 `dtDiff` 与 `dtEtaSq`）。 -/
theorem hH2_Tseq_of_perLayer {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {dtEtaSq E : ℕ → ℝ}
    {c0 CE Kmax K : ℝ}
    (hc0 : 0 < c0) (hCend : 0 < 1 / 2 + CE) (hdt : 0 ≤ dt) (hKmax : 1 ≤ Kmax)
    (hTnn : ∀ k, 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hEnn : ∀ k, 0 ≤ E k)
    (h2 : ∀ m, m ≤ l + 1 →
      E m ≤ (c0 / (16 * (1 / 2 + CE))) * dt
          * (∑ k ∈ Finset.range m, Tseq M dx Rf
              (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + Kmax * (dt / (2 * (c0 / (16 * (1 / 2 + CE)))))
            * (∑ k ∈ Finset.range m, (E (k + 1) + E k)))
    (hK : K = Kmax * 16 * (1 / 2 + CE) ^ 2 / c0) :
    H2Absorb E (fun k => Tseq M dx Rf
      (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i)
      (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) c0 CE K dt l := by
  exact hH2_of_perLayer_Tseq (M := M) (l := l) (dx := dx) (Rf := Rf)
    (dte := fun i => dtDiff dt (sub2 Tex T) i)
    (dtxi := fun i => dtDiff dt (sub2 Caex Ca) i)
    (dtze := fun i => dtDiff dt (sub2 Wex W) i)
    dtEtaSq (E := E) (c0 := c0) (CE := CE) (dt := dt) (Kmax := Kmax) (K := K)
    hc0 hCend hdt hKmax hTnn hEnn h2 hK

/-- `hJ2` 的自然选择：`J2RHS k = J2 k + (1/dt)(Hbdy(k+1) − Hbdy k)`。 -/
def J2RHSOf {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
      (Wex := Wex) k
    + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W k k)

/-- 取 `J2RHS = J2RHSOf` 时，theorem1 的 `hJ2` 自动成立（反射）。 -/
theorem hJ2_of_J2RHSOf {M N l : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} :
    ∀ k ≤ l,
      J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k)
        ≤ J2RHSOf (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
            (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k := by
  intro k _
  exact le_refl _

/-- `hC` 的一致性特例：当 `C₁=…=C₇=0` 且 `CE'=Csum'=M2'=0` 时，账本不等式自动成立。 -/
theorem hC_of_zeroC {E H : ℕ → ℝ} {D2 dt : ℝ} {l : ℕ} :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          ((0 : ℝ) + 0 + 0 + 0 + 0)) + 0 + 0
        ≤ 0 * (E (m + 1) + E m)
          + 0 * dt * (∑ k ∈ Finset.range (m + 1),
              (H (k + 1) + H k + E k))
          + 0 * D2 := by
  intro m _
  simp

/-- `h1` 的径向参数条件（`tq=q·Rb`, `tR≤2/Rf²·n2n1`, `q²≤4/Rf²(n1²+n2²)`,
`Rb²≤Cb(S²+D²)`）对任意 `tq,tR` 与 `Rf>0` 都可满足：可取
`q=tq, Rb=1, Cb=1, S=1, D=0` 及充分大的 `n1=n2`。 -/
theorem exists_J1_radial_params {Rf tq tR : ℝ} (hRf : 0 < Rf) :
    ∃ q Rb n1 n2 Cb S D : ℝ,
      tq = q * Rb ∧ tR ≤ 2 / Rf ^ 2 * (n2 * n1)
        ∧ q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2)
        ∧ Rb ^ 2 ≤ Cb * (S ^ 2 + D ^ 2) := by
  set N : ℝ := max 1 (max (|tq| * Rf) (tR * Rf ^ 2 / 2)) with hNdef
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNtq : |tq| * Rf ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNtR : tR * Rf ^ 2 / 2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hNnn : 0 ≤ N := le_of_lt hNpos
  have hRf2 : 0 < Rf ^ 2 := by positivity
  have hN2 : N ≤ N ^ 2 := by nlinarith
  refine ⟨tq, 1, N, N, 1, 1, 0, ?_, ?_, ?_, ?_⟩
  · ring
  · have hcase : tR ≤ 2 / Rf ^ 2 * (N * N) := by
      by_cases htr : 0 ≤ tR
      · have h1 : tR * Rf ^ 2 / 2 ≤ N := hNtR
        have h2 : tR * Rf ^ 2 / 2 ≤ N ^ 2 := le_trans h1 hN2
        have h3 : tR * Rf ^ 2 ≤ 2 * N ^ 2 := by linarith
        have h4 : tR ≤ (2 * N ^ 2) / Rf ^ 2 := by
          rw [le_div_iff₀ hRf2]
          linarith
        have h5 : (2 * N ^ 2) / Rf ^ 2 = 2 / Rf ^ 2 * (N * N) := by ring
        linarith
      · have htr' : tR ≤ 0 := le_of_not_ge htr
        have hRHSnn : 0 ≤ 2 / Rf ^ 2 * (N * N) := by positivity
        linarith
    linarith
  · have hsq : (|tq| * Rf) ^ 2 ≤ N ^ 2 := by
      have hab : 0 ≤ |tq| * Rf := mul_nonneg (abs_nonneg tq) (le_of_lt hRf)
      simpa [sq] using mul_self_le_mul_self hab hNtq
    have hsq2 : (|tq| * Rf) ^ 2 = tq ^ 2 * Rf ^ 2 := by
      rw [mul_pow, sq_abs]
    have hq2 : tq ^ 2 * Rf ^ 2 ≤ N ^ 2 := by linarith
    have h4 : tq ^ 2 ≤ 8 * N ^ 2 / Rf ^ 2 := by
      rw [le_div_iff₀ hRf2]
      nlinarith
    calc tq ^ 2 ≤ 8 * N ^ 2 / Rf ^ 2 := h4
      _ = 4 / Rf ^ 2 * (N ^ 2 + N ^ 2) := by ring
  · norm_num

/-- `h1` 径向参数的具体选择 `N = max 1 (max (|tq| Rf) (tR Rf²/2))`。 -/
def radialN (Rf tq tR : ℝ) : ℝ :=
  max 1 (max (|tq| * Rf) (tR * Rf ^ 2 / 2))

/-- 具体选择 `q=tq, Rb=1, n1=n2=N, Cb=1, S=1, D=0` 满足全部径向条件。 -/
theorem J1_radial_params_spec {Rf tq tR : ℝ} (hRf : 0 < Rf) :
    tq = tq * 1
      ∧ tR ≤ 2 / Rf ^ 2 * (radialN Rf tq tR * radialN Rf tq tR)
      ∧ tq ^ 2 ≤ 4 / Rf ^ 2 * (radialN Rf tq tR ^ 2 + radialN Rf tq tR ^ 2)
      ∧ (1 : ℝ) ^ 2 ≤ 1 * (1 ^ 2 + 0 ^ 2) := by
  set N : ℝ := radialN Rf tq tR with hNdef
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNtq : |tq| * Rf ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNtR : tR * Rf ^ 2 / 2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hNnn : 0 ≤ N := le_of_lt hNpos
  have hRf2 : 0 < Rf ^ 2 := by positivity
  have hN2 : N ≤ N ^ 2 := by nlinarith
  refine ⟨by ring, ?_, ?_, by norm_num⟩
  · have hcase : tR ≤ 2 / Rf ^ 2 * (N * N) := by
      by_cases htr : 0 ≤ tR
      · have h1 : tR * Rf ^ 2 / 2 ≤ N := hNtR
        have h2 : tR * Rf ^ 2 / 2 ≤ N ^ 2 := le_trans h1 hN2
        have h3 : tR * Rf ^ 2 ≤ 2 * N ^ 2 := by linarith
        have h4 : tR ≤ (2 * N ^ 2) / Rf ^ 2 := by
          rw [le_div_iff₀ hRf2]
          linarith
        have h5 : (2 * N ^ 2) / Rf ^ 2 = 2 / Rf ^ 2 * (N * N) := by ring
        linarith
      · have htr' : tR ≤ 0 := le_of_not_ge htr
        have hRHSnn : 0 ≤ 2 / Rf ^ 2 * (N * N) := by positivity
        linarith
    linarith
  · have hsq : (|tq| * Rf) ^ 2 ≤ N ^ 2 := by
      have hab : 0 ≤ |tq| * Rf := mul_nonneg (abs_nonneg tq) (le_of_lt hRf)
      simpa [sq] using mul_self_le_mul_self hab hNtq
    have hsq2 : (|tq| * Rf) ^ 2 = tq ^ 2 * Rf ^ 2 := by
      rw [mul_pow, sq_abs]
    have hq2 : tq ^ 2 * Rf ^ 2 ≤ N ^ 2 := by linarith
    have h4 : tq ^ 2 ≤ 8 * N ^ 2 / Rf ^ 2 := by
      rw [le_div_iff₀ hRf2]
      nlinarith
    calc tq ^ 2 ≤ 8 * N ^ 2 / Rf ^ 2 := h4
      _ = 4 / Rf ^ 2 * (N ^ 2 + N ^ 2) := by ring

/-- `Tseq ≥ 0`（`dx>0` 且径向项非负）。 -/
theorem Tseq_nonneg {M : ℕ} {dx Rf : ℝ} (hdx : 0 < dx)
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) (k : ℕ)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    0 ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k := by
  rw [Tseq_eq]
  have h1 := l2sq_nonneg (M := M) hdx (dte k)
  have h2 := l2sq_nonneg (M := M) hdx (dtxi k)
  have h3 := l2sq_nonneg (M := M) hdx (dtze k)
  linarith

/-- `Tseq` 的各分量界：时间差商的 `l2sq` 不超过 `Tseq`。 -/
theorem l2sq_dte_le_Tseq {M : ℕ} {dx Rf : ℝ} (hdx : 0 < dx)
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) (k : ℕ)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    l2sq M dx (dte k) ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k := by
  rw [Tseq_eq]
  have h2 := l2sq_nonneg (M := M) hdx (dtxi k)
  have h3 := l2sq_nonneg (M := M) hdx (dtze k)
  linarith

theorem l2sq_dtxi_le_Tseq {M : ℕ} {dx Rf : ℝ} (hdx : 0 < dx)
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) (k : ℕ)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    l2sq M dx (dtxi k) ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k := by
  rw [Tseq_eq]
  have h1 := l2sq_nonneg (M := M) hdx (dte k)
  have h3 := l2sq_nonneg (M := M) hdx (dtze k)
  linarith

theorem l2sq_dtze_le_Tseq {M : ℕ} {dx Rf : ℝ} (hdx : 0 < dx)
    (dte dtxi dtze : ℕ → Grid) (dtEtaSq : ℕ → ℝ) (k : ℕ)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    l2sq M dx (dtze k) ≤ Tseq M dx Rf dte dtxi dtze dtEtaSq k := by
  rw [Tseq_eq]
  have h1 := l2sq_nonneg (M := M) hdx (dte k)
  have h2 := l2sq_nonneg (M := M) hdx (dtxi k)
  linarith

/-- `‖μ_T δ_t e‖² ≤ cTm² · Tseq`（`|μ_T| ≤ cTm`）。 -/
theorem l2sq_muT_dte_le_Tseq {M N : ℕ} {p : Params} {dx Rf dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {cTm : ℝ}
    (hdx : 0 < dx) (hcTm : 0 ≤ cTm)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (dtEtaSq : ℕ → ℝ) (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    l2sq M dx (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      ≤ cTm ^ 2 * Tseq M dx Rf
          (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
  have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muT co nc k j) (g := fun j => dtDiff dt (sub2 Tex T) k j)
    hcTm hmuT
  have hle := l2sq_dte_le_Tseq (M := M) (dx := dx) (Rf := Rf) hdx
    (fun i => dtDiff dt (sub2 Tex T) i)
    (fun i => dtDiff dt (sub2 Caex Ca) i)
    (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k hEta
  exact le_trans hmul (mul_le_mul_of_nonneg_left hle (sq_nonneg cTm))

/-- `‖μ_C δ_t ξ‖² ≤ cC² · Tseq`（`|μ_C| ≤ cC`）。 -/
theorem l2sq_muC_dtxi_le_Tseq {M N : ℕ} {p : Params} {dx Rf dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {cC : ℝ}
    (hdx : 0 < dx) (hcC : 0 ≤ cC)
    (hmuC : ∀ j, |muC co nc k j| ≤ cC)
    (dtEtaSq : ℕ → ℝ) (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    l2sq M dx (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
      ≤ cC ^ 2 * Tseq M dx Rf
          (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
  have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => muC co nc k j) (g := fun j => dtDiff dt (sub2 Caex Ca) k j)
    hcC hmuC
  have hle := l2sq_dtxi_le_Tseq (M := M) (dx := dx) (Rf := Rf) hdx
    (fun i => dtDiff dt (sub2 Tex T) i)
    (fun i => dtDiff dt (sub2 Caex Ca) i)
    (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k hEta
  exact le_trans hmul (mul_le_mul_of_nonneg_left hle (sq_nonneg cC))

/-- `‖λ μ_T δ_t e‖² ≤ cT² · Tseq`（`|λ μ_T| ≤ cT`）。 -/
theorem l2sq_lam_muT_dte_le_Tseq {M N : ℕ} {p : Params} {dx Rf dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {cT : ℝ}
    (hdx : 0 < dx) (hcT : 0 ≤ cT)
    (hlam : ∀ j, |co.lam k j * muT co nc k j| ≤ cT)
    (dtEtaSq : ℕ → ℝ) (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    l2sq M dx (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j)
      ≤ cT ^ 2 * Tseq M dx Rf
          (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
  have hmul := l2sq_mul_sq_le (M := M) (dx := dx) hdx
    (f := fun j => co.lam k j * muT co nc k j)
    (g := fun j => dtDiff dt (sub2 Tex T) k j) hcT hlam
  have hle := l2sq_dte_le_Tseq (M := M) (dx := dx) (Rf := Rf) hdx
    (fun i => dtDiff dt (sub2 Tex T) i)
    (fun i => dtDiff dt (sub2 Caex Ca) i)
    (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k hEta
  exact le_trans hmul (mul_le_mul_of_nonneg_left hle (sq_nonneg cT))

/-- `E0` 非负（`dx>0` 且 `etaSq≥0`）。 -/
theorem E0_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (e xi ze : Grid) {etaSq : ℝ} (heta : 0 ≤ etaSq) :
    0 ≤ E0 M dx e xi ze etaSq := by
  unfold E0
  have h1 := l2sq_nonneg (M := M) hdx e
  have h2 := l2sq_nonneg (M := M) hdx xi
  have h3 := l2sq_nonneg (M := M) hdx ze
  linarith

/-- `E0` 的三个 `l2sq` 分量界。 -/
theorem l2sq_sub2T_le_E0 {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {etaSq : ℝ} (heta : 0 ≤ etaSq) :
    l2sq M dx (sub2 Tex T k) ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k)
      (sub2 Wex W k) etaSq := by
  unfold E0
  have h2 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca k)
  have h3 := l2sq_nonneg (M := M) hdx (sub2 Wex W k)
  linarith

theorem l2sq_sub2Ca_le_E0 {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {etaSq : ℝ} (heta : 0 ≤ etaSq) :
    l2sq M dx (sub2 Caex Ca k) ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k)
      (sub2 Wex W k) etaSq := by
  unfold E0
  have h1 := l2sq_nonneg (M := M) hdx (sub2 Tex T k)
  have h3 := l2sq_nonneg (M := M) hdx (sub2 Wex W k)
  linarith

theorem l2sq_sub2W_le_E0 {M : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {etaSq : ℝ} (heta : 0 ≤ etaSq) :
    l2sq M dx (sub2 Wex W k) ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k)
      (sub2 Wex W k) etaSq := by
  unfold E0
  have h1 := l2sq_nonneg (M := M) hdx (sub2 Tex T k)
  have h2 := l2sq_nonneg (M := M) hdx (sub2 Caex Ca k)
  linarith

end FVMNew
