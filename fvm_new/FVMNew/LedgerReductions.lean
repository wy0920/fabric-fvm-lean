import FVMNew.JInst
import FVMNew.EnergyTelescope
import FVMNew.J2Bound
import FVMNew.PremiseReductions

/-!
# `h3` / `h4` 的账本归约

把 `J3_le_ledger` / `J4_le_ledger` 的 `eps` 重新缩放为
`eps' = eps / (2 cTm² + 2 cC² + 2)`，使它们的 `Tseq` 系数正好变成 `eps`，
从而得到 theorem1 中 `h3` / `h4` 的形状，并给出显式的 `C3` / `C4`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 缩放后的小 `eps`：`eps' = eps / (2cTm² + 2cC² + 2)`。 -/
def epsScale (eps cTm cC : ℝ) : ℝ := eps / (2 * cTm ^ 2 + 2 * cC ^ 2 + 2)

theorem h3_of_J3_le_ledger {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (heps : 0 < eps)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC) (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hAT : ∀ k, ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j * p.Cva)| ≤ AmaxT)
    (hAC : ∀ k, ∀ j ∈ Finset.range M, |-(co.epsH k j * co.u k j)| ≤ AmaxC)
    (hDivD : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (divX dx (fun i => co.D_half k i) j) ^ 2 ≤ KCa)
    (hDivW : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (divX dx (fun i => co.Dw k i) j) ^ 2 ≤ KW) :
    ∀ k ≤ l,
      J3 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k
        ≤ eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
          + (AmaxT ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Tex T (k + 1))
            + AmaxC ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Caex Ca (k + 1))
            + dx * (KCa / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
                  (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
                + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
                  (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))) := by
  intro k hk
  have hden : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have heps' : 0 < epsScale eps cTm cC := by
    unfold epsScale
    exact div_pos heps hden
  have h := J3_le_ledger (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (eps := epsScale eps cTm cC) (AmaxT := AmaxT) (AmaxC := AmaxC)
    (KCa := KCa) (KW := KW) (cTm := cTm) (cC := cC)
    dtEtaSq hdx heps' hAmaxT hAmaxC hKCa hKW hcTm hcC (hmuT k) (hmu k) (hEta k)
    (hAT k) (hAC k) (hDivD k) (hDivW k)
  have hcoef : epsScale eps cTm cC * (2 * cTm ^ 2 + 2 * cC ^ 2 + 2) = eps := by
    unfold epsScale
    field_simp
  have hEq : epsScale eps cTm cC *
        ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) *
          Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      = eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
    rw [← mul_assoc, hcoef]
  rw [hEq] at h
  exact h

/-- 缩放 `eps` 后由 `J4_le_ledger` 得到 theorem1 中 `h4` 的形状。 -/
theorem h4_of_J4_le_ledger {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    (dA dB dD dDw : ℕ → ℕ → ℝ)
    {eps KA KB KD KW cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (heps : 0 < eps)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdA : ∀ k, ∀ j ∈ Finset.range M, (dA k j) ^ 2 ≤ KA)
    (hdB : ∀ k, ∀ j ∈ Finset.range M, (dB k j) ^ 2 ≤ KB)
    (hdD : ∀ k, ∀ j ∈ Finset.Ico 1 M, (divX dx (dD k) j) ^ 2 ≤ KD)
    (hdDw : ∀ k, ∀ j ∈ Finset.Ico 1 M, (divX dx (dDw k) j) ^ 2 ≤ KW) :
    ∀ k ≤ l,
      J4 dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
          (Caex := Caex) (Wex := Wex) k (dA k) (dB k) (dD k) (dDw k)
        ≤ eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
          + (KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
            + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
            + dx * (KD / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
                  (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
                + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
                  (DeltaX dx (Wex (k + 1)) j) ^ 2))) := by
  intro k hk
  have hden : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have heps' : 0 < epsScale eps cTm cC := by
    unfold epsScale
    exact div_pos heps hden
  have h := J4_le_ledger (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (dA := dA k) (dB := dB k) (dD := dD k) (dDw := dDw k)
    (eps := epsScale eps cTm cC) (KA := KA) (KB := KB) (KD := KD) (KW := KW)
    (cTm := cTm) (cC := cC) dtEtaSq hdx heps' hKA hKB hKD hKW hcTm hcC
    (hmuT k) (hmu k) (hEta k) (hdA k) (hdB k) (hdD k) (hdDw k)
  have hcoef : epsScale eps cTm cC * (2 * cTm ^ 2 + 2 * cC ^ 2 + 2) = eps := by
    unfold epsScale
    field_simp
  have hEq : epsScale eps cTm cC *
        ((2 * cTm ^ 2 + 2 * cC ^ 2 + 2) *
          Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      = eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
    rw [← mul_assoc, hcoef]
  rw [hEq] at h
  exact h

/-- 逐层 `|J7| ≤ c(Δx²+Δt)` ⇒ theorem1 中 `h7`（`C7 m` 取 `Te·c(Δx²+Δt)`）。 -/
theorem h7_of_J7_time_sum_bound {M N m : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps c Te : ℝ} (rT0 rTM rC0 rCM rW0 rWM : ℕ → ℝ)
    (heps : 0 ≤ eps) (hdt : 0 ≤ dt) (hc : 0 ≤ c)
    (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (hJ7 : ∀ k, k ≤ m →
      |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|
        ≤ c * (dx ^ 2 + dt))
    (hHnn : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1))
    {T2 : ℕ → ℝ} (hT2nn : 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), T2 k)) :
    dt * (∑ k ∈ Finset.range (m + 1),
        J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k))
      ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k))
        + Te * (c * (dx ^ 2 + dt)) := by
  have habs := J7_time_sum_bound (M := M) (N := N) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex)
    (dt := dt) (dx := dx) (c := c) (Te := Te) (m := m)
    rT0 rTM rC0 rCM rW0 rWM hdt hc hTe hJ7
  have hsum : dt * (∑ k ∈ Finset.range (m + 1),
        J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k))
      ≤ dt * (∑ k ∈ Finset.range (m + 1),
        |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|) := by
    apply mul_le_mul_of_nonneg_left _ hdt
    apply Finset.sum_le_sum
    intro k _
    exact le_abs_self _
  have h1 : 0 ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) := by
    exact mul_nonneg (mul_nonneg (by norm_num) heps) hHnn
  have h2 : 0 ≤ eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) :=
    mul_nonneg heps hT2nn
  linarith [hsum, habs, h1, h2]

/-- `J6` 的 `eps` 缩放：`eps / (8/Δx²·(cTm²+cC²+1) + 4/Δx)`。 -/
def epsScale6 (eps dx cTm cC : ℝ) : ℝ :=
  eps / (8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx)

/-- 逐层 `J6_le_ledger` ⇒ theorem1 中 `h6` 形状（右端 `C6 = ΔtΣE6`）。 -/
theorem h6_of_J6_le_ledger {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    (dKe dD dDw dDn dDwn : ℕ → ℕ → ℝ)
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hM : 1 ≤ M) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdKe : ∀ k, ∀ j ∈ Finset.range M, (dKe k j) ^ 2 ≤ K1)
    (hdD : ∀ k, ∀ j ∈ Finset.range M, (dD k j) ^ 2 ≤ K2)
    (hdDw : ∀ k, ∀ j ∈ Finset.range M, (dDw k j) ^ 2 ≤ K3)
    (hdD0 : ∀ k, (dDn k 0 - dD k 0) ^ 2 ≤ K4)
    (hdDM : ∀ k, (dDn k M - dD k (M - 1)) ^ 2 ≤ K5)
    {T2 : ℕ → ℝ} (hT2nn : ∀ m ≤ l, 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), T2 k))
    (hHnn : ∀ m ≤ l, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k)
              (dDn k) (dDwn k))
        ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1),
              Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
                (fun i => dtDiff dt (sub2 Caex Ca) i)
                (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
            + (∑ k ∈ Finset.range (m + 1), T2 k)))
          + eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + dt * (∑ k ∈ Finset.range (m + 1),
              (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
                + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
                + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
                + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
                    * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
                + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
                    * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2))) := by
  intro m hm
  have hden : 0 < 8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx := by
    have hx2 : 0 < dx ^ 2 := by positivity
    have hc : 0 ≤ cTm ^ 2 + cC ^ 2 + 1 := by nlinarith [sq_nonneg cTm, sq_nonneg cC]
    have h1 : 0 ≤ 8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hx2)) hc
    have h2 : 0 < 4 / dx := by positivity
    linarith
  have he : 0 < epsScale6 eps dx cTm cC := by
    unfold epsScale6
    exact div_pos heps hden
  have hcoef : epsScale6 eps dx cTm cC *
      (8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx) = eps := by
    unfold epsScale6
    field_simp
  have hlayer : ∀ k ≤ m,
      |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
          (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k) (dDn k) (dDwn k)|
        ≤ eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
          + (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
            + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
            + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
            + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
                * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
            + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
                * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)) := by
    intro k hk
    have h := J6_le_ledger (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
      (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
      (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
      (dKe := dKe k) (dD := dD k) (dDw := dDw k) (dDn := dDn k) (dDwn := dDwn k)
      (eps := epsScale6 eps dx cTm cC) (K1 := K1) (K2 := K2) (K3 := K3)
      (K4 := K4) (K5 := K5) (cTm := cTm) (cC := cC)
      dtEtaSq hdx hM he hK1 hK2 hK3 hK4 hK5 hcTm hcC
      (hmuT k) (hmu k) (hEta k) (hdKe k) (hdD k) (hdDw k) (hdD0 k) (hdDM k)
    have hEq : epsScale6 eps dx cTm cC *
          ((8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        = eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
      rw [← mul_assoc, hcoef]
    rw [hEq] at h
    exact h
  have hsum_abs : (∑ k ∈ Finset.range (m + 1),
        |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k) (dDn k) (dDwn k)|)
      ≤ ∑ k ∈ Finset.range (m + 1),
          (eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
                (fun i => dtDiff dt (sub2 Caex Ca) i)
                (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
            + (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
              + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
              + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
              + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
                  * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
              + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
                  * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact hlayer k (by have := Finset.mem_range.mp hk; omega)
  have hsum_le : dt * (∑ k ∈ Finset.range (m + 1),
        J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k) (dDn k) (dDwn k))
      ≤ dt * (∑ k ∈ Finset.range (m + 1),
          (eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
                (fun i => dtDiff dt (sub2 Caex Ca) i)
                (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
            + (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
              + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
              + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
              + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
                  * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
              + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
                  * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)))) := by
    have hsum_J_le_abs : (∑ k ∈ Finset.range (m + 1),
        J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
            (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k) (dDn k) (dDwn k))
        ≤ ∑ k ∈ Finset.range (m + 1),
          |J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k) (dDn k) (dDwn k)| := by
      apply Finset.sum_le_sum
      intro k _
      exact le_abs_self _
    exact mul_le_mul_of_nonneg_left (le_trans hsum_J_le_abs hsum_abs) hdt
  have hnonneg1 : 0 ≤ eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) :=
    mul_nonneg (le_of_lt heps) (hHnn m hm)
  have hnonneg2 : 0 ≤ eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) :=
    mul_nonneg (le_of_lt heps) (hT2nn m hm)
  have hsplit : dt * (∑ k ∈ Finset.range (m + 1),
        (eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
          + (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
            + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
            + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
            + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
                * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
            + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
                * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2))))
      = eps * (dt * (∑ k ∈ Finset.range (m + 1),
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k))
        + dt * (∑ k ∈ Finset.range (m + 1),
            (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
              + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
              + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
              + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
                  * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
              + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
                  * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2))) := by
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    ring
  rw [hsplit] at hsum_le
  have hgoal : eps * (dt * ((∑ k ∈ Finset.range (m + 1),
        Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      + (∑ k ∈ Finset.range (m + 1), T2 k)))
      = eps * (dt * (∑ k ∈ Finset.range (m + 1),
          Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k))
        + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) := by ring
  rw [hgoal]
  linarith [hsum_le, hnonneg1, hnonneg2]

/-- `J5` 的小参数缩放：`eps/3`（使 `J5_le_est_assembled` 的 `6ε` 变成 `2ε`）。 -/
def epsScale5 (eps : ℝ) : ℝ := eps / 3

/-- 缩放的 `J5_le_est_assembled` ⇒ theorem1 中 `h5` 形状（系数 `2ε`，显式 `C5`）。 -/
theorem h5_of_J5_le_est_assembled {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    (dGam CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℕ → ℝ)
    {eps Ec Δt A B CG cT cTm cC c1 c2 c3 K1 K2 K3 CD : ℝ}
    (dtEtaSq etaSq : ℕ → ℝ) (D2 : ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (heps1 : eps ≤ 3)
    (hEc : 0 ≤ Ec) (hΔt : 0 ≤ Δt)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAC : A ≤ CG) (hBC : B ≤ CG)
    (hCG : 1 ≤ CG) (hCGt : CG * Δt ≤ eps / 3)
    (hcT : 0 ≤ cT) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hetaK : ∀ k, 0 ≤ etaSq k) (hetaK1 : ∀ k, 0 ≤ etaSq (k + 1))
    (hG : ∀ k j, |dGam k j| ≤ Ec * (|sub2 Tex T k j| + |sub2 Caex Ca k j|
            + |sub2 Wex W k j|)
            + Δt * (A * |dtDiff dt (sub2 Tex T) k j| + B * |dtDiff dt (sub2 Caex Ca) k j|))
    (hlam : ∀ k j, |co.lam k j * muT co nc k j| ≤ cT)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hCv : ∀ k j, |co.Cv k j - CvEx k j| ≤ c1)
    (heps2 : ∀ k j, |co.eps k j - epsEx k j| ≤ c2)
    (hrho : ∀ k j, |p.rho * (1 - co.eps k j) - rhosEx k j| ≤ c3)
    (hR1 : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (R1 k j * muT co nc k j) ^ 2 ≤ K1)
    (hR2 : ∀ k, ∀ j ∈ Finset.Ico 1 M,
      (R2 k j * muC co nc k j) ^ 2 ≤ K2)
    (hR3 : ∀ k, ∀ j ∈ Finset.Ico 1 M, (R3 k j) ^ 2 ≤ K3)
    (hD2 : ∀ k,
      (epsScale5 eps / 2) * (c1 ^ 2 * l2sq M dx (dTEx k) + c2 ^ 2 * l2sq M dx (dCaEx k)
              + c3 ^ 2 * l2sq M dx (dWEx k))
            + dx * ((K1 + K2 + K3) / (4 * epsScale5 eps)
                * (∑ j ∈ Finset.Ico 1 M, (1 : ℝ)))
          ≤ CD * D2)
    (hE0K : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hE0K1 : ∀ k, 0 ≤ E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
      (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    (hTseq : ∀ k, 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
      (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k) :
    ∀ k ≤ l,
      J5 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (dGam k) (CvEx k) (dTEx k) (epsEx k) (dCaEx k)
          (rhosEx k) (dWEx k) (R1 k) (R2 k) (R3 k)
        ≤ 2 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k
          + (3 * epsScale5 eps * Ec ^ 2
              + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3)
                  / (epsScale5 eps * dt ^ 2))
              * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
                + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                    (sub2 Wex W (k + 1)) (etaSq (k + 1)))
          + CD * D2 := by
  intro k hk
  have he3 : 0 < epsScale5 eps := by
    unfold epsScale5
    positivity
  have he1 : epsScale5 eps ≤ 1 := by
    unfold epsScale5
    linarith
  have hCGt' : CG * Δt ≤ epsScale5 eps := by
    unfold epsScale5
    exact hCGt
  have h := J5_le_est_assembled (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    (dGam := dGam k) (CvEx := CvEx k) (dTEx := dTEx k) (epsEx := epsEx k)
    (dCaEx := dCaEx k) (rhosEx := rhosEx k) (dWEx := dWEx k)
    (R1 := R1 k) (R2 := R2 k) (R3 := R3 k)
    (eps := epsScale5 eps) (Ec := Ec) (Δt := Δt) (A := A) (B := B) (CG := CG)
    (cT := cT) (cTm := cTm) (cC := cC) (c1 := c1) (c2 := c2) (c3 := c3)
    (K1 := K1) (K2 := K2) (K3 := K3) (Rf := Rf) (CD := CD)
    (dtEtaSq := dtEtaSq) (etaSq := etaSq) (D2 := D2)
    hdx hdt he3 he1 hEc hΔt hA0 hB0 hAC hBC hCG hCGt' hcT hcTm hcC hc1 hc2 hc3
    hK1 hK2 hK3 (hEta k) (hetaK k) (hetaK1 k) (hG k) (hlam k) (hmuT k) (hmu k)
    (hCv k) (heps2 k) (hrho k) (hR1 k) (hR2 k) (hR3 k) (hD2 k)
    (hE0K k) (hE0K1 k) (hTseq k)
  have hcoef : 6 * epsScale5 eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i)
        dtEtaSq k
      = 2 * eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i)
        dtEtaSq k := by
    unfold epsScale5
    ring
  rw [hcoef] at h
  exact h

/-- 单层的 `J1_le_pieces` ⇒ theorem1 中 `h1` 形状（`GamS = 0`、显式 `C1`）。 -/
theorem h1_of_J1_le_pieces {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (dGam : ℕ → ℝ)
    {q Rb n1 n2 Cb S D eps : ℝ}
    (dtEtaSq : ℕ → ℝ) (T2 : ℝ)
    (hdx : 0 ≤ dx) (heps : 0 < eps) (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (htq : tq = q * Rb) (htR : tR ≤ 2 / Rf ^ 2 * (n2 * n1))
    (hq2 : q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb2 : Rb ^ 2 ≤ Cb * (S ^ 2 + D ^ 2))
    (hTseqnn : 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hT2nn : 0 ≤ T2) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        tq tR dGam (fun _ => 0)
      ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
        + ((1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2))
          + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4)
          + (eps / 2) * (l2sq M dx (fun j => co.lam k j * dGam j)
              + l2sq M dx dGam)
          + (1 / (2 * eps)) * (l2sq M dx (fun j => muT co nc k j
                  * dtDiff dt (sub2 Tex T) k j)
              + l2sq M dx (fun j => muC co nc k j
                  * dtDiff dt (sub2 Caex Ca) k j))) := by
  have h := J1_le_pieces (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) (k := k)
    tq tR dGam (fun _ => 0) (q := q) (Rb := Rb) (n1 := n1) (n2 := n2)
    (Rf := Rf) (Cb := Cb) (S := S) (D := D) (eps := eps)
    hdx heps hRf hCb htq htR hq2 hRb2
  simp only [Pi.zero_apply, sub_zero] at h
  have hnonneg : 0 ≤ eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + eps * T2 := by
    exact add_nonneg (mul_nonneg (le_of_lt heps) hTseqnn)
      (mul_nonneg (le_of_lt heps) hT2nn)
  have hrhs : eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
      = eps * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + eps * T2 := by ring
  rw [hrhs]
  linarith

/-- 由 `J2_le_j2form` 得到 `h2` 对 `J2RHSOf` 的界（显式 `C2` 含 `Hgrad` 和与 `Bnd` 差）。 -/
theorem h2_of_J2_le_j2form {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hAT : 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
    (hAC : 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
    (hAW : 0 ≤ ∑ j ∈ Finset.range M,
        co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
    {eps C T2 : ℝ} (dtEtaSq : ℕ → ℝ)
    (hcap : |∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
          * ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2)
          * dxDiff dx (muT co nc k) j * dx|
        + |∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
          * ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2)
          * dxDiff dx (muC co nc k) j * dx|
        + |(muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0|
        + |(muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M|
        + |(muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0|
        + |(muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M|
        + |(co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0|
        + |(co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M|
        ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i)
              (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
            + C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
                + Hgrad dx co nc Tex T Caex Ca Wex W k k)) :
    J2RHSOf (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
        + (C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
              + Hgrad dx co nc Tex T Caex Ca Wex W k k)
          + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
                (T := T) (Ca := Ca) k (k + 1)
              - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
                (T := T) (Ca := Ca) k k)) := by
  have h := J2_le_j2form (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) hdx hdt hM hAT hAC hAW
    (T1 := Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (T2 := T2) (eps := eps) (C := C) hcap
  have hb1 := Hbdy_eq (M := M) (N := N) (p := p) (dx := dx) (co := co) (nc := nc)
    (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
    (k := k) (m := k + 1)
  have hb0 := Hbdy_eq (M := M) (N := N) (p := p) (dx := dx) (co := co) (nc := nc)
    (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
    (k := k) (m := k)
  unfold J2RHSOf
  rw [hb1, hb0]
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  field_simp [hdtne]
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt hdt)
  field_simp [hdtne] at hm
  linarith [hm]


/-- `h1` 的径向参数已自动选择（`radialN`）的版本：不再需要 `q,Rb,n1,n2,Cb,S,D`
与四个径向条件作为假设。 -/
theorem h1_of_J1_le_pieces_auto {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (dGam : ℕ → ℝ) {eps : ℝ}
    (dtEtaSq : ℕ → ℝ) (T2 : ℝ)
    (hdx : 0 ≤ dx) (heps : 0 < eps) (hRf : 0 < Rf)
    (hTseqnn : 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hT2nn : 0 ≤ T2) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        tq tR dGam (fun _ => 0)
      ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
        + ((1 / (4 * Rf ^ 2)
              * (radialN Rf tq tR ^ 2 + radialN Rf tq tR ^ 2)
            + 4 * 1 * (1 ^ 2 + 0 ^ 2))
          + (radialN Rf tq tR ^ 2 + radialN Rf tq tR ^ 2 / Rf ^ 4)
          + (eps / 2) * (l2sq M dx (fun j => co.lam k j * dGam j)
              + l2sq M dx dGam)
          + (1 / (2 * eps)) * (l2sq M dx (fun j => muT co nc k j
                  * dtDiff dt (sub2 Tex T) k j)
              + l2sq M dx (fun j => muC co nc k j
                  * dtDiff dt (sub2 Caex Ca) k j))) := by
  have hspec := J1_radial_params_spec (Rf := Rf) (tq := tq) (tR := tR) hRf
  exact h1_of_J1_le_pieces (M := M) (p := p) (dx := dx) (dt := dt) (Rf := Rf)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k)
    tq tR dGam (q := tq) (Rb := 1) (n1 := radialN Rf tq tR)
    (n2 := radialN Rf tq tR) (Cb := 1) (S := 1) (D := 0) (eps := eps)
    dtEtaSq T2 hdx heps hRf (by norm_num) hspec.1 hspec.2.1 hspec.2.2.1
    hspec.2.2.2 hTseqnn hT2nn

/-- `J1_le_est`（带 `GamS` 误差界 `hGerr`）⇒ `h1` 形状，`C1` 由常数、
`(εCG/2+(cTm²+cC²)/(εΔt²))·(E0^{k+1}+E0^k)` 组成。 -/
theorem h1_of_J1_le_est {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (dGam : ℕ → ℝ)
    {q Rb n1 n2 Cb S D eps cTm cC CG : ℝ}
    (etaSq dtEtaSq : ℕ → ℝ) (T2 : ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps)
    (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC) (hCG : 0 ≤ CG)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (htq : tq = q * Rb) (htR : tR ≤ 2 / Rf ^ 2 * (n2 * n1))
    (hq2 : q ^ 2 ≤ 4 / Rf ^ 2 * (n1 ^ 2 + n2 ^ 2))
    (hRb2 : Rb ^ 2 ≤ Cb * (S ^ 2 + D ^ 2))
    (hGerr : l2sq M dx (fun j => co.lam k j * dGam j) + l2sq M dx dGam
      ≤ CG * (l2sq M dx (sub2 Tex T (k + 1))
          + l2sq M dx (sub2 Caex Ca (k + 1))
          + l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)))
    (hetaK : 0 ≤ etaSq k) (hetaK1 : 0 ≤ etaSq (k + 1))
    (hTseqnn : 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hT2nn : 0 ≤ T2) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        tq tR dGam (fun _ => 0)
      ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
        + ((1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2))
          + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4)
          + (eps * CG / 2 + (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2))
              * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
                + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                    (sub2 Wex W (k + 1)) (etaSq (k + 1)))) := by
  have h := J1_le_est (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) tq tR dGam (fun _ => 0)
    (q := q) (Rb := Rb) (n1 := n1) (n2 := n2) (Rf := Rf) (Cb := Cb)
    (S := S) (D := D) (eps := eps) (cTm := cTm) (cC := cC) (CG := CG)
    etaSq hdx hdt heps hRf hCb hcTm hcC hCG hmuT hmu htq htR hq2 hRb2
    (by simpa using hGerr) hetaK hetaK1
  have hnonneg : 0 ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2) :=
    mul_nonneg (le_of_lt heps) (add_nonneg hTseqnn hT2nn)
  linarith


/-- 温度权下界 `1 ≤ K_e μ̄_T` + 边界项非负 ⇒ `slopeSq T ≤ 2·Hglob`（对应 `C₃/C₄`
中的 `slopeSq` 项可被 `Hglob` 吸收）。 -/
theorem slopeSq_le_two_Hglob {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : 0 < dx)
    (hw : ∀ j ∈ Finset.range M,
      1 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hgradC : 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgradW : 0 ≤ gradW dx co Wex W k (k + 1))
    (hbnd : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)) :
    slopeSq M dx (sub2 Tex T (k + 1))
      ≤ 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
  have hgrad := gradT_ge (M := M) (N := N) (dx := dx) (co := co) (nc := nc)
    (Tex := Tex) (T := T) (k := k) (m := k + 1) (cγ := 1) hdx.le hw
  have hslope : dx * (∑ j ∈ Finset.range M,
        (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      = slopeSq M dx (sub2 Tex T (k + 1)) := by
    unfold slopeSq dxDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [ne_of_gt hdx]
  have hgrad' : slopeSq M dx (sub2 Tex T (k + 1))
      ≤ gradT dx co nc Tex T k (k + 1) := by
    simpa [hslope] using hgrad
  calc
    slopeSq M dx (sub2 Tex T (k + 1))
        ≤ gradT dx co nc Tex T k (k + 1) := hgrad'
    _ ≤ gradT dx co nc Tex T k (k + 1) + gradC dx co nc Caex Ca k (k + 1)
          + gradW dx co Wex W k (k + 1)
          + 2 * Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k (k + 1) := by
        linarith [hgradC, hgradW, hbnd]
    _ = 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
        rw [Hglob_succ k, Hbdy_eq]
        unfold Hgrad
        ring

/-- 水蒸气权下界 `1 ≤ D_half μ̄_C` + 其余梯度项与边界项非负 ⇒
`slopeSq C_a ≤ 2·Hglob`。 -/
theorem slopeSq_Ca_le_two_Hglob {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : 0 < dx)
    (hw : ∀ j ∈ Finset.range M,
      1 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hgradT : 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgradW : 0 ≤ gradW dx co Wex W k (k + 1))
    (hbnd : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)) :
    slopeSq M dx (sub2 Caex Ca (k + 1))
      ≤ 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
  have hgrad := gradC_ge (M := M) (N := N) (dx := dx) (co := co) (nc := nc)
    (Caex := Caex) (Ca := Ca) (k := k) (m := k + 1) (cγ := 1) hdx.le hw
  have hslope : dx * (∑ j ∈ Finset.range M,
        (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      = slopeSq M dx (sub2 Caex Ca (k + 1)) := by
    unfold slopeSq dxDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [ne_of_gt hdx]
  have hgrad' : slopeSq M dx (sub2 Caex Ca (k + 1))
      ≤ gradC dx co nc Caex Ca k (k + 1) := by
    simpa [hslope] using hgrad
  calc
    slopeSq M dx (sub2 Caex Ca (k + 1))
        ≤ gradC dx co nc Caex Ca k (k + 1) := hgrad'
    _ ≤ gradT dx co nc Tex T k (k + 1) + gradC dx co nc Caex Ca k (k + 1)
          + gradW dx co Wex W k (k + 1)
          + 2 * Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k (k + 1) := by
        linarith [hgradT, hgradW, hbnd]
    _ = 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
        rw [Hglob_succ k, Hbdy_eq]
        unfold Hgrad
        ring

/-- 自由水权下界 `1 ≤ D_w` + 其余梯度项与边界项非负 ⇒
`slopeSq ζ ≤ 2·Hglob`。 -/
theorem slopeSq_W_le_two_Hglob {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : 0 < dx)
    (hw : ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j)
    (hgradT : 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgradC : 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hbnd : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)) :
    slopeSq M dx (sub2 Wex W (k + 1))
      ≤ 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
  have hgrad := gradW_ge (M := M) (N := N) (dx := dx) (co := co)
    (Wex := Wex) (W := W) (k := k) (m := k + 1) (cγ := 1) hdx.le hw
  have hslope : dx * (∑ j ∈ Finset.range M,
        (dxDiff dx (sub2 Wex W (k + 1)) j) ^ 2)
      = slopeSq M dx (sub2 Wex W (k + 1)) := by
    unfold slopeSq dxDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [ne_of_gt hdx]
  have hgrad' : slopeSq M dx (sub2 Wex W (k + 1))
      ≤ gradW dx co Wex W k (k + 1) := by
    simpa [hslope] using hgrad
  calc
    slopeSq M dx (sub2 Wex W (k + 1))
        ≤ gradW dx co Wex W k (k + 1) := hgrad'
    _ ≤ gradT dx co nc Tex T k (k + 1) + gradC dx co nc Caex Ca k (k + 1)
          + gradW dx co Wex W k (k + 1)
          + 2 * Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k (k + 1) := by
        linarith [hgradT, hgradC, hbnd]
    _ = 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
        rw [Hglob_succ k, Hbdy_eq]
        unfold Hgrad
        ring

/-- `J₃/J₄` 中 `Δ_x` 平方和 absorbed：`Δx Σ_{Ico} (Δ_x v)^2 ≤ slopeSq v`。 -/
theorem deltaX_sq_sum_le_slopeSq {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (hM : 1 ≤ M)
    (v : Grid) :
    dx * (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2) ≤ slopeSq M dx v := by
  have hdxne : dx ≠ 0 := ne_of_gt hdx
  have hpoint : ∀ j ∈ Finset.Ico 1 M,
      (DeltaX dx v j) ^ 2
        ≤ ((dxDiff dx v j) ^ 2 + (dxDiff dx v (j - 1)) ^ 2) / 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hEq : DeltaX dx v j = (dxDiff dx v j + dxDiff dx v (j - 1)) / 2 := by
      unfold DeltaX dxDiff
      have hp : j - 1 + 1 = j := by omega
      rw [hp]
      field_simp
      ring
    rw [hEq]
    nlinarith [sq_nonneg (dxDiff dx v j - dxDiff dx v (j - 1))]
  have hsum_le : (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2)
      ≤ (∑ j ∈ Finset.Ico 1 M, (dxDiff dx v j) ^ 2
          + ∑ j ∈ Finset.Ico 1 M, (dxDiff dx v (j - 1)) ^ 2) / 2 := by
    calc (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2)
        ≤ ∑ j ∈ Finset.Ico 1 M,
            (((dxDiff dx v j) ^ 2 + (dxDiff dx v (j - 1)) ^ 2) / 2) :=
          Finset.sum_le_sum hpoint
      _ = _ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hSub1 : (∑ j ∈ Finset.Ico 1 M, (dxDiff dx v j) ^ 2)
      ≤ ∑ j ∈ Finset.range M, (dxDiff dx v j) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    · intro x _ _
      exact sq_nonneg _
  have hSub2 : (∑ j ∈ Finset.Ico 1 M, (dxDiff dx v (j - 1)) ^ 2)
      ≤ ∑ j ∈ Finset.range M, (dxDiff dx v j) ^ 2 := by
    rw [sum_Ico_eq_range_succ hM (fun j => (dxDiff dx v (j - 1)) ^ 2)]
    have hsimp : (∑ j ∈ Finset.range (M - 1),
        (dxDiff dx v (j + 1 - 1)) ^ 2)
        = ∑ j ∈ Finset.range (M - 1), (dxDiff dx v j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_sub_cancel]
    rw [hsimp]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x _ _
      exact sq_nonneg _
  have hcomb : (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2)
      ≤ ∑ j ∈ Finset.range M, (dxDiff dx v j) ^ 2 := by
    nlinarith [hsum_le, hSub1, hSub2]
  have htot := dx_sum_dxDiff_sq (M := M) hdxne v
  calc dx * (∑ j ∈ Finset.Ico 1 M, (DeltaX dx v j) ^ 2)
      ≤ dx * (∑ j ∈ Finset.range M, (dxDiff dx v j) ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (le_of_lt hdx)
    _ = slopeSq M dx v := htot

/-- `J₃` 的 `μ_C` 加权 `Δ_x` 平方和吸收：`dx Σ μ_C²(Δ_x C_a)² ≤ cC²·slopeSq C_a`。 -/
theorem deltaX_muC_sq_le_slopeSq {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Caex Ca : ℕ → ℕ → ℝ} {k : ℕ} {cC : ℝ}
    (hdx : 0 < dx) (hM : 1 ≤ M) (hcC : 0 ≤ cC)
    (hmu : ∀ j, |muC co nc k j| ≤ cC) :
    dx * (∑ j ∈ Finset.Ico 1 M, (muC co nc k j) ^ 2
        * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ cC ^ 2 * slopeSq M dx (sub2 Caex Ca (k + 1)) := by
  have h1 := mul_le_mul_of_nonneg_left
    (deltaX_sq_sum_le_slopeSq (M := M) hdx hM (sub2 Caex Ca (k + 1)))
    (sq_nonneg cC)
  have h2 : dx * (∑ j ∈ Finset.Ico 1 M, (muC co nc k j) ^ 2
        * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ cC ^ 2 * (dx * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by
    calc dx * (∑ j ∈ Finset.Ico 1 M, (muC co nc k j) ^ 2
          * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        ≤ dx * (∑ j ∈ Finset.Ico 1 M,
            cC ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hdx)
          apply Finset.sum_le_sum
          intro j _
          have hsq : (muC co nc k j) ^ 2 ≤ cC ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_nonneg hcC] using hmu j)
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = cC ^ 2 * (dx * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)) := by
          rw [← Finset.mul_sum]
          ring
  exact le_trans h2 h1

/-- `h₃` 槽位 `C₃` 序列表达式（四条 `slopeSq`/`Δ_x` 状态项）。 -/
noncomputable def C3expr {M N : ℕ} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (k : ℕ) : ℝ :=
  AmaxT ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Tex T (k + 1))
    + AmaxC ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Caex Ca (k + 1))
    + dx * (KCa / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))

/-- `C3expr` 展开等式。 -/
theorem C3expr_eq {M N : ℕ} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (k : ℕ) :
    C3expr (dx := dx) (co := co) (nc := nc) (Tex := Tex) (T := T)
        (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC) (KCa := KCa) (KW := KW)
        (cTm := cTm) (cC := cC) k
      = AmaxT ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Tex T (k + 1))
        + AmaxC ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Caex Ca (k + 1))
        + dx * (KCa / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
            + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)) := rfl
/-- `C₃` 槽位的 `Hglob` 系数 `K3 = (AmaxT²+AmaxC²+KCa cC²+KW)/(2 ε_s)`。 -/
noncomputable def C3K (eps cTm cC AmaxT AmaxC KCa KW : ℝ) : ℝ :=
  (AmaxT ^ 2 + AmaxC ^ 2 + KCa * cC ^ 2 + KW) / (2 * epsScale eps cTm cC)

/-- `C3K ≥ 0`（`eps>0`，各项非负）。 -/
theorem C3K_nonneg {eps cTm cC AmaxT AmaxC KCa KW : ℝ}
    (heps : 0 < eps) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW) :
    0 ≤ C3K eps cTm cC AmaxT AmaxC KCa KW := by
  unfold C3K
  have hDpos : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have hEpos : 0 < epsScale eps cTm cC := by
    unfold epsScale
    exact div_pos heps hDpos
  apply div_nonneg
  · nlinarith [sq_nonneg AmaxT, sq_nonneg AmaxC, sq_nonneg cC, hKCa, hKW]
  · linarith
/-- `h3` 中的 `C₃` 全体状态项吸收到 `Hglob`：四条 `slopeSq`/`Δ_x` 项在权下界、
梯度非负与边界项非负条件下被 `((AmaxT²+AmaxC²+KCa cC²+KW)/(2 ε_s))·Hglob` 控制。 -/
theorem C3_le_Hglob_absorption {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hM : 1 ≤ M)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hwT : ∀ j ∈ Finset.range M,
      1 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ j ∈ Finset.range M,
      1 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hwW : ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j)
    (hgradT : 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgradC : 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgradW : 0 ≤ gradW dx co Wex W k (k + 1))
    (hbnd : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)) :
    AmaxT ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Tex T (k + 1))
      + AmaxC ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Caex Ca (k + 1))
      + dx * (KCa / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
            (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
          + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
    ≤ ((AmaxT ^ 2 + AmaxC ^ 2 + KCa * cC ^ 2 + KW)
        / (2 * epsScale eps cTm cC))
        * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
  set E : ℝ := epsScale eps cTm cC with hE
  have hDpos : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have hEpos : 0 < E := by
    rw [hE]
    unfold epsScale
    exact div_pos heps hDpos
  have h4Epos : 0 < 4 * E := by linarith
  have h2Epos : 0 < 2 * E := by linarith
  have hT := slopeSq_le_two_Hglob (M := M) (N := N) (p := p) (dx := dx)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (k := k) hdx hwT hgradC hgradW hbnd
  have hC := slopeSq_Ca_le_two_Hglob (M := M) (N := N) (p := p) (dx := dx)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (k := k) hdx hwC hgradT hgradW hbnd
  have hW := slopeSq_W_le_two_Hglob (M := M) (N := N) (p := p) (dx := dx)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (k := k) hdx hwW hgradT hgradC hbnd
  have hD := deltaX_muC_sq_le_slopeSq (M := M) (N := N) (p := p) (dx := dx)
    (co := co) (nc := nc) (Caex := Caex) (Ca := Ca) (k := k) (cC := cC)
    hdx hM hcC hmu
  have hDW := deltaX_sq_sum_le_slopeSq (M := M) (dx := dx) hdx hM
    (sub2 Wex W (k + 1))
  have hD' : dx * (∑ j ∈ Finset.Ico 1 M, (muC co nc k j) ^ 2
      * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ cC ^ 2 * (2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) := by
    calc dx * (∑ j ∈ Finset.Ico 1 M, (muC co nc k j) ^ 2
          * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        ≤ cC ^ 2 * slopeSq M dx (sub2 Caex Ca (k + 1)) := hD
      _ ≤ cC ^ 2 * (2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :=
          mul_le_mul_of_nonneg_left hC (sq_nonneg cC)
  have hDW' : dx * (∑ j ∈ Finset.Ico 1 M,
      (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)
      ≤ 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    calc dx * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2)
        ≤ slopeSq M dx (sub2 Wex W (k + 1)) := hDW
      _ ≤ 2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := hW
  have hT1 : AmaxT ^ 2 / (4 * E) * slopeSq M dx (sub2 Tex T (k + 1))
      ≤ AmaxT ^ 2 / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    calc AmaxT ^ 2 / (4 * E) * slopeSq M dx (sub2 Tex T (k + 1))
        ≤ AmaxT ^ 2 / (4 * E) * (2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :=
          mul_le_mul_of_nonneg_left hT
            (div_nonneg (sq_nonneg AmaxT) (le_of_lt h4Epos))
      _ = AmaxT ^ 2 / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
          field_simp [ne_of_gt hEpos]
          try ring
  have hC1 : AmaxC ^ 2 / (4 * E) * slopeSq M dx (sub2 Caex Ca (k + 1))
      ≤ AmaxC ^ 2 / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    calc AmaxC ^ 2 / (4 * E) * slopeSq M dx (sub2 Caex Ca (k + 1))
        ≤ AmaxC ^ 2 / (4 * E) * (2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :=
          mul_le_mul_of_nonneg_left hC
            (div_nonneg (sq_nonneg AmaxC) (le_of_lt h4Epos))
      _ = AmaxC ^ 2 / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
          field_simp [ne_of_gt hEpos]
          try ring
  have hD1 : KCa / (4 * E) * (dx * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
      ≤ KCa * cC ^ 2 / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    calc KCa / (4 * E) * (dx * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        ≤ KCa / (4 * E) * (cC ^ 2 * (2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))) :=
          mul_le_mul_of_nonneg_left hD' (div_nonneg hKCa (le_of_lt h4Epos))
      _ = KCa * cC ^ 2 / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
          field_simp [ne_of_gt hEpos]
          try ring
  have hW1 : KW / (4 * E) * (dx * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
      ≤ KW / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    calc KW / (4 * E) * (dx * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
        ≤ KW / (4 * E) * (2 * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :=
          mul_le_mul_of_nonneg_left hDW' (div_nonneg hKW (le_of_lt h4Epos))
      _ = KW / (2 * E) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
          field_simp [ne_of_gt hEpos]
          try ring
  have hcoeff : (AmaxT ^ 2 + AmaxC ^ 2 + KCa * cC ^ 2 + KW) / (2 * E)
      = AmaxT ^ 2 / (2 * E) + AmaxC ^ 2 / (2 * E)
        + KCa * cC ^ 2 / (2 * E) + KW / (2 * E) := by
    field_simp [ne_of_gt hEpos]
    try ring
  have hL : AmaxT ^ 2 / (4 * E) * slopeSq M dx (sub2 Tex T (k + 1))
      + AmaxC ^ 2 / (4 * E) * slopeSq M dx (sub2 Caex Ca (k + 1))
      + dx * (KCa / (4 * E) * (∑ j ∈ Finset.Ico 1 M,
            (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
          + KW / (4 * E) * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
      = (AmaxT ^ 2 / (4 * E) * slopeSq M dx (sub2 Tex T (k + 1))
          + AmaxC ^ 2 / (4 * E) * slopeSq M dx (sub2 Caex Ca (k + 1)))
        + (KCa / (4 * E) * (dx * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2))
            + KW / (4 * E) * (dx * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))) := by ring
  rw [hL, hcoeff]
  nlinarith [hT1, hC1, hD1, hW1]

/-- 序列级 `C₃` 槽位界：`C3_le_Hglob_absorption` + `Hglob_bound_to_slot`，
输出可直接作为 `hC_of_named_component_bounds_hvar` 的 `hC3` 假设。 -/
theorem C3_slot_bound {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ} {etaSq : ℕ → ℝ}
    {eps AmaxT AmaxC KCa KW cTm cC : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps) (hM : 1 ≤ M)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hwT : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hwW : ∀ k, ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j)
    (hgradT : ∀ k, 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgradC : ∀ k, 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgradW : ∀ k, 0 ≤ gradW dx co Wex W k (k + 1))
    (hbnd : ∀ k, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1))
    (hE0 : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hH : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k) :
    ∀ k ≤ l,
      AmaxT ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Tex T (k + 1))
        + AmaxC ^ 2 / (4 * epsScale eps cTm cC) * slopeSq M dx (sub2 Caex Ca (k + 1))
        + dx * (KCa / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (sub2 Caex Ca (k + 1)) j) ^ 2)
            + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (sub2 Wex W (k + 1)) j) ^ 2))
        ≤ ((AmaxT ^ 2 + AmaxC ^ 2 + KCa * cC ^ 2 + KW)
            / (2 * epsScale eps cTm cC))
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k
              + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)) := by
  intro k hk
  have hC3 := C3_le_Hglob_absorption (M := M) (N := N) (p := p) (dx := dx)
    (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
    (Wex := Wex) (W := W) (k := k) hdx heps hM hAmaxT hAmaxC hKCa hKW hcTm hcC
    (hmuT k) (hmu k) (hwT k) (hwC k) (hwW k) (hgradT k) (hgradC k) (hgradW k) (hbnd k)
  have hden : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have hEsc : 0 < epsScale eps cTm cC := by
    unfold epsScale
    exact div_pos heps hden
  have hK3nn : 0 ≤ (AmaxT ^ 2 + AmaxC ^ 2 + KCa * cC ^ 2 + KW)
      / (2 * epsScale eps cTm cC) := by
    apply div_nonneg
    · nlinarith [sq_nonneg AmaxT, sq_nonneg AmaxC, sq_nonneg cC, hKCa, hKW]
    · linarith
  have hS : Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k
        + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k) := by
    linarith [hH k, hE0 k]
  exact le_trans hC3 (mul_le_mul_of_nonneg_left hS hK3nn)
/-- `h₄` 槽位 `C₄` 序列表达式（精确解 `slopeSq`/`Δ_x` 状态项）。 -/
noncomputable def C4expr {M N : ℕ} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps KA KB KD KW cTm cC : ℝ} (k : ℕ) : ℝ :=
  KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
    + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
    + dx * (KD / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
          (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
        + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
          (DeltaX dx (Wex (k + 1)) j) ^ 2))

/-- `C4expr` 展开等式。 -/
theorem C4expr_eq {M N : ℕ} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps KA KB KD KW cTm cC : ℝ} (k : ℕ) :
    C4expr (dx := dx) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
        (Wex := Wex) (eps := eps) (KA := KA) (KB := KB) (KD := KD) (KW := KW)
        (cTm := cTm) (cC := cC) k
      = KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
        + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
        + dx * (KD / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
            + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (Wex (k + 1)) j) ^ 2)) := rfl
/-- `C₄` 槽位的常数界 `K4 = (KA·ST+KB·SC+KD·Sa+KW·Sw)/(4 ε_s)`。 -/
noncomputable def C4K (eps cTm cC KA KB KD KW ST SC Sa Sw : ℝ) : ℝ :=
  (KA * ST + KB * SC + KD * Sa + KW * Sw) / (4 * epsScale eps cTm cC)

/-- `C4K ≥ 0`（`eps>0`，各项非负）。 -/
theorem C4K_nonneg {eps cTm cC KA KB KD KW ST SC Sa Sw : ℝ}
    (heps : 0 < eps) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD) (hKW : 0 ≤ KW)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSa : 0 ≤ Sa) (hSw : 0 ≤ Sw) :
    0 ≤ C4K eps cTm cC KA KB KD KW ST SC Sa Sw := by
  unfold C4K
  have hDpos : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have hEpos : 0 < epsScale eps cTm cC := by
    unfold epsScale
    exact div_pos heps hDpos
  apply div_nonneg
  · nlinarith [hKA, hKB, hKD, hKW, hST, hSC, hSa, hSw]
  · positivity
/-- `h4` 的 `C₄` 是**纯常数型**余项（精确解的斜率/中心差分），给定四个常数界即整体由
常数控制；因此可交给 `hC_of_constant_bounds` 的 `M2'·D2` 吸收。 -/
theorem C4_le_const_absorption {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {eps KA KB KD KW cTm cC ST SC Sa Sw : ℝ}
    (heps : 0 < eps)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hST : slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hSC : slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hSa : dx * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2) ≤ Sa)
    (hSw : dx * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (Wex (k + 1)) j) ^ 2) ≤ Sw) :
    KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
      + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
      + dx * (KD / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
            (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
          + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (Wex (k + 1)) j) ^ 2))
    ≤ (KA * ST + KB * SC + KD * Sa + KW * Sw)
        / (4 * epsScale eps cTm cC) := by
  have hDpos : 0 < 2 * cTm ^ 2 + 2 * cC ^ 2 + 2 := by
    nlinarith [sq_nonneg cTm, sq_nonneg cC]
  have hEpos : 0 < epsScale eps cTm cC := by
    unfold epsScale
    exact div_pos heps hDpos
  have h4Epos : 0 < 4 * epsScale eps cTm cC := by positivity
  have h1 := mul_le_mul_of_nonneg_left hST
    (div_nonneg hKA (le_of_lt h4Epos))
  have h2 := mul_le_mul_of_nonneg_left hSC
    (div_nonneg hKB (le_of_lt h4Epos))
  have h3 := mul_le_mul_of_nonneg_left hSa
    (div_nonneg hKD (le_of_lt h4Epos))
  have h4 := mul_le_mul_of_nonneg_left hSw
    (div_nonneg hKW (le_of_lt h4Epos))
  have hL : KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
      + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
      + dx * (KD / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
            (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
          + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (Wex (k + 1)) j) ^ 2))
      = KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
        + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
        + KD / (4 * epsScale eps cTm cC) * (dx * (∑ j ∈ Finset.Ico 1 M,
            (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2))
        + KW / (4 * epsScale eps cTm cC) * (dx * (∑ j ∈ Finset.Ico 1 M,
            (DeltaX dx (Wex (k + 1)) j) ^ 2)) := by ring
  have hR : (KA * ST + KB * SC + KD * Sa + KW * Sw)
      / (4 * epsScale eps cTm cC)
      = KA * ST / (4 * epsScale eps cTm cC)
        + KB * SC / (4 * epsScale eps cTm cC)
        + KD * Sa / (4 * epsScale eps cTm cC)
        + KW * Sw / (4 * epsScale eps cTm cC) := by
    field_simp [ne_of_gt h4Epos]
  have e1 : KA / (4 * epsScale eps cTm cC) * ST
      = KA * ST / (4 * epsScale eps cTm cC) := by ring
  have e2 : KB / (4 * epsScale eps cTm cC) * SC
      = KB * SC / (4 * epsScale eps cTm cC) := by ring
  have e3 : KD / (4 * epsScale eps cTm cC) * Sa
      = KD * Sa / (4 * epsScale eps cTm cC) := by ring
  have e4 : KW / (4 * epsScale eps cTm cC) * Sw
      = KW * Sw / (4 * epsScale eps cTm cC) := by ring
  rw [hL, hR, ← e1, ← e2, ← e3, ← e4]
  nlinarith [h1, h2, h3, h4]

/-- 序列级 `C₄` 槽位界：四个精确解正则性常数界（对 `k≤l` 一致）⇒
`C₄^k ≤ (KA ST+KB SC+KD Sa+KW Sw)/(4ε_s)`，可直接作为 `hC4` 假设。 -/
theorem C4_slot_bound {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {l : ℕ}
    {eps KA KB KD KW cTm cC ST SC Sa Sw : ℝ}
    (heps : 0 < eps)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD) (hKW : 0 ≤ KW)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hST : ∀ k ≤ l, slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hSC : ∀ k ≤ l, slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hSa : ∀ k ≤ l, dx * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2) ≤ Sa)
    (hSw : ∀ k ≤ l, dx * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (Wex (k + 1)) j) ^ 2) ≤ Sw) :
    ∀ k ≤ l,
      KA / (4 * epsScale eps cTm cC) * slopeSq M dx (Tex (k + 1))
        + KB / (4 * epsScale eps cTm cC) * slopeSq M dx (Caex (k + 1))
        + dx * (KD / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2)
            + KW / (4 * epsScale eps cTm cC) * (∑ j ∈ Finset.Ico 1 M,
              (DeltaX dx (Wex (k + 1)) j) ^ 2))
      ≤ (KA * ST + KB * SC + KD * Sa + KW * Sw)
          / (4 * epsScale eps cTm cC) := by
  intro k hk
  exact C4_le_const_absorption (M := M) (N := N) (p := p) (dx := dx)
    (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) (eps := eps) (KA := KA) (KB := KB)
    (KD := KD) (KW := KW) (cTm := cTm) (cC := cC) (ST := ST) (SC := SC)
    (Sa := Sa) (Sw := Sw) heps hKA hKB hKD hKW hcTm hcC
    (hST k hk) (hSC k hk) (hSa k hk) (hSw k hk)
/-- `h5` 的 `E0` 状态项系数。 -/
noncomputable def C5coef (eps Ec cT cTm cC dt : ℝ) : ℝ :=
  3 * epsScale5 eps * Ec ^ 2
    + (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3) / (epsScale5 eps * dt ^ 2)

/-- `h₅` 槽位 `C₅` 序列表达式（`E0` 状态项 + `CD·D2` 常数项）。 -/
noncomputable def C5expr {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {eps Ec cT cTm cC CD D2 : ℝ} (etaSq : ℕ → ℝ) (k : ℕ) : ℝ :=
  C5coef eps Ec cT cTm cC dt
      * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
        + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
            (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    + CD * D2

/-- `C5expr` 展开等式。 -/
theorem C5expr_eq {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {eps Ec cT cTm cC CD D2 : ℝ} (etaSq : ℕ → ℝ) (k : ℕ) :
    C5expr (M := M) (N := N) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        (eps := eps) (Ec := Ec) (cT := cT) (cTm := cTm) (cC := cC)
        (CD := CD) (D2 := D2) etaSq k
      = C5coef eps Ec cT cTm cC dt
          * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
            + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1)))
        + CD * D2 := rfl
/-- `C₅` 槽位常数项 `K5 = CD·D2`。 -/
noncomputable def C5K (CD D2 : ℝ) : ℝ := CD * D2

/-- `C5K ≥ 0`。 -/
theorem C5K_nonneg {CD D2 : ℝ} (hCD : 0 ≤ CD) (hD2 : 0 ≤ D2) : 0 ≤ C5K CD D2 := by
  unfold C5K
  exact mul_nonneg hCD hD2
/-- `h5` 的 `C₅` 状态项与 `E0`/`Hglob` 混合吸收形式：
`K(E0^k+E0^{k+1})+CD·D2 ≤ K(E0^{k+1}−E0^k)+ (2K/Δt)Δt(H^{k+1}+H^k+E0^k)+CD·D2`。 -/
theorem C5_mixed_absorption {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    {eps Ec cT cTm cC CD D2 : ℝ} {etaSq : ℕ → ℝ}
    (hdt : 0 < dt)
    (hK5 : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hE0k : 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hE0k1 : 0 ≤ E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
      (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    (hHk : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hHk1 : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :
    C5coef eps Ec cT cTm cC dt
        * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1)))
        + CD * D2
      ≤ C5coef eps Ec cT cTm cC dt
          * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1))
            - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
        + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k
              + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
        + CD * D2 := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have hcoef : (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
      = 2 * C5coef eps Ec cT cTm cC dt := by
    field_simp [hdtne]
  rw [hcoef]
  nlinarith [hK5, hE0k, hE0k1, hHk, hHk1]

/-- 序列级 `C₅` 槽位界（供 `hC_of_named_component_bounds_hvar` 的 `hC5` 使用）。 -/
theorem C5_slot_bound {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {eps Ec cT cTm cC CD D2 : ℝ} {etaSq : ℕ → ℝ} {l : ℕ}
    (hdt : 0 < dt) (hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt)
    (hE0 : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hH : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k) :
    ∀ k ≤ l,
      C5coef eps Ec cT cTm cC dt
          * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
            + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1)))
          + CD * D2
        ≤ C5coef eps Ec cT cTm cC dt
            * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1))
              - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
              * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k
                + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + CD * D2 := by
  intro k _
  exact C5_mixed_absorption (Rf := Rf) (etaSq := etaSq) hdt hC5nn
    (hE0 k) (hE0 (k + 1)) (hH k) (hH (k + 1))

/-- 逐层常数界求和：若每层 `C k ≤ K` 且 `(m+1)Δt ≤ Te`，则 `Δt·Σ_{k≤m} C k ≤ Te·K`
（`h₆` 的 `C₆` 常数型余项吸收）。 -/
theorem weighted_sum_le_const {C : ℕ → ℝ} {dt Te K : ℝ} {m : ℕ}
    (hdt : 0 ≤ dt) (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (hC : ∀ k, k ≤ m → C k ≤ K) (hK : 0 ≤ K) :
    dt * (∑ k ∈ Finset.range (m + 1), C k) ≤ Te * K := by
  have hsum : (∑ k ∈ Finset.range (m + 1), C k) ≤ ((m : ℝ) + 1) * K := by
    calc (∑ k ∈ Finset.range (m + 1), C k)
        ≤ ∑ _k ∈ Finset.range (m + 1), K := by
          apply Finset.sum_le_sum
          intro k hk
          exact hC k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ((m : ℝ) + 1) * K := by simp
  have hm := mul_le_mul_of_nonneg_left hsum hdt
  have hTeK := mul_le_mul_of_nonneg_right hTe hK
  have hring : dt * (((m : ℝ) + 1) * K) = ((m : ℝ) + 1) * dt * K := by ring
  rw [hring] at hm
  exact le_trans hm hTeK

/-- `h1` 的 `E0` 状态项系数。 -/
noncomputable def C1coef (eps CG cTm cC dt : ℝ) : ℝ :=
  eps * CG / 2 + (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2)

/-- `h1` 的常数项（`J1_le_pieces` 的几何/径向常数部分）。 -/
noncomputable def C1const (Rf Cb S D n1 n2 : ℝ) : ℝ :=
  1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2)
    + 4 * Cb * (S ^ 2 + D ^ 2)
    + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4)

/-- `C1const ≥ 0`（`Rf>0, Cb≥0`）。 -/
theorem C1const_nonneg {Rf Cb S D n1 n2 : ℝ}
    (hRf : 0 < Rf) (hCb : 0 ≤ Cb) : 0 ≤ C1const Rf Cb S D n1 n2 := by
  unfold C1const
  have h1 : 0 ≤ 1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) := by positivity
  have h2 : 0 ≤ 4 * Cb * (S ^ 2 + D ^ 2) := by positivity
  have h3 : 0 ≤ n1 ^ 2 + n2 ^ 2 / Rf ^ 4 := by positivity
  linarith

/-- `C1const` 与 `h1_of_J1_le_est` 中常数项写法一致。 -/
theorem C1const_eq {Rf Cb S D n1 n2 : ℝ} :
    C1const Rf Cb S D n1 n2
      = (1 / (4 * Rf ^ 2) * (n1 ^ 2 + n2 ^ 2) + 4 * Cb * (S ^ 2 + D ^ 2))
        + (n1 ^ 2 + n2 ^ 2 / Rf ^ 4) := by
  unfold C1const
  ring

/-- `C1coef` 与 `h1_of_J1_le_est` 中系数写法一致。 -/
theorem C1coef_eq {eps CG cTm cC dt : ℝ} :
    C1coef eps CG cTm cC dt
      = eps * CG / 2 + (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2) := rfl

/-- `h1` 的 `C₁` 状态项与 `E0`/`Hglob` 混合吸收形式（常数项 `K1` 保留）。 -/
theorem C1_mixed_absorption {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    {eps CG cTm cC K1 : ℝ} {etaSq : ℕ → ℝ}
    (hdt : 0 < dt)
    (hK1 : 0 ≤ K1) (hC1 : 0 ≤ C1coef eps CG cTm cC dt)
    (hE0k : 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hE0k1 : 0 ≤ E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
      (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    (hHk : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hHk1 : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :
    K1 + C1coef eps CG cTm cC dt
        * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1)))
      ≤ C1coef eps CG cTm cC dt
          * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1))
            - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
        + (2 * C1coef eps CG cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k
              + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
        + K1 := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have hcoef : (2 * C1coef eps CG cTm cC dt / dt) * dt
      = 2 * C1coef eps CG cTm cC dt := by
    field_simp [hdtne]
  rw [hcoef]
  nlinarith [hC1, hE0k, hE0k1, hHk, hHk1]

/-- `h1_of_J1_le_est` 的自动径向参数版：取 `radialN` 消去
`q,Rb,n1,n2,Cb,S,D` 与四个径向条件假设，`C₁` 常数用 `C1const`/`C1coef` 表示。 -/
theorem h1_of_J1_le_est_auto {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (tq tR : ℝ) (dGam : ℕ → ℝ) {eps cTm cC CG : ℝ}
    (etaSq dtEtaSq : ℕ → ℝ) (T2 : ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (hRf : 0 < Rf)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC) (hCG : 0 ≤ CG)
    (hmuT : ∀ j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ j, |muC co nc k j| ≤ cC)
    (hGerr : l2sq M dx (fun j => co.lam k j * dGam j) + l2sq M dx dGam
      ≤ CG * (l2sq M dx (sub2 Tex T (k + 1))
          + l2sq M dx (sub2 Caex Ca (k + 1))
          + l2sq M dx (sub2 Tex T k) + l2sq M dx (sub2 Caex Ca k)))
    (hetaK : 0 ≤ etaSq k) (hetaK1 : 0 ≤ etaSq (k + 1))
    (hTseqnn : 0 ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
        (fun i => dtDiff dt (sub2 Caex Ca) i)
        (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
    (hT2nn : 0 ≤ T2) :
    J1 p dx dt M co nc (T := T) (Ca := Ca) (Tex := Tex) (Caex := Caex) k
        tq tR dGam (fun _ => 0)
      ≤ eps * (Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k + T2)
        + (C1const Rf 1 1 0 (radialN Rf tq tR) (radialN Rf tq tR)
          + C1coef eps CG cTm cC dt
              * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
                + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                    (sub2 Wex W (k + 1)) (etaSq (k + 1)))) := by
  have hspec := J1_radial_params_spec (Rf := Rf) (tq := tq) (tR := tR) hRf
  have h := h1_of_J1_le_est (M := M) (N := N) (p := p) (dx := dx) (dt := dt)
    (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W) (Tex := Tex)
    (Caex := Caex) (Wex := Wex) (k := k) tq tR dGam
    (q := tq) (Rb := 1) (n1 := radialN Rf tq tR) (n2 := radialN Rf tq tR)
    (Cb := 1) (S := 1) (D := 0) (eps := eps) (cTm := cTm) (cC := cC) (CG := CG)
    etaSq dtEtaSq T2 hdx hdt heps hRf (by norm_num) hcTm hcC hCG hmuT hmu
    hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2 hGerr hetaK hetaK1 hTseqnn hT2nn
  simpa [C1const, C1coef] using h
/-- `C₁_mixed_absorption` 的常数项具体化为 `C1const` 的版本。 -/
theorem C1_mixed_absorption_const {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    {eps CG cTm cC Cb S D n1 n2 : ℝ} {etaSq : ℕ → ℝ}
    (hdt : 0 < dt) (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (hC1 : 0 ≤ C1coef eps CG cTm cC dt)
    (hE0k : 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hE0k1 : 0 ≤ E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
      (sub2 Wex W (k + 1)) (etaSq (k + 1)))
    (hHk : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hHk1 : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)) :
    C1const Rf Cb S D n1 n2 + C1coef eps CG cTm cC dt
        * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
          + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1)))
      ≤ C1coef eps CG cTm cC dt
          * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
              (sub2 Wex W (k + 1)) (etaSq (k + 1))
            - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
        + (2 * C1coef eps CG cTm cC dt / dt) * dt
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k
              + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
        + C1const Rf Cb S D n1 n2 := by
  exact C1_mixed_absorption (p := p) (Rf := Rf) (etaSq := etaSq)
    (K1 := C1const Rf Cb S D n1 n2)
    hdt (C1const_nonneg hRf hCb) hC1 hE0k hE0k1 hHk hHk1

/-- `h₁` 槽位中的 `C₁` 序列表达式（`C1const + C1coef·(E0^k+E0^{k+1})`）。 -/
noncomputable def C1expr {M N : ℕ} {dx dt Rf : ℝ}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {eps CG cTm cC Cb S D n1 n2 : ℝ}
    (etaSq : ℕ → ℝ) (k : ℕ) : ℝ :=
  C1const Rf Cb S D n1 n2 + C1coef eps CG cTm cC dt
    * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
      + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
          (sub2 Wex W (k + 1)) (etaSq (k + 1)))

/-- `C1expr` 展开等式。 -/
theorem C1expr_eq {M N : ℕ} {dx dt Rf : ℝ}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {eps CG cTm cC Cb S D n1 n2 : ℝ}
    (etaSq : ℕ → ℝ) (k : ℕ) :
    C1expr (M := M) (N := N) (dx := dx) (dt := dt) (Rf := Rf) (Tex := Tex) (T := T)
        (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        (eps := eps) (CG := CG) (cTm := cTm) (cC := cC) (Cb := Cb)
        (S := S) (D := D) (n1 := n1) (n2 := n2) etaSq k
      = C1const Rf Cb S D n1 n2 + C1coef eps CG cTm cC dt
          * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
            + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1))) := rfl
/-- 序列级 `C₁` 槽位界（供 `hC_of_named_component_bounds_hvar` 的 `hC1` 使用）：
`C1const+C1coef·(E0^k+E0^{k+1})` 的混合吸收对 `k≤l` 逐点成立。 -/
theorem C1_slot_bound {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ}
    {eps CG cTm cC Cb S D n1 n2 : ℝ} {etaSq : ℕ → ℝ} {l : ℕ}
    (hdt : 0 < dt) (hRf : 0 < Rf) (hCb : 0 ≤ Cb)
    (hC1nn : 0 ≤ C1coef eps CG cTm cC dt)
    (hE0 : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hH : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k) :
    ∀ k ≤ l,
      C1const Rf Cb S D n1 n2 + C1coef eps CG cTm cC dt
          * (E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)
            + E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1)))
        ≤ C1coef eps CG cTm cC dt
            * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1))
              - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + (2 * C1coef eps CG cTm cC dt / dt) * dt
              * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k
                + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + C1const Rf Cb S D n1 n2 := by
  intro k _
  exact C1_mixed_absorption_const (etaSq := etaSq) hdt hRf hCb hC1nn
    (hE0 k) (hE0 (k + 1)) (hH k) (hH (k + 1))

/-- `C1coef ≥ 0` 的基本充分条件。 -/
theorem C1coef_nonneg {eps CG cTm cC dt : ℝ}
    (heps : 0 < eps) (hdt : 0 < dt) (hCG : 0 ≤ CG)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC) :
    0 ≤ C1coef eps CG cTm cC dt := by
  unfold C1coef
  have h1 : 0 ≤ eps * CG / 2 := by positivity
  have h2 : 0 ≤ (cTm ^ 2 + cC ^ 2) / (eps * dt ^ 2) :=
    div_nonneg (by nlinarith [sq_nonneg cTm, sq_nonneg cC]) (by positivity)
  linarith

/-- `C5coef ≥ 0` 的基本充分条件。 -/
theorem C5coef_nonneg {eps Ec cT cTm cC dt : ℝ}
    (heps : 0 < eps) (hdt : 0 < dt) (hEc : 0 ≤ Ec)
    (hcT : 0 ≤ cT) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC) :
    0 ≤ C5coef eps Ec cT cTm cC dt := by
  unfold C5coef epsScale5
  have h3 : 0 < eps / 3 := by positivity
  have h1 : 0 ≤ 3 * (eps / 3) * Ec ^ 2 := by positivity
  have h2 : 0 ≤ (4 * cT ^ 2 + cTm ^ 2 + 5 * cC ^ 2 + 3)
      / (eps / 3 * dt ^ 2) :=
    div_nonneg (by nlinarith [sq_nonneg cT, sq_nonneg cTm, sq_nonneg cC])
      (by positivity)
  linarith


/-- `h₂` 中的逐层 `C₂` 余项表达式（`hC2eq` 的自然候选）。 -/
noncomputable def C2expr {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} (k : ℕ) (C : ℝ) : ℝ :=
  C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      + Hgrad dx co nc Tex T Caex Ca Wex W k k)
    + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
          (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
        - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
          (T := T) (Ca := Ca) k k)

theorem C2expr_eq {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} (k : ℕ) (C : ℝ) :
    C2expr (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        k C
      = C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
              (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k) := rfl
/-- 取 `C2 := C2expr ...` 时，`hC_of_named_component_bounds_hvar` 的 `hC2eq` 假设自动满足。 -/
theorem C2expr_hC2eq {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ} {C : ℝ} :
    ∀ k ≤ l,
      C2expr (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
        (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
        k C
      = C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
              (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k) := by
  intro k _
  exact C2expr_eq k C

/-- `h₂` 的 `C₂` 逐层吸收（`Hgrad`/`Bnd` 关系假设形式；`hvar` 版本见 `C2_variable_absorption`）。 -/
theorem C2_mixed_absorption {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    {C E0k : ℝ} {etaSq : ℕ → ℝ}
    (hdt : 0 < dt) (hC : 0 ≤ C) (hE0k : 0 ≤ E0k)
    (hHk : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hHk1 : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hHg1 : Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hHg0 : Hgrad dx co nc Tex T Caex Ca Wex W k k
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hB1 : Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hB0 : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k k) :
    dt * (C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
              (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k))
      ≤ (C + 1 / dt) * dt
          * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k) := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have hH1 : Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := hHg1
  have hH0 : Hgrad dx co nc Tex T Caex Ca Wex W k k
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W k := hHg0
  have hstep : C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
        + Hgrad dx co nc Tex T Caex Ca Wex W k k)
      + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
          (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
        - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
          (T := T) (Ca := Ca) k k)
      ≤ C * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k)
        + (1 / dt) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    have h1 : C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        ≤ C * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith
    have h2 : (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
          (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
        - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
          (T := T) (Ca := Ca) k k)
        ≤ (1 / dt) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have hmulti := mul_le_mul_of_nonneg_left hstep (le_of_lt hdt)
  have hr : dt * (C * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k)
        + (1 / dt) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
      = C * dt * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k)
        + Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    field_simp [hdtne]
    try ring
  have hgoal : (C + 1 / dt) * dt
      * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k)
      = C * dt * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k)
        + C * dt * E0k
        + (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k) := by
    field_simp [hdtne]
    try ring
  rw [hgoal]
  have hnonneg : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
      + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k := by
    linarith
  have hCdtE0 : 0 ≤ C * dt * E0k :=
    mul_nonneg (mul_nonneg hC (le_of_lt hdt)) hE0k
  linarith [hmulti, hr, hnonneg, hCdtE0]

/-- `C₂` 的广义混合吸收：把同层项界放松为
`Hgrad k k ≤ (1+q)Hglob k`（`q≥0`，例如 `q=Δt·Cvar`），得到系数
`(C+1/Δt+C·q)Δt(...)`。 -/
theorem C2_mixed_absorption_gen {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    {C E0k q : ℝ} {etaSq : ℕ → ℝ}
    (hdt : 0 < dt) (hC : 0 ≤ C) (hq : 0 ≤ q) (hE0k : 0 ≤ E0k)
    (hHk : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hHk1 : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hHg1 : Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hHg0 : Hgrad dx co nc Tex T Caex Ca Wex W k k
      ≤ (1 + q) * Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hB1 : Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hB0 : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k k) :
    dt * (C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
              (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k))
      ≤ (C + 1 / dt + C * q) * dt
          * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k) := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have hsum : Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      + Hgrad dx co nc Tex T Caex Ca Wex W k k
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + (1 + q) * Hglob p dx co nc Tex T Caex Ca Wex W k := by
    linarith
  have hstep1 := mul_le_mul_of_nonneg_left hsum hC
  have hstep2 : (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
        (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
      - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
        (T := T) (Ca := Ca) k k)
      ≤ (1 / dt) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hstep := add_le_add hstep1 hstep2
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hdt)
  have hEqL : dt * (C * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + (1 + q) * Hglob p dx co nc Tex T Caex Ca Wex W k)
        + (1 / dt) * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
      = C * dt * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k)
        + C * q * dt * Hglob p dx co nc Tex T Caex Ca Wex W k
        + Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
    field_simp [hdtne]
    ring
  rw [hEqL] at hmul
  have hgoal : (C + 1 / dt + C * q) * dt
      * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k)
      = C * dt * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k)
        + C * q * dt * Hglob p dx co nc Tex T Caex Ca Wex W k
        + Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + C * q * dt * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
        + Hglob p dx co nc Tex T Caex Ca Wex W k
        + (C * dt + 1 + C * q * dt) * E0k := by
    field_simp [hdtne]
    ring
  rw [hgoal]
  have hx1 : 0 ≤ C * q * dt * Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hq) (le_of_lt hdt)) hHk1
  have hCdt : 0 ≤ C * dt := mul_nonneg hC (le_of_lt hdt)
  have hCqdt : 0 ≤ C * q * dt := mul_nonneg (mul_nonneg hC hq) (le_of_lt hdt)
  have hx3 : 0 ≤ (C * dt + 1 + C * q * dt) * E0k :=
    mul_nonneg (by linarith) hE0k
  linarith [hmul, hx1, hx3, hHk]

/-- 系数时间变化界（`hvar`）⇒ 同层系数/同层误差的 `Hgrad` 可由相邻 `Hglob` 控制：
`Hgrad (j+1) (j+1) ≤ (1+dt·Cvar)·Hglob (j+1)`。 -/
theorem Hgrad_succ_self_le_of_hvar {M N : ℕ} {p : Params} {dx dt Cvar : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {j : ℕ}
    (hdt : 0 ≤ dt) (hCvar : 0 ≤ Cvar)
    (hvar : |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
      ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
    (hH : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
    (hBnd : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) (j + 1) (j + 1)) :
    Hgrad dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)
      ≤ (1 + dt * Cvar) * Hglob p dx co nc Tex T Caex Ca Wex W (j + 1) := by
  have hle : Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)
      ≤ (1 + dt * Cvar) * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
    have h1 := (abs_le.mp hvar).1
    nlinarith [h1, hH, hdt, hCvar]
  have hB := Hbdy_eq (M := M) (N := N) (p := p) (dx := dx) (co := co) (nc := nc)
    (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
    (k := j + 1) (m := j + 1)
  rw [hB] at hle
  rw [Hglob_succ j]
  linarith

/-- `C₂` 的 `hvar` 驱动吸收：`k=0` 时由 `Hglob 0=Hbdy 0 0` 得同层界，
`k≥1` 时用 `Hgrad_succ_self_le_of_hvar` 得 `Hgrad k k≤(1+Δt·Cvar)Hglob k`。 -/
theorem C2_variable_absorption {M N : ℕ} {p : Params} {dx dt Cvar : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k l : ℕ}
    {C E0k : ℝ} {etaSq : ℕ → ℝ}
    (hdt : 0 < dt) (hC : 0 ≤ C) (hCvar : 0 ≤ Cvar) (hE0k : 0 ≤ E0k)
    (hHk : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hHk1 : 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hHg1 : Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hB1 : Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
    (hB0 : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k k)
    (hk : k ≤ l)
    (hvar : ∀ j < l, |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
      ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    dt * (C * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          + Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
              (Caex := Caex) (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k))
      ≤ (C + 1 / dt + C * (dt * Cvar)) * dt
          * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k + E0k) := by
  have hHg0 : Hgrad dx co nc Tex T Caex Ca Wex W k k
      ≤ (1 + dt * Cvar) * Hglob p dx co nc Tex T Caex Ca Wex W k := by
    by_cases hk0 : k = 0
    · subst k
      have hHk' := hHk
      rw [Hglob_zero, Hbdy_eq] at hHk'
      rw [Hglob_zero, Hbdy_eq]
      have hr : 0 ≤ dt * Cvar := mul_nonneg (le_of_lt hdt) hCvar
      have hprod : 0 ≤ (dt * Cvar)
          * (Hgrad dx co nc Tex T Caex Ca Wex W 0 0
            + Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
                (T := T) (Ca := Ca) 0 0) := mul_nonneg hr hHk'
      nlinarith [hB0, hprod]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hH : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1) := by
        rw [← Hglob_succ j]
        exact hHk
      have hv := hvar j (by omega)
      exact Hgrad_succ_self_le_of_hvar (j := j) (le_of_lt hdt) hCvar hv hH hB0
  exact C2_mixed_absorption_gen (etaSq := etaSq) (q := dt * Cvar) hdt hC
    (mul_nonneg (le_of_lt hdt) hCvar) hE0k hHk hHk1 hHg1 hHg0 hB1 hB0

/-- `Hgrad k(k+1) ≤ Hglob(k+1)`（只需 `Bnd k(k+1) ≥ 0`）。 -/
theorem Hgrad_le_Hglob_succ {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    (hB : 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)) :
    Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
  rw [Hglob_succ k, Hbdy_eq]
  linarith

/-- `Bnd k(k+1) ≤ Hglob(k+1)`（只需 `Hgrad k(k+1) ≥ 0`）。 -/
theorem Bnd_le_Hglob_succ {M N : ℕ} {p : Params} {dx : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {k : ℕ}
    (hH : 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)) :
    Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
      (T := T) (Ca := Ca) k (k + 1)
      ≤ Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
  rw [Hglob_succ k, Hbdy_eq]
  linarith

/-- `h7` 的常数余项 `Te·c·(dx²+Δt)`。 -/
noncomputable def C7const (c Te dx dt : ℝ) : ℝ := Te * (c * (dx ^ 2 + dt))

/-- `h7` 结论中的常数余项恰为 `C7const`。 -/
theorem C7const_eq (c Te dx dt : ℝ) :
    C7const c Te dx dt = Te * (c * (dx ^ 2 + dt)) := rfl

/-- `h7` 常数余项非负（`c,Δt,Te ≥ 0`）。 -/
theorem C7const_nonneg {c Te dx dt : ℝ} (hc : 0 ≤ c) (hdt : 0 ≤ dt)
    (hTe : 0 ≤ Te) : 0 ≤ C7const c Te dx dt := by
  unfold C7const
  have hsq : 0 ≤ dx ^ 2 := sq_nonneg dx
  exact mul_nonneg hTe (mul_nonneg hc (by linarith))

/-- `h₇` 槽位的常数序列 `C7seq := fun _ => C7const c Te dx dt`。 -/
noncomputable def C7seq (c Te dx dt : ℝ) : ℕ → ℝ := fun _ => C7const c Te dx dt

/-- `h₇` 槽位界：`C7seq c Te dx dt m ≤ C7const c Te dx dt`。 -/
theorem C7_slot_bound {c Te dx dt : ℝ} {l : ℕ} :
    ∀ m ≤ l, C7seq c Te dx dt m ≤ C7const c Te dx dt := by
  intro m _
  exact le_rfl
/-- 把 `C ≤ K·H^{k+1}`（`K≥0`）转成 `hC_of_component_bounds` 的混合型：
`C ≤ (K/Δt)Δt(H^{k+1}+H^k+E0^k)`。 -/
theorem Hglob_bound_to_mixed {C K dt H1 H0 E0k : ℝ}
    (hdt : 0 < dt) (hK : 0 ≤ K) (hH0 : 0 ≤ H0) (hE0 : 0 ≤ E0k)
    (hC : C ≤ K * H1) :
    C ≤ (K / dt) * dt * (H1 + H0 + E0k) := by
  have hdtne : dt ≠ 0 := ne_of_gt hdt
  have hR : (K / dt) * dt * (H1 + H0 + E0k) = K * (H1 + H0 + E0k) := by
    field_simp [hdtne]
  rw [hR]
  nlinarith [hC, hK, hH0, hE0]

/-- `Hglob` 型界的直接槽位化：`C≤K·H^{k+1}`（`K≥0`）⇒
`C≤K·(H^{k+1}+H^k+E0^k)`（用于 `hC_of_named_component_bounds_hvar` 的槽位）。 -/
theorem Hglob_bound_to_slot {C K H1 H0 E0k : ℝ}
    (hK : 0 ≤ K) (hH0 : 0 ≤ H0) (hE0 : 0 ≤ E0k)
    (hC : C ≤ K * H1) :
    C ≤ K * (H1 + H0 + E0k) := by
  nlinarith [hC, hK, hH0, hE0]

/-- `h₆` 的逐层常数界 `C6const`。 -/
noncomputable def C6const (eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM : ℝ) : ℝ :=
  (K1 * ST + K2 * SC + K3 * SW + K4 * SB0 + K5 * SBM)
    / (4 * epsScale6 eps dx cTm cC)

/-- `C6const ≥ 0`（`eps>0, dx>0`，常数界非负）。 -/
theorem C6const_nonneg {eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSW : 0 ≤ SW)
    (hSB0 : 0 ≤ SB0) (hSBM : 0 ≤ SBM) :
    0 ≤ C6const eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM := by
  unfold C6const
  have hDpos : 0 < 8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx := by
    have hx2 : 0 < dx ^ 2 := by positivity
    have hc : 0 ≤ cTm ^ 2 + cC ^ 2 + 1 := by nlinarith [sq_nonneg cTm, sq_nonneg cC]
    have h1 : 0 ≤ 8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hx2)) hc
    have h2 : 0 < 4 / dx := by positivity
    linarith
  have hEpos : 0 < epsScale6 eps dx cTm cC := by
    unfold epsScale6
    exact div_pos heps hDpos
  apply div_nonneg
  · nlinarith [hK1, hK2, hK3, hK4, hK5, hST, hSC, hSW, hSB0, hSBM]
  · positivity
/-- `h₆` 槽位的 `C₆` 加权序列 `dt·Σ_{k≤m} C6layer(k)`。 -/
noncomputable def C6seq {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ} (m : ℕ) : ℝ :=
  dt * (∑ k ∈ Finset.range (m + 1),
    (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
      + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
      + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
      + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
          * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
      + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
          * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)))

/-- `C6seq` 展开等式。 -/
theorem C6seq_eq {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ} (m : ℕ) :
    C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
        (Tex := Tex) (Caex := Caex) (Wex := Wex)
        (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (K5 := K5)
        (cTm := cTm) (cC := cC) m
      = dt * (∑ k ∈ Finset.range (m + 1),
        (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
          + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
          + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
          + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
              * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
          + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
              * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2))) := rfl
/-- `h₆` 槽位在 `l·Δt≤Te` 口径下的常数界 `K6 = (Te+Δt)·C6const`。 -/
noncomputable def C6K (eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM Te dt : ℝ) : ℝ :=
  (Te + dt) * C6const eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM

/-- `C6K ≥ 0`。 -/
theorem C6K_nonneg {eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM Te dt : ℝ}
    (hdx : 0 < dx) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSW : 0 ≤ SW)
    (hSB0 : 0 ≤ SB0) (hSBM : 0 ≤ SBM)
    (hTe : 0 ≤ Te) (hdt : 0 ≤ dt) :
    0 ≤ C6K eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM Te dt := by
  unfold C6K
  exact mul_nonneg (by linarith)
    (C6const_nonneg hdx heps hK1 hK2 hK3 hK4 hK5 hST hSC hSW hSB0 hSBM)
/-- `h6` 的逐层 `C₆` 常数余项整体吸收：以精确解的五个常数界
`ST,SC,SW,SB0,SBM` 表示 `C₆^k ≤ C6const`，并由 `(m+1)Δt≤Te` 得
`Δt·Σ_{k≤m} C₆^k ≤ Te·C6const`。 -/
theorem C6_weighted_const_absorption {M N m : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ}
    {ST SC SW SB0 SBM Te : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (heps : 0 < eps) (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSW : 0 ≤ SW)
    (hSB0 : 0 ≤ SB0) (hSBM : 0 ≤ SBM)
    (hslopeT : ∀ k ≤ m, slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hslopeC : ∀ k ≤ m, slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hslopeW : ∀ k ≤ m, slopeSq M dx (Wex (k + 1)) ≤ SW)
    (hb0 : ∀ k ≤ m, (muC co nc k 0) ^ 2
      * (dxDiff dx (Caex (k + 1)) 0) ^ 2 ≤ SB0)
    (hbM : ∀ k ≤ m, (muC co nc k M) ^ 2
      * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2 ≤ SBM) :
    dt * (∑ k ∈ Finset.range (m + 1),
        (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
          + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
          + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
          + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
              * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
          + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
              * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2)))
      ≤ Te * ((K1 * ST + K2 * SC + K3 * SW + K4 * SB0 + K5 * SBM)
          / (4 * epsScale6 eps dx cTm cC)) := by
  have hDpos : 0 < 8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) + 4 / dx := by
    have hx2 : 0 < dx ^ 2 := by positivity
    have hc : 0 ≤ cTm ^ 2 + cC ^ 2 + 1 := by nlinarith [sq_nonneg cTm, sq_nonneg cC]
    have h1 : 0 ≤ 8 / dx ^ 2 * (cTm ^ 2 + cC ^ 2 + 1) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hx2)) hc
    have h2 : 0 < 4 / dx := by positivity
    linarith
  have hEpos : 0 < epsScale6 eps dx cTm cC := by
    unfold epsScale6
    exact div_pos heps hDpos
  have h4pos : 0 < 4 * epsScale6 eps dx cTm cC := by positivity
  have hKconst : 0 ≤ (K1 * ST + K2 * SC + K3 * SW + K4 * SB0 + K5 * SBM)
      / (4 * epsScale6 eps dx cTm cC) :=
    div_nonneg (by nlinarith [hK1, hK2, hK3, hK4, hK5, hST, hSC, hSW, hSB0, hSBM])
      (le_of_lt h4pos)
  have hlayer : ∀ k ≤ m,
      (K1 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Tex (k + 1))
        + K2 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Caex (k + 1))
        + K3 / (4 * epsScale6 eps dx cTm cC) * slopeSq M dx (Wex (k + 1))
        + K4 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (Caex (k + 1)) 0) ^ 2)
        + K5 / (4 * epsScale6 eps dx cTm cC) * ((muC co nc k M) ^ 2
            * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2))
      ≤ (K1 * ST + K2 * SC + K3 * SW + K4 * SB0 + K5 * SBM)
          / (4 * epsScale6 eps dx cTm cC) := by
    intro k hk
    have h1 := mul_le_mul_of_nonneg_left (hslopeT k hk)
      (div_nonneg hK1 (le_of_lt h4pos))
    have h2 := mul_le_mul_of_nonneg_left (hslopeC k hk)
      (div_nonneg hK2 (le_of_lt h4pos))
    have h3 := mul_le_mul_of_nonneg_left (hslopeW k hk)
      (div_nonneg hK3 (le_of_lt h4pos))
    have h4 := mul_le_mul_of_nonneg_left (hb0 k hk)
      (div_nonneg hK4 (le_of_lt h4pos))
    have h5 := mul_le_mul_of_nonneg_left (hbM k hk)
      (div_nonneg hK5 (le_of_lt h4pos))
    have hEne : epsScale6 eps dx cTm cC ≠ 0 := ne_of_gt hEpos
    have hEq : (K1 * ST + K2 * SC + K3 * SW + K4 * SB0 + K5 * SBM)
        / (4 * epsScale6 eps dx cTm cC)
        = K1 * ST / (4 * epsScale6 eps dx cTm cC)
          + K2 * SC / (4 * epsScale6 eps dx cTm cC)
          + K3 * SW / (4 * epsScale6 eps dx cTm cC)
          + K4 * SB0 / (4 * epsScale6 eps dx cTm cC)
          + K5 * SBM / (4 * epsScale6 eps dx cTm cC) := by
      field_simp [hEne]
      try ring
    have e1 : K1 / (4 * epsScale6 eps dx cTm cC) * ST
        = K1 * ST / (4 * epsScale6 eps dx cTm cC) := by ring
    have e2 : K2 / (4 * epsScale6 eps dx cTm cC) * SC
        = K2 * SC / (4 * epsScale6 eps dx cTm cC) := by ring
    have e3 : K3 / (4 * epsScale6 eps dx cTm cC) * SW
        = K3 * SW / (4 * epsScale6 eps dx cTm cC) := by ring
    have e4 : K4 / (4 * epsScale6 eps dx cTm cC) * SB0
        = K4 * SB0 / (4 * epsScale6 eps dx cTm cC) := by ring
    have e5 : K5 / (4 * epsScale6 eps dx cTm cC) * SBM
        = K5 * SBM / (4 * epsScale6 eps dx cTm cC) := by ring
    rw [hEq, ← e1, ← e2, ← e3, ← e4, ← e5]
    nlinarith [h1, h2, h3, h4, h5]
  exact weighted_sum_le_const hdt hTe hlayer hKconst


/-- `h₆` 槽位的命名序列/常数界：`C6seq m ≤ Te·C6const`。 -/
theorem C6_slot_bound {M N m : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ}
    {ST SC SW SB0 SBM Te : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (heps : 0 < eps)
    (hTe : ((m : ℝ) + 1) * dt ≤ Te)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSW : 0 ≤ SW)
    (hSB0 : 0 ≤ SB0) (hSBM : 0 ≤ SBM)
    (hslopeT : ∀ k ≤ m, slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hslopeC : ∀ k ≤ m, slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hslopeW : ∀ k ≤ m, slopeSq M dx (Wex (k + 1)) ≤ SW)
    (hb0 : ∀ k ≤ m, (muC co nc k 0) ^ 2
      * (dxDiff dx (Caex (k + 1)) 0) ^ 2 ≤ SB0)
    (hbM : ∀ k ≤ m, (muC co nc k M) ^ 2
      * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2 ≤ SBM) :
    C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
        (Tex := Tex) (Caex := Caex) (Wex := Wex)
        (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (K5 := K5)
        (cTm := cTm) (cC := cC) m
      ≤ Te * C6const eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM := by
  simpa [C6seq, C6const] using
    C6_weighted_const_absorption (p := p) (Rf := Rf) (T := T) (Ca := Ca) (W := W) hdx hdt heps hTe hK1 hK2 hK3 hK4 hK5
      hcTm hcC hST hSC hSW hSB0 hSBM hslopeT hslopeC hslopeW hb0 hbM
/-- `h₆` 槽位界（`hTe : l·Δt≤Te` 版本，对所有 `m≤l`）：
`C6seq m ≤ (Te+Δt)·C6const`。 -/
theorem C6_slot_bound_l {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ}
    {ST SC SW SB0 SBM Te : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (heps : 0 < eps) (hTe : (l : ℝ) * dt ≤ Te)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSW : 0 ≤ SW)
    (hSB0 : 0 ≤ SB0) (hSBM : 0 ≤ SBM)
    (hslopeT : ∀ k ≤ l, slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hslopeC : ∀ k ≤ l, slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hslopeW : ∀ k ≤ l, slopeSq M dx (Wex (k + 1)) ≤ SW)
    (hb0 : ∀ k ≤ l, (muC co nc k 0) ^ 2
      * (dxDiff dx (Caex (k + 1)) 0) ^ 2 ≤ SB0)
    (hbM : ∀ k ≤ l, (muC co nc k M) ^ 2
      * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2 ≤ SBM) :
    ∀ m ≤ l,
      C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
          (Tex := Tex) (Caex := Caex) (Wex := Wex)
          (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (K5 := K5)
          (cTm := cTm) (cC := cC) m
        ≤ (Te + dt) * C6const eps dx cTm cC K1 K2 K3 K4 K5 ST SC SW SB0 SBM := by
  intro m hm
  have hTe_m : ((m : ℝ) + 1) * dt ≤ Te + dt := by
    have hml : (m : ℝ) ≤ l := by exact_mod_cast hm
    nlinarith [hTe, hdt, hml]
  exact C6_slot_bound (p := p) (Rf := Rf) (T := T) (Ca := Ca) (W := W)
    hdx hdt heps hTe_m hK1 hK2 hK3 hK4 hK5 hcTm hcC hST hSC hSW hSB0 hSBM
    (fun k hk => hslopeT k (le_trans hk hm))
    (fun k hk => hslopeC k (le_trans hk hm))
    (fun k hk => hslopeW k (le_trans hk hm))
    (fun k hk => hb0 k (le_trans hk hm))
    (fun k hk => hbM k (le_trans hk hm))
/-- `h7` 的全局常数版：在 `l·Δt≤Te` 下取 `C7 := C7seq c (Te+Δt) dx dt`，
把 `h7_of_J7_time_sum_bound` 的逐 `m` 版本推广到所有 `m≤l`。 -/
theorem h7_of_J7_le_const_l {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps c Te : ℝ} (rT0 rTM rC0 rCM rW0 rWM : ℕ → ℝ) {T2 : ℕ → ℝ}
    (heps : 0 ≤ eps) (hdt : 0 ≤ dt) (hc : 0 ≤ c) (hTe : (l : ℝ) * dt ≤ Te)
    (hJ7 : ∀ k ≤ l,
      |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|
        ≤ c * (dx ^ 2 + dt))
    (hHnn : ∀ m ≤ l, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1))
    (hT2nn : ∀ m ≤ l, 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), T2 k)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k))
        ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k))
          + C7seq c (Te + dt) dx dt m := by
  intro m hm
  have hTe_m : ((m : ℝ) + 1) * dt ≤ Te + dt := by
    have hml : (m : ℝ) ≤ l := by exact_mod_cast hm
    nlinarith [hTe, hdt, hml]
  have h := h7_of_J7_time_sum_bound (M := M) (N := N) (p := p) (dx := dx)
    (dt := dt) (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps) (c := c) (Te := Te + dt)
    (m := m) rT0 rTM rC0 rCM rW0 rWM heps hdt hc hTe_m
    (fun k hk => hJ7 k (le_trans hk hm)) (hHnn m hm) (hT2nn m hm)
  simpa [C7seq, C7const] using h

/-- `h6` 的 `C6seq` 常数项形式：与 `h6_of_J6_le_ledger` 相同的逐层输入，
第三项直接写成 `C6seq`。 -/
theorem h6_of_J6_le_ledger_C6seq {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    (dKe dD dDw dDn dDwn : ℕ → ℕ → ℝ) (dtEtaSq : ℕ → ℝ)
    {eps K1 K2 K3 K4 K5 cTm cC : ℝ} {T2 : ℕ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hM : 1 ≤ M) (heps : 0 < eps)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5)
    (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hEta : ∀ k, 0 ≤ 2 / Rf ^ 2 * dtEtaSq k)
    (hdKe : ∀ k, ∀ j ∈ Finset.range M, (dKe k j) ^ 2 ≤ K1)
    (hdD : ∀ k, ∀ j ∈ Finset.range M, (dD k j) ^ 2 ≤ K2)
    (hdDw : ∀ k, ∀ j ∈ Finset.range M, (dDw k j) ^ 2 ≤ K3)
    (hdD0 : ∀ k, (dDn k 0 - dD k 0) ^ 2 ≤ K4)
    (hdDM : ∀ k, (dDn k M - dD k (M - 1)) ^ 2 ≤ K5)
    (hT2nn : ∀ m ≤ l, 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), T2 k))
    (hHnn : ∀ m ≤ l, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          J6 p dx dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex)
              (Caex := Caex) (Wex := Wex) k (dKe k) (dD k) (dDw k)
              (dDn k) (dDwn k))
        ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1),
              Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
                (fun i => dtDiff dt (sub2 Caex Ca) i)
                (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
            + (∑ k ∈ Finset.range (m + 1), T2 k)))
          + eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
              (Tex := Tex) (Caex := Caex) (Wex := Wex)
              (eps := eps) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4)
              (K5 := K5) (cTm := cTm) (cC := cC) m := by
  simpa [C6seq] using h6_of_J6_le_ledger dKe dD dDw dDn dDwn dtEtaSq
    hdx hdt hM heps hK1 hK2 hK3 hK4 hK5 hcTm hcC hmuT hmu hEta
    hdKe hdD hdDw hdD0 hdDM hT2nn hHnn
/-- `h7` 的 `C7seq c Te dx dt` 版（用更强的 `(l+1)Δt≤Te`，使所有 `m≤l` 上
`(m+1)Δt≤Te`，从而 `C7` 正好为全槽位 `hC` 使用的 `C7seq c Te dx dt`）。 -/
theorem h7_of_J7_le_const_l_te {M N l : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ}
    {eps c Te : ℝ} (rT0 rTM rC0 rCM rW0 rWM : ℕ → ℝ) {T2 : ℕ → ℝ}
    (heps : 0 ≤ eps) (hdt : 0 ≤ dt) (hc : 0 ≤ c)
    (hTe : ((l : ℝ) + 1) * dt ≤ Te)
    (hJ7 : ∀ k ≤ l,
      |J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k)|
        ≤ c * (dx ^ 2 + dt))
    (hHnn : ∀ m ≤ l, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W (m + 1))
    (hT2nn : ∀ m ≤ l, 0 ≤ dt * (∑ k ∈ Finset.range (m + 1), T2 k)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          J7 dt M co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex)
            (Wex := Wex) k (rT0 k) (rTM k) (rC0 k) (rCM k) (rW0 k) (rWM k))
        ≤ 2 * eps * Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k))
          + C7seq c Te dx dt m := by
  intro m hm
  have hTe_m : ((m : ℝ) + 1) * dt ≤ Te := by
    have hml : (m : ℝ) ≤ l := by exact_mod_cast hm
    nlinarith [hTe, hdt, hml]
  have h := h7_of_J7_time_sum_bound (M := M) (N := N) (p := p) (dx := dx)
    (dt := dt) (Rf := Rf) (co := co) (nc := nc) (T := T) (Ca := Ca) (W := W)
    (Tex := Tex) (Caex := Caex) (Wex := Wex) (eps := eps) (c := c) (Te := Te)
    (m := m) rT0 rTM rC0 rCM rW0 rWM heps hdt hc hTe_m
    (fun k hk => hJ7 k (le_trans hk hm)) (hHnn m hm) (hT2nn m hm)
  simpa [C7seq, C7const] using h
end FVMNew
