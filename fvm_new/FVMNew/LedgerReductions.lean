import FVMNew.JInst
import FVMNew.EnergyTelescope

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

end FVMNew
