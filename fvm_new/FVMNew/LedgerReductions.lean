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

end FVMNew
