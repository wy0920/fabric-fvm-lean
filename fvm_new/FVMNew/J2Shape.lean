import FVMNew.J2Bound
import FVMNew.J2Merge

/-!
# `J_2` 的 `j2_telescope` 形状

`J_2 ≤ -(1/dt)(Hbdy_{k+1} - Hbdy_k) + ε·T₁ + C·(Hbdy_{k+1} + Hbdy_k)`。
-/

noncomputable section

open FVM

namespace FVMNew

set_option maxHeartbeats 3000000 in
/-- **`J_2` 的 `j2_telescope` 形状**。 -/
theorem J2_le_j2shape {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {eps cT cC AmaxT AmaxC K1 K2 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hAT : 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
    (hAC : 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
    (hAW : 0 ≤ ∑ j ∈ Finset.range M,
        co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
    (hbT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : 0 ≤ muC co nc k M / (2 * RdM p))
    (heps : 0 < eps) (hcT : 0 < cT) (hcC : 0 < cC)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC)
    (hD1 : (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (hD2 : (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2)
    (hwT : ∀ j ∈ Finset.range M,
      cT ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ j ∈ Finset.range M,
      cC ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hgT : 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgC : 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgW : 0 ≤ gradW dx co Wex W k (k + 1))
    (hHk : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k k) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      ≤ - (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k)
        + eps * (dx * ((∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
            + (∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
          + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
            + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
            + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
                / (4 * eps * cC * dx)))
          * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
              + Hbdy p dx co nc Tex T Caex Ca Wex W k k) := by
  have hexp := J2_le_expanded (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (AmaxT := AmaxT) (AmaxC := AmaxC) (K1 := K1) (K2 := K2) (eps := eps)
    hdx hdt hM hAT hAC hAW hbT0 hbTM hbC0 hbCM heps hAmaxT hAmaxC hK1 hK2 hA hB hD1 hD2
  have hHb : Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W k k
      = (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k (k + 1)
          - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k k) := by
    rw [Hbdy_eq (p := p) (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex)
      (Ca := Ca) (Wex := Wex) (W := W), Hbdy_eq (p := p) (co := co) (nc := nc)
      (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)]
    ring
  rw [hHb]
  have gT := gradT_ge (M := M) (dx := dx) hdx.le (co := co) (nc := nc)
    (Tex := Tex) (T := T) (k := k) (m := k + 1) (cγ := cT) hwT
  have gC := gradC_ge (M := M) (dx := dx) hdx.le (co := co) (nc := nc)
    (Caex := Caex) (Ca := Ca) (k := k) (m := k + 1) (cγ := cC) hwC
  have g2T : gradT dx co nc Tex T k (k + 1)
      ≤ 2 * Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    unfold Hgrad
    linarith [hgC, hgW]
  have g2C : gradC dx co nc Caex Ca k (k + 1)
      ≤ 2 * Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    unfold Hgrad
    linarith [hgT, hgW]
  have hle : Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) :=
    Hgrad_le_Hbdy hbT0 hbTM hbC0 hbCM
  have b1 : (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2
      ≤ ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2 :=
    dxDiff_zero_sq_le_sum (by omega) _
  have b2 : (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2
      ≤ ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2 :=
    dxDiff_last_sq_le_sum (by omega) _
  have sT : dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      ≤ gradT dx co nc Tex T k (k + 1) / cT := by
    rw [le_div_iff₀ hcT]
    nlinarith [gT]
  have sC : dx * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ gradC dx co nc Caex Ca k (k + 1) / cC := by
    rw [le_div_iff₀ hcC]
    nlinarith [gC]
  have sC' : (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ gradC dx co nc Caex Ca k (k + 1) / (cC * dx) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < cC * dx)]
    have h2 := mul_le_mul_of_nonneg_left sC hcC.le
    rw [mul_div_cancel₀ _ hcC.ne'] at h2
    nlinarith [h2]
  have sq0 := mul_le_mul_of_nonneg_left b1 (sq_nonneg (muC co nc k 0))
  have sqM := mul_le_mul_of_nonneg_left b2 (sq_nonneg (muC co nc k M))
  have hK1' : (muC co nc k 0) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2
      ≤ (muC co nc k 0) ^ 2
        * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2) := sq0
  have hK2' : (muC co nc k M) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2
      ≤ (muC co nc k M) ^ 2
        * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2) := sqM
  have hKsum : K1 * ((muC co nc k 0) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 * ((muC co nc k M) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)
      ≤ (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by
    nlinarith [hK1', hK2', hK1, hK2, sq_nonneg (muC co nc k 0), sq_nonneg (muC co nc k M)]
  -- C 的非负性
  have hC0 : 0 ≤ 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT)) := by positivity
  have hC1 : 0 ≤ 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC)) := by positivity
  have hKs0 : 0 ≤ 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
      / (4 * eps * cC * dx)) := by
    have : 0 ≤ (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2) := by
      nlinarith [sq_nonneg (muC co nc k 0), sq_nonneg (muC co nc k M)]
    positivity
  have hC : 0 ≤ 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
      + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
      + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
          / (4 * eps * cC * dx)) := by linarith
  -- Amax 项
  have hW1 : AmaxT ^ 2 * 1 ^ 2 / (4 * eps)
        * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      ≤ 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
          * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    have hA' : 0 ≤ AmaxT ^ 2 * 1 ^ 2 / (4 * eps) := by positivity
    calc AmaxT ^ 2 * 1 ^ 2 / (4 * eps)
          * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
        ≤ AmaxT ^ 2 * 1 ^ 2 / (4 * eps)
            * (gradT dx co nc Tex T k (k + 1) / cT) :=
          mul_le_mul_of_nonneg_left sT hA'
      _ = (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT)) * gradT dx co nc Tex T k (k + 1) := by
          field_simp
      _ ≤ (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
            * (2 * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [g2T, hle]
      _ = 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
            * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by ring
  have hW2 : AmaxC ^ 2 * 1 ^ 2 / (4 * eps)
        * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      ≤ 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
          * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    have hA' : 0 ≤ AmaxC ^ 2 * 1 ^ 2 / (4 * eps) := by positivity
    calc AmaxC ^ 2 * 1 ^ 2 / (4 * eps)
          * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)
        ≤ AmaxC ^ 2 * 1 ^ 2 / (4 * eps)
            * (gradC dx co nc Caex Ca k (k + 1) / cC) :=
          mul_le_mul_of_nonneg_left sC hA'
      _ = (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC)) * gradC dx co nc Caex Ca k (k + 1) := by
          field_simp
      _ ≤ (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
            * (2 * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [g2C, hle]
      _ = 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
            * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by ring
  -- K 项
  have hKterm : K1 / (4 * eps) * ((muC co nc k 0) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)
      ≤ (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2) / (4 * eps)
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by
    have ht := mul_le_mul_of_nonneg_left hKsum (by positivity : (0 : ℝ) ≤ 1 / (4 * eps))
    have e1 : (1 / (4 * eps)) * (K1 * ((muC co nc k 0) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
          + K2 * ((muC co nc k M) ^ 2 * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2))
        = K1 / (4 * eps) * ((muC co nc k 0) ^ 2
              * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
          + K2 / (4 * eps) * ((muC co nc k M) ^ 2
              * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2) := by ring
    have e2 : (1 / (4 * eps)) * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        = (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2) / (4 * eps)
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2) := by ring
    rw [e1, e2] at ht
    exact ht
  -- 链式：K 项 ≤ C3·Hbdy
  have hKs0' : 0 ≤ (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2) / (4 * eps) := by
    have : 0 ≤ (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2) := by
      nlinarith [sq_nonneg (muC co nc k 0), sq_nonneg (muC co nc k M)]
    positivity
  have hKmid := mul_le_mul_of_nonneg_left sC' hKs0'
  have hKdiv : gradC dx co nc Caex Ca k (k + 1) / (cC * dx)
      ≤ (2 * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)) / (cC * dx) :=
    div_le_div_of_nonneg_right (by linarith [g2C, hle]) (by positivity)
  have hKmid2 := mul_le_mul_of_nonneg_left hKdiv hKs0'
  have hKfinal : K1 / (4 * eps) * ((muC co nc k 0) ^ 2
          * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2
          * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)
      ≤ 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
          / (4 * eps * cC * dx)) * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    have e : (K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2) / (4 * eps)
          * ((2 * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)) / (cC * dx))
        = 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
            / (4 * eps * cC * dx)) * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by ring
    linarith [hKterm, hKmid, hKmid2, e]
  -- 把 C·(H_{k+1}+H_k) 用于吸收
  have hsumHb := mul_le_mul_of_nonneg_left
    (by linarith [hHk] : Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
      ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
        + Hbdy p dx co nc Tex T Caex Ca Wex W k k) hC
  -- 目标右端 = hexp 的余项 ≤ εT1 + C·(Hbdy 和)
  have hEdiff : - (1 / dt) * ((Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
          - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        + (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k (k + 1)
          - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
            (T := T) (Ca := Ca) k k))
      = - (1 / dt) * (Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hgrad dx co nc Tex T Caex Ca Wex W k k)
        - (1 / dt) * (Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k (k + 1)
            - Bnd (p := p) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
              (T := T) (Ca := Ca) k k) := by ring
  rw [hEdiff]
  -- 键：C 是 C0+C1+C3
  have hCsplit : 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
      + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
      + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
          / (4 * eps * cC * dx))
      = 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
        + (2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
          + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
              / (4 * eps * cC * dx))) := by ring
  have hWAS : AmaxT ^ 2 * 1 ^ 2 / (4 * eps)
        * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      + AmaxC ^ 2 * 1 ^ 2 / (4 * eps)
        * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2)
      + (K1 / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
          + K2 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2))
      ≤ (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
          + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
          + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
              / (4 * eps * cC * dx)))
        * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    have h1 := hW1
    have h2 := hW2
    have h3 := hKfinal
    nlinarith [h1, h2, h3]
  have hsum_eq : (dx * (eps * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps))
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      + (AmaxC ^ 2 * 1 ^ 2 / (4 * eps))
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
    + (eps * ((dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + K1 / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)))
    = eps * (dx * ((∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
          + (∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
        + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
      + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps)
          * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
        + AmaxC ^ 2 * 1 ^ 2 / (4 * eps)
          * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
      + (K1 / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)) := by ring
  have hX : (AmaxT ^ 2 * 1 ^ 2 / (4 * eps)
          * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
        + AmaxC ^ 2 * 1 ^ 2 / (4 * eps)
          * (dx * ∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
        + (K1 / (4 * eps) * ((muC co nc k 0) ^ 2
              * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
            + K2 / (4 * eps) * ((muC co nc k M) ^ 2
              * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2))
      ≤ (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
          + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
          + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
              / (4 * eps * cC * dx)))
        * Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    linarith [hW1, hW2, hKfinal]
  have hWS : (dx * (eps * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      + (AmaxT ^ 2 * 1 ^ 2 / (4 * eps))
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Tex T (k + 1)) j) ^ 2)
      + (AmaxC ^ 2 * 1 ^ 2 / (4 * eps))
          * (∑ j ∈ Finset.range M, (dxDiff dx (sub2 Caex Ca (k + 1)) j) ^ 2))
    + (eps * ((dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + K1 / (4 * eps) * ((muC co nc k 0) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) 0) ^ 2)
        + K2 / (4 * eps) * ((muC co nc k M) ^ 2
            * (dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)) ^ 2)))
      ≤ eps * (dx * ((∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
          + (∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
        + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
        + (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
            + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
            + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
                / (4 * eps * cC * dx)))
          * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
              + Hbdy p dx co nc Tex T Caex Ca Wex W k k) := by
    linarith [hsum_eq, hX, hsumHb]
  linarith [hexp, hWS]

set_option maxHeartbeats 1000000 in
/-- **`J_2` 的 `j2_telescope` 结论形式**（`H₁ := Hbdy_{k+1}`、`H₂ := Hbdy_k`、`T₂ := 0`）。 -/
theorem J2_j2telescope {M N : ℕ} {p : Params} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {eps cT cC AmaxT AmaxC K1 K2 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hAT : 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
    (hAC : 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
    (hAW : 0 ≤ ∑ j ∈ Finset.range M,
        co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
    (hbT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : 0 ≤ muC co nc k M / (2 * RdM p))
    (heps : 0 < eps) (hcT : 0 < cT) (hcC : 0 < cC)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC)
    (hD1 : (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (hD2 : (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2)
    (hwT : ∀ j ∈ Finset.range M,
      cT ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ j ∈ Finset.range M,
      cC ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hgT : 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgC : 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgW : 0 ≤ gradW dx co Wex W k (k + 1))
    (hHk : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k k) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k)
      ≤ eps * (dx * ((∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
            + (∑ j ∈ Finset.range M,
              ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
          + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2 + 0)
        + (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
            + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
            + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
                / (4 * eps * cC * dx)))
          * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
              + Hbdy p dx co nc Tex T Caex Ca Wex W k k) := by
  refine j2_telescope
    (H1 := Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1))
    (H2 := Hbdy p dx co nc Tex T Caex Ca Wex W k k)
    (T1 := dx * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2)
    (T2 := 0) (eps := eps)
    (C := 2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
      + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
      + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
          / (4 * eps * cC * dx)))
    hdt ?_
  have hs := J2_le_j2shape (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (eps := eps) (cT := cT) (cC := cC) (AmaxT := AmaxT) (AmaxC := AmaxC)
    (K1 := K1) (K2 := K2)
    hdx hdt hM hAT hAC hAW hbT0 hbTM hbC0 hbCM heps hcT hcC hAmaxT hAmaxC hK1 hK2
    hA hB hD1 hD2 hwT hwC hgT hgC hgW hHk
  have hT2 : eps * (dx * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2 + 0)
      = eps * (dx * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2) := by ring
  rw [hT2]
  exact hs

/-- **`J_2` 耗散项与 `Tseq` 的对齐**：差分平均形式
`Δx Σ avg(δ_te)² + Δx Σ avg(δ_tξ)² + (δ_tξ_0)² + (δ_tξ_M)²`
`≤ (2 + 4/Δx)·𝓣^{k+1/2}`（`AvgBound` + `sobolev_linf`）。 -/
theorem J2_T_le_Tseq {M : ℕ} {dx dt Rf : ℝ}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (dtEtaSq : ℕ → ℝ) (hdx : 0 < dx) (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    dx * ((∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
          + (∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
        + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2
      ≤ (2 + 4 / dx) *
          Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
  have hA := dx_avg_sq_le_two_l2sq (M := M) hdx (fun j => dtDiff dt (sub2 Tex T) k j)
  have hB := dx_avg_sq_le_two_l2sq (M := M) hdx (fun j => dtDiff dt (sub2 Caex Ca) k j)
  have hb0 := sobolev_linf (M := M) hdx (v := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (j := 0) (Nat.zero_le M)
  have hbM := sobolev_linf (M := M) hdx (v := fun j => dtDiff dt (sub2 Caex Ca) k j)
    (j := M) (le_refl M)
  have hze := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Wex W) k j)
  have ha := l2sq_nonneg (M := M) hdx (fun j => dtDiff dt (sub2 Tex T) k j)
  have hT : l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
        + l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
      ≤ Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k := by
    rw [Tseq_eq]
    linarith [hze, hEta]
  have hsum : dx * ((∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
      = dx * (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
        + dx * (∑ j ∈ Finset.range M,
          ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2) := by
    ring
  have htotal : dx * ((∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Tex T) k j + dtDiff dt (sub2 Tex T) k (j + 1)) / 2) ^ 2)
          + (∑ j ∈ Finset.range M,
            ((dtDiff dt (sub2 Caex Ca) k j + dtDiff dt (sub2 Caex Ca) k (j + 1)) / 2) ^ 2))
        + (dtDiff dt (sub2 Caex Ca) k 0) ^ 2 + (dtDiff dt (sub2 Caex Ca) k M) ^ 2
      ≤ 2 * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
        + 2 * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + 2 / dx * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + 2 / dx * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) := by
    rw [hsum]
    linarith [hA, hB, hb0, hbM]
  have hcoef : 2 ≤ 2 + 4 / dx := by
    have : 0 ≤ 4 / dx := by positivity
    linarith
  have h1 : 2 * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
      ≤ (2 + 4 / dx) * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j) :=
    mul_le_mul_of_nonneg_right hcoef ha
  have h2 : 2 * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + 2 / dx * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
        + 2 / dx * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
      = (2 + 4 / dx) * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j) := by ring
  have h3 : (2 + 4 / dx) * l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
        + (2 + 4 / dx) * l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)
      = (2 + 4 / dx) * (l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
          + l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j)) := by ring
  have h4 : (2 + 4 / dx) * (l2sq M dx (fun j => dtDiff dt (sub2 Tex T) k j)
          + l2sq M dx (fun j => dtDiff dt (sub2 Caex Ca) k j))
      ≤ (2 + 4 / dx) * Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  linarith [htotal, h1, h2, h3, h4]

/-- **`J_2` 的账本形状**：把 `J2_j2telescope` 的耗散项换成 `(2+4/Δx)·𝓣`，
得到 `J_2 + (1/Δt)(H^{k+1}−H^k) ≤ ε·C_T·𝓣 + C(H^{k+1}+H^k)`。 -/
theorem J2_le_ledger {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {eps cT cC AmaxT AmaxC K1 K2 : ℝ}
    (dtEtaSq : ℕ → ℝ)
    (hdx : 0 < dx) (hdt : 0 < dt) (hM : 1 ≤ M)
    (hAT : 0 ≤ ∑ j ∈ Finset.range M, co.Ke k j
        * ((muT co nc k j + muT co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Tex T) k) j) ^ 2 * dx)
    (hAC : 0 ≤ ∑ j ∈ Finset.range M, co.D_half k j
        * ((muC co nc k j + muC co nc k (j + 1)) / 2)
        * (dxDiff dx (dtDiff dt (sub2 Caex Ca) k) j) ^ 2 * dx)
    (hAW : 0 ≤ ∑ j ∈ Finset.range M,
        co.Dw k j * (dxDiff dx (dtDiff dt (sub2 Wex W) k) j) ^ 2 * dx)
    (hbT0 : 0 ≤ muT co nc k 0 / (2 * p.Rt0))
    (hbTM : 0 ≤ muT co nc k M / (2 * RtM p))
    (hbC0 : 0 ≤ muC co nc k 0 / (2 * p.Rd0))
    (hbCM : 0 ≤ muC co nc k M / (2 * RdM p))
    (heps : 0 < eps) (hcT : 0 < cT) (hcC : 0 < cC)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hA : ∀ j ∈ Finset.range M, |co.Ke k j * dxDiff dx (muT co nc k) j| ≤ AmaxT)
    (hB : ∀ j ∈ Finset.range M, |co.D_half k j * dxDiff dx (muC co nc k) j| ≤ AmaxC)
    (hD1 : (co.D_node k 0 - co.D_half k 0) ^ 2 ≤ K1)
    (hD2 : (co.D_node k M - co.D_half k (M - 1)) ^ 2 ≤ K2)
    (hwT : ∀ j ∈ Finset.range M,
      cT ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ j ∈ Finset.range M,
      cC ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hgT : 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgC : 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgW : 0 ≤ gradW dx co Wex W k (k + 1))
    (hHk : 0 ≤ Hbdy p dx co nc Tex T Caex Ca Wex W k k)
    (hEta : 0 ≤ 2 / Rf ^ 2 * dtEtaSq k) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
        + (1 / dt) * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
            - Hbdy p dx co nc Tex T Caex Ca Wex W k k)
      ≤ eps * ((2 + 4 / dx) *
            Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
              (fun i => dtDiff dt (sub2 Caex Ca) i) (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
        + (2 * (AmaxT ^ 2 * 1 ^ 2 / (4 * eps * cT))
            + 2 * (AmaxC ^ 2 * 1 ^ 2 / (4 * eps * cC))
            + 2 * ((K1 * (muC co nc k 0) ^ 2 + K2 * (muC co nc k M) ^ 2)
                / (4 * eps * cC * dx)))
          * (Hbdy p dx co nc Tex T Caex Ca Wex W k (k + 1)
              + Hbdy p dx co nc Tex T Caex Ca Wex W k k) := by
  have h := J2_j2telescope (M := M) (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    (eps := eps) (cT := cT) (cC := cC) (AmaxT := AmaxT) (AmaxC := AmaxC)
    (K1 := K1) (K2 := K2)
    hdx hdt hM hAT hAC hAW hbT0 hbTM hbC0 hbCM heps hcT hcC hAmaxT hAmaxC hK1 hK2
    hA hB hD1 hD2 hwT hwC hgT hgC hgW hHk
  have hT := J2_T_le_Tseq (M := M) (dx := dx) (dt := dt) (Rf := Rf)
    (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) (k := k)
    dtEtaSq hdx hEta
  have hmul := mul_le_mul_of_nonneg_left hT (le_of_lt heps)
  linarith [h, hmul]

end FVMNew
