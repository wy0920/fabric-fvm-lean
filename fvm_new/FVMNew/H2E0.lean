import FVMNew.H2Absorb

/-!
# Stage D2d：四个分量的 H2 ⟹ 对 `E0` / `Tdiss` 的逐层 H2（含 `max{1, R_f²/2}`）

`E0 M dx e ξ ζ η = l2sq e + l2sq ξ + l2sq ζ + η`；
`Tdiss M dx δe δξ δζ δη R_f = l2sq δe + l2sq δξ + l2sq δζ + (2/R_f²)δη`。

三个宏观分量用 `h2_l2sq`（参数 `ε`），径向 `η` 用 H2（参数 `ε̃ := ε·(2/R_f²)`）：

`E0^m ≤ εΔt Σ Tdiss + Δt/(2ε)·max{1, R_f²/2}·Σ(E0^{k+1}+E0^k)`。

这是 `h2Absorb_of_h2` 的前提（`Kmax := max{1, R_f²/2}`、`ε := c₀/(16 C_end)`）。
-/

noncomputable section

open FVM

namespace FVMNew

set_option maxHeartbeats 1200000 in
/-- **D2d**。 -/
theorem h2_E0 {M : ℕ} {dx dt eps epsEta Rf : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (heps : 0 < eps) (hepsEta : 0 < epsEta)
    (hrel : epsEta = eps * (2 / Rf ^ 2))
    {e xi ze : ℕ → Grid} (he0 : e 0 = fun _ => 0) (hxi0 : xi 0 = fun _ => 0)
    (hze0 : ze 0 = fun _ => 0)
    {etaSq dEtaSq : ℕ → ℝ}
    (hEta_nn : ∀ k, 0 ≤ etaSq k)
    (heta : ∀ m, etaSq m ≤ epsEta * dt * (∑ k ∈ Finset.range m, dEtaSq k)
        + dt / (2 * epsEta) * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k)))
    {m : ℕ} :
    E0 M dx (e m) (xi m) (ze m) (etaSq m)
      ≤ eps * dt * (∑ k ∈ Finset.range m, Tdiss M dx
            (fun j => (e (k + 1) j - e k j) / dt)
            (fun j => (xi (k + 1) j - xi k j) / dt)
            (fun j => (ze (k + 1) j - ze k j) / dt) (dEtaSq k) Rf)
        + dt / (2 * eps) * (max 1 (Rf ^ 2 / 2))
            * (∑ k ∈ Finset.range m,
                (E0 M dx (e (k + 1)) (xi (k + 1)) (ze (k + 1)) (etaSq (k + 1))
                  + E0 M dx (e k) (xi k) (ze k) (etaSq k))) := by
  have h1 := h2_l2sq (M := M) (dx := dx) (dt := dt) (eps := eps) hdx hdt heps he0 (m := m)
  have h2 := h2_l2sq (M := M) (dx := dx) (dt := dt) (eps := eps) hdx hdt heps hxi0 (m := m)
  have h3 := h2_l2sq (M := M) (dx := dx) (dt := dt) (eps := eps) hdx hdt heps hze0 (m := m)
  have h4 := heta m
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  have hEtaT : epsEta * dt * (∑ k ∈ Finset.range m, dEtaSq k)
      = eps * dt * (∑ k ∈ Finset.range m, (2 / Rf ^ 2) * dEtaSq k) := by
    rw [hrel, ← Finset.mul_sum]
    ring
  have hEtaS : dt / (2 * epsEta) * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k))
      = (Rf ^ 2 / 2) * (dt / (2 * eps)) * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k)) := by
    rw [hrel]
    have hRf2 : Rf ^ 2 ≠ 0 := by
      intro h0
      rw [h0] at hrel
      simp at hrel
      rw [hrel] at hepsEta
      linarith
    field_simp
  have hTsum : (∑ k ∈ Finset.range m, Tdiss M dx
        (fun j => (e (k + 1) j - e k j) / dt)
        (fun j => (xi (k + 1) j - xi k j) / dt)
        (fun j => (ze (k + 1) j - ze k j) / dt) (dEtaSq k) Rf)
      = (∑ k ∈ Finset.range m, l2sq M dx (fun j => (e (k + 1) j - e k j) / dt))
        + (∑ k ∈ Finset.range m, l2sq M dx (fun j => (xi (k + 1) j - xi k j) / dt))
        + (∑ k ∈ Finset.range m, l2sq M dx (fun j => (ze (k + 1) j - ze k j) / dt))
        + (∑ k ∈ Finset.range m, (2 / Rf ^ 2) * dEtaSq k) := by
    unfold Tdiss
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hEsum : (∑ k ∈ Finset.range m,
        (E0 M dx (e (k + 1)) (xi (k + 1)) (ze (k + 1)) (etaSq (k + 1))
          + E0 M dx (e k) (xi k) (ze k) (etaSq k)))
      = ((∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k)))
          + (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k))))
        + ((∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k)))
          + (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k))) := by
    unfold E0
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hTsum, hEsum]
  rw [hEtaT, hEtaS] at hsum
  -- 非负性
  have hl2sq_nn : ∀ v : Grid, 0 ≤ l2sq M dx v := by
    intro v
    unfold l2sq
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j)) (sq_nonneg _)
  have se_nn : 0 ≤ ∑ k ∈ Finset.range m, l2sq M dx (fun j => (e (k + 1) j - e k j) / dt) :=
    Finset.sum_nonneg (fun k _ => hl2sq_nn _)
  have sxi_nn : 0 ≤ ∑ k ∈ Finset.range m, l2sq M dx (fun j => (xi (k + 1) j - xi k j) / dt) :=
    Finset.sum_nonneg (fun k _ => hl2sq_nn _)
  have sze_nn : 0 ≤ ∑ k ∈ Finset.range m, l2sq M dx (fun j => (ze (k + 1) j - ze k j) / dt) :=
    Finset.sum_nonneg (fun k _ => hl2sq_nn _)
  have sEe_nn : 0 ≤ ∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k)) :=
    Finset.sum_nonneg (fun k _ => by have := hl2sq_nn (e (k + 1)); have := hl2sq_nn (e k); linarith)
  have sExi_nn : 0 ≤ ∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k)) :=
    Finset.sum_nonneg (fun k _ => by have := hl2sq_nn (xi (k + 1)); have := hl2sq_nn (xi k); linarith)
  have sEze_nn : 0 ≤ ∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k)) :=
    Finset.sum_nonneg (fun k _ => by have := hl2sq_nn (ze (k + 1)); have := hl2sq_nn (ze k); linarith)
  have seta_nn : 0 ≤ ∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k) :=
    Finset.sum_nonneg (fun k _ => by have := hEta_nn (k + 1); have := hEta_nn k; linarith)
  have hmax1 : (1 : ℝ) ≤ max 1 (Rf ^ 2 / 2) := le_max_left _ _
  have hmax2 : Rf ^ 2 / 2 ≤ max 1 (Rf ^ 2 / 2) := le_max_right _ _
  have hc : 0 ≤ dt / (2 * eps) := by positivity
  -- 四项分别放大到 `dt/(2ε)·max·(相应分量)`
  have st1 : dt / (2 * eps) * (∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k)))
      ≤ dt / (2 * eps) * max 1 (Rf ^ 2 / 2)
          * (∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k))) := by
    have hle : (∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k)))
        ≤ max 1 (Rf ^ 2 / 2) * (∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k))) := by
      have := mul_le_mul_of_nonneg_right hmax1 sEe_nn
      linarith [this]
    nlinarith [mul_le_mul_of_nonneg_left hle hc]
  have st2 : dt / (2 * eps) * (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k)))
      ≤ dt / (2 * eps) * max 1 (Rf ^ 2 / 2)
          * (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k))) := by
    have hle : (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k)))
        ≤ max 1 (Rf ^ 2 / 2) * (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k))) := by
      have := mul_le_mul_of_nonneg_right hmax1 sExi_nn
      linarith [this]
    nlinarith [mul_le_mul_of_nonneg_left hle hc]
  have st3 : dt / (2 * eps) * (∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k)))
      ≤ dt / (2 * eps) * max 1 (Rf ^ 2 / 2)
          * (∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k))) := by
    have hle : (∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k)))
        ≤ max 1 (Rf ^ 2 / 2) * (∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k))) := by
      have := mul_le_mul_of_nonneg_right hmax1 sEze_nn
      linarith [this]
    nlinarith [mul_le_mul_of_nonneg_left hle hc]
  have st4 : (Rf ^ 2 / 2) * (dt / (2 * eps))
        * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k))
      ≤ dt / (2 * eps) * max 1 (Rf ^ 2 / 2)
          * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k)) := by
    have hle : (Rf ^ 2 / 2) * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k))
        ≤ max 1 (Rf ^ 2 / 2) * (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k)) := by
      have := mul_le_mul_of_nonneg_right hmax2 seta_nn
      linarith [this]
    have := mul_le_mul_of_nonneg_left hle hc
    nlinarith [this]
  -- 目标右端的第二组项等于四个放大量之和
  have hfinal : (∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k)))
        + (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k)))
        + (∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k)))
        + (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k))
      = ((∑ k ∈ Finset.range m, (l2sq M dx (e (k + 1)) + l2sq M dx (e k)))
          + (∑ k ∈ Finset.range m, (l2sq M dx (xi (k + 1)) + l2sq M dx (xi k))))
        + ((∑ k ∈ Finset.range m, (l2sq M dx (ze (k + 1)) + l2sq M dx (ze k)))
          + (∑ k ∈ Finset.range m, (etaSq (k + 1) + etaSq k))) := by ring
  unfold E0
  nlinarith [hsum, st1, st2, st3, st4, hfinal]

end FVMNew
