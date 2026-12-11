import FVMNew.Flux

/-!
# Module D.3：`φ` 的前向递推与正性（第一部分）

由 D.2 得前向递推
`φ_{m+1} = φ_m + c_m·Σ_{l≤m} w_{r,l} φ_l`，`c_m := 1/(d_fΔt(m+1/2)) > 0`。
* `phi_nonpos_of_nonpos`：若 `φ_0 ≤ 0` 则一切 `φ_m ≤ 0`（强归纳）；
* `phi_0_pos`：故 `φ_0 > 0`（否则与 `φ_{M_r}=1` 矛盾）。

严格递推 `0 < φ_0 < … < φ_{M_r−1} < 1` 见 `Monotone2.lean`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 前向递推系数 `c_m = 1/(d_fΔt(m+1/2))`。 -/
def cR (df dt : ℝ) (m : ℕ) : ℝ := 1 / (df * dt * ((m : ℝ) + 1 / 2))

theorem cR_pos {df dt : ℝ} (hdf : 0 < df) (hdt : 0 < dt) (m : ℕ) : 0 < cR df dt m := by
  unfold cR
  have h : (0 : ℝ) < df * dt * ((m : ℝ) + 1 / 2) := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2 : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
    positivity
  exact one_div_pos.mpr h

/-- **前向递推**：`φ_{m+1} = φ_m + c_m (Σ_{l≤m} w_{r,l}φ_l)`。 -/
theorem phi_recursion {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hdr : 0 < dr) (hdf : 0 < df) (hdt : 0 < dt)
    (hflux : ∀ m, m ≤ Mr - 1 →
      Fflux df dt dr phi m = dr * (∑ l ∈ Finset.range (m + 1), radW Mr dr l * phi l))
    {m : ℕ} (hm : m ≤ Mr - 1) :
    phi (m + 1) = phi m
      + cR df dt m * (dr * (∑ l ∈ Finset.range (m + 1), radW Mr dr l * phi l)) := by
  have h := hflux m hm
  unfold Fflux at h
  have hne : df * dt * ((m : ℝ) + 1 / 2) ≠ 0 := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2 : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
    have : 0 < df * dt * ((m : ℝ) + 1 / 2) := by positivity
    exact ne_of_gt this
  have hdr0 : dr ≠ 0 := ne_of_gt hdr
  unfold cR
  field_simp at h ⊢
  linarith [h]

/-- **若 `φ_0 ≤ 0` 则全部 `φ_m ≤ 0`**（强归纳：递推右端和为非正）。 -/
theorem phi_nonpos_of_nonpos {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdr : 0 < dr) (hdf : 0 < df) (hdt : 0 < dt)
    (hflux : ∀ m, m ≤ Mr - 1 →
      Fflux df dt dr phi m = dr * (∑ l ∈ Finset.range (m + 1), radW Mr dr l * phi l))
    (h0 : phi 0 ≤ 0) :
    ∀ m, m ≤ Mr → phi m ≤ 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0]; exact h0
    · have hn1 : 1 ≤ n := hnpos
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hrec := phi_recursion (Mr := Mr) (df := df) (dt := dt) (dr := dr) (phi := phi)
        hdr hdf hdt hflux (m := n - 1) (by omega)
      rw [hsub] at hrec
      have hsum : (∑ l ∈ Finset.range n, radW Mr dr l * phi l) ≤ 0 := by
        apply Finset.sum_nonpos
        intro l hl
        have hl' : l < n := Finset.mem_range.mp hl
        have hlM : l < Mr := by omega
        have hw : 0 ≤ radW Mr dr l := le_of_lt (radW_pos hdr (i := l) (le_of_lt hlM))
        exact mul_nonpos_of_nonneg_of_nonpos hw (ih l hl' (by omega))
      have hc : 0 ≤ cR df dt (n - 1) := le_of_lt (cR_pos hdf hdt (n - 1))
      have hprod : cR df dt (n - 1) * (dr * (∑ l ∈ Finset.range n, radW Mr dr l * phi l)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdr) hsum)
      have hprev : phi (n - 1) ≤ 0 := ih (n - 1) (by omega) (by omega)
      rw [hrec]
      linarith [hprev, hprod]

/-- **`φ_0 > 0`**：若 `φ_0 ≤ 0` 则 `φ_{M_r} ≤ 0`，与 `φ_{M_r}=1` 矛盾。 -/
theorem phi_0_pos {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdr : 0 < dr) (hdf : 0 < df) (hdt : 0 < dt)
    (hphi : phi Mr = 1)
    (hflux : ∀ m, m ≤ Mr - 1 →
      Fflux df dt dr phi m = dr * (∑ l ∈ Finset.range (m + 1), radW Mr dr l * phi l)) :
    0 < phi 0 := by
  by_contra hcon
  have hle : phi 0 ≤ 0 := by linarith
  have hall := phi_nonpos_of_nonpos hMr hdr hdf hdt hflux hle Mr (le_refl Mr)
  rw [hphi] at hall
  linarith

end FVMNew
