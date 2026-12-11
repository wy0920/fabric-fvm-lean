import FVMNew.Monotone

/-!
# Module D.3（续）：严格递推 `0 < φ_0 < … < φ_{M_r−1} < 1`

* `phi_mono`：强归纳同时证明 `0 < φ_m` 与 `φ_m < φ_{m+1}`；
* `phi_lt_one`：由单调链与 `φ_{M_r} = 1` 得 `φ_m < 1`（`m ≤ M_r−1`）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 由强归纳假设得到 `0 < φ_l`（`1 ≤ l ≤ n`）。 -/
private theorem phi_pos_of_lt {Mr : ℕ} {df dt dr : ℝ} {phi : Grid} {n l : ℕ}
    (ih : ∀ k, k < n → k ≤ Mr - 1 → 0 < phi k ∧ phi k < phi (k + 1))
    (hl : 1 ≤ l) (hln : l ≤ n) (hlM : l ≤ Mr - 1) : 0 < phi l := by
  have h := ih (l - 1) (by omega) (by omega)
  have hsub : l - 1 + 1 = l := Nat.sub_add_cancel hl
  rw [hsub] at h
  linarith [h.1, h.2]

/-- **D.3（严格递推）**：`0 < φ_m` 且 `φ_m < φ_{m+1}`（`m ≤ M_r−1`）。 -/
theorem phi_mono {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdr : 0 < dr) (hdf : 0 < df) (hdt : 0 < dt)
    (hflux : ∀ m, m ≤ Mr - 1 →
      Fflux df dt dr phi m = dr * (∑ l ∈ Finset.range (m + 1), radW Mr dr l * phi l))
    (hpos0 : 0 < phi 0) :
    ∀ m, m ≤ Mr - 1 → 0 < phi m ∧ phi m < phi (m + 1) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0]
      refine ⟨hpos0, ?_⟩
      have hrec := phi_recursion (Mr := Mr) (df := df) (dt := dt) (dr := dr) (phi := phi)
        hdr hdf hdt hflux (m := 0) (by omega)
      have hsum0 : (∑ l ∈ Finset.range (0 + 1), radW Mr dr l * phi l) = radW Mr dr 0 * phi 0 := by
        simp
      have hprod : 0 < cR df dt 0 * (dr * (∑ l ∈ Finset.range (0 + 1), radW Mr dr l * phi l)) := by
        rw [hsum0]
        exact mul_pos (cR_pos hdf hdt 0)
          (mul_pos hdr (mul_pos (radW_pos hdr (i := 0) (by omega)) hpos0))
      rw [hrec]
      linarith
    · have hnM : n ≤ Mr - 1 := by omega
      have hprev : 0 < phi n := by
        have h := ih (n - 1) (by omega) (by omega)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
        rw [hsub] at h
        linarith [h.1, h.2]
      refine ⟨hprev, ?_⟩
      have hrec := phi_recursion (Mr := Mr) (df := df) (dt := dt) (dr := dr) (phi := phi)
        hdr hdf hdt hflux (m := n) (by omega)
      have hterm : ∀ l ∈ Finset.range (n + 1), 0 ≤ radW Mr dr l * phi l := by
        intro l hl
        have hln : l ≤ n := by
          have := Finset.mem_range.mp hl
          omega
        have hlM : l ≤ Mr := by omega
        have hphil : 0 ≤ phi l := by
          rcases Nat.eq_zero_or_pos l with h0 | hp
          · rw [h0]; exact le_of_lt hpos0
          · exact le_of_lt (phi_pos_of_lt (df := df) (dt := dt) (dr := dr) (ih := ih) hp (by omega) (by omega))
        exact mul_nonneg (le_of_lt (radW_pos hdr hlM)) hphil
      have hsingle : radW Mr dr 0 * phi 0
          ≤ ∑ l ∈ Finset.range (n + 1), radW Mr dr l * phi l :=
        Finset.single_le_sum hterm (by simp)
      have hsumpos : 0 < dr * (∑ l ∈ Finset.range (n + 1), radW Mr dr l * phi l) :=
        mul_pos hdr (lt_of_lt_of_le (mul_pos (radW_pos hdr (i := 0) (by omega)) hpos0) hsingle)
      have hprod : 0 < cR df dt n
          * (dr * (∑ l ∈ Finset.range (n + 1), radW Mr dr l * phi l)) :=
        mul_pos (cR_pos hdf hdt n) hsumpos
      rw [hrec]
      linarith

/-- **D.3（上界）**：`φ_m < 1`（`m ≤ M_r−1`）。 -/
theorem phi_lt_one {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hphi : phi Mr = 1)
    (hmono : ∀ m, m ≤ Mr - 1 → 0 < phi m ∧ phi m < phi (m + 1))
    {m : ℕ} (hm : m ≤ Mr - 1) : phi m < 1 := by
  by_contra hcon
  have h1 : 1 ≤ phi m := by linarith
  -- 从 `m` 起严格大于 1
  have hchain : ∀ k, m + 1 ≤ k → k ≤ Mr → 1 < phi k := by
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
      intro _
      have hmono_m := hmono m hm
      linarith [h1, hmono_m.2]
    | succ j hj ihj =>
      intro _
      have hmono_j := hmono j (by omega)
      linarith [ihj (by omega), hmono_j.2]
  have hcontra := hchain Mr (by omega) (le_refl Mr)
  rw [hphi] at hcontra
  linarith

end FVMNew
