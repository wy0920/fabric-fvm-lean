import FVMNew.E2E.«05_AprioriLemma2»
import FVMNew.WeightedCS

/-!
# E2E 05b: sharp discrete one-dimensional Sobolev bound

The auxiliary weighted C-S lemma is used to prove the σ-version
`|v j|^2 ≤ σ ‖δ_x v‖^2 + (1/σ + 1/L) ‖v‖^2`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec}

/-- Trapezoidal weights have total mass `M Δx`. -/
theorem sum_wMac_eq (M : ℕ) (hM : 1 ≤ M) (dx : ℝ) :
    (∑ j ∈ Finset.range (M + 1), FVMNew.wMac M dx j) = (M : ℝ) * dx := by
  induction M, hM using Nat.le_induction with
  | base =>
      simp [Finset.sum_range_succ, FVMNew.wMac]
  | succ M hM ih =>
      have hsplit_new : (∑ j ∈ Finset.range (M + 2), FVMNew.wMac (M + 1) dx j)
          = (∑ j ∈ Finset.range (M + 1), FVMNew.wMac (M + 1) dx j)
            + FVMNew.wMac (M + 1) dx (M + 1) := by
        rw [Finset.sum_range_succ]
      have hsplit_old : (∑ j ∈ Finset.range (M + 1), FVMNew.wMac M dx j)
          = (∑ j ∈ Finset.range M, FVMNew.wMac M dx j)
            + FVMNew.wMac M dx M := by
        rw [Finset.sum_range_succ]
      have hsplit_new' : (∑ j ∈ Finset.range (M + 1), FVMNew.wMac (M + 1) dx j)
          = (∑ j ∈ Finset.range M, FVMNew.wMac (M + 1) dx j)
            + FVMNew.wMac (M + 1) dx M := by
        rw [Finset.sum_range_succ]
      have hsame : (∑ j ∈ Finset.range M, FVMNew.wMac (M + 1) dx j)
          = ∑ j ∈ Finset.range M, FVMNew.wMac M dx j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjM : j < M := Finset.mem_range.mp hj
        unfold FVMNew.wMac
        by_cases h0 : j = 0
        · subst j
          simp
        · have h1 : j ≠ M := by omega
          have h2 : j ≠ M + 1 := by omega
          simp [h0, h1, h2]
      have hlast : FVMNew.wMac (M + 1) dx (M + 1) = dx / 2 := by
        unfold FVMNew.wMac
        simp
      have hmid : FVMNew.wMac (M + 1) dx M = dx := by
        unfold FVMNew.wMac
        have hne0 : M ≠ 0 := by omega
        have hne : M ≠ M + 1 := by omega
        simp [hne0, hne]
      have hold : FVMNew.wMac M dx M = dx / 2 := by
        unfold FVMNew.wMac
        simp
      rw [hsplit_new, hsplit_new', hsame, hmid, hlast]
      have hOld := hsplit_old
      rw [hold, ih] at hOld
      push_cast
      linarith

/-- For an E2E mesh the trapezoidal weight sum equals the interval length `L`. -/
theorem sum_wMac_mesh (m : MeshSpec) :
    (∑ j ∈ Finset.range (m.M + 1), FVMNew.wMac m.M m.dx j) = m.L := by
  have hM1 : 1 ≤ m.M := by
    have := m.hM
    omega
  rw [sum_wMac_eq m.M hM1 m.dx]
  unfold MeshSpec.dx
  field_simp [ne_of_gt (by
    have := m.hM
    omega : (0 : ℕ) < m.M)]

/-- Total absolute variation of the squared grid values. -/
def edgeAbsSum (M : ℕ) (v : Grid) : ℝ :=
  ∑ i ∈ Finset.range M, |v (i + 1) ^ 2 - v i ^ 2|

theorem edgeAbsSum_nonneg (M : ℕ) (v : Grid) : 0 ≤ edgeAbsSum M v := by
  unfold edgeAbsSum
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem abs_sq_sub_le_edgeAbsSum (M : ℕ) (v : Grid) {j k : ℕ}
    (hj : j ≤ M) (hk : k ≤ M) :
    |v j ^ 2 - v k ^ 2| ≤ edgeAbsSum M v := by
  rcases le_total k j with hkj | hjk
  · calc |v j ^ 2 - v k ^ 2|
        = |∑ i ∈ Finset.Ico k j, (v (i + 1) ^ 2 - v i ^ 2)| := by
          rw [Finset.sum_Ico_sub (fun i => v i ^ 2) hkj]
      _ ≤ ∑ i ∈ Finset.Ico k j, |v (i + 1) ^ 2 - v i ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range M, |v (i + 1) ^ 2 - v i ^ 2| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le hi.2 hj)
        · intro i _ _
          exact abs_nonneg _
  · rw [abs_sub_comm]
    calc |v k ^ 2 - v j ^ 2|
        = |∑ i ∈ Finset.Ico j k, (v (i + 1) ^ 2 - v i ^ 2)| := by
          rw [Finset.sum_Ico_sub (fun i => v i ^ 2) hjk]
      _ ≤ ∑ i ∈ Finset.Ico j k, |v (i + 1) ^ 2 - v i ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range M, |v (i + 1) ^ 2 - v i ^ 2| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le hi.2 hk)
        · intro i _ _
          exact abs_nonneg _

/-- Splitting off the new endpoint in the trapezoidal `L²` norm. -/
theorem l2sq_succ (M : ℕ) (hM : 1 ≤ M) (dx : ℝ) (v : Grid) :
    FVMNew.l2sq (M + 1) dx v
      = FVMNew.l2sq M dx v + dx / 2 * v M ^ 2 + dx / 2 * v (M + 1) ^ 2 := by
  have hsame : (∑ j ∈ Finset.range M,
      FVMNew.wMac (M + 1) dx j * v j ^ 2)
      = ∑ j ∈ Finset.range M, FVMNew.wMac M dx j * v j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    unfold FVMNew.wMac
    by_cases h0 : j = 0
    · subst j
      simp
    · have h1 : j ≠ M := by omega
      have h2 : j ≠ M + 1 := by omega
      simp [h0, h1, h2]
  have hnewM : FVMNew.wMac (M + 1) dx M = dx := by
    unfold FVMNew.wMac
    have hne0 : M ≠ 0 := by omega
    have hne : M ≠ M + 1 := by omega
    simp [hne0, hne]
  have holdM : FVMNew.wMac M dx M = dx / 2 := by
    unfold FVMNew.wMac
    simp
  have hnewLast : FVMNew.wMac (M + 1) dx (M + 1) = dx / 2 := by
    unfold FVMNew.wMac
    simp
  unfold FVMNew.l2sq
  rw [Finset.sum_range_succ (fun j => FVMNew.wMac (M + 1) dx j * v j ^ 2) (M + 1)]
  have hleft : (∑ j ∈ Finset.range (M + 1), FVMNew.wMac (M + 1) dx j * v j ^ 2)
      = (∑ j ∈ Finset.range (M + 1), FVMNew.wMac M dx j * v j ^ 2)
        + dx / 2 * v M ^ 2 := by
    rw [Finset.sum_range_succ (fun j => FVMNew.wMac (M + 1) dx j * v j ^ 2) M,
      Finset.sum_range_succ (fun j => FVMNew.wMac M dx j * v j ^ 2) M,
      hsame, hnewM, holdM]
    ring
  rw [hnewLast, hleft]

/-- Adjacent-square sum equals four times the trapezoidal `L²` energy. -/
theorem adj_sq_sum_eq (M : ℕ) (hM : 1 ≤ M) (dx : ℝ) (v : Grid) :
    2 * dx * (∑ i ∈ Finset.range M, (v i ^ 2 + v (i + 1) ^ 2))
      = 4 * FVMNew.l2sq M dx v := by
  induction M, hM using Nat.le_induction with
  | base =>
      unfold FVMNew.l2sq FVMNew.wMac
      norm_num [Finset.sum_range_succ]
      ring
  | succ M hM ih =>
      have hrec := l2sq_succ M hM dx v
      have hsplit : (∑ i ∈ Finset.range (M + 1),
          (v i ^ 2 + v (i + 1) ^ 2))
          = (∑ i ∈ Finset.range M, (v i ^ 2 + v (i + 1) ^ 2))
            + v M ^ 2 + v (M + 1) ^ 2 := by
        rw [Finset.sum_range_succ]
        ring
      rw [hsplit, hrec]
      nlinarith [ih]

theorem l2sq_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    0 ≤ FVMNew.l2sq M dx v := by
  unfold FVMNew.l2sq FVMNew.wMac
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> nlinarith [sq_nonneg (v j)]

theorem slopeSq_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    0 ≤ FVMNew.slopeSq M dx v := by
  unfold FVMNew.slopeSq
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- Sharp edge-variation bound used in the discrete Sobolev interpolation. -/
theorem edgeAbsSum_le (M : ℕ) (hM : 1 ≤ M) {dx : ℝ} (hdx : 0 < dx) (v : Grid) :
    edgeAbsSum M v
      ≤ Real.sqrt (4 * FVMNew.l2sq M dx v * FVMNew.slopeSq M dx v) := by
  have hsqrtpos : 0 < Real.sqrt dx := Real.sqrt_pos.mpr hdx
  have hsqrtne : Real.sqrt dx ≠ 0 := ne_of_gt hsqrtpos
  have hsq : (Real.sqrt dx) ^ 2 = dx := Real.sq_sqrt (le_of_lt hdx)
  let f : ℕ → ℝ := fun i => Real.sqrt dx * |v (i + 1) + v i|
  let g : ℕ → ℝ := fun i => |v (i + 1) - v i| / Real.sqrt dx
  have hfg : (∑ i ∈ Finset.range M, f i * g i) = edgeAbsSum M v := by
    unfold edgeAbsSum
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f, g]
    field_simp [hsqrtne]
    rw [← abs_mul]
    congr 1
    ring
  have hf2 : (∑ i ∈ Finset.range M, f i ^ 2)
      = dx * ∑ i ∈ Finset.range M, (v (i + 1) + v i) ^ 2 := by
    dsimp only [f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, sq_abs, hsq]
  have hf2le : (∑ i ∈ Finset.range M, f i ^ 2)
      ≤ 4 * FVMNew.l2sq M dx v := by
    rw [hf2]
    have hpoint : ∀ i ∈ Finset.range M,
        dx * (v (i + 1) + v i) ^ 2 ≤ 2 * dx * (v i ^ 2 + v (i + 1) ^ 2) := by
      intro i _
      nlinarith [sq_nonneg (v (i + 1) - v i), sq_nonneg (v (i + 1) + v i)]
    calc dx * (∑ i ∈ Finset.range M, (v (i + 1) + v i) ^ 2)
        = ∑ i ∈ Finset.range M, dx * (v (i + 1) + v i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range M, 2 * dx * (v i ^ 2 + v (i + 1) ^ 2) :=
        Finset.sum_le_sum hpoint
      _ = 2 * dx * (∑ i ∈ Finset.range M, (v i ^ 2 + v (i + 1) ^ 2)) := by
        rw [Finset.mul_sum]
      _ = 4 * FVMNew.l2sq M dx v := by rw [adj_sq_sum_eq M hM dx v]
  have hg2 : (∑ i ∈ Finset.range M, g i ^ 2) = FVMNew.slopeSq M dx v := by
    unfold FVMNew.slopeSq
    dsimp only [g]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, sq_abs, hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range M) (f := f) (g := g)
  rw [hfg] at hcs
  have hSsq : (edgeAbsSum M v) ^ 2
      ≤ 4 * FVMNew.l2sq M dx v * FVMNew.slopeSq M dx v := by
    rw [← hg2]
    exact hcs.trans (mul_le_mul_of_nonneg_right hf2le
      (Finset.sum_nonneg (fun i _ => sq_nonneg (g i))))
  have hSnonneg := edgeAbsSum_nonneg M v
  calc edgeAbsSum M v
      = Real.sqrt ((edgeAbsSum M v) ^ 2) := (Real.sqrt_sq hSnonneg).symm
    _ ≤ Real.sqrt (4 * FVMNew.l2sq M dx v * FVMNew.slopeSq M dx v) :=
      Real.sqrt_le_sqrt hSsq

/-- Sharp discrete interpolation inequality for the raw mesh parameters. -/
theorem sobolev_sigma_raw (M : ℕ) (hM : 1 ≤ M) {dx σ : ℝ} (hdx : 0 < dx) (hσ : 0 < σ)
    (v : Grid) {j : ℕ} (hj : j ≤ M) :
    v j ^ 2
      ≤ σ * FVMNew.slopeSq M dx v
        + (1 / σ + 1 / ((M : ℝ) * dx)) * FVMNew.l2sq M dx v := by
  let w : ℕ → ℝ := FVMNew.wMac M dx
  let S : ℝ := edgeAbsSum M v
  let A : ℝ := FVMNew.l2sq M dx v
  let B : ℝ := FVMNew.slopeSq M dx v
  let L : ℝ := (M : ℝ) * dx
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hLpos : 0 < L := mul_pos hMpos hdx
  have hw_nonneg : ∀ k, 0 ≤ w k := by
    intro k
    dsimp only [w]
    unfold FVMNew.wMac
    split_ifs <;> nlinarith
  have hw_sum : (∑ k ∈ Finset.range (M + 1), w k) = L := by
    dsimp only [w, L]
    exact sum_wMac_eq M (by omega) dx
  have hA_nn : 0 ≤ A := l2sq_nonneg hdx v
  have hB_nn : 0 ≤ B := slopeSq_nonneg hdx v
  have hS_nn : 0 ≤ S := edgeAbsSum_nonneg M v
  have hedge : S ≤ Real.sqrt (4 * A * B) := by
    dsimp only [S, A, B]
    exact edgeAbsSum_le M hM hdx v
  have hpoint : ∀ k ≤ M, v j ^ 2 ≤ v k ^ 2 + S := by
    intro k hk
    have h := abs_sq_sub_le_edgeAbsSum M v hj hk
    have hle : v j ^ 2 - v k ^ 2 ≤ |v j ^ 2 - v k ^ 2| := le_abs_self _
    dsimp only [S]
    linarith
  have hsum_le : (∑ k ∈ Finset.range (M + 1), w k * v j ^ 2)
      ≤ ∑ k ∈ Finset.range (M + 1), w k * (v k ^ 2 + S) := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hpoint k (by simpa using Finset.mem_range.mp hk))
      (hw_nonneg k)
  have hleft : (∑ k ∈ Finset.range (M + 1), w k * v j ^ 2) = L * v j ^ 2 := by
    rw [← Finset.sum_mul, hw_sum]
  have hright : (∑ k ∈ Finset.range (M + 1), w k * (v k ^ 2 + S))
      = A + S * L := by
    dsimp only [w, A]
    unfold FVMNew.l2sq
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (M + 1), FVMNew.wMac M dx k * S)
        = S * L := by
      rw [← Finset.sum_mul]
      have hsum : (∑ k ∈ Finset.range (M + 1), FVMNew.wMac M dx k) = L := by
        dsimp only [L]
        exact sum_wMac_eq M (by omega) dx
      rw [hsum]
      ring
    rw [h1]
  have hmain : L * v j ^ 2 ≤ A + S * L := by
    rw [← hleft, ← hright]
    exact hsum_le
  have hmain' : v j ^ 2 ≤ A / L + S := by
    rw [div_add' _ _ _ (ne_of_gt hLpos)]
    apply (le_div_iff₀ hLpos).mpr
    nlinarith [hmain]
  have hsqrt : Real.sqrt (4 * A * B) = 2 * Real.sqrt A * Real.sqrt B := by
    have hsq : (2 * Real.sqrt A * Real.sqrt B) ^ 2 = 4 * A * B := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hYoung : 2 * Real.sqrt A * Real.sqrt B ≤ σ * B + A / σ := by
    have hnonneg : 0 ≤ (σ * Real.sqrt B - Real.sqrt A) ^ 2 / σ :=
      div_nonneg (sq_nonneg _) (le_of_lt hσ)
    have heq : (σ * Real.sqrt B - Real.sqrt A) ^ 2 / σ
        = σ * B + A / σ - 2 * Real.sqrt A * Real.sqrt B := by
      field_simp [ne_of_gt hσ]
      rw [sub_sq, mul_pow, Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn]
      ring
    linarith
  have hbound : v j ^ 2 ≤ A / L + Real.sqrt (4 * A * B) := by linarith [hmain', hedge]
  rw [hsqrt] at hbound
  have hfin : A / L + (σ * B + A / σ) = σ * B + (1 / σ + 1 / L) * A := by
    field_simp [ne_of_gt hLpos, ne_of_gt hσ]
    ring
  dsimp only [A, B, L] at hbound hfin ⊢
  nlinarith [hbound, hYoung, hfin]

/-- The σ-version of discrete Sobolev interpolation for an E2E mesh. -/
theorem sobolev_sigma (m : MeshSpec) {σ : ℝ} (hσ : 0 < σ) (v : Grid)
    {j : ℕ} (hj : j ≤ m.M) :
    v j ^ 2
      ≤ σ * normDxSq m v
        + (1 / σ + 1 / m.L) * normL2Sq m v := by
  have hM1 : 1 ≤ m.M := by
    have := m.hM
    omega
  have hraw := sobolev_sigma_raw m.M hM1 m.dx_pos hσ v hj
  have hL : (m.M : ℝ) * m.dx = m.L := by
    unfold MeshSpec.dx
    field_simp [ne_of_gt (by
      have := m.hM
      omega : (0 : ℕ) < m.M)]
  rw [normDxSq_eq_slopeSq (ne_of_gt m.dx_pos) v, normL2Sq_eq_l2sq m v, ← hL]
  exact hraw

/-- Generic `L^infty` bound from an `H¹` energy bound. -/
theorem linf_sq_of_normH1Sq_le (m : MeshSpec) {v : Grid} {B : ℝ}
    (hv : normH1Sq m v ≤ B) {j : ℕ} (hj : j ≤ m.M) :
    v j ^ 2 ≤ (1 + 1 / m.L) * B := by
  have hL : 0 < m.L := m.hL
  have hσ : (0 : ℝ) < 1 := by norm_num
  have h := sobolev_sigma m hσ v hj
  have hcoef : (0 : ℝ) ≤ 1 + 1 / m.L := by positivity
  have herr : v j ^ 2 ≤ (1 + 1 / m.L) * (normL2Sq m v + normDxSq m v) := by
    calc v j ^ 2
        ≤ normDxSq m v + (1 + 1 / m.L) * normL2Sq m v := by simpa using h
      _ ≤ (1 + 1 / m.L) * (normL2Sq m v + normDxSq m v) := by
        have hDx := normDxSq_nonneg m v
        have hc : 1 ≤ 1 + 1 / m.L := by
          have : 0 ≤ 1 / m.L := by positivity
          linarith
        nlinarith
  calc v j ^ 2
      ≤ (1 + 1 / m.L) * (normL2Sq m v + normDxSq m v) := herr
    _ = (1 + 1 / m.L) * normH1Sq m v := by rfl
    _ ≤ (1 + 1 / m.L) * B := mul_le_mul_of_nonneg_left hv hcoef

/-- Generic pointwise slope bound from a gradient-energy bound. -/
theorem dxDiff_sq_of_normDxSq_le (m : MeshSpec) {v : Grid} {B : ℝ}
    (hv : normDxSq m v ≤ B) {j : ℕ} (hj : j < m.M) :
    (dxDiff m.dx v j) ^ 2 ≤ B / m.dx := by
  have hdx : 0 < m.dx := m.dx_pos
  have h := FVMNew.sobolev_slope (M := m.M) hdx (v := v) hj
  have hn : normDxSq m v = FVMNew.slopeSq m.M m.dx v :=
    normDxSq_eq_slopeSq (ne_of_gt hdx) v
  have hle : FVMNew.slopeSq m.M m.dx v ≤ B := by rwa [← hn]
  have hmul : 1 / m.dx * FVMNew.slopeSq m.M m.dx v ≤ 1 / m.dx * B :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hdiv : (1 / m.dx) * B = B / m.dx := by ring
  have hh := h.trans hmul
  rw [hdiv] at hh
  simpa [dxDiff] using hh

/-- The paper's `s_0²` is the right-hand side `mainRHS`. -/
theorem s0_sq_eq_mainRHS (m : MeshSpec) {E0 : ℝ} (hE0 : 0 ≤ E0) :
    s0 m E0 ^ 2 = mainRHS m E0 := by
  unfold s0 mainRHS
  rw [mul_pow, Real.sq_sqrt hE0]

end E2E
end FVMNew
