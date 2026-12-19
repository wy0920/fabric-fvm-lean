import FVMNew.E2E.«09m_CleanJ2VolYoung»

set_option maxHeartbeats 1000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Pointwise Young inequality using `0 ≤ G ≤ 3`. -/
theorem abs_mul_young_three {a G α : ℝ} (ha : 0 ≤ a) (hG0 : 0 ≤ G)
    (hG3 : G ≤ 3) (hα : 0 < α) :
    a * G ≤ α * a ^ 2 + (3 / (4 * α)) * G := by
  have hy := young_abs_le (eps := α) hα (a := a) (b := G)
  rw [abs_of_nonneg (mul_nonneg ha hG0)] at hy
  have hGsq : G ^ 2 ≤ 3 * G := by nlinarith
  have hdiv : G ^ 2 / (4 * α) ≤ (3 * G) / (4 * α) := by
    apply div_le_div_of_nonneg_right hGsq (by positivity)
  have hEq : (3 * G) / (4 * α) = (3 / (4 * α)) * G := by ring
  nlinarith [hy, hdiv, hEq]

/-- Weighted adjacent square sum is bounded by twice the full trapezoid sum. -/
theorem adjacent_sq_sum_le_two (v : Grid) :
    (m.dx / 2) * (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2))
      ≤ m.dx * (∑ i ∈ Finset.range (m.M + 1), (v i) ^ 2) := by
  let S : ℝ := ∑ i ∈ Finset.range (m.M + 1), (v i) ^ 2
  have hle1 : (∑ j ∈ Finset.range m.M, (v (j + 1)) ^ 2) ≤ S := by
    have hs := Finset.sum_range_succ' (fun j => (v j) ^ 2) m.M
    dsimp only [S]
    nlinarith [hs, sq_nonneg (v 0)]
  have hle2 : (∑ j ∈ Finset.range m.M, (v j) ^ 2) ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hx)))
      (fun x _ _ => sq_nonneg (v x))
  have hsum : (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2)) ≤ 2 * S := by
    rw [Finset.sum_add_distrib]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum
    (div_nonneg m.dx_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hEq : (m.dx / 2) * (2 * S) = m.dx * S := by ring
  linarith [hmul, hEq.le, hEq.ge]

theorem adjacent_sum_le_two (w : ℕ → ℝ) (hw : ∀ j ≤ m.M, 0 ≤ w j) :
    (m.dx / 2) * (∑ j ∈ Finset.range m.M, (w j + w (j + 1)))
      ≤ m.dx * (∑ i ∈ Finset.range (m.M + 1), w i) := by
  let S : ℝ := ∑ i ∈ Finset.range (m.M + 1), w i
  have hle1 : (∑ j ∈ Finset.range m.M, w (j + 1)) ≤ S := by
    have hs := Finset.sum_range_succ' w m.M
    dsimp only [S]
    have hw0 : 0 ≤ w 0 := hw 0 (Nat.zero_le _)
    nlinarith [hs]
  have hle2 : (∑ j ∈ Finset.range m.M, w j) ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hx)))
      (fun x hx _ => hw x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)))
  have hsum : (∑ j ∈ Finset.range m.M, (w j + w (j + 1))) ≤ 2 * S := by
    rw [Finset.sum_add_distrib]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum
    (div_nonneg m.dx_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hEq : (m.dx / 2) * (2 * S) = m.dx * S := by ring
  linarith [hmul, hEq.le, hEq.ge]

/-- Summed Young bound for one time-difference component times the gradient
square sum. -/
theorem time_majorant_young (v : Grid) (G : ℕ → ℝ) {c α : ℝ}
    (hc : 0 ≤ c) (hα : 0 < α)
    (hG0 : ∀ j < m.M, 0 ≤ G j) (hG3 : ∀ j < m.M, G j ≤ 3) :
    (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        c * (|v j| + |v (j + 1)|) * G j)
      ≤ 2 * c * α * normL2Sq m v
        + (3 * c / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
  have hpoint : ∀ j < m.M,
      c * (|v j| + |v (j + 1)|) * G j
        ≤ c * α * ((v j) ^ 2 + (v (j + 1)) ^ 2)
          + (3 * c / (2 * α)) * G j := by
    intro j hj
    have h1 := abs_mul_young_three (a := |v j|) (G := G j) (α := α)
      (abs_nonneg _) (hG0 j hj) (hG3 j hj) hα
    have h2 := abs_mul_young_three (a := |v (j + 1)|) (G := G j) (α := α)
      (abs_nonneg _) (hG0 j hj) (hG3 j hj) hα
    have hsq1 : |v j| ^ 2 = (v j) ^ 2 := sq_abs _
    have hsq2 : |v (j + 1)| ^ 2 = (v (j + 1)) ^ 2 := sq_abs _
    rw [hsq1] at h1
    rw [hsq2] at h2
    have hc1 : c * |v j| * G j
        ≤ c * (α * (v j) ^ 2 + (3 / (4 * α)) * G j) := by
      have := mul_le_mul_of_nonneg_left h1 hc
      simpa [mul_assoc] using this
    have hc2 : c * |v (j + 1)| * G j
        ≤ c * (α * (v (j + 1)) ^ 2 + (3 / (4 * α)) * G j) := by
      have := mul_le_mul_of_nonneg_left h2 hc
      simpa [mul_assoc] using this
    calc c * (|v j| + |v (j + 1)|) * G j
        = c * |v j| * G j + c * |v (j + 1)| * G j := by ring
      _ ≤ c * (α * (v j) ^ 2 + (3 / (4 * α)) * G j)
            + c * (α * (v (j + 1)) ^ 2 + (3 / (4 * α)) * G j) :=
          add_le_add hc1 hc2
      _ = c * α * ((v j) ^ 2 + (v (j + 1)) ^ 2)
            + (3 * c / (2 * α)) * G j := by
          field_simp [hα.ne']
          ring
  have hsum := Finset.sum_le_sum (s := Finset.range m.M) (fun j hj => hpoint j (Finset.mem_range.mp hj))
  have hdxhalf : 0 ≤ m.dx / 2 := div_nonneg m.dx_pos.le (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum hdxhalf
  have hsplit : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
      (c * α * ((v j) ^ 2 + (v (j + 1)) ^ 2) + (3 * c / (2 * α)) * G j))
      = c * α * ((m.dx / 2) * (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2)))
        + (3 * c / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
    have hA : (∑ j ∈ Finset.range m.M,
        c * α * ((v j) ^ 2 + (v (j + 1)) ^ 2))
        = c * α * (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2)) := by
      rw [Finset.mul_sum]
    have hB : (∑ j ∈ Finset.range m.M, (3 * c / (2 * α)) * G j)
        = (3 * c / (2 * α)) * (∑ j ∈ Finset.range m.M, G j) := by
      rw [Finset.mul_sum]
    rw [Finset.sum_add_distrib, hA, hB]
    ring
  have hpair : (m.dx / 2) * (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2))
      ≤ 2 * normL2Sq m v := by
    refine (adjacent_sq_sum_le_two v).trans ?_
    exact dx_sum_sq_le_two_normL2Sq (m := m) v
  have hpairMul := mul_le_mul_of_nonneg_left hpair (mul_nonneg hc hα.le)
  have hEq2 : c * α * (2 * normL2Sq m v) = 2 * c * α * normL2Sq m v := by ring
  calc (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        c * (|v j| + |v (j + 1)|) * G j)
      ≤ (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          (c * α * ((v j) ^ 2 + (v (j + 1)) ^ 2) + (3 * c / (2 * α)) * G j)) := hmul
    _ = c * α * ((m.dx / 2) *
          (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2)))
        + (3 * c / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := hsplit
    _ ≤ c * α * (2 * normL2Sq m v)
        + (3 * c / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
        nlinarith [hpairMul, hEq2]
    _ = 2 * c * α * normL2Sq m v
        + (3 * c / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
        rw [hEq2]

/-- Constant from the radial weighted Cauchy–Schwarz estimate. -/
noncomputable def j2VolRadK (m : MeshSpec) : ℝ :=
  (m.Rf ^ 2 / 2) * (Real.sqrt 2 / m.Rf)

theorem j2VolRadK_nonneg : 0 ≤ j2VolRadK (m := m) := by
  unfold j2VolRadK
  have hRf := m.hRf
  positivity

theorem j2VolRad_le_sqrt_normRadSq (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    j2VolRad (m := m) (pm := pm) ex S k j
      ≤ j2VolRadK (m := m) * Real.sqrt (normRadSq m (dtErrEta m ex S k j)) := by
  let u : Grid := fun r => |dtErrEta m ex S k j r|
  have h := radAvgGrid_abs_le (m := m) u
  have hrad : radAvgGrid m u
      = (2 / m.Rf ^ 2) * j2VolRad (m := m) (pm := pm) ex S k j := by
    unfold radAvgGrid j2VolRad
    rfl
  have hnorm : normRadSq m u = normRadSq m (dtErrEta m ex S k j) := by
    unfold normRadSq
    apply Finset.sum_congr rfl
    intro r hr
    dsimp only [u]
    rw [sq_abs]
  have hnonneg : 0 ≤ radAvgGrid m u := by
    unfold radAvgGrid
    apply mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
    apply Finset.sum_nonneg
    intro r hr
    exact mul_nonneg (e2eRadW_nonneg m (by have := Finset.mem_range.mp hr; omega))
      (abs_nonneg _)
  rw [abs_of_nonneg hnonneg, hrad, hnorm] at h
  have hRf2 : 0 ≤ m.Rf ^ 2 / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hRf2
  have hEq : (m.Rf ^ 2 / 2) * ((2 / m.Rf ^ 2)
        * j2VolRad (m := m) (pm := pm) ex S k j)
      = j2VolRad (m := m) (pm := pm) ex S k j := by
    field_simp [m.hRf.ne']
  rw [hEq] at hmul
  -- hmax: `radAvgGrid u = (2/Rf^2) * rad`; rewrite coefficient.
  dsimp only [j2VolRadK]
  simpa only [j2VolRadK, mul_assoc] using hmul

/-- Summed Young bound for the weighted radial time-difference majorant. -/
theorem rad_majorant_young (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) (G : ℕ → ℝ) {c α : ℝ}
    (hc : 0 ≤ c) (hα : 0 < α)
    (hG0 : ∀ j < m.M, 0 ≤ G j) (hG3 : ∀ j < m.M, G j ≤ 3) :
    (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        c * (j2VolRad (m := m) (pm := pm) ex S k j
          + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j)
      ≤ 2 * c * α * normXRSq m (fun j => dtErrEta m ex S k j)
        + (3 * c * (j2VolRadK (m := m)) ^ 2 / (2 * α))
            * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
  let K : ℝ := j2VolRadK (m := m)
  have hK0 : 0 ≤ K := j2VolRadK_nonneg
  let Z : ℕ → ℝ := fun j => normRadSq m (dtErrEta m ex S k j)
  have hZ0 : ∀ j, 0 ≤ Z j := fun j => normRadSq_nonneg m _
  have hpoint : ∀ j < m.M,
      c * (j2VolRad (m := m) (pm := pm) ex S k j
          + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j
        ≤ c * α * (Z j + Z (j + 1)) + (3 * c * K ^ 2 / (2 * α)) * G j := by
    intro j hj
    have hradj := j2VolRad_le_sqrt_normRadSq (m := m) (pm := pm) ex S k j
    have hradj1 := j2VolRad_le_sqrt_normRadSq (m := m) (pm := pm) ex S k (j + 1)
    let g : ℝ := G j
    have hg0 : 0 ≤ g := by dsimp only [g]; exact hG0 j hj
    have hg3 : g ≤ 3 := by dsimp only [g]; exact hG3 j hj
    have h1 : j2VolRad (m := m) (pm := pm) ex S k j * g
        ≤ α * Z j + (K ^ 2 * 3 / (4 * α)) * g := by
      have hradjK : j2VolRad (m := m) (pm := pm) ex S k j
          ≤ K * Real.sqrt (Z j) := by
        simpa only [K, Z] using hradj
      have hy := young_abs_le (eps := α) hα
        (a := Real.sqrt (Z j)) (b := K * g)
      have hZsqrt : (Real.sqrt (Z j)) ^ 2 = Z j := Real.sq_sqrt (hZ0 j)
      have hb0 : 0 ≤ K * g := mul_nonneg hK0 hg0
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb0), hZsqrt] at hy
      have hg2 : g ^ 2 ≤ 3 * g := by nlinarith
      have hdiv : (K * g) ^ 2 / (4 * α) ≤ (K ^ 2 * 3 / (4 * α)) * g := by
        calc (K * g) ^ 2 / (4 * α) = (K ^ 2 / (4 * α)) * g ^ 2 := by ring
          _ ≤ (K ^ 2 / (4 * α)) * (3 * g) :=
              mul_le_mul_of_nonneg_left hg2 (div_nonneg (sq_nonneg K) (by positivity : 0 ≤ 4 * α))
          _ = (K ^ 2 * 3 / (4 * α)) * g := by ring
      have hcomb : j2VolRad (m := m) (pm := pm) ex S k j * g
          ≤ Real.sqrt (Z j) * (K * g) := by
        have hh := mul_le_mul_of_nonneg_right hradjK hg0
        calc j2VolRad (m := m) (pm := pm) ex S k j * g
            ≤ (K * Real.sqrt (Z j)) * g := hh
          _ = Real.sqrt (Z j) * (K * g) := by ring
      calc j2VolRad (m := m) (pm := pm) ex S k j * g
          ≤ Real.sqrt (Z j) * (K * g) := hcomb
        _ ≤ α * Z j + (K * g) ^ 2 / (4 * α) := hy
        _ ≤ α * Z j + (K ^ 2 * 3 / (4 * α)) * g := by linarith [hdiv]
    have h2 : j2VolRad (m := m) (pm := pm) ex S k (j + 1) * g
        ≤ α * Z (j + 1) + (K ^ 2 * 3 / (4 * α)) * g := by
      have hradjK : j2VolRad (m := m) (pm := pm) ex S k (j + 1)
          ≤ K * Real.sqrt (Z (j + 1)) := by
        simpa only [K, Z] using hradj1
      have hy := young_abs_le (eps := α) hα
        (a := Real.sqrt (Z (j + 1))) (b := K * g)
      have hZsqrt : (Real.sqrt (Z (j + 1))) ^ 2 = Z (j + 1) := Real.sq_sqrt (hZ0 (j + 1))
      have hb0 : 0 ≤ K * g := mul_nonneg hK0 hg0
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb0), hZsqrt] at hy
      have hg2 : g ^ 2 ≤ 3 * g := by nlinarith
      have hdiv : (K * g) ^ 2 / (4 * α) ≤ (K ^ 2 * 3 / (4 * α)) * g := by
        calc (K * g) ^ 2 / (4 * α) = (K ^ 2 / (4 * α)) * g ^ 2 := by ring
          _ ≤ (K ^ 2 / (4 * α)) * (3 * g) :=
              mul_le_mul_of_nonneg_left hg2 (div_nonneg (sq_nonneg K) (by positivity : 0 ≤ 4 * α))
          _ = (K ^ 2 * 3 / (4 * α)) * g := by ring
      have hcomb : j2VolRad (m := m) (pm := pm) ex S k (j + 1) * g
          ≤ Real.sqrt (Z (j + 1)) * (K * g) := by
        have hh := mul_le_mul_of_nonneg_right hradjK hg0
        calc j2VolRad (m := m) (pm := pm) ex S k (j + 1) * g
            ≤ (K * Real.sqrt (Z (j + 1))) * g := hh
          _ = Real.sqrt (Z (j + 1)) * (K * g) := by ring
      calc j2VolRad (m := m) (pm := pm) ex S k (j + 1) * g
          ≤ Real.sqrt (Z (j + 1)) * (K * g) := hcomb
        _ ≤ α * Z (j + 1) + (K * g) ^ 2 / (4 * α) := hy
        _ ≤ α * Z (j + 1) + (K ^ 2 * 3 / (4 * α)) * g := by linarith [hdiv]
    calc c * (j2VolRad (m := m) (pm := pm) ex S k j
          + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j
        = c * (j2VolRad (m := m) (pm := pm) ex S k j * g + j2VolRad (m := m) (pm := pm) ex S k (j + 1) * g) := by
          dsimp only [g]; ring
      _ ≤ c * (α * Z j + (K ^ 2 * 3 / (4 * α)) * g
            + (α * Z (j + 1) + (K ^ 2 * 3 / (4 * α)) * g)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
      _ = c * α * (Z j + Z (j + 1)) + (3 * c * K ^ 2 / (2 * α)) * G j := by
          field_simp [hα.ne']
          ring
  have hsum := Finset.sum_le_sum (s := Finset.range m.M)
    (fun j hj => hpoint j (Finset.mem_range.mp hj))
  have hdxhalf : 0 ≤ m.dx / 2 := div_nonneg m.dx_pos.le (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum hdxhalf
  have hZsum : (m.dx / 2) * (∑ j ∈ Finset.range m.M, (Z j + Z (j + 1)))
      ≤ 2 * normXRSq m (fun j => dtErrEta m ex S k j) := by
    let U : ℕ → Grid := fun j => dtErrEta m ex S k j
    have hpair : (m.dx / 2) * (∑ j ∈ Finset.range m.M, (Z j + Z (j + 1)))
        ≤ m.dx * (∑ j ∈ Finset.range (m.M + 1), Z j) :=
      adjacent_sum_le_two (m := m) (w := fun j => Z j)
        (fun j hj => hZ0 j)
    exact hpair.trans (dx_sum_normRadSq_le_two_normXRSq (m := m) (U := U))
  have hsplit : (m.dx / 2) * (∑ j ∈ Finset.range m.M,
      (c * α * (Z j + Z (j + 1)) + (3 * c * K ^ 2 / (2 * α)) * G j))
      = c * α * ((m.dx / 2) * (∑ j ∈ Finset.range m.M, (Z j + Z (j + 1))))
        + (3 * c * K ^ 2 / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
    have hA : (∑ j ∈ Finset.range m.M, c * α * (Z j + Z (j + 1)))
        = c * α * (∑ j ∈ Finset.range m.M, (Z j + Z (j + 1))) := by
      rw [Finset.mul_sum]
    have hB : (∑ j ∈ Finset.range m.M, (3 * c * K ^ 2 / (2 * α)) * G j)
        = (3 * c * K ^ 2 / (2 * α)) * (∑ j ∈ Finset.range m.M, G j) := by
      rw [Finset.mul_sum]
    rw [Finset.sum_add_distrib, hA, hB]
    ring
  have hZmul := mul_le_mul_of_nonneg_left hZsum (mul_nonneg hc hα.le)
  have hEqZ : c * α * (2 * normXRSq m (fun j => dtErrEta m ex S k j))
      = 2 * c * α * normXRSq m (fun j => dtErrEta m ex S k j) := by ring
  calc (m.dx / 2) * (∑ j ∈ Finset.range m.M,
        c * (j2VolRad (m := m) (pm := pm) ex S k j
          + j2VolRad (m := m) (pm := pm) ex S k (j + 1)) * G j)
      ≤ (m.dx / 2) * (∑ j ∈ Finset.range m.M,
          (c * α * (Z j + Z (j + 1)) + (3 * c * K ^ 2 / (2 * α)) * G j)) := hmul
    _ = c * α * ((m.dx / 2) * (∑ j ∈ Finset.range m.M, (Z j + Z (j + 1))))
        + (3 * c * K ^ 2 / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := hsplit
    _ ≤ c * α * (2 * normXRSq m (fun j => dtErrEta m ex S k j))
        + (3 * c * K ^ 2 / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
        nlinarith [hZmul, hEqZ]
    _ = 2 * c * α * normXRSq m (fun j => dtErrEta m ex S k j)
        + (3 * c * K ^ 2 / (2 * α)) * ((m.dx / 2) * ∑ j ∈ Finset.range m.M, G j) := by
        rw [hEqZ]

end E2E
end FVMNew
