import FVMNew.E2E.«09z_CleanJ4conv»

set_option maxHeartbeats 2000000

/-!
# Absorb the clean `J4conv` coefficient bound into `Tdiss` and `E0`

After cancelling the `dx` factor in `J4CoeffBound`, the remaining pointwise
error majorant is square-summable into `E0^k`.  Pointwise Young with the
time-difference averages then gives

`|J4conv k| ≤ η * Tdiss k + C * E0 k`

with explicit nonnegative `C`.
-/

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

theorem avg_abs_sq_sum_le (v : Grid) :
    (∑ j ∈ Finset.range m.M, (avg (fun i => |v i|) j) ^ 2)
      ≤ ∑ i ∈ Finset.range (m.M + 1), (v i) ^ 2 := by
  have hpt : ∀ j ∈ Finset.range m.M,
      (avg (fun i => |v i|) j) ^ 2 ≤ ((v j) ^ 2 + (v (j + 1)) ^ 2) / 2 := by
    intro j hj
    unfold avg
    exact sq_half_sum_abs_le (v j) (v (j + 1))
  have hs := Finset.sum_le_sum hpt
  have hpair : (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2))
      ≤ 2 * ∑ i ∈ Finset.range (m.M + 1), (v i) ^ 2 := by
    have h := adjacent_sq_sum_le_two (m := m) (v := v)
    nlinarith [h, m.dx_pos]
  have hhalf : (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2) / 2)
      = (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2)) / 2 := by
    rw [Finset.sum_div]
  calc (∑ j ∈ Finset.range m.M, (avg (fun i => |v i|) j) ^ 2)
      ≤ ∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2) / 2 := hs
    _ = (∑ j ∈ Finset.range m.M, ((v j) ^ 2 + (v (j + 1)) ^ 2)) / 2 := hhalf
    _ ≤ ∑ i ∈ Finset.range (m.M + 1), (v i) ^ 2 := by linarith [hpair]

theorem j4convErrMajorant_sq_sum_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    (∑ j ∈ Finset.range m.M,
        (j4convErrMajorant (m := m) (pm := pm) hyp ex S k j) ^ 2)
      ≤ 3 * ((∑ i ∈ Finset.range (m.M + 1), (errW ex S k i) ^ 2)
        + 4 * (∑ i ∈ Finset.range (m.M + 1), (errCa ex S k i) ^ 2)
        + 4 * (∑ i ∈ Finset.range (m.M + 1), (errT ex S k i) ^ 2)) := by
  let W : Grid := errW ex S k
  let C : Grid := errCa ex S k
  let T : Grid := errT ex S k
  have hpt : ∀ j ∈ Finset.range m.M,
      (j4convErrMajorant (m := m) (pm := pm) hyp ex S k j) ^ 2
        ≤ 3 * ((avg (fun i => |W i|) j) ^ 2
          + (|C j| + |C (j + 1)|) ^ 2
          + (|T j| + |T (j + 1)|) ^ 2) := by
    intro j hj
    unfold j4convErrMajorant
    dsimp only [W, C, T]
    have havg : 0 ≤ avg (fun i => |errW ex S k i|) j := by
      unfold avg; positivity
    have hc := abs_nonneg (errCa ex S k j)
    have hc1 := abs_nonneg (errCa ex S k (j + 1))
    have ht := abs_nonneg (errT ex S k j)
    have ht1 := abs_nonneg (errT ex S k (j + 1))
    let a := avg (fun i => |errW ex S k i|) j
    let b := |errCa ex S k j| + |errCa ex S k (j + 1)|
    let c := |errT ex S k j| + |errT ex S k (j + 1)|
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hs := Finset.sum_le_sum hpt
  have hW := avg_abs_sq_sum_le (m := m) (v := W)
  have hCpt : ∀ j ∈ Finset.range m.M,
      (|C j| + |C (j + 1)|) ^ 2 ≤ 2 * ((C j) ^ 2 + (C (j + 1)) ^ 2) := by
    intro j hj
    have ha := abs_nonneg (C j)
    have hb := abs_nonneg (C (j + 1))
    have hca : |C j| ^ 2 = (C j) ^ 2 := sq_abs _
    have hcb : |C (j + 1)| ^ 2 = (C (j + 1)) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|C j| - |C (j + 1)|), hca, hcb]
  have hTpt : ∀ j ∈ Finset.range m.M,
      (|T j| + |T (j + 1)|) ^ 2 ≤ 2 * ((T j) ^ 2 + (T (j + 1)) ^ 2) := by
    intro j hj
    have ha := abs_nonneg (T j)
    have hb := abs_nonneg (T (j + 1))
    have hca : |T j| ^ 2 = (T j) ^ 2 := sq_abs _
    have hcb : |T (j + 1)| ^ 2 = (T (j + 1)) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|T j| - |T (j + 1)|), hca, hcb]
  have hCsum := Finset.sum_le_sum hCpt
  have hTsum := Finset.sum_le_sum hTpt
  have hpairC : (∑ j ∈ Finset.range m.M, ((C j) ^ 2 + (C (j + 1)) ^ 2))
      ≤ 2 * ∑ i ∈ Finset.range (m.M + 1), (C i) ^ 2 := by
    have h := adjacent_sq_sum_le_two (m := m) (v := C)
    nlinarith [h, m.dx_pos]
  have hpairT : (∑ j ∈ Finset.range m.M, ((T j) ^ 2 + (T (j + 1)) ^ 2))
      ≤ 2 * ∑ i ∈ Finset.range (m.M + 1), (T i) ^ 2 := by
    have h := adjacent_sq_sum_le_two (m := m) (v := T)
    nlinarith [h, m.dx_pos]
  have hW' : (∑ j ∈ Finset.range m.M, (avg (fun i => |W i|) j) ^ 2)
      ≤ ∑ i ∈ Finset.range (m.M + 1), (W i) ^ 2 := hW
  have hsumEq : (∑ j ∈ Finset.range m.M,
      3 * ((avg (fun i => |W i|) j) ^ 2
        + (|C j| + |C (j + 1)|) ^ 2
        + (|T j| + |T (j + 1)|) ^ 2))
      = 3 * ((∑ j ∈ Finset.range m.M, (avg (fun i => |W i|) j) ^ 2)
        + (∑ j ∈ Finset.range m.M, (|C j| + |C (j + 1)|) ^ 2)
        + (∑ j ∈ Finset.range m.M, (|T j| + |T (j + 1)|) ^ 2)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine hs.trans ?_
  rw [hsumEq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  dsimp only [W, C, T] at hW' hCsum hTsum hpairC hpairT
  have hCfinal : (∑ j ∈ Finset.range m.M, (|errCa ex S k j| + |errCa ex S k (j + 1)|) ^ 2)
      ≤ 4 * ∑ i ∈ Finset.range (m.M + 1), (errCa ex S k i) ^ 2 := by
    calc (∑ j ∈ Finset.range m.M, (|errCa ex S k j| + |errCa ex S k (j + 1)|) ^ 2)
        ≤ ∑ j ∈ Finset.range m.M,
            2 * ((errCa ex S k j) ^ 2 + (errCa ex S k (j + 1)) ^ 2) := hCsum
      _ = 2 * (∑ j ∈ Finset.range m.M,
            ((errCa ex S k j) ^ 2 + (errCa ex S k (j + 1)) ^ 2)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (2 * ∑ i ∈ Finset.range (m.M + 1), (errCa ex S k i) ^ 2) :=
          mul_le_mul_of_nonneg_left hpairC (by norm_num)
      _ = 4 * ∑ i ∈ Finset.range (m.M + 1), (errCa ex S k i) ^ 2 := by ring
  have hTfinal : (∑ j ∈ Finset.range m.M, (|errT ex S k j| + |errT ex S k (j + 1)|) ^ 2)
      ≤ 4 * ∑ i ∈ Finset.range (m.M + 1), (errT ex S k i) ^ 2 := by
    calc (∑ j ∈ Finset.range m.M, (|errT ex S k j| + |errT ex S k (j + 1)|) ^ 2)
        ≤ ∑ j ∈ Finset.range m.M,
            2 * ((errT ex S k j) ^ 2 + (errT ex S k (j + 1)) ^ 2) := hTsum
      _ = 2 * (∑ j ∈ Finset.range m.M,
            ((errT ex S k j) ^ 2 + (errT ex S k (j + 1)) ^ 2)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (2 * ∑ i ∈ Finset.range (m.M + 1), (errT ex S k i) ^ 2) :=
          mul_le_mul_of_nonneg_left hpairT (by norm_num)
      _ = 4 * ∑ i ∈ Finset.range (m.M + 1), (errT ex S k i) ^ 2 := by ring
  nlinarith [hW', hCfinal, hTfinal]

theorem dx_mul_j4convErrMajorant_sq_sum_le (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    m.dx * (∑ j ∈ Finset.range m.M,
        (j4convErrMajorant (m := m) (pm := pm) hyp ex S k j) ^ 2)
      ≤ 24 * E0 m ex S k := by
  have hs := j4convErrMajorant_sq_sum_le (m := m) (pm := pm) hyp ex S k
  have hW := dx_sum_sq_le_two_normL2Sq (m := m) (v := errW ex S k)
  have hC := dx_sum_sq_le_two_normL2Sq (m := m) (v := errCa ex S k)
  have hT := dx_sum_sq_le_two_normL2Sq (m := m) (v := errT ex S k)
  have hEW := normL2Sq_nonneg m (errW ex S k)
  have hEC := normL2Sq_nonneg m (errCa ex S k)
  have hET := normL2Sq_nonneg m (errT ex S k)
  have hEx := normXRSq_nonneg m (fun j => errEta ex S k j)
  unfold E0
  have hm := mul_le_mul_of_nonneg_left hs m.dx_pos.le
  have hConst : m.dx * (3 * ((∑ i ∈ Finset.range (m.M + 1), (errW ex S k i) ^ 2)
        + 4 * (∑ i ∈ Finset.range (m.M + 1), (errCa ex S k i) ^ 2)
        + 4 * (∑ i ∈ Finset.range (m.M + 1), (errT ex S k i) ^ 2)))
      = 3 * (m.dx * (∑ i ∈ Finset.range (m.M + 1), (errW ex S k i) ^ 2))
        + 12 * (m.dx * (∑ i ∈ Finset.range (m.M + 1), (errCa ex S k i) ^ 2))
        + 12 * (m.dx * (∑ i ∈ Finset.range (m.M + 1), (errT ex S k i) ^ 2)) := by ring
  rw [hConst] at hm
  nlinarith [hm, hW, hC, hT, hEW, hEC, hET, hEx]

/-- `J4conv` after cancelling `dx` in its coefficient bound: the remaining
right side is an unweighted correlation of the layer-`k` error majorant with
the two time-difference averages.  It has no negative power of `dx`.

**Open scale gap:** the two sums are unweighted, whereas `Tdiss` and `E0`
are `dx`-weighted squared norms.  A direct Cauchy–Schwarz estimate would give
`sqrt(E0*Tdiss)/dx`, so this correlation form is not yet absorbed into
`eta*Tdiss + C*E0`. -/
theorem abs_J4conv_le_err_correlation (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (reg : ExactRegularity m pm ex) (hrange : ExactInRanges m pm hyp ex)
    {k : ℕ} (hk : k + 1 < m.N) (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ i ≤ m.M, 0 ≤ (i : ℝ) * m.dx)
    (hxL : ∀ i ≤ m.M, (i : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    |J4conv m pm ex S k|
      ≤ (reg.ET * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0))))
          * j4convErrK (m := m) (pm := pm) hyp
          * (∑ j ∈ Finset.range m.M,
              j4convErrMajorant (m := m) (pm := pm) hyp ex S k j
                * avg (fun i => |dtErrT m ex S k i|) j)
        + (reg.ECa * (hyp.alphaCaMax / (1 - pm.eps0)))
          * j4convBK (m := m) (pm := pm) hyp
          * (∑ j ∈ Finset.range m.M,
              j4convErrMajorant (m := m) (pm := pm) hyp ex S k j
                * avg (fun i => |dtErrCa m ex S k i|) j) := by
  let E : ℕ → ℝ := fun j => j4convErrMajorant (m := m) (pm := pm) hyp ex S k j
  let Tavg : ℕ → ℝ := fun j => avg (fun i => |dtErrT m ex S k i|) j
  let Cavg : ℕ → ℝ := fun j => avg (fun i => |dtErrCa m ex S k i|) j
  let fT : ℝ := reg.ET * (hyp.alphaTMax / (hyp.lamMin * (1 - pm.eps0)))
  let fC : ℝ := reg.ECa * (hyp.alphaCaMax / (1 - pm.eps0))
  have hfT : 0 ≤ fT := by
    dsimp only [fT]
    have hden : 0 < hyp.lamMin * (1 - pm.eps0) :=
      mul_pos hyp.lamMin_pos (sub_pos.mpr hyp.eps0_lt_one)
    exact mul_nonneg reg.ET_nonneg
      (div_nonneg (le_trans hyp.alphaTMin_pos.le hyp.alphaTMin_le) hden.le)
  have hfC : 0 ≤ fC := by
    dsimp only [fC]
    exact mul_nonneg reg.ECa_nonneg
      (div_nonneg (le_trans hyp.alphaCaMin_pos.le hyp.alphaCaMin_le)
        (sub_pos.mpr hyp.eps0_lt_one).le)
  have hTavg_nn : ∀ j, 0 ≤ Tavg j := by
    intro j; dsimp only [Tavg]; unfold avg; positivity
  have hCavg_nn : ∀ j, 0 ≤ Cavg j := by
    intro j; dsimp only [Cavg]; unfold avg; positivity
  have hE_nn : ∀ j, 0 ≤ E j := fun j => j4convErrMajorant_nonneg hyp ex S k j
  have hconv := abs_J4conv_le_timeBound (m := m) (pm := pm) hyp ex S reg hrange
    hk hbox hx0 hxL ht0 htTe
  rw [J4convTimeBound_eq_sums] at hconv
  dsimp only [J4convAY, J4convBC] at hconv
  let S1 : ℝ := m.dx * (∑ j ∈ Finset.range m.M,
    J4CoeffBound hyp ex S k j * fT * ((|dtErrT m ex S k j|
      + |dtErrT m ex S k (j + 1)|) / 2))
  let S2 : ℝ := m.dx * (∑ j ∈ Finset.range m.M,
    J4BCoeffBound hyp ex S k j * fC * ((|dtErrCa m ex S k j|
      + |dtErrCa m ex S k (j + 1)|) / 2))
  have hconv' : |J4conv m pm ex S k| ≤ S1 + S2 := by
    refine hconv.trans (le_of_eq ?_)
    dsimp only [S1, S2, fT, fC]
    rw [mul_add]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
  have hS1 : S1 ≤ fT * j4convErrK (m := m) (pm := pm) hyp
      * (∑ j ∈ Finset.range m.M, E j * Tavg j) := by
    dsimp only [S1]
    calc m.dx * (∑ j ∈ Finset.range m.M,
          J4CoeffBound hyp ex S k j * fT * ((|dtErrT m ex S k j|
            + |dtErrT m ex S k (j + 1)|) / 2))
        = fT * (∑ j ∈ Finset.range m.M,
            (m.dx * J4CoeffBound hyp ex S k j) * Tavg j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [Tavg, avg]
          ring
      _ ≤ fT * (∑ j ∈ Finset.range m.M,
            (j4convErrK (m := m) (pm := pm) hyp * E j) * Tavg j) := by
          apply mul_le_mul_of_nonneg_left _ hfT
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_right
            (dx_mul_J4CoeffBound_le hyp ex S k j) (hTavg_nn j)
      _ = fT * j4convErrK (m := m) (pm := pm) hyp
            * (∑ j ∈ Finset.range m.M, E j * Tavg j) := by
          rw [Finset.mul_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
  have hS2 : S2 ≤ fC * j4convBK (m := m) (pm := pm) hyp
      * (∑ j ∈ Finset.range m.M, E j * Cavg j) := by
    dsimp only [S2]
    calc m.dx * (∑ j ∈ Finset.range m.M,
          J4BCoeffBound hyp ex S k j * fC * ((|dtErrCa m ex S k j|
            + |dtErrCa m ex S k (j + 1)|) / 2))
        = fC * (∑ j ∈ Finset.range m.M,
            (m.dx * J4BCoeffBound hyp ex S k j) * Cavg j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [Cavg, avg]
          ring
      _ ≤ fC * (∑ j ∈ Finset.range m.M,
            (j4convBK (m := m) (pm := pm) hyp * E j) * Cavg j) := by
          apply mul_le_mul_of_nonneg_left _ hfC
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_right
            (dx_mul_J4BCoeffBound_le hyp ex S k j) (hCavg_nn j)
      _ = fC * j4convBK (m := m) (pm := pm) hyp
            * (∑ j ∈ Finset.range m.M, E j * Cavg j) := by
          rw [Finset.mul_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
  dsimp only [E, Tavg, Cavg] at hS1 hS2
  nlinarith [hconv', hS1, hS2]

end E2E
end FVMNew
