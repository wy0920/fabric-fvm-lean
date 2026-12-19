import FVMNew.E2E.«09ae_DwMeanSlope»

set_option maxHeartbeats 2000000

noncomputable section

open FVM
open scoped BigOperators

namespace FVMNew
namespace E2E

variable {m : MeshSpec} {pm : PhysModel}

/-- Explicit upper bound for the mean derivative `dwMean` on the expanded
interval. -/
noncomputable def dwMeanUpper (hyp : H1H2H3 m pm) : ℝ :=
  |deriv pm.Dw ((hyp.Wmin - hyp.delta + (hyp.Wmax + hyp.delta)) / 2)|
    + 2 * dwDerivLip (m := m) (pm := pm) hyp
      * ((hyp.Wmax + hyp.delta) - (hyp.Wmin - hyp.delta))

theorem dwMeanUpper_nonneg (hyp : H1H2H3 m pm) :
    0 ≤ dwMeanUpper (m := m) (pm := pm) hyp := by
  unfold dwMeanUpper
  have hK := dwDerivLip_nonneg (m := m) (pm := pm) hyp
  have hlen : 0 ≤ (hyp.Wmax + hyp.delta) - (hyp.Wmin - hyp.delta) := by
    linarith [hyp.Wmin_le, hyp.delta_pos]
  positivity

theorem abs_dwMean_le (hyp : H1H2H3 m pm) {a b : ℝ}
    (ha : a ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta))
    (hb : b ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta)) :
    |dwMean pm a b| ≤ dwMeanUpper (m := m) (pm := pm) hyp := by
  let lo := hyp.Wmin - hyp.delta
  let hi := hyp.Wmax + hyp.delta
  have hlt : lo < hi := by
    dsimp only [lo, hi]
    linarith [hyp.Wmin_le, hyp.delta_pos]
  let mid : ℝ := (lo + hi) / 2
  have hmid : mid ∈ Set.Ioo lo hi := by
    constructor
    · dsimp only [mid]
      linarith
    · dsimp only [mid]
      linarith
  have hL := dwMean_lipschitz_Ioo (m := m) (pm := pm) hyp ha hb hmid hmid
  have hmidval : dwMean pm mid mid = deriv pm.Dw mid := by
    unfold dwMean
    have hc : (fun t : ℝ => deriv pm.Dw (mid + t * (mid - mid)))
        = fun _ => deriv pm.Dw mid := by
      funext t
      ring_nf
    rw [hc]
    simp
  have hdist : |a - mid| + |b - mid| ≤ hi - lo := by
    have h1 : |a - mid| ≤ (hi - lo) / 2 := by
      rw [abs_le]
      constructor <;> dsimp only [mid] <;> linarith [ha.1, ha.2]
    have h2 : |b - mid| ≤ (hi - lo) / 2 := by
      rw [abs_le]
      constructor <;> dsimp only [mid] <;> linarith [hb.1, hb.2]
    linarith
  have hK := dwDerivLip_nonneg (m := m) (pm := pm) hyp
  have hbound : |dwMean pm a b - deriv pm.Dw mid|
      ≤ 2 * dwDerivLip (m := m) (pm := pm) hyp * (hi - lo) := by
    rw [← hmidval]
    have := hL
    nlinarith [hK, hdist]
  have htri : |dwMean pm a b| ≤ |dwMean pm a b - deriv pm.Dw mid|
      + |deriv pm.Dw mid| := by
    simpa only [sub_add_cancel] using abs_add_le (dwMean pm a b - deriv pm.Dw mid)
      (deriv pm.Dw mid)
  unfold dwMeanUpper
  dsimp only [lo, hi, mid] at hbound htri hdist
  nlinarith [hbound, htri]

/-- Construct the local `C²` data package for `Dw` from smoothness, the
apriori `L^∞` estimate and smallness of `dx`. -/
noncomputable def dwC2Local_of_smooth (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hrange : ExactInRanges m pm hyp ex) {E0 : ℝ} (hE0 : 0 ≤ E0) {k : ℕ}
    (hmain : MainH1Bound m pm ex S E0 k)
    (hcond : AprioriStepCond m pm hyp tb E0) (hdxlt : m.dx < 1)
    (hk : k + 1 < m.N) :
    DwC2Local m pm hyp ex S k := by
  let lo : ℝ := hyp.Wmin - hyp.delta
  let hi : ℝ := hyp.Wmax + hyp.delta
  let D : ℝ := deltaA m pm hyp * Real.sqrt m.dx
  let M1 : ℝ := dwMeanUpper (m := m) (pm := pm) hyp
  let M2 : ℝ := 2 * dwDerivLip (m := m) (pm := pm) hyp
  have hdelta : 0 < deltaA m pm hyp := deltaA_pos m pm hyp
  have hK : 0 ≤ dwDerivLip (m := m) (pm := pm) hyp :=
    dwDerivLip_nonneg (m := m) (pm := pm) hyp
  have hD : 0 ≤ D := mul_nonneg hdelta.le (Real.sqrt_nonneg _)
  have hM1 : 0 ≤ M1 := dwMeanUpper_nonneg (m := m) (pm := pm) hyp
  have hM2 : 0 ≤ M2 := by dsimp only [M2]; positivity
  have hk_le : k ≤ m.N := by omega
  have hLinf := apriori_Linf_all (m := m) (pm := pm) hyp tb ex S hE0 hmain hcond
  have hsqrtlt : Real.sqrt m.dx < 1 := by
    by_contra hnot
    have hge : 1 ≤ Real.sqrt m.dx := le_of_not_gt hnot
    have hsq : 1 ≤ Real.sqrt m.dx ^ 2 := by nlinarith
    have hdx : 1 ≤ m.dx := by simpa [Real.sq_sqrt m.dx_pos.le] using hsq
    linarith
  have hDlt : D < deltaA m pm hyp := by
    dsimp only [D]
    have := mul_lt_mul_of_pos_left hsqrtlt hdelta
    simpa using this
  have hDlt' : D < hyp.delta := by simpa only [deltaA] using hDlt
  have hstrict : ∀ j ≤ m.M,
      S.W k j ∈ Set.Ioo lo hi ∧ ex.Wex k j ∈ Set.Ioo lo hi := by
    intro j hj
    have hex := hrange.W_mem k hk_le j hj
    have herr := hLinf.2.2 j hj
    have herr' : |ex.Wex k j - S.W k j| ≤ D := by
      simpa only [errW, D, deltaA] using herr
    have habs := abs_le.mp herr'
    constructor
    · constructor
      · dsimp only [lo]
        linarith [hex.1, habs.1, habs.2, hDlt']
      · dsimp only [hi]
        linarith [hex.2, habs.2, hDlt']
    · constructor
      · dsimp only [lo]
        linarith [hex.1, hyp.delta_pos]
      · dsimp only [hi]
        linarith [hex.2, hyp.delta_pos]
  let g : ℕ → ℝ := fun j => dwMean pm (S.W k j) (ex.Wex k j)
  let P2 : ℕ → ℝ := fun i => g (i + 1)
  let DP : ℕ → ℝ := fun i => g (i + 1) - g i
  refine {
    M1 := M1
    M2 := M2
    d0 := D
    M1_nonneg := hM1
    M2_nonneg := hM2
    d0_nonneg := hD
    err_bound := by
      intro i hi
      simpa only [errW, D, deltaA] using hLinf.2.2 i hi
    P2 := P2
    DP := DP
    P2_bound := by
      intro i hi
      have hs := hstrict (i + 1) (Nat.succ_le_of_lt hi)
      have hb := abs_dwMean_le (m := m) (pm := pm) hyp hs.1 hs.2
      simpa only [P2, g, M1] using hb
    DP_bound := by
      intro i hi
      have h0 := hstrict i (le_of_lt hi)
      have h1 := hstrict (i + 1) (Nat.succ_le_of_lt hi)
      have hlip := dwMean_lipschitz_Ioo (m := m) (pm := pm) hyp
        h1.1 h1.2 h0.1 h0.2
      let A : ℝ := |S.W k (i + 1) - S.W k i|
      let E : ℝ := |(S.W k (i + 1) - ex.Wex k (i + 1))
        - (S.W k i - ex.Wex k i)|
      have htri : |ex.Wex k (i + 1) - ex.Wex k i| ≤ A + E := by
        have hEq : ex.Wex k (i + 1) - ex.Wex k i
            = (S.W k (i + 1) - S.W k i)
              - ((S.W k (i + 1) - ex.Wex k (i + 1))
                - (S.W k i - ex.Wex k i)) := by ring
        rw [hEq]
        exact abs_sub _ _
      have hA : 0 ≤ A := abs_nonneg _
      have hE : 0 ≤ E := abs_nonneg _
      have hgoal : dwDerivLip (m := m) (pm := pm) hyp
          * (A + |ex.Wex k (i + 1) - ex.Wex k i|)
          ≤ M2 * (A + E) := by
        dsimp only [M2]
        nlinarith [hlip, htri, hA, hE, hK]
      exact (by simpa only [DP, g, P2, A, E] using hlip.trans hgoal)
    decomp := by
      intro i hi
      have h0 := hstrict i (le_of_lt hi)
      have h1 := hstrict (i + 1) (Nat.succ_le_of_lt hi)
      have h1icc : S.W k (i + 1) ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) := by
        simpa only [lo, hi] using Set.Ioo_subset_Icc_self h1.1
      have h1icc' : ex.Wex k (i + 1) ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) := by
        simpa only [lo, hi] using Set.Ioo_subset_Icc_self h1.2
      have h0icc : S.W k i ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) := by
        simpa only [lo, hi] using Set.Ioo_subset_Icc_self h0.1
      have h0icc' : ex.Wex k i ∈ Set.Icc (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) := by
        simpa only [lo, hi] using Set.Ioo_subset_Icc_self h0.2
      have hm1 := dwMean_mul_sub (m := m) (pm := pm) hyp h1icc h1icc'
      have hm0 := dwMean_mul_sub (m := m) (pm := pm) hyp h0icc h0icc'
      have hg1 : pm.Dw (S.W k (i + 1)) - pm.Dw (ex.Wex k (i + 1))
          = (S.W k (i + 1) - ex.Wex k (i + 1)) * g (i + 1) := by
        dsimp only [g]
        linarith [hm1]
      have hg0 : pm.Dw (S.W k i) - pm.Dw (ex.Wex k i)
          = (S.W k i - ex.Wex k i) * g i := by
        dsimp only [g]
        linarith [hm0]
      dsimp only [dwN, P2, DP]
      rw [hg1, hg0]
      ring
  }

end E2E
end FVMNew
