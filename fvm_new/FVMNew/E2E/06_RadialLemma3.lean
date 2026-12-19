import FVMNew.E2E.«05_AprioriLemma2»
import FVM.Discrete.SBP
import FVMNew.Notation
import FVMNew.WeightedCS

/-!
# Radial energy identity with the JSC261208_NEW weights

For the paper weights `e2eRadWAt` and the radial operator `radLap`, the
discrete integration-by-parts identity is

`Σ_{i<Mr} w_i u_i (radLap u)_i
  = d_f u_{Mr} (Mr−1/2)(u_{Mr}−u_{Mr−1})
    − d_f ‖δ_r u‖_r²`.

This is the radial energy identity used in the error estimate with the new
four-variable scheme.  It also reduces to the homogeneous-boundary identity
when `u Mr = 0`.
-/

noncomputable section

namespace FVMNew
namespace E2E

open FVM

/-- The E2E weight agrees with the reusable paper weight `FVMNew.wR`. -/
theorem e2eRadW_eq_wR (m : MeshSpec) (i : ℕ) :
    e2eRadW m i = wR m.Mr m.dr i := by
  have hRf : m.Rf = (m.Mr : ℝ) * m.dr := by
    unfold MeshSpec.dr
    field_simp [ne_of_gt (by
      have h := m.hMr
      omega : (0 : ℕ) < m.Mr)]
  unfold e2eRadW wR FVMNew.radW
  by_cases h0 : i = 0
  · simp [h0]
    ring
  · by_cases hM : i = m.Mr
    · rw [hM]
      simp [hRf]
      ring
    · simp [h0, hM]
      ring

/-- Sum of all paper radial weights equals `R_f^2/2`. -/
theorem e2eRadW_sum (m : MeshSpec) :
    (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i) = m.Rf ^ 2 / 2 := by
  have hwr := wR_sum (Mr := m.Mr) (dr := m.dr) m.hMr
  have hRf : m.Rf = (m.Mr : ℝ) * m.dr := by
    unfold MeshSpec.dr
    field_simp [ne_of_gt (by
      have h := m.hMr
      omega : (0 : ℕ) < m.Mr)]
  calc (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i)
      = ∑ i ∈ Finset.range (m.Mr + 1), wR m.Mr m.dr i := by
        exact Finset.sum_congr rfl (fun i _ => e2eRadW_eq_wR m i)
    _ = ((m.Mr : ℝ) * m.dr) ^ 2 / 2 := hwr
    _ = m.Rf ^ 2 / 2 := by rw [hRf]

/-- Local paper weights as a function of the raw mesh data. -/
def e2eRadWAt (Mr : ℕ) (Rf dr : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then dr ^ 2 / 8
  else if i = Mr then (Rf ^ 2 - (((Mr : ℝ) - 1 / 2) * dr) ^ 2) / 2
  else (i : ℝ) * dr ^ 2

/-- Local radial gradient norm with the paper weights. -/
def e2eRadGradSqAt (Mr : ℕ) (Rf dr : ℝ) (u : Grid) : ℝ :=
  dr * ∑ i ∈ Finset.range Mr,
    (((i : ℝ) + 1 / 2) * dr) * (radDiff dr u i) ^ 2

theorem radialEnergy_paperWeights {Mr : ℕ} {Rf df dr : ℝ}
    (hMr : 2 ≤ Mr) (hdr : dr ≠ 0) (u : Grid) :
    (∑ i ∈ Finset.range Mr,
        e2eRadWAt Mr Rf dr i * u i * radLap df dr u i)
      = df * u Mr * (((Mr : ℝ) - 1 / 2) * (u Mr - u (Mr - 1)))
        - df * e2eRadGradSqAt Mr Rf dr u := by
  let A : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) * radDiff dr u i
  let F : ℕ → ℝ := fun i => e2eRadWAt Mr Rf dr i * u i * radLap df dr u i
  have hMr1 : 1 ≤ Mr := by omega
  have hsplit : (∑ i ∈ Finset.range Mr, F i)
      = F 0 + ∑ i ∈ Finset.Icc 1 (Mr - 1), F i := by
    have hset : Finset.range Mr = insert 0 (Finset.Icc 1 (Mr - 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have h0 : F 0 = df * dr * u 0 * A 0 := by
    dsimp only [F, A]
    unfold e2eRadWAt radLap radOp0 radDiff
    simp only [Nat.cast_zero, zero_add, ↓reduceIte]
    field_simp [hdr]
    ring
  have hdiv : ∀ i, 1 ≤ i → radDiv dr u i = A i - A (i - 1) := by
    intro i hi1
    dsimp only [A]
    unfold radDiv
    rw [Nat.cast_sub hi1]
    field_simp [hdr]
    ring
  have hmid : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      F i = df * dr * (u i * (A i - A (i - 1))) := by
    intro i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    have hiMr : i ≠ Mr := by omega
    have hiR : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hW : e2eRadWAt Mr Rf dr i = (i : ℝ) * dr ^ 2 := by
      unfold e2eRadWAt
      simp [hi0, hiMr]
    have hLap : radLap df dr u i = (df / ((i : ℝ) * dr)) * radDiv dr u i := by
      unfold radLap
      simp [hi0]
    dsimp only [F]
    rw [hW, hLap, hdiv i hi1]
    field_simp [hiR, hdr]
  have hIcc : (∑ i ∈ Finset.Icc 1 (Mr - 1), F i)
      = df * dr * (∑ i ∈ Finset.Icc 1 (Mr - 1), u i * (A i - A (i - 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by
      exact hmid i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hparts : A 0 * u 0
      + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * u i)
      - A (Mr - 1) * u Mr
      = ∑ i ∈ Finset.range Mr, A i * (u i - u (i + 1)) :=
    sum_by_parts A u Mr hMr1
  have hsumA : A 0 * u 0
      + (∑ i ∈ Finset.Icc 1 (Mr - 1), u i * (A i - A (i - 1)))
      = A (Mr - 1) * u Mr
        - ∑ i ∈ Finset.range Mr, A i * (u (i + 1) - u i) := by
    have h' : (∑ i ∈ Finset.Icc 1 (Mr - 1), u i * (A i - A (i - 1)))
        = ∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * u i := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hneg : (∑ i ∈ Finset.range Mr, A i * (u (i + 1) - u i))
        = - ∑ i ∈ Finset.range Mr, A i * (u i - u (i + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h', hneg]
    linarith [hparts]
  have hgrad : (∑ i ∈ Finset.range Mr, A i * (u (i + 1) - u i))
      = e2eRadGradSqAt Mr Rf dr u / dr := by
    have hL2 : e2eRadGradSqAt Mr Rf dr u
        = dr * (∑ i ∈ Finset.range Mr, A i * (u (i + 1) - u i)) := by
      unfold e2eRadGradSqAt
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [A]
      unfold radDiff
      field_simp [hdr]
    rw [hL2]
    field_simp [hdr]
  have hAm : dr * A (Mr - 1) = ((Mr : ℝ) - 1 / 2) * (u Mr - u (Mr - 1)) := by
    dsimp only [A]
    unfold radDiff
    rw [Nat.cast_sub hMr1, Nat.sub_add_cancel hMr1]
    field_simp [hdr]
    ring
  rw [hsplit, h0, hIcc]
  have hcombine : df * dr * u 0 * A 0
      + df * dr * (∑ i ∈ Finset.Icc 1 (Mr - 1), u i * (A i - A (i - 1)))
      = df * dr * (A 0 * u 0
        + ∑ i ∈ Finset.Icc 1 (Mr - 1), u i * (A i - A (i - 1))) := by ring
  rw [hcombine, hsumA, mul_sub]
  rw [hgrad]
  have hbound : df * dr * (A (Mr - 1) * u Mr)
      = df * u Mr * (((Mr : ℝ) - 1 / 2) * (u Mr - u (Mr - 1))) := by
    calc df * dr * (A (Mr - 1) * u Mr)
        = df * u Mr * (dr * A (Mr - 1)) := by ring
      _ = df * u Mr * (((Mr : ℝ) - 1 / 2) * (u Mr - u (Mr - 1))) := by rw [hAm]
  rw [hbound]
  field_simp [hdr]

/-- Homogeneous radial boundary error `u Mr = 0` gives negative dissipation. -/
theorem radialEnergy_paperWeights_homogeneous {Mr : ℕ} {Rf df dr : ℝ}
    (hMr : 2 ≤ Mr) (hdr : dr ≠ 0) (u : Grid) (h0 : u Mr = 0) :
    (∑ i ∈ Finset.range Mr,
        e2eRadWAt Mr Rf dr i * u i * radLap df dr u i)
      = - df * e2eRadGradSqAt Mr Rf dr u := by
  rw [radialEnergy_paperWeights hMr hdr u, h0]
  ring

theorem radialEnergy_e2e (m : MeshSpec) (df : ℝ) (u : Grid) :
    (∑ i ∈ Finset.range m.Mr, e2eRadW m i * u i * radLap df m.dr u i)
      = df * u m.Mr * (((m.Mr : ℝ) - 1 / 2) * (u m.Mr - u (m.Mr - 1)))
        - df * normDrRadSq m u := by
  have h := radialEnergy_paperWeights (Mr := m.Mr) (Rf := m.Rf) (df := df) (dr := m.dr)
    m.hMr (ne_of_gt m.dr_pos) u
  simpa [e2eRadW, e2eRadWAt, normDrRadSq, e2eRadGradSqAt] using h

theorem radialWeightedStep_of_rows {Mr : ℕ} {Rf df dr dt : ℝ}
    (hMr : 2 ≤ Mr) (hdr : dr ≠ 0) (u v : Grid)
    (h0 : (v 0 - u 0) / dt = radOp0 df dr v)
    (hi : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      (v i - u i) / dt = radLap df dr v i) :
    (∑ i ∈ Finset.range (Mr + 1),
        e2eRadWAt Mr Rf dr i * ((v i - u i) / dt))
      = df * (((Mr : ℝ) - 1 / 2) * dr) * ((v Mr - v (Mr - 1)) / dr)
        + e2eRadWAt Mr Rf dr Mr * ((v Mr - u Mr) / dt) := by
  let D : ℕ → ℝ := fun i => (v i - u i) / dt
  let A : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) * radDiff dr v i
  have hMr1 : 1 ≤ Mr := by omega
  have hsplit := sum_range_split (fun i => e2eRadWAt Mr Rf dr i * D i) hMr1
  have h0' : e2eRadWAt Mr Rf dr 0 * D 0 = df * dr * A 0 := by
    dsimp only [D, A]
    rw [h0]
    unfold e2eRadWAt radOp0 radDiff
    simp only [Nat.cast_zero, zero_add, ↓reduceIte]
    field_simp [hdr]
    ring
  have hdiv : ∀ i, 1 ≤ i → radDiv dr v i = A i - A (i - 1) := by
    intro i hi1
    dsimp only [A]
    unfold radDiv
    rw [Nat.cast_sub hi1]
    field_simp [hdr]
    ring
  have hmid : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      e2eRadWAt Mr Rf dr i * D i = df * dr * (A i - A (i - 1)) := by
    intro i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    have hiMr : i ≠ Mr := by omega
    have hiR : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hW : e2eRadWAt Mr Rf dr i = (i : ℝ) * dr ^ 2 := by
      unfold e2eRadWAt
      simp [hi0, hiMr]
    have hLap : radLap df dr v i = (df / ((i : ℝ) * dr)) * radDiv dr v i := by
      unfold radLap
      simp [hi0]
    dsimp only [D]
    rw [hi i hi1 hiM, hW, hLap, hdiv i hi1]
    field_simp [hiR, hdr]
  have htel : (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)))
      = A (Mr - 1) - A 0 := by
    have hgen : ∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (A i - A (i - 1)))
        = A n - A 0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          simp only [Nat.add_sub_cancel]
          ring
    exact hgen (Mr - 1) (by omega)
  rw [hsplit, h0']
  have hsumIcc :
      (∑ i ∈ Finset.Icc 1 (Mr - 1), e2eRadWAt Mr Rf dr i * D i)
        = df * dr * (A (Mr - 1) - A 0) := by
    calc (∑ i ∈ Finset.Icc 1 (Mr - 1), e2eRadWAt Mr Rf dr i * D i)
        = ∑ i ∈ Finset.Icc 1 (Mr - 1), df * dr * (A i - A (i - 1)) :=
          Finset.sum_congr rfl (fun i hi => by
            exact hmid i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
      _ = df * dr * (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1))) := by
          rw [Finset.mul_sum]
      _ = df * dr * (A (Mr - 1) - A 0) := by rw [htel]
  rw [hsumIcc]
  have hAm : A (Mr - 1) = ((Mr : ℝ) - 1 / 2) * radDiff dr v (Mr - 1) := by
    dsimp only [A]
    rw [Nat.cast_sub hMr1]
    ring_nf
  rw [hAm]
  dsimp only [D]
  unfold radDiff
  rw [Nat.sub_add_cancel hMr1]
  field_simp [hdr]
  ring

/-- Discrete radial mass conservation for the E2E four-variable scheme. -/
theorem cfAvg_step (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j
      = m.dt * qHat m pm S.Cfp k j := by
  let Ssum : ℝ := ∑ i ∈ Finset.range (m.Mr + 1),
    e2eRadW m i * ((S.Cfp (k + 1) j i - S.Cfp k j i) / m.dt)
  have hsum := radialWeightedStep_of_rows (Rf := m.Rf) (df := pm.df)
    (dt := m.dt) m.hMr (ne_of_gt m.dr_pos) (S.Cfp k j) (S.Cfp (k + 1) j)
    (by simpa [radOp0, dtDiff] using hs.radial_center k j hk hj)
    (fun i hi1 hiM => by
      have h := hs.radial_interior k j i hk hj hi1 hiM
      simpa [radLap, dtDiff] using h)
  have hsum' : Ssum = pm.df * (((m.Mr : ℝ) - 1 / 2) * m.dr) *
        ((S.Cfp (k + 1) j m.Mr - S.Cfp (k + 1) j (m.Mr - 1)) / m.dr)
      + e2eRadW m m.Mr *
        ((S.Cfp (k + 1) j m.Mr - S.Cfp k j m.Mr) / m.dt) := by
    simpa [Ssum, e2eRadW, e2eRadWAt] using hsum
  have hsub : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp (k + 1) j i)
      - (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp k j i)
      = ∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hdtSum : (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)) = m.dt * Ssum := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      field_simp [ne_of_gt m.dt_pos])
  calc cfAvg m S.Cfp (k + 1) j - cfAvg m S.Cfp k j
      = (2 / m.Rf ^ 2) *
          ((∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp (k + 1) j i)
            - (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * S.Cfp k j i)) := by
          unfold cfAvg
          ring
    _ = (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1),
            e2eRadW m i * (S.Cfp (k + 1) j i - S.Cfp k j i)) := by rw [hsub]
    _ = (2 / m.Rf ^ 2) * (m.dt * Ssum) := by rw [hdtSum]
    _ = m.dt * ((2 / m.Rf ^ 2) * Ssum) := by ring
    _ = m.dt * qHat m pm S.Cfp k j := by
          rw [show Ssum = _ from hsum']
          unfold qHat radDiff
          have hidx : (m.Mr - 1) + 1 = m.Mr := by
            have := m.hMr
            omega
          rw [hidx]

/-- Exact-sample radial-average step with the radial truncation residual. -/
theorem cfAvg_exact_step (ex : ExactSolutionData m pm) (k j : ℕ) :
    cfAvg m ex.Cfex (k + 1) j - cfAvg m ex.Cfex k j
      = m.dt * qHat m pm ex.Cfex k j
        + m.dt * ((2 / m.Rf ^ 2) *
            ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
  let v : Grid := ex.Cfex (k + 1) j
  let u : Grid := ex.Cfex k j
  let u' : Grid := fun i => if i < m.Mr then v i - m.dt * radLap pm.df m.dr v i else u i
  have hMrpos : 0 < m.Mr := by
    have := m.hMr
    omega
  have hdt : m.dt ≠ 0 := ne_of_gt m.dt_pos
  have hcenter : (v 0 - u' 0) / m.dt = radOp0 pm.df m.dr v := by
    dsimp only [u']
    rw [if_pos hMrpos]
    unfold radLap
    simp
    field_simp [hdt]
  have hinterior : ∀ i, 1 ≤ i → i ≤ m.Mr - 1 →
      (v i - u' i) / m.dt = radLap pm.df m.dr v i := by
    intro i hi1 hiM
    have hi : i < m.Mr := by omega
    dsimp only [u']
    rw [if_pos hi]
    field_simp [hdt]
    ring
  have hbase := radialWeightedStep_of_rows (Rf := m.Rf) (df := pm.df)
    (dt := m.dt) m.hMr (ne_of_gt m.dr_pos) u' v hcenter hinterior
  have hbaseE : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ((v i - u' i) / m.dt))
      = pm.df * (((m.Mr : ℝ) - 1 / 2) * m.dr) *
          ((v m.Mr - v (m.Mr - 1)) / m.dr)
        + e2eRadW m m.Mr * ((v m.Mr - u m.Mr) / m.dt) := by
    simpa [u', e2eRadW, e2eRadWAt] using hbase
  have hdelta : ∀ i, i < m.Mr →
      (v i - u i) / m.dt = (v i - u' i) / m.dt + R4exInt m pm ex k j i := by
    intro i hi
    dsimp only [u']
    rw [if_pos hi]
    unfold R4exInt
    field_simp [hdt]
    ring
  have hRMr : (v m.Mr - u m.Mr) / m.dt = (v m.Mr - u' m.Mr) / m.dt := by
    dsimp only [u']
    rw [if_neg (by omega)]
  have hsumEq : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ((v i - u i) / m.dt))
      = (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ((v i - u' i) / m.dt))
        + (∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
    rw [Finset.sum_range_succ (fun i => e2eRadW m i * ((v i - u i) / m.dt)) m.Mr,
      Finset.sum_range_succ (fun i => e2eRadW m i * ((v i - u' i) / m.dt)) m.Mr]
    have hlast : e2eRadW m m.Mr * ((v m.Mr - u m.Mr) / m.dt)
        = e2eRadW m m.Mr * ((v m.Mr - u' m.Mr) / m.dt) := by rw [hRMr]
    rw [hlast]
    have hAB : (∑ i ∈ Finset.range m.Mr, e2eRadW m i * ((v i - u i) / m.dt))
        = (∑ i ∈ Finset.range m.Mr, e2eRadW m i * ((v i - u' i) / m.dt))
          + ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have hiM : i < m.Mr := Finset.mem_range.mp hi
        rw [hdelta i hiM]
        ring)
    rw [hAB]
    ring
  have hdtSum : (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * (ex.Cfex (k + 1) j i - ex.Cfex k j i))
      = m.dt * (∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * ((v i - u i) / m.dt)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      dsimp only [v, u]
      field_simp [hdt]
      )
  have hsub : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ex.Cfex (k + 1) j i)
      - (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ex.Cfex k j i)
      = ∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * (ex.Cfex (k + 1) j i - ex.Cfex k j i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  calc cfAvg m ex.Cfex (k + 1) j - cfAvg m ex.Cfex k j
      = (2 / m.Rf ^ 2) *
          ((∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ex.Cfex (k + 1) j i)
            - (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i * ex.Cfex k j i)) := by
          unfold cfAvg
          ring
    _ = (2 / m.Rf ^ 2) * (m.dt * (∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * ((v i - u i) / m.dt))) := by rw [hsub, hdtSum]
    _ = m.dt * ((2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * ((v i - u i) / m.dt))) := by ring
    _ = m.dt * ((2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * ((v i - u' i) / m.dt)
          + ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i)) := by
          rw [hsumEq, hbaseE]
    _ = m.dt * qHat m pm ex.Cfex k j
        + m.dt * ((2 / m.Rf ^ 2) *
            ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
          rw [hbaseE]
          unfold qHat radDiff
          have hidx : (m.Mr - 1) + 1 = m.Mr := by
            have := m.hMr
            omega
          dsimp only [v, u]
          rw [hidx]
          ring

/-- `cfAvg` is linear in its radial argument. -/
theorem cfAvg_sub (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (l j : ℕ) :
    cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) l j
      = cfAvg m ex.Cfex l j - cfAvg m S.Cfp l j := by
  unfold cfAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Conservative radial-flux error representation `eq:q_eta_def`. -/
theorem qEta_rep (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) :
    qEta m pm ex S k j
      = (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
            ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt))
        - (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
  have hex := cfAvg_exact_step (m := m) (pm := pm) ex k j
  have hnum := cfAvg_step (m := m) (pm := pm) S hs hk hj
  have hlin1 := cfAvg_sub (m := m) (pm := pm) ex S (k + 1) j
  have hlin0 := cfAvg_sub (m := m) (pm := pm) ex S k j
  have hdt : m.dt ≠ 0 := ne_of_gt m.dt_pos
  have hc := congrArg (fun x => x) hex
  have hdifference :
      (cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) (k + 1) j
        - cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) k j)
        = m.dt * qEta m pm ex S k j
          + m.dt * ((2 / m.Rf ^ 2) *
              ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
    rw [hlin1, hlin0]
    unfold qEta
    linear_combination hex - hnum
  have hformula :
      cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) (k + 1) j
        - cfAvg m (fun k j i => ex.Cfex k j i - S.Cfp k j i) k j
        = m.dt * ((2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
            ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt))) := by
    have hsum : (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
          (errEta ex S (k + 1) j i - errEta ex S k j i))
        = m.dt * (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
          ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hdt]
    unfold cfAvg
    change (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * errEta ex S (k + 1) j i)
      - (2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * errEta ex S k j i) =
      m.dt * ((2 / m.Rf ^ 2) * (∑ i ∈ Finset.range (m.Mr + 1),
        e2eRadW m i * ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt)))
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hrearr : (∑ x ∈ Finset.range (m.Mr + 1),
          (e2eRadW m x * errEta ex S (k + 1) j x - e2eRadW m x * errEta ex S k j x))
        = ∑ i ∈ Finset.range (m.Mr + 1),
          e2eRadW m i * (errEta ex S (k + 1) j i - errEta ex S k j i) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrearr]
    rw [hsum]
    ring
  have hEq : m.dt * ((2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range (m.Mr + 1), e2eRadW m i *
            ((errEta ex S (k + 1) j i - errEta ex S k j i) / m.dt)))
      = m.dt * (qEta m pm ex S k j
          + (2 / m.Rf ^ 2) *
              ∑ i ∈ Finset.range m.Mr, e2eRadW m i * R4exInt m pm ex k j i) := by
    rw [← hformula, hdifference]
    ring
  have hA := mul_left_cancel₀ hdt hEq
  rw [hA]
  ring

/-- Positivity of a single paper radial weight. -/
theorem e2eRadW_nonneg (m : MeshSpec) {i : ℕ} (hi : i ≤ m.Mr) :
    0 ≤ e2eRadW m i := by
  rw [e2eRadW_eq_wR]
  unfold wR
  exact mul_nonneg (le_of_lt m.dr_pos)
    (le_of_lt (FVMNew.radW_pos (Mr := m.Mr) (dr := m.dr) m.dr_pos hi))

/-- Weighted C-S form of the radial flux-error bound `eq:q_eta_bound`. -/
theorem lemma3_q_eta_bound (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) :
    |qEta m pm ex S k j|
      ≤ (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) *
          (Real.sqrt (normRadSq m (dtErrEta m ex S k j))
            + Real.sqrt (∑ i ∈ Finset.range m.Mr,
                e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)) := by
  let w : ℕ → ℝ := e2eRadW m
  let sAll : Finset ℕ := Finset.range (m.Mr + 1)
  let sInt : Finset ℕ := Finset.range m.Mr
  let a : ℕ → ℝ := dtErrEta m ex S k j
  let b : ℕ → ℝ := fun i => R4exInt m pm ex k j i
  have hw : ∀ i ∈ sAll, 0 ≤ w i := by
    intro i hi
    have hiM : i ≤ m.Mr := by
      have := Finset.mem_range.mp hi
      omega
    exact e2eRadW_nonneg m hiM
  have hwInt : ∀ i ∈ sInt, 0 ≤ w i := by
    intro i hi
    have hiM : i ≤ m.Mr := by
      have := Finset.mem_range.mp hi
      omega
    exact e2eRadW_nonneg m hiM
  have hWAll_nn : 0 ≤ ∑ i ∈ sAll, w i := by
    dsimp only [sAll, w]
    rw [e2eRadW_sum m]
    positivity
  have hWInt_nn : 0 ≤ ∑ i ∈ sInt, w i := by
    dsimp only [sInt, w]
    exact Finset.sum_nonneg (fun i hi => e2eRadW_nonneg m (by
      have := Finset.mem_range.mp hi
      omega))
  have hA_nn : 0 ≤ ∑ i ∈ sAll, w i * a i ^ 2 := by
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hB_nn : 0 ≤ ∑ i ∈ sInt, w i * b i ^ 2 := by
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hwInt i hi) (sq_nonneg _))
  have hAcs := weighted_cs_abs sAll w a hw hWAll_nn hA_nn
  have hBcs := weighted_cs_abs sInt w b hwInt hWInt_nn hB_nn
  have hWInt_le : (∑ i ∈ sInt, w i) ≤ (∑ i ∈ sAll, w i) := by
    dsimp only [sInt, sAll]
    rw [Finset.sum_range_succ (fun i => w i) m.Mr]
    exact le_add_of_nonneg_right (e2eRadW_nonneg m (le_refl _))
  have hWAll_eq : (∑ i ∈ sAll, w i) = m.Rf ^ 2 / 2 := by
    dsimp only [sAll, w]
    exact e2eRadW_sum m
  have hA_bound : |∑ i ∈ sAll, w i * a i|
      ≤ Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (normRadSq m a) := by
    rw [← hWAll_eq]
    exact hAcs
  have hB_bound : |∑ i ∈ sInt, w i * b i|
      ≤ Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2) := by
    have hsqrtle : Real.sqrt (∑ i ∈ sInt, w i) ≤ Real.sqrt (m.Rf ^ 2 / 2) := by
      apply Real.sqrt_le_sqrt
      rw [← hWAll_eq]
      exact hWInt_le
    calc |∑ i ∈ sInt, w i * b i|
        ≤ Real.sqrt (∑ i ∈ sInt, w i) * Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2) := hBcs
      _ ≤ Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2) := by
        exact mul_le_mul_of_nonneg_right hsqrtle (Real.sqrt_nonneg _)
  have hc : 0 ≤ 2 / m.Rf ^ 2 := by positivity
  calc |qEta m pm ex S k j|
      = |(2 / m.Rf ^ 2) * (∑ i ∈ sAll, w i * a i) -
          (2 / m.Rf ^ 2) * (∑ i ∈ sInt, w i * b i)| := by
        rw [qEta_rep S hs ex hk hj]
        rfl
    _ = |(2 / m.Rf ^ 2) *
          ((∑ i ∈ sAll, w i * a i) - (∑ i ∈ sInt, w i * b i))| := by ring_nf
    _ = (2 / m.Rf ^ 2) *
          |(∑ i ∈ sAll, w i * a i) - (∑ i ∈ sInt, w i * b i)| :=
        by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ (2 / m.Rf ^ 2) *
          (|∑ i ∈ sAll, w i * a i| + |∑ i ∈ sInt, w i * b i|) := by
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc
    _ ≤ (2 / m.Rf ^ 2) *
          (Real.sqrt (m.Rf ^ 2 / 2) * Real.sqrt (normRadSq m a)
            + Real.sqrt (m.Rf ^ 2 / 2) *
                Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hA_bound hB_bound) hc
    _ = (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) *
          (Real.sqrt (normRadSq m a)
            + Real.sqrt (∑ i ∈ sInt, w i * b i ^ 2)) := by ring
    _ = (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) *
          (Real.sqrt (normRadSq m (dtErrEta m ex S k j))
            + Real.sqrt (∑ i ∈ Finset.range m.Mr,
                e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)) := by rfl

/-- The weighted coefficient simplifies to `sqrt 2 / R_f`. -/
theorem q_coeff_sqrt2 (m : MeshSpec) :
    (2 / m.Rf ^ 2) * Real.sqrt (m.Rf ^ 2 / 2) = Real.sqrt 2 / m.Rf := by
  have hsq : (m.Rf / Real.sqrt 2) ^ 2 = m.Rf ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt (m.Rf ^ 2 / 2) = m.Rf / Real.sqrt 2 := by
    rw [← hsq, Real.sqrt_sq (div_nonneg (le_of_lt m.hRf) (Real.sqrt_nonneg 2))]
  rw [hsqrt]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [ne_of_gt m.hRf, hs2]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The manuscript's `sqrt 2 / R_f` form of `lemma3_q_eta_bound`. -/
theorem lemma3_q_eta_bound_sqrt2 (S : FourVarSolution m pm) (hs : FourVarSchemeEqs m pm S)
    (ex : ExactSolutionData m pm) {k j : ℕ}
    (hk : k < m.N) (hj : j ≤ m.M) :
    |qEta m pm ex S k j|
      ≤ Real.sqrt 2 / m.Rf *
          (Real.sqrt (normRadSq m (dtErrEta m ex S k j))
            + Real.sqrt (∑ i ∈ Finset.range m.Mr,
                e2eRadW m i * (R4exInt m pm ex k j i) ^ 2)) := by
  have h := lemma3_q_eta_bound S hs ex hk hj
  rw [q_coeff_sqrt2 m] at h
  exact h

/-- The boundary tangent residual `R_b` of equation `eq:tan_dt_split`. -/
def Rtan (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) : ℝ :=
  dtErrEta m ex S k j m.Mr
    - (pm.alphaCa (S.T k j) (S.Ca k j) * dtErrCa m ex S k j
      - pm.alphaT (S.T k j) (S.Ca k j) * dtErrT m ex S k j)

/-- Algebra of equation `eq:tan_dt_split`. -/
theorem lemma3_tan_dt_split (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    dtErrEta m ex S k j m.Mr
      = pm.alphaCa (S.T k j) (S.Ca k j) * dtErrCa m ex S k j
        - pm.alphaT (S.T k j) (S.Ca k j) * dtErrT m ex S k j
        + Rtan m pm ex S k j := by
  unfold Rtan
  ring

/-- Bilinear radial gradient form with the paper edge weights. -/
def radGradBilin (m : MeshSpec) (u v : Grid) : ℝ :=
  m.dr * ∑ i ∈ Finset.range m.Mr,
    (((i : ℝ) + 1 / 2) * m.dr) * radDiff m.dr u i * radDiff m.dr v i

theorem normDrRadSq_eq_radGradBilin (m : MeshSpec) (u : Grid) :
    normDrRadSq m u = radGradBilin m u u := by
  unfold normDrRadSq radGradBilin
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radGradBilin_comm (m : MeshSpec) (u v : Grid) :
    radGradBilin m u v = radGradBilin m v u := by
  unfold radGradBilin
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radGradBilin_sub_left (m : MeshSpec) (u v w : Grid) :
    radGradBilin m (fun i => u i - v i) w
      = radGradBilin m u w - radGradBilin m v w := by
  unfold radGradBilin radDiff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radGradBilin_sub_right (m : MeshSpec) (u v w : Grid) :
    radGradBilin m u (fun i => v i - w i)
      = radGradBilin m u v - radGradBilin m u w := by
  unfold radGradBilin radDiff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radGradBilin_smul_left (m : MeshSpec) (c : ℝ) (u v : Grid) :
    radGradBilin m (fun i => c * u i) v = c * radGradBilin m u v := by
  unfold radGradBilin radDiff
  have hsum : (∑ i ∈ Finset.range m.Mr,
      (((i : ℝ) + 1 / 2) * m.dr) *
        ((c * u (i + 1) - c * u i) / m.dr) * ((v (i + 1) - v i) / m.dr))
      = c * (∑ i ∈ Finset.range m.Mr,
      (((i : ℝ) + 1 / 2) * m.dr) *
        ((u (i + 1) - u i) / m.dr) * ((v (i + 1) - v i) / m.dr)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

theorem radGradBilin_self_nonneg (m : MeshSpec) (u : Grid) :
    0 ≤ radGradBilin m u u := by
  rw [← normDrRadSq_eq_radGradBilin]
  unfold normDrRadSq
  apply mul_nonneg (le_of_lt m.dr_pos)
  apply Finset.sum_nonneg
  intro i _
  have hi : 0 ≤ ((i : ℝ) + 1 / 2) * m.dr :=
    mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) (le_of_lt m.dr_pos)
  exact mul_nonneg hi (sq_nonneg _)

/-- Raw-data bilinear radial gradient form used by the summation-by-parts proof. -/
def e2eRadGradBilinAt (Mr : ℕ) (dr : ℝ) (a g : Grid) : ℝ :=
  dr * ∑ i ∈ Finset.range Mr,
    (((i : ℝ) + 1 / 2) * dr) * radDiff dr a i * radDiff dr g i

/-- Weighted discrete radial integration-by-parts identity for two grids. -/
theorem radialSBP_bilinear_at {Mr : ℕ} {Rf df dr : ℝ}
    (hMr : 2 ≤ Mr) (hdr : dr ≠ 0) (a g : Grid) :
    (∑ i ∈ Finset.range Mr,
        e2eRadWAt Mr Rf dr i * a i * radLap df dr g i)
      = df * a Mr * (((Mr : ℝ) - 1 / 2) * (g Mr - g (Mr - 1)))
        - df * e2eRadGradBilinAt Mr dr a g := by
  let A : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) * radDiff dr g i
  let F : ℕ → ℝ := fun i => e2eRadWAt Mr Rf dr i * a i * radLap df dr g i
  have hMr1 : 1 ≤ Mr := by omega
  have hsplit : (∑ i ∈ Finset.range Mr, F i)
      = F 0 + ∑ i ∈ Finset.Icc 1 (Mr - 1), F i := by
    have hset : Finset.range Mr = insert 0 (Finset.Icc 1 (Mr - 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have h0 : F 0 = df * dr * a 0 * A 0 := by
    dsimp only [F, A]
    unfold e2eRadWAt radLap radOp0 radDiff
    simp only [Nat.cast_zero, zero_add, ↓reduceIte]
    field_simp [hdr]
    ring
  have hdiv : ∀ i, 1 ≤ i → radDiv dr g i = A i - A (i - 1) := by
    intro i hi1
    dsimp only [A]
    unfold radDiv
    rw [Nat.cast_sub hi1]
    field_simp [hdr]
    ring
  have hmid : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      F i = df * dr * (a i * (A i - A (i - 1))) := by
    intro i hi1 hiM
    have hi0 : i ≠ 0 := by omega
    have hiMr : i ≠ Mr := by omega
    have hiR : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hW : e2eRadWAt Mr Rf dr i = (i : ℝ) * dr ^ 2 := by
      unfold e2eRadWAt
      simp [hi0, hiMr]
    have hLap : radLap df dr g i = (df / ((i : ℝ) * dr)) * radDiv dr g i := by
      unfold radLap
      simp [hi0]
    dsimp only [F]
    rw [hW, hLap, hdiv i hi1]
    field_simp [hiR, hdr]
  have hIcc : (∑ i ∈ Finset.Icc 1 (Mr - 1), F i)
      = df * dr * (∑ i ∈ Finset.Icc 1 (Mr - 1), a i * (A i - A (i - 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by
      exact hmid i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hparts : A 0 * a 0
      + (∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * a i)
      - A (Mr - 1) * a Mr
      = ∑ i ∈ Finset.range Mr, A i * (a i - a (i + 1)) :=
    sum_by_parts A a Mr hMr1
  have hsumA : A 0 * a 0
      + (∑ i ∈ Finset.Icc 1 (Mr - 1), a i * (A i - A (i - 1)))
      = A (Mr - 1) * a Mr
        - ∑ i ∈ Finset.range Mr, A i * (a (i + 1) - a i) := by
    have h' : (∑ i ∈ Finset.Icc 1 (Mr - 1), a i * (A i - A (i - 1)))
        = ∑ i ∈ Finset.Icc 1 (Mr - 1), (A i - A (i - 1)) * a i := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hneg : (∑ i ∈ Finset.range Mr, A i * (a (i + 1) - a i))
        = - ∑ i ∈ Finset.range Mr, A i * (a i - a (i + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h', hneg]
    linarith [hparts]
  have hgrad : (∑ i ∈ Finset.range Mr, A i * (a (i + 1) - a i))
      = e2eRadGradBilinAt Mr dr a g / dr := by
    have hL2 : e2eRadGradBilinAt Mr dr a g
        = dr * (∑ i ∈ Finset.range Mr, A i * (a (i + 1) - a i)) := by
      unfold e2eRadGradBilinAt
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [A]
      unfold radDiff
      field_simp [hdr]
    rw [hL2]
    field_simp [hdr]
  have hAm : dr * A (Mr - 1) = ((Mr : ℝ) - 1 / 2) * (g Mr - g (Mr - 1)) := by
    dsimp only [A]
    unfold radDiff
    rw [Nat.cast_sub hMr1, Nat.sub_add_cancel hMr1]
    field_simp [hdr]
    ring
  rw [hsplit, h0, hIcc]
  have hcombine : df * dr * a 0 * A 0
      + df * dr * (∑ i ∈ Finset.Icc 1 (Mr - 1), a i * (A i - A (i - 1)))
      = df * dr * (A 0 * a 0
        + ∑ i ∈ Finset.Icc 1 (Mr - 1), a i * (A i - A (i - 1))) := by ring
  rw [hcombine, hsumA, mul_sub]
  rw [hgrad]
  have hbound : df * dr * (A (Mr - 1) * a Mr)
      = df * a Mr * (((Mr : ℝ) - 1 / 2) * (g Mr - g (Mr - 1))) := by
    calc df * dr * (A (Mr - 1) * a Mr)
        = df * a Mr * (dr * A (Mr - 1)) := by ring
      _ = df * a Mr * (((Mr : ℝ) - 1 / 2) * (g Mr - g (Mr - 1))) := by rw [hAm]
  rw [hbound]
  field_simp [hdr]

/-- Radial-flux error equals the conservative flux of the radial error grid. -/
theorem qEta_eq_qHat_errEta (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k j : ℕ) :
    qEta m pm ex S k j
      = qHat m pm (fun l j i => errEta ex S l j i) k j := by
  unfold qEta qHat errEta radDiff
  ring

/-- Weighted sum of squared time differences from one radial error step. -/
theorem radial_error_test_sum (S : FourVarSolution m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    (∑ i ∈ Finset.range m.Mr, e2eRadW m i *
        (dtErrEta m ex S k j i) ^ 2)
      = (pm.df * ((m.Mr : ℝ) - 1 / 2) *
            (errEta ex S (k + 1) j m.Mr - errEta ex S (k + 1) j (m.Mr - 1))
            * dtErrEta m ex S k j m.Mr)
        - pm.df * radGradBilin m (dtErrEta m ex S k j) (errEta ex S (k + 1) j)
        + (∑ i ∈ Finset.range m.Mr,
            e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i) := by
  let a : Grid := dtErrEta m ex S k j
  let u : Grid := errEta ex S (k + 1) j
  have hpoint : ∀ i < m.Mr, a i = radLap pm.df m.dr u i + R4exInt m pm ex k j i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      have h0 := radial_center_error S hs ex hk hj
      dsimp only [a, u]
      rw [h0]
      have hRL : radLap pm.df m.dr (errEta ex S (k + 1) j) 0
          = radOp0 pm.df m.dr (errEta ex S (k + 1) j) := by
        unfold radLap
        simp
      rw [hRL]
      unfold R4exInt R4exCenter
      simp [radLap]
    · have hi1 : 1 ≤ i := by omega
      have hiM : i ≤ m.Mr - 1 := by omega
      exact radial_interior_error S hs ex hk hj hi1 hiM
  have hreplace : (∑ i ∈ Finset.range m.Mr, e2eRadW m i * a i ^ 2)
      = (∑ i ∈ Finset.range m.Mr, e2eRadW m i * a i * radLap pm.df m.dr u i)
        + (∑ i ∈ Finset.range m.Mr,
            e2eRadW m i * R4exInt m pm ex k j i * a i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiM : i < m.Mr := Finset.mem_range.mp hi
    have hp := hpoint i hiM
    rw [show a i ^ 2 = a i * (radLap pm.df m.dr u i + R4exInt m pm ex k j i) by
      rw [← hp]; ring]
    ring
  have hsbp := radialSBP_bilinear_at (Rf := m.Rf) (df := pm.df) (dr := m.dr)
    m.hMr (ne_of_gt m.dr_pos) a u
  have hsbp' : (∑ i ∈ Finset.range m.Mr,
        e2eRadW m i * a i * radLap pm.df m.dr u i)
      = pm.df * a m.Mr * (((m.Mr : ℝ) - 1 / 2) *
          (u m.Mr - u (m.Mr - 1))) - pm.df * radGradBilin m a u := by
    simpa [e2eRadW, e2eRadWAt, radGradBilin, e2eRadGradBilinAt] using hsbp
  rw [hreplace, hsbp']
  dsimp only [a, u]
  ring

/-- The full radial time-difference energy inequality `eq:radial_dt_eng`. -/
theorem lemma3_radial_dt_eng (S : FourVarSolution m pm)
    (hyp : H1H2H3 m pm)
    (hs : FourVarSchemeEqs m pm S) (ex : ExactSolutionData m pm)
    {k j : ℕ} (hk : k < m.N) (hj : j ≤ m.M) :
    (2 / m.Rf ^ 2) *
        normRadSq m (dtErrEta m ex S k j)
      + (pm.df / (m.Rf ^ 2 * m.dt)) *
        (normDrRadSq m (errEta ex S (k + 1) j)
          - normDrRadSq m (errEta ex S k j))
      ≤ qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
        + (2 / m.Rf ^ 2) *
          (∑ i ∈ Finset.range m.Mr,
            e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i) := by
  let a : Grid := dtErrEta m ex S k j
  let u : Grid := errEta ex S (k + 1) j
  let v : Grid := errEta ex S k j
  let G : ℝ := radGradBilin m u u
  let H : ℝ := radGradBilin m v v
  let C : ℝ := radGradBilin m a u
  let Sint : ℝ := ∑ i ∈ Finset.range m.Mr, e2eRadW m i * a i ^ 2
  let Rsum : ℝ := ∑ i ∈ Finset.range m.Mr,
    e2eRadW m i * R4exInt m pm ex k j i * a i
  have hsum := radial_error_test_sum S hs ex hk hj
  have hnormSplit : normRadSq m a =
      Sint + e2eRadW m m.Mr * a m.Mr ^ 2 := by
    unfold normRadSq
    rw [Finset.sum_range_succ]
  have hq : qEta m pm ex S k j
      = (2 / m.Rf ^ 2) *
          (pm.df * (((m.Mr : ℝ) - 1 / 2) * (u m.Mr - u (m.Mr - 1)))
            + e2eRadW m m.Mr * a m.Mr) := by
    rw [qEta_eq_qHat_errEta ex S k j]
    unfold qHat radDiff
    dsimp only [a, u, v, errEta, dtErrEta]
    field_simp [ne_of_gt m.dt_pos]
    have hidx : (m.Mr - 1) + 1 = m.Mr := by
      have := m.hMr
      omega
    rw [hidx]
    field_simp [ne_of_gt m.dr_pos]
  have hgradScaled : m.dt * C = G - radGradBilin m u v := by
    have ha : a = fun i => m.dt⁻¹ * (u i - v i) := by
      funext i
      dsimp only [a, u, v, dtErrEta, errEta]
      ring
    dsimp only [C, G]
    rw [ha, radGradBilin_smul_left, radGradBilin_sub_left]
    field_simp [ne_of_gt m.dt_pos]
    rw [radGradBilin_comm m v u]
  have hcrossNonneg : 0 ≤ G - 2 * radGradBilin m u v + H := by
    have hnn := radGradBilin_self_nonneg m (fun i => u i - v i)
    have hexpand : radGradBilin m (fun i => u i - v i) (fun i => u i - v i)
        = G - 2 * radGradBilin m u v + H := by
      dsimp only [G, H]
      rw [radGradBilin_sub_left, radGradBilin_sub_right,
        radGradBilin_sub_right]
      have hc := radGradBilin_comm m v u
      linarith
    linarith
  have hgradIneq : (2 * pm.df / m.Rf ^ 2) * C
      ≥ (pm.df / (m.Rf ^ 2 * m.dt)) * (G - H) := by
    have hdt : 0 < m.dt := m.dt_pos
    have hRf : 0 < m.Rf ^ 2 := sq_pos_of_ne_zero (ne_of_gt m.hRf)
    have hdf : 0 ≤ pm.df := le_of_lt hyp.df_pos
    have h2 : 2 * (m.dt * C) ≥ G - H := by
      dsimp only [G, H, C] at *
      linarith [hcrossNonneg, hgradScaled]
    have hgoal : pm.df * (G - H) ≤ 2 * pm.df * (m.dt * C) := by
      nlinarith [h2, hdf]
    have hL : (2 * pm.df / m.Rf ^ 2) * C
        = (2 * pm.df * (m.dt * C)) / (m.Rf ^ 2 * m.dt) := by
      field_simp [ne_of_gt hdt, ne_of_gt hRf]
    have hR : (pm.df / (m.Rf ^ 2 * m.dt)) * (G - H)
        = (pm.df * (G - H)) / (m.Rf ^ 2 * m.dt) := by
      ring
    rw [hL, hR]
    exact div_le_div_of_nonneg_right hgoal (le_of_lt (mul_pos hRf hdt))
  have hbase : Sint = pm.df * ((m.Mr : ℝ) - 1 / 2) *
        (u m.Mr - u (m.Mr - 1)) * a m.Mr - pm.df * C + Rsum := by
    simpa [Sint, Rsum, C, a, u, v] using hsum
  have hqmul : qEta m pm ex S k j * a m.Mr
      = (2 / m.Rf ^ 2) * (pm.df * (((m.Mr : ℝ) - 1 / 2) *
          (u m.Mr - u (m.Mr - 1))) * a m.Mr
        + e2eRadW m m.Mr * a m.Mr ^ 2) := by
    rw [hq]
    ring
  dsimp only [Sint, Rsum, C, G, H, a, u, v] at hbase hgradIneq hqmul hnormSplit
  rw [hnormSplit, hbase, hqmul]
  have hmain : (2 / m.Rf ^ 2) * (-pm.df * C)
      + (pm.df / (m.Rf ^ 2 * m.dt)) * (G - H) ≤ 0 := by
    have h := hgradIneq
    have heq : (2 / m.Rf ^ 2) * (-pm.df * C)
        = -((2 * pm.df / m.Rf ^ 2) * C) := by ring
    linarith [h, heq]
  dsimp only [C, G, H] at hmain
  rw [normDrRadSq_eq_radGradBilin m (errEta ex S (k + 1) j),
    normDrRadSq_eq_radGradBilin m (errEta ex S k j)]
  ring_nf at hmain
  rw [inv_pow] at hmain
  dsimp only [a, u, v] at hmain
  ring_nf at hmain
  ring_nf
  linarith [hmain]


end E2E
end FVMNew
