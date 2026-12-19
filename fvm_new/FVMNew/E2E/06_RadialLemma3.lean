import FVMNew.E2E.«05_AprioriLemma2»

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

end E2E
end FVMNew
