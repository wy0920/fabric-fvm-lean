import FVMNew.E2E.«04_ErrorEquations»
import FVM.Consistency.TaylorOrder1

/-! # Taylor terms for weighted macro half-cell residuals

The inward spatial slope uses the positive mesh width on either boundary.
Its second-order remainder admits a small time difference by applying the
same spatial Taylor bound to the time derivative, not by subtracting two
pointwise estimates and then dividing by the time step.
-/

noncomputable section

open Set

namespace FVMNew.E2E

/-- Residual of the inward one-sided slope after its linear and quadratic
Taylor terms at the boundary point `x`. The neighbouring point is `y`. -/
def halfCellFluxDefect (h x y : ℝ) (f : ℝ → ℝ) : ℝ :=
  (f y - f x) / h - ((y - x) / h * deriv f x + h / 2 * iteratedDeriv 2 f x)

theorem abs_halfCellFluxDefect_le {h x y M : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hxy : |y - x| = h) (hf : ContDiff ℝ 3 f)
    (hM : ∀ z ∈ uIoo x y, |iteratedDeriv 3 f z| ≤ M) :
    |halfCellFluxDefect h x y f| ≤ M * h ^ 2 / 6 := by
  have hne : y ≠ x := by intro he; simp [he] at hxy; linarith
  have hs : ∀ k : ℕ, k ≤ 2 → ∀ z, ContDiffAt ℝ (k : WithTop ℕ∞) f z := by
    intro k hk z
    exact hf.contDiffAt.of_le (by exact_mod_cast (show k ≤ 3 by omega))
  have ht := FVM.taylorN_bound (n := 2) hne hs hf.contDiffOn hM
  rw [show (∑ k ∈ Finset.range (2 + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (y - x) ^ k * iteratedDeriv k f x)) =
        f x + (y - x) * deriv f x + (y - x) ^ 2 / 2 * iteratedDeriv 2 f x by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [iteratedDeriv_zero, iteratedDeriv_one]; ring_nf; simp] at ht
  norm_num [hxy] at ht
  have hsq : (y - x) ^ 2 = h ^ 2 := by rw [← sq_abs, hxy]
  have heq : halfCellFluxDefect h x y f =
      (f y - (f x + (y - x) * deriv f x + (y - x) ^ 2 / 2 * iteratedDeriv 2 f x)) / h := by
    rw [halfCellFluxDefect, hsq]
    field_simp [hh.ne']; ring
  rw [heq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  convert ht using 1; ring

/-- With compatible mixed derivatives the time derivative of the spatial
defect is the *same* spatial defect applied to the time-derivative profile. -/
theorem hasDerivAt_halfCellFluxDefect {h x y t : ℝ} {f : ℝ → ℝ → ℝ} {ft : ℝ → ℝ}
    (hx : HasDerivAt (fun u => f u x) (ft x) t)
    (hy : HasDerivAt (fun u => f u y) (ft y) t)
    (h1 : HasDerivAt (fun u => deriv (f u) x) (deriv ft x) t)
    (h2 : HasDerivAt (fun u => iteratedDeriv 2 (f u) x) (iteratedDeriv 2 ft x) t) :
    HasDerivAt (fun u => halfCellFluxDefect h x y (f u)) (halfCellFluxDefect h x y ft) t :=
  ((hy.sub hx).div_const h).sub ((h1.const_mul _).add (h2.const_mul _))

/-- The time increment of the inward spatial truncation costs `O(Δt h²)`.
Full endpoint time differentiability of the four traces is an explicit
extension assumption; spatial regularity and bounds on `∂t f` are needed
only at interior times of this estimate. -/
theorem abs_sub_halfCellFluxDefect_le {h x y a b M : ℝ} {f ft : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hxy : |y - x| = h) (hab : a < b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt (fun u => f u x) (ft t x) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt (fun u => f u y) (ft t y) t)
    (h1 : ∀ t ∈ Icc a b, HasDerivAt (fun u => deriv (f u) x) (deriv (ft t) x) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivAt (fun u => iteratedDeriv 2 (f u) x) (iteratedDeriv 2 (ft t) x) t)
    (hf : ∀ t ∈ Ioo a b, ContDiff ℝ 3 (ft t))
    (hM : ∀ t ∈ Ioo a b, ∀ z ∈ uIoo x y, |iteratedDeriv 3 (ft t) z| ≤ M) :
    |halfCellFluxDefect h x y (f b) - halfCellFluxDefect h x y (f a)| ≤ (M * h ^ 2 / 6) * (b - a) := by
  let E := fun t => halfCellFluxDefect h x y (f t)
  have hd : ∀ t ∈ Icc a b, HasDerivAt E (halfCellFluxDefect h x y (ft t)) t :=
    fun t ht => hasDerivAt_halfCellFluxDefect (hx t ht) (hy t ht) (h1 t ht) (h2 t ht)
  have hc : ContinuousOn E (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope E hab hc
    (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv] at hslope
  have he : E b - E a = halfCellFluxDefect h x y (ft t) * (b - a) := by
    -- The slope identity here is for the two distinct times, not the spatial mesh.
    exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope).symm
  change |E b - E a| ≤ _
  rw [he, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (abs_halfCellFluxDefect_le hh hxy (hf t ht) (hM t ht))
    (sub_nonneg.mpr hab.le)

/-- The old-layer face weight can vary in time. Its increment multiplies a
small spatial defect, so there is still no inverse mesh factor. -/
theorem abs_weighted_halfCellFluxDefect_increment_le {A B E F K L M N h dt : ℝ}
    (hA : |A| ≤ K) (hAB : |A - B| ≤ L * dt)
    (hF : |F| ≤ M * h ^ 2 / 6) (hEF : |E - F| ≤ (N * h ^ 2 / 6) * dt) :
    |A * E - B * F| ≤ ((K * N + L * M) / 6) * (dt * h ^ 2) := by
  calc
    |A * E - B * F| = |A * (E - F) + (A - B) * F| := by congr 1; ring
    _ ≤ |A| * |E - F| + |A - B| * |F| := by
      simpa only [abs_mul] using abs_add_le (A * (E - F)) ((A - B) * F)
    _ ≤ K * ((N * h ^ 2 / 6) * dt) + (L * dt) * (M * h ^ 2 / 6) := by
      exact add_le_add
        (mul_le_mul hA hEF (abs_nonneg _) ((abs_nonneg _).trans hA))
        (mul_le_mul hAB hF (abs_nonneg _) ((abs_nonneg _).trans hAB))
    _ = _ := by ring

/-- Difference between the time secant and the time derivative at the old
layer. It is the storage Taylor term when the PDE is evaluated at that layer. -/
def oldTimeDefect (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (t + δ) - f t) / δ - deriv f t

theorem abs_oldTimeDefect_le {δ t M : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (hM : ∀ z ∈ Ioo t (t + δ), |iteratedDeriv 2 f z| ≤ M) :
    |oldTimeDefect δ f t| ≤ M * δ / 2 := by
  have hlt : t < t + δ := lt_add_of_pos_right _ hδ
  have h := FVM.taylor1_bound (M := M) hlt.ne' (fun _ => hf.contDiffAt.of_le (by norm_num))
    hf.contDiffOn (by simpa only [uIoo_of_le hlt.le] using hM)
  rw [add_sub_cancel_left, abs_of_pos hδ] at h
  rw [show oldTimeDefect δ f t = (f (t + δ) - (f t + δ * deriv f t)) / δ by
    unfold oldTimeDefect; field_simp [hδ.ne']; ring]
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
  convert h using 1; ring

/-- Genuine `O(δ (b-a))` increment bound for the storage defect, using
one more derivative, rather than `O(δ)` from two pointwise inequalities. -/
theorem abs_sub_oldTimeDefect_le {δ a b M : ℝ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hab : a < b) (hf : Differentiable ℝ f)
    (hdf : ContDiff ℝ 2 (deriv f))
    (hM : ∀ z ∈ Ioo a (b + δ), |iteratedDeriv 2 (deriv f) z| ≤ M) :
    |oldTimeDefect δ f b - oldTimeDefect δ f a| ≤ (M * δ / 2) * (b - a) := by
  have hd (t : ℝ) : HasDerivAt (oldTimeDefect δ f) (oldTimeDefect δ (deriv f) t) t := by
    have hshift := (hf (t + δ)).hasDerivAt.comp t ((hasDerivAt_id t).add_const δ)
    have hd' := ((hshift.sub (hf t).hasDerivAt).div_const δ).sub
      ((hdf.differentiable (by norm_num) t).hasDerivAt)
    convert hd' using 1
    · funext u
      rfl
    · simp [oldTimeDefect]
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope (oldTimeDefect δ f) hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  rw [(hd t).deriv] at hslope
  rw [← ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope), abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (abs_oldTimeDefect_le hδ hdf
    (fun z hz => hM z ⟨ht.1.trans hz.1, hz.2.trans (by linarith [ht.2])⟩)) (sub_nonneg.mpr hab.le)

open FVM

variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}

/-- The actual left free-water defect weighted by the half-cell width.
`f` is the new-layer exact profile; its homogeneous Neumann condition
removes the term linear in space from the inward-flux expansion. -/
theorem scaled_R3Lex_eq_halfCellFluxDefect {k : ℕ} {f : ℝ → ℝ}
    (h0 : ex.Wex (k + 1) 0 = f 0) (h1 : ex.Wex (k + 1) 1 = f m.dx)
    (hn : deriv f 0 = 0) :
    m.dx / 2 * R3Lex m pm ex k =
      m.dx / 2 * (rhoSN pm ex.Wex k 0 * dtDiff m.dt ex.Wex k 0
        - gamLin pm ex.Tex ex.Caex ex.Wex k 0
        - dwFace pm ex.Wex k 0 * iteratedDeriv 2 f 0)
      - dwFace pm ex.Wex k 0 * halfCellFluxDefect m.dx 0 m.dx f := by
  unfold R3Lex rhsWLeft dxDiff halfCellFluxDefect
  rw [h0, h1, hn]
  field_simp [m.dx_pos.ne']; ring

/-- The right free-water defect uses the inward slope `(f(L-dx)-f(L))/dx`,
with the same sign in front of the quadratic Taylor term as on the left. -/
theorem scaled_R3Rex_eq_halfCellFluxDefect {k : ℕ} {f : ℝ → ℝ}
    (hM : ex.Wex (k + 1) m.M = f m.L)
    (hprev : ex.Wex (k + 1) (m.M - 1) = f (m.L - m.dx))
    (hn : deriv f m.L = 0) :
    m.dx / 2 * R3Rex m pm ex k =
      m.dx / 2 * (rhoSN pm ex.Wex k m.M * dtDiff m.dt ex.Wex k m.M
        - gamLin pm ex.Tex ex.Caex ex.Wex k m.M
        - dwFace pm ex.Wex k (m.M - 1) * iteratedDeriv 2 f m.L)
      - dwFace pm ex.Wex k (m.M - 1) * halfCellFluxDefect m.dx m.L (m.L - m.dx) f := by
  have hj : m.M - 1 + 1 = m.M := by have := m.hM; omega
  unfold R3Rex rhsWRight dxDiff halfCellFluxDefect
  rw [hj, hM, hprev, hn]
  field_simp [m.dx_pos.ne']; ring

end FVMNew.E2E
