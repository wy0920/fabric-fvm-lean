import FVMNew.E2E.«06d_HalfCellTaylor»

/-! # Actual free-water half-cell residuals after PDE cancellation

Both sides use an inward difference. Substituting the old-layer exact PDE
cancels the storage, source and second spatial derivative at leading order.
The remaining products are organized with their own space/time rates, rather
than applying a time difference to a pointwise bound on the total residual.
-/

noncomputable section

open FVM

namespace FVMNew.E2E

inductive WaterSide where
  | left | right

namespace WaterSide

def node (m : MeshSpec) : WaterSide → ℕ
  | left => 0
  | right => m.M

def face (m : MeshSpec) : WaterSide → ℕ
  | left => 0
  | right => m.M - 1

def neighbor (m : MeshSpec) : WaterSide → ℕ
  | left => 1
  | right => m.M - 1

def point (m : MeshSpec) : WaterSide → ℝ
  | left => 0
  | right => m.L

def inward (m : MeshSpec) : WaterSide → ℝ
  | left => m.dx
  | right => m.L - m.dx

def residual (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) :
    WaterSide → ℕ → ℝ
  | left => R3Lex m pm ex
  | right => R3Rex m pm ex

end WaterSide

variable {m : MeshSpec} {pm : PhysModel} {ex : ExactSolutionData m pm}

/-- The local sample/PDE identities needed for cancellation. The old-time
PDE contains the nodal continuous diffusivity, not the discrete face average.
`w t x` denotes the exact free-water profile. -/
structure WaterBoundaryExact (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (s : WaterSide) (w : ℝ → ℝ → ℝ) (r : ℕ) : Prop where
  samples : ∀ k ≤ r + 1, ex.Wex k (s.node m) = w (k * m.dt) (s.point m)
  inwardSamples : ∀ k ≤ r + 1, ex.Wex k (s.neighbor m) = w (k * m.dt) (s.inward m)
  neumann : ∀ k ≤ r, deriv (w ((k + 1 : ℕ) * m.dt)) (s.point m) = 0
  equation : ∀ k ≤ r,
    rhoSN pm ex.Wex k (s.node m) * deriv (fun t => w t (s.point m)) (k * m.dt) =
      dwN pm ex.Wex k (s.node m) * iteratedDeriv 2 (w (k * m.dt)) (s.point m)
      + gamN pm ex.Tex ex.Caex ex.Wex k (s.node m)

/-- The difference of old nodal and face diffusivities, the time shift of
the second spatial derivative, and the explicit linearized-source shift
are the only terms left besides the two Taylor defects. -/
theorem scaled_waterBoundaryResidual_eq {s : WaterSide} {w : ℝ → ℝ → ℝ} {r k : ℕ}
    (d : WaterBoundaryExact m pm ex s w r) (hk : k ≤ r) :
    let j := s.node m
    let i := s.face m
    let x := s.point m
    let t := (k : ℝ) * m.dt
    let t' := ((k + 1 : ℕ) : ℝ) * m.dt
    let A := dwFace pm ex.Wex k i
    let Q := iteratedDeriv 2 (w t) x
    m.dx / 2 * s.residual m pm ex k =
      m.dx / 2 * (rhoSN pm ex.Wex k j * oldTimeDefect m.dt (fun u => w u x) t
        + (dwN pm ex.Wex k j - A) * Q
        - A * (iteratedDeriv 2 (w t') x - Q)
        - (gamLin pm ex.Tex ex.Caex ex.Wex k j - gamN pm ex.Tex ex.Caex ex.Wex k j))
      - A * halfCellFluxDefect m.dx x (s.inward m) (w t') := by
  dsimp only
  have hnew : k + 1 ≤ r + 1 := Nat.add_le_add_right hk 1
  have hf : m.dx / 2 * s.residual m pm ex k =
      m.dx / 2 * (rhoSN pm ex.Wex k (s.node m) * dtDiff m.dt ex.Wex k (s.node m)
        - gamLin pm ex.Tex ex.Caex ex.Wex k (s.node m)
        - dwFace pm ex.Wex k (s.face m) *
            iteratedDeriv 2 (w ((k + 1 : ℕ) * m.dt)) (s.point m))
      - dwFace pm ex.Wex k (s.face m) *
          halfCellFluxDefect m.dx (s.point m) (s.inward m) (w ((k + 1 : ℕ) * m.dt)) := by
    cases s
    · exact scaled_R3Lex_eq_halfCellFluxDefect (d.samples _ hnew) (d.inwardSamples _ hnew)
        (d.neumann _ hk)
    · exact scaled_R3Rex_eq_halfCellFluxDefect (d.samples _ hnew) (d.inwardSamples _ hnew)
        (d.neumann _ hk)
  have ht : ((k + 1 : ℕ) : ℝ) * m.dt = (k : ℝ) * m.dt + m.dt := by push_cast; ring
  have htime : oldTimeDefect m.dt (fun u => w u (s.point m)) (k * m.dt) =
      dtDiff m.dt ex.Wex k (s.node m) - deriv (fun u => w u (s.point m)) (k * m.dt) := by
    unfold oldTimeDefect dtDiff
    rw [d.samples _ hnew, d.samples _ (by omega), ht]
  have hpde := d.equation k hk
  rw [hf, htime, mul_sub (rhoSN pm ex.Wex k (s.node m)), hpde]
  ring

/-- A simultaneous magnitude and first-increment bound on a prefix.
`B` may include a positive power of a mesh step; the estimate for the
increment gains one additional factor of `dt`. -/
structure PrefixRate (r : ℕ) (dt B : ℝ) (u : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ B
  value : ∀ k ≤ r, |u k| ≤ B
  incr : ∀ k < r, |u (k + 1) - u k| ≤ dt * B

namespace PrefixRate

variable {r : ℕ} {dt A B : ℝ} {u v : ℕ → ℝ}

theorem mono (hu : PrefixRate r dt A u) (hdt : 0 ≤ dt) (hAB : A ≤ B) :
    PrefixRate r dt B u :=
  ⟨hu.nonneg.trans hAB, fun k hk => (hu.value k hk).trans hAB,
    fun k hk => (hu.incr k hk).trans (mul_le_mul_of_nonneg_left hAB hdt)⟩

theorem congr (hu : PrefixRate r dt A u) (h : ∀ k ≤ r, u k = v k) : PrefixRate r dt A v :=
  ⟨hu.nonneg, fun k hk => h k hk ▸ hu.value k hk,
    fun k hk => h (k + 1) (by omega) ▸ h k hk.le ▸ hu.incr k hk⟩

theorem add (hu : PrefixRate r dt A u) (hv : PrefixRate r dt B v) :
    PrefixRate r dt (A + B) (fun k => u k + v k) where
  nonneg := add_nonneg hu.nonneg hv.nonneg
  value k hk := (abs_add_le _ _).trans (add_le_add (hu.value k hk) (hv.value k hk))
  incr k hk := by
    rw [show u (k + 1) + v (k + 1) - (u k + v k) =
      (u (k + 1) - u k) + (v (k + 1) - v k) by ring, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hu.incr k hk) (hv.incr k hk))

theorem neg (hu : PrefixRate r dt A u) : PrefixRate r dt A (fun k => -u k) where
  nonneg := hu.nonneg
  value k hk := by simpa only [abs_neg] using hu.value k hk
  incr k hk := by simpa only [neg_sub_neg, abs_sub_comm (u k)] using hu.incr k hk

theorem sub (hu : PrefixRate r dt A u) (hv : PrefixRate r dt B v) :
    PrefixRate r dt (A + B) (fun k => u k - v k) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem const_mul (hu : PrefixRate r dt A u) {a : ℝ} (ha : 0 ≤ a) :
    PrefixRate r dt (a * A) (fun k => a * u k) where
  nonneg := mul_nonneg ha hu.nonneg
  value k hk := by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (hu.value k hk) ha
  incr k hk := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_left_comm dt]
    exact mul_le_mul_of_nonneg_left (hu.incr k hk) ha

/-- Discrete product rule: the increment uses one rate and one magnitude
in each term, with no division by the time step. -/
theorem mul (hu : PrefixRate r dt A u) (hv : PrefixRate r dt B v) :
    PrefixRate r dt (2 * A * B) (fun k => u k * v k) where
  nonneg := mul_nonneg (mul_nonneg (by norm_num) hu.nonneg) hv.nonneg
  value k hk := by
    rw [abs_mul]
    exact (mul_le_mul (hu.value k hk) (hv.value k hk) (abs_nonneg _) hu.nonneg).trans (by
      nlinarith [mul_nonneg hu.nonneg hv.nonneg])
  incr k hk := by
    rw [show u (k + 1) * v (k + 1) - u k * v k =
      u (k + 1) * (v (k + 1) - v k) + (u (k + 1) - u k) * v k by ring]
    calc
      _ ≤ |u (k + 1)| * |v (k + 1) - v k| + |u (k + 1) - u k| * |v k| := by
        simpa only [abs_mul] using abs_add_le (u (k + 1) * (v (k + 1) - v k)) ((u (k + 1) - u k) * v k)
      _ ≤ A * (dt * B) + (dt * A) * B := add_le_add
        (mul_le_mul (hu.value _ (by omega)) (hv.incr k hk) (abs_nonneg _) hu.nonneg)
        (mul_le_mul (hu.incr k hk) (hv.value _ hk.le) (abs_nonneg _) ((abs_nonneg _).trans (hu.incr k hk)))
      _ = _ := by ring

end PrefixRate

/-- Convert separate second- and third-derivative Taylor constants into a
single prefix constant, without taking any maximum over grid indices. -/
theorem oldTimeDefect_rate {m : MeshSpec} {r : ℕ} {f : ℝ → ℝ} {M₂ M₃ : ℝ}
    (h₂ : 0 ≤ M₂) (hf : ContDiff ℝ 2 f) (hdf : ContDiff ℝ 2 (deriv f))
    (hb₂ : ∀ t ∈ Set.Ioo 0 (((r + 1 : ℕ) : ℝ) * m.dt), |iteratedDeriv 2 f t| ≤ M₂)
    (hb₃ : ∀ t ∈ Set.Ioo 0 (((r + 1 : ℕ) : ℝ) * m.dt), |iteratedDeriv 2 (deriv f) t| ≤ M₃) :
    PrefixRate r m.dt ((max M₂ M₃ / 2) * m.dt) (fun k => oldTimeDefect m.dt f (k * m.dt)) := by
  have ht (k : ℕ) : ((k + 1 : ℕ) : ℝ) * m.dt = (k : ℝ) * m.dt + m.dt := by push_cast; ring
  have hspan (a b : ℕ) (hab : b ≤ r) {z : ℝ} (hz : z ∈ Set.Ioo ((a : ℝ) * m.dt) ((b : ℝ) * m.dt + m.dt)) :
      z ∈ Set.Ioo 0 (((r + 1 : ℕ) : ℝ) * m.dt) := by
    refine ⟨(mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le).trans_lt hz.1, hz.2.trans_le ?_⟩
    rw [← ht]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) m.dt_pos.le
  refine ⟨mul_nonneg (div_nonneg (h₂.trans (le_max_left _ _)) (by norm_num)) m.dt_pos.le, ?_, ?_⟩
  · intro k hk
    calc
      _ ≤ M₂ * m.dt / 2 := abs_oldTimeDefect_le m.dt_pos hf (fun z hz => hb₂ z (hspan k k hk hz))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_max_left M₂ M₃) m.dt_pos.le]
  · intro k hk
    have hlt : (k : ℝ) * m.dt < ((k + 1 : ℕ) : ℝ) * m.dt := by rw [ht]; linarith [m.dt_pos]
    calc
      _ ≤ (M₃ * m.dt / 2) * (((k + 1 : ℕ) : ℝ) * m.dt - (k : ℝ) * m.dt) :=
        abs_sub_oldTimeDefect_le m.dt_pos hlt (hf.differentiable (by norm_num)) hdf
          (fun z hz => hb₃ z (hspan k (k + 1) (by omega) hz))
      _ = (m.dt ^ 2 / 2) * M₃ := by rw [ht]; ring
      _ ≤ (m.dt ^ 2 / 2) * max M₂ M₃ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = _ := by ring

/-- The inward Taylor defect on the new layer satisfies both rate bounds
from third spatial and mixed time-space derivatives on the physical strip. -/
theorem waterBoundary_fluxDefect_rate {s : WaterSide} {r : ℕ} {w wt : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) :
    let x := s.point m
    let y := s.inward m
    let I := Set.Icc m.dt (((r + 1 : ℕ) : ℝ) * m.dt)
    (∀ t ∈ I, ContDiff ℝ 3 (w t)) →
    (∀ t ∈ I, ∀ z ∈ Set.uIoo x y, |iteratedDeriv 3 (w t) z| ≤ C) →
    (∀ t ∈ I, HasDerivAt (fun u => w u x) (wt t x) t) →
    (∀ t ∈ I, HasDerivAt (fun u => w u y) (wt t y) t) →
    (∀ t ∈ I, HasDerivAt (fun u => deriv (w u) x) (deriv (wt t) x) t) →
    (∀ t ∈ I, HasDerivAt (fun u => iteratedDeriv 2 (w u) x) (iteratedDeriv 2 (wt t) x) t) →
    (∀ t ∈ I, ContDiff ℝ 3 (wt t)) →
    (∀ t ∈ I, ∀ z ∈ Set.uIoo x y, |iteratedDeriv 3 (wt t) z| ≤ C) →
    PrefixRate r m.dt ((C / 6) * m.dx ^ 2)
      (fun k => halfCellFluxDefect m.dx x y (w (((k + 1 : ℕ) : ℝ) * m.dt))) := by
  dsimp only
  intro hreg hbound hx hy h₁ h₂ hregt hboundt
  have hxy : |s.inward m - s.point m| = m.dx := by
    cases s
    · simpa only [WaterSide.inward, WaterSide.point, sub_zero] using abs_of_pos m.dx_pos
    · simpa only [WaterSide.inward, WaterSide.point, sub_sub_cancel_left, abs_neg] using abs_of_pos m.dx_pos
  let τ (k : ℕ) := ((k + 1 : ℕ) : ℝ) * m.dt
  have hstep (k : ℕ) : τ (k + 1) = τ k + m.dt := by dsimp [τ]; push_cast; ring
  have htime (k : ℕ) (hk : k ≤ r) : τ k ∈ Set.Icc m.dt (τ r) := by
    constructor
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k) m.dt_pos.le
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) m.dt_pos.le
  refine ⟨mul_nonneg (div_nonneg hC (by norm_num)) (sq_nonneg _), ?_, ?_⟩
  · intro k hk
    have h := abs_halfCellFluxDefect_le m.dx_pos hxy (hreg _ (htime k hk)) (hbound _ (htime k hk))
    convert h using 1; ring
  · intro k hk
    have hi : Set.Icc (τ k) (τ (k + 1)) ⊆ Set.Icc m.dt (τ r) :=
      fun _ hu => ⟨(htime k hk.le).1.trans hu.1, hu.2.trans (htime _ (by omega)).2⟩
    have hlt : τ k < τ (k + 1) := by rw [hstep]; linarith [m.dt_pos]
    have h := abs_sub_halfCellFluxDefect_le m.dx_pos hxy hlt
      (fun t ht => hx t (hi ht)) (fun t ht => hy t (hi ht))
      (fun t ht => h₁ t (hi ht)) (fun t ht => h₂ t (hi ht))
      (fun t ht => hregt t (hi ⟨ht.1.le, ht.2.le⟩)) (fun t ht => hboundt t (hi ⟨ht.1.le, ht.2.le⟩))
    convert h using 1
    rw [hstep]; ring

/-- The mismatch is a genuine spatial increment, not a difference of two
independently bounded O(1) coefficients. The orientation is the same on
the left and the right. -/
theorem waterBoundary_dwN_sub_face {s : WaterSide} {k : ℕ} :
    dwN pm ex.Wex k (s.node m) - dwFace pm ex.Wex k (s.face m) =
      (1 / 2 : ℝ) * (dwN pm ex.Wex k (s.node m) - dwN pm ex.Wex k (s.neighbor m)) := by
  have hj : m.M - 1 + 1 = m.M := by have := m.hM; omega
  cases s <;> simp only [WaterSide.node, WaterSide.face, WaterSide.neighbor, dwFace, avg, hj] <;> ring

theorem waterBoundary_mismatch_rate {s : WaterSide} {r : ℕ} {C : ℝ}
    (h : PrefixRate r m.dt (C * m.dx) (fun k =>
      dwN pm ex.Wex k (s.node m) - dwN pm ex.Wex k (s.neighbor m))) :
    PrefixRate r m.dt ((C / 2) * m.dx) (fun k => dwN pm ex.Wex k (s.node m) - dwFace pm ex.Wex k (s.face m)) := by
  have h' := (h.const_mul (a := 1 / 2) (by norm_num)).congr
    (fun k _ => (waterBoundary_dwN_sub_face (m := m) (pm := pm) (ex := ex) (s := s) (k := k)).symm)
  convert h' using 1; ring

/-- The source shift contains only the old-layer sensitivities times the
exact new-minus-old T/Ca increments. -/
theorem waterBoundary_sourceShift_rate {r j : ℕ} {CT CC MT MC : ℝ}
    (hT : PrefixRate r m.dt CT (fun k => dTGamN pm ex.Tex ex.Caex ex.Wex k j))
    (hC : PrefixRate r m.dt CC (fun k => HGamN pm ex.Tex ex.Caex ex.Wex k j))
    (ht : PrefixRate r m.dt (MT * m.dt) (fun k => ex.Tex (k + 1) j - ex.Tex k j))
    (hc : PrefixRate r m.dt (MC * m.dt) (fun k => ex.Caex (k + 1) j - ex.Caex k j)) :
    PrefixRate r m.dt ((2 * CT * MT + 2 * CC * MC) * m.dt)
      (fun k => gamLin pm ex.Tex ex.Caex ex.Wex k j - gamN pm ex.Tex ex.Caex ex.Wex k j) := by
  have h := ((hT.mul ht).add (hC.mul hc)).congr
    (v := fun k => gamLin pm ex.Tex ex.Caex ex.Wex k j - gamN pm ex.Tex ex.Caex ex.Wex k j)
    (fun k _ => by unfold gamLin; ring)
  convert h using 1; ring

/-- Conditional pointwise and adjacent-step estimates for the actual
free-water boundary channel. The inputs are separate analytic rates for
storage, face diffusivity and primitive defects; none is a bound on
the assembled `R3Lex`/`R3Rex`. In particular `Cm` measures the O(dx)
nodal-to-face mismatch and its O(dx·dt) increment. -/
theorem scaled_waterBoundaryResidual_rate {s : WaterSide} {w : ℝ → ℝ → ℝ} {r : ℕ}
    (d : WaterBoundaryExact m pm ex s w r) (hmesh : m.dx ≤ 1)
    {Cs Ct Ca Cm C2 Cq Cg Ce : ℝ} :
    let j := s.node m
    let x := s.point m
    let t := fun k : ℕ => (k : ℝ) * m.dt
    let A := fun k => dwFace pm ex.Wex k (s.face m)
    let Q := fun k => iteratedDeriv 2 (w (t k)) x
    PrefixRate r m.dt Cs (fun k => rhoSN pm ex.Wex k j) →
    PrefixRate r m.dt (Ct * m.dt) (fun k => oldTimeDefect m.dt (fun u => w u x) (t k)) →
    PrefixRate r m.dt Ca A →
    PrefixRate r m.dt (Cm * m.dx) (fun k => dwN pm ex.Wex k j - A k) →
    PrefixRate r m.dt C2 Q →
    PrefixRate r m.dt (Cq * m.dt) (fun k => Q (k + 1) - Q k) →
    PrefixRate r m.dt (Cg * m.dt) (fun k => gamLin pm ex.Tex ex.Caex ex.Wex k j - gamN pm ex.Tex ex.Caex ex.Wex k j) →
    PrefixRate r m.dt (Ce * m.dx ^ 2) (fun k => halfCellFluxDefect m.dx x (s.inward m) (w (t (k + 1)))) →
    PrefixRate r m.dt ((Cs * Ct + Ca * Cq + Cg / 2 + Cm * C2 + 2 * Ca * Ce) * (m.dx ^ 2 + m.dt))
      (fun k => m.dx / 2 * s.residual m pm ex k) := by
  dsimp only
  intro hs ht ha hm htwo hq hg he
  have hd := (((hs.mul ht).add (hm.mul htwo)).sub (ha.mul hq)).sub hg
  have hb := (hd.const_mul (a := m.dx / 2) (div_nonneg m.dx_pos.le (by norm_num))).sub (ha.mul he)
  refine (hb.mono m.dt_pos.le ?_).congr (fun k hk => (scaled_waterBoundaryResidual_eq d hk).symm)
  have hCt := nonneg_of_mul_nonneg_left ht.nonneg m.dt_pos
  have hCm := nonneg_of_mul_nonneg_left hm.nonneg m.dx_pos
  have hCq := nonneg_of_mul_nonneg_left hq.nonneg m.dt_pos
  have hCg := nonneg_of_mul_nonneg_left hg.nonneg m.dt_pos
  have hCe := nonneg_of_mul_nonneg_left he.nonneg (pow_pos m.dx_pos 2)
  have hT : 0 ≤ Cs * Ct + Ca * Cq + Cg / 2 := add_nonneg
    (add_nonneg (mul_nonneg hs.nonneg hCt) (mul_nonneg ha.nonneg hCq)) (div_nonneg hCg (by norm_num))
  have hX : 0 ≤ Cm * C2 + 2 * Ca * Ce := add_nonneg (mul_nonneg hCm htwo.nonneg)
    (mul_nonneg (mul_nonneg (by norm_num) ha.nonneg) hCe)
  calc
    _ = (Cs * Ct + Ca * Cq + Cg / 2) * (m.dx * m.dt)
        + (Cm * C2 + 2 * Ca * Ce) * m.dx ^ 2 := by ring
    _ ≤ (Cs * Ct + Ca * Cq + Cg / 2) * m.dt
        + (Cm * C2 + 2 * Ca * Ce) * m.dx ^ 2 := by
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmesh m.dt_pos.le
    _ ≤ _ := by
      calc
        _ ≤ (Cs * Ct + Ca * Cq + Cg / 2) * (m.dx ^ 2 + m.dt)
            + (Cm * C2 + 2 * Ca * Ce) * (m.dx ^ 2 + m.dt) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hT)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right m.dt_pos.le) hX)
        _ = _ := by ring

end FVMNew.E2E
