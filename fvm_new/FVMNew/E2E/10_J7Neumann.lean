import FVMNew.E2E.«09d_CleanJ7»
import FVMNew.E2E.«09c_TruncationHyp»
import FVMNew.E2E.«09a_CleanJ3»

/-! # The two Neumann channels in `J7`
The sampled boundary residuals already include their half-cell factor. Unlike
the Robin channels they have no numerical multiplier. Time SBP therefore only
differentiates exact data. The terminal endpoint trace and the history traces
use different Sobolev parameters so that the history coefficient is fixed.
-/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def J7Neumann (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ) : ℝ :=
  MacroBoundary.WL.residual m pm ex k * dtErrW m ex S k 0 +
  MacroBoundary.WR.residual m pm ex k * dtErrW m ex S k m.M

def j7NeuL2 (hyp : H1H2H3 m pm) (ε : ℝ) := 2 * (1 / (ε * hyp.DwMin / 4) + 1 / m.L)

def j7NeuHist (hyp : H1H2H3 m pm) := 2 * (2 / hyp.DwMin + (1 + 1 / m.L))

def j7NeuRho (m : MeshSpec) (tb : TruncationBounds) := tb.cmW ^ 2 * (1 + m.Te) / 2

theorem j7NeuL2_nonneg (hyp : H1H2H3 m pm) {ε : ℝ} (hε : 0 < ε) : 0 ≤ j7NeuL2 hyp ε := by
  unfold j7NeuL2
  have := hyp.DwMin_pos; have := m.hL; positivity

theorem j7NeuHist_nonneg (hyp : H1H2H3 m pm) : 0 ≤ j7NeuHist hyp := by
  unfold j7NeuHist
  have := hyp.DwMin_pos; have := m.hL; positivity

theorem j7NeuRho_nonneg (m : MeshSpec) (tb : TruncationBounds) : 0 ≤ j7NeuRho m tb := by
  unfold j7NeuRho
  have := m.hTe; positivity

/-- Absolute two-sided form of the time-SBP kernel, with unit Young parameter. -/
private theorem neu_sbp {a v : ℕ → ℝ} {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    {r : ℕ} (hr : r < m.N) (hv : v 0 = 0) (ha : ∀ k ≤ r, |a k| ≤ c * ρ)
    (hda : ∀ k < r, |a (k+1) - a k| ≤ c * m.dt * ρ) :
    |m.dt * ∑ k ∈ Finset.range (r+1), a k * ((v (k+1) - v k) / m.dt)| ≤
      v (r+1)^2 + m.dt * (∑ k ∈ Finset.range r, v (k+1)^2) + (c * ρ)^2 * (1 + m.Te) / 4 := by
  have one (b : ℕ → ℝ) (hb : ∀ k ≤ r, |b k| ≤ c * ρ)
      (hdb : ∀ k < r, |b (k+1) - b k| ≤ c * m.dt * ρ) :=
    sbp_channel_le m.dt_pos hc hρ (show (0:ℝ) < 1 by norm_num) hv hb hdb (node_t_le m hr.le)
  have hp := one a ha hda
  have hn := one (fun k => -a k) (by simpa only [abs_neg] using ha) (by
    intro k hk
    simpa only [neg_sub_neg, abs_sub_comm (a k) (a (k+1))] using hda k hk)
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, one_mul, mul_one] at hp hn
  exact abs_le.mpr ⟨by linarith only [hn], hp⟩

private theorem neu_node (m : MeshSpec) (j : ℕ) (hj : j ≤ m.M) :
    0 ≤ (j : ℝ) * m.dx ∧ (j : ℝ) * m.dx ≤ m.L := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) m.dx_pos.le, ?_⟩
  cases j with
  | zero => simpa using m.hL.le
  | succ j => exact node_x_succ_le m hj

/-- Trace bound at a new error layer using only the old numerical coefficient box. -/
private theorem neu_trace (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    {k j : ℕ} (hk : k ≤ m.N) (hj : j ≤ m.M) (hb : LayerInExpanded m pm hyp S k)
    {σ : ℝ} (hσ : 0 < σ) :
    (errW ex S (k+1) j)^2 ≤ σ * (2 / hyp.DwMin) * HmacroNext m pm ex S k +
      (1/σ + 1/m.L) * normL2Sq m (errW ex S (k+1)) := by
  have h := dx_gradW_sq_le_HmacroNext hyp ex S hb (neu_node m)
    (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m hk)
  have hd : normDxSq m (errW ex S (k+1)) ≤ (2 / hyp.DwMin) * HmacroNext m pm ex S k := by
    simpa only [normDxSq, ipGrad, sq] using h
  rw [mul_assoc]
  exact (sobolev_sigma m hσ _ hj).trans (add_le_add (mul_le_mul_of_nonneg_left hd hσ.le) le_rfl)

/-- Absolute prefix estimate for the two actual water half-cells. `box` stops at
`r`; the new terminal error remains in its unabsorbed `L²`-term. -/
theorem abs_sum_J7Neumann_le (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (ht : TruncationHyp m pm ex tb) (hm : InitialMatch ex S) {r : ℕ} (hr : r < m.N)
    (box : ∀ k ≤ r, LayerInExpanded m pm hyp S k) {ε : ℝ} (hε : 0 < ε) :
    |m.dt * ∑ k ∈ Finset.range (r+1), J7Neumann m pm ex S k| ≤
      ε * HmacroNext m pm ex S r + j7NeuL2 hyp ε * normL2Sq m (errW ex S (r+1)) +
      j7NeuHist hyp * m.dt * (∑ k ∈ Finset.range r, (HmacroNext m pm ex S k + E0 m ex S (k+1))) +
      j7NeuRho m tb * (m.dx^2 + m.dt)^2 := by
  let ρ := m.dx^2 + m.dt
  let σ := ε * hyp.DwMin / 4
  let H := HmacroNext m pm ex S
  let N := fun k => normL2Sq m (errW ex S (k+1))
  let E := fun k => E0 m ex S (k+1)
  let C := 2/hyp.DwMin + (1 + 1/m.L)
  have hρ : 0 ≤ ρ := add_nonneg (sq_nonneg _) m.dt_pos.le
  have hD := hyp.DwMin_pos
  have hL := m.hL
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hs : σ * (2/hyp.DwMin) = ε/2 := by dsimp [σ]; field_simp; ring
  have hNE (k : ℕ) : N k ≤ E k := by
    dsimp only [E, N, E0]
    linarith only [normL2Sq_nonneg m (errT ex S (k+1)), normL2Sq_nonneg m (errCa ex S (k+1)),
      normXRSq_nonneg m (fun j => errEta ex S (k+1) j)]
  have traceH (k : ℕ) (hk : k < r) (j : ℕ) (hj : j ≤ m.M) :
      (errW ex S (k+1) j)^2 ≤ C * (H k + E k) := by
    have ht₀ : 0 ≤ (k:ℝ)*m.dt := mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le
    have htime := node_t_le m (k := k) (by omega)
    have hH : 0 ≤ H k := HmacroNext_nonneg hyp ex S k (box k hk.le)
      (fun i hi => (neu_node m i hi).1) (fun i hi => (neu_node m i hi).2) ht₀ htime
    have hE := (normL2Sq_nonneg m _).trans (hNE k)
    have p := neu_trace hyp ex S (k := k) (by omega) hj (box k hk.le) (show (0:ℝ)<1 by norm_num)
    simp only [one_mul, div_one] at p
    change _ ≤ (2/hyp.DwMin) * H k + (1 + 1/m.L) * N k at p
    refine p.trans ?_
    have h1 : 0 ≤ 2/hyp.DwMin := by positivity
    have h2 : 0 ≤ 1 + 1/m.L := by positivity
    dsimp only [C]
    nlinarith only [mul_nonneg h1 hE, mul_nonneg h2 hH, mul_le_mul_of_nonneg_left (hNE k) h2]
  have channel (b : MacroBoundary) (hb : b.coeff tb = tb.cmW) (j : ℕ) (hj : j ≤ m.M) :
      |m.dt * ∑ k ∈ Finset.range (r+1), b.residual m pm ex k * dtErrW m ex S k j| ≤
        (ε/2) * H r + (1/σ + 1/m.L) * N r + m.dt * C * (∑ k ∈ Finset.range r, (H k + E k)) +
        (tb.cmW * ρ)^2 * (1+m.Te) / 4 := by
    have h := neu_sbp (m := m) (a := b.residual m pm ex) (v := fun k => errW ex S k j)
      tb.cmW_nonneg hρ hr (errW_zero_of_initialMatch hm hj)
      (fun k hk => by simpa only [hb, ρ] using ht.boundary b k (by omega))
      (fun k hk => by simpa only [hb, ρ] using ht.boundaryDiff b k (by omega))
    have hf := neu_trace hyp ex S hr.le hj (box r le_rfl) hσ
    rw [hs] at hf
    have hh := Finset.sum_le_sum (s := Finset.range r) (fun k hk => traceH k (Finset.mem_range.mp hk) j hj)
    rw [← Finset.mul_sum] at hh
    rw [mul_assoc m.dt C]
    exact h.trans (add_le_add (add_le_add hf (mul_le_mul_of_nonneg_left hh m.dt_pos.le)) le_rfl)
  have h0 := channel .WL rfl 0 (Nat.zero_le _)
  have hM := channel .WR rfl m.M le_rfl
  conv_lhs => simp only [J7Neumann, Finset.sum_add_distrib, mul_add]
  refine (abs_add_le _ _).trans ((add_le_add h0 hM).trans (le_of_eq ?_))
  dsimp only [j7NeuL2, j7NeuHist, j7NeuRho, H, E, N, C, σ, ρ]
  ring

end FVMNew.E2E
