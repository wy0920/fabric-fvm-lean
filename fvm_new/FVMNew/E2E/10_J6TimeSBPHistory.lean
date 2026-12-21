import FVMNew.E2E.«10_J6TimeSBP»
import FVMNew.E2E.«09c_OldGradient»
import FVMNew.E2E.«10_J6FluxVariationHeat»
import FVMNew.E2E.«10_TestedPrefix»

/-! # Converting three weighted face rate estimates into a J6 history estimate

Young's parameter is shared across the three fields. The sum of their raw
squared gradients is exactly `oldGrad (k+1)`; its energy is measured with the
coefficients at `k`. No box at the tested new layer is needed for this step.
-/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Squared face norm of the forward difference of a time-indexed flux. -/
def j6FluxRateSq (m : MeshSpec) (G : ℕ → Grid) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range m.M, ((G (k+1) j - G k j)/m.dt)^2

theorem abs_j6History_young (m : MeshSpec) (G e : ℕ → Grid) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |j6History m G e k| ≤ δ * j6FluxRateSq m G k + (1 / (4 * δ)) * normDxSq m (e (k+1)) := by
  let a j := (G (k+1) j - G k j)/m.dt
  let b := dxDiff m.dx (e (k+1))
  have hs := (Finset.abs_sum_le_sum_abs (fun j => a j * b j) (Finset.range m.M)).trans
    (Finset.sum_le_sum (fun j _ => (young_abs_le (a := a j) (b := b j) hδ)))
  unfold j6History; rw [abs_mul, abs_of_pos m.dx_pos]
  refine (mul_le_mul_of_nonneg_left hs m.dx_pos.le).trans_eq ?_
  simp only [j6FluxRateSq,normDxSq,ipGrad,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,← sq]
  dsimp only [a,b]; ring

/-- Coefficient of the single current `HmacroNext` in the history estimate. -/
def j6HistoryH (h : H1H2H3 m pm) (RT RC RW ε : ℝ) : ℝ :=
  (1 / (4 * (ε / (2 * (1 + RT^2 + RC^2 + RW^2))))) * (2 / j2VolCmin h)

theorem j6HistoryH_nonneg (h : H1H2H3 m pm) (RT RC RW : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 ≤ j6HistoryH h RT RC RW ε := by
  have := j2VolCmin_pos h
  unfold j6HistoryH; positivity

/-- Algebraic last step for the concrete flux-rate estimates: the input estimates
are squared *face norms*, not an estimate of the history or its time prefix. -/
theorem abs_j6History_three_of_rates (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (r : ExactRegularity m pm ex) {k : ℕ} (hk : k ≤ m.N) (box : LayerInExpanded m pm h S k)
    {RT RC RW ε : ℝ} (he : 0 < ε)
    (hT : j6FluxRateSq m (j6GT m pm ex S) k ≤ 2*RT^2*(E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k))
    (hC : j6FluxRateSq m (j6GC m pm ex S) k ≤ 2*RC^2*(E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k))
    (hW : j6FluxRateSq m (j6GW m pm ex S) k ≤ 2*RW^2*(E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k)) :
    |j6History m (j6GT m pm ex S) (errT ex S) k + j6History m (j6GC m pm ex S) (errCa ex S) k
      + j6History m (j6GW m pm ex S) (errW ex S) k| ≤ ε * Tdiss m ex S k + ε * (E0 m ex S k + E0 m ex S (k+1))
        + j6HistoryH h RT RC RW ε * HmacroNext m pm ex S k := by
  let s := 1 + RT^2 + RC^2 + RW^2
  let δ := ε / (2*s)
  let X := E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < δ := div_pos he (by positivity)
  have hang : δ * (2*s) = ε := div_mul_cancel₀ ε (by positivity)
  change _ ≤ 2*RT^2*X at hT
  change _ ≤ 2*RC^2*X at hC
  change _ ≤ 2*RW^2*X at hW
  have ep (i : ℕ) : 0 ≤ E0 m ex S i := add_nonneg (add_nonneg (add_nonneg (normL2Sq_nonneg m _) (normL2Sq_nonneg m _)) (normL2Sq_nonneg m _)) (normXRSq_nonneg m _)
  have hX : 0 ≤ X := add_nonneg (add_nonneg (ep _) (ep _)) (Tdiss_nonneg ex S k)
  have hg := oldGrad_succ_le_Hmacro h ex S r hk box
  let b := 1 / (4*δ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hgrad := mul_le_mul_of_nonneg_left hg hb
  unfold oldGrad at hgrad
  have ut := abs_j6History_young m (j6GT m pm ex S) (errT ex S) k hd
  have uc := abs_j6History_young m (j6GC m pm ex S) (errCa ex S) k hd
  have uw := abs_j6History_young m (j6GW m pm ex S) (errW ex S) k hd
  have rates : δ * (j6FluxRateSq m (j6GT m pm ex S) k + j6FluxRateSq m (j6GC m pm ex S) k + j6FluxRateSq m (j6GW m pm ex S) k) ≤ ε * X := by
    rw [← hang, mul_assoc]; apply mul_le_mul_of_nonneg_left _ hd.le
    dsimp only [s]; linarith only [hT,hC,hW,hX]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  change _ ≤ ε * _ + ε * _ + (b * (2 / j2VolCmin h)) * _
  change _ ≤ δ * _ + b * _ at ut uc uw
  dsimp only [X] at rates
  linarith only [rates,hgrad,ut,uc,uw]

/-- Reindex the history range `0..n-1` into the old-energy prefix `0..n`.
In particular the shifted error `E0 (k+1)` never reaches the new layer `n+1`. -/
theorem j6History_sum_reindex {dt ε C : ℝ} (hdt : 0 ≤ dt) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (f x t g : ℕ → ℝ) (n : ℕ) (hx : ∀ k, 0 ≤ x k) (hg : ∀ k < n, 0 ≤ g k)
    (h : ∀ k < n, |f k| ≤ ε * t k + ε * (x k + x (k+1)) + C * g k) :
    |dt * ∑ k ∈ Finset.range n, f k| ≤ ε * (dt * ∑ k ∈ Finset.range n, t k)
      + (2*ε + C) * (dt * ∑ k ∈ Finset.range (n+1), (j2Lag g k + x k)) := by
  have hs := (Finset.abs_sum_le_sum_abs f (Finset.range n)).trans
    (Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have h₀ : (∑ j ∈ Finset.range n, x j) ≤ ∑ j ∈ Finset.range (n+1), x j := by
    rw [Finset.sum_range_succ]; linarith only [hx n]
  have h₁ : (∑ j ∈ Finset.range n, x (j+1)) ≤ ∑ j ∈ Finset.range (n+1), x j := by
    rw [Finset.sum_range_succ']; linarith only [hx 0]
  have hlag : (∑ j ∈ Finset.range (n+1), j2Lag g j) = ∑ j ∈ Finset.range n, g j := by
    rw [Finset.sum_range_succ']; simp [j2Lag]
  have hgs : 0 ≤ ∑ j ∈ Finset.range n, g j := Finset.sum_nonneg (fun j hj => hg j (Finset.mem_range.mp hj))
  have hxs : 0 ≤ ∑ j ∈ Finset.range (n+1), x j := Finset.sum_nonneg (fun j _ => hx j)
  rw [abs_mul, abs_of_nonneg hdt,Finset.sum_add_distrib,hlag]
  rw [mul_left_comm ε dt, mul_left_comm (2*ε+C) dt, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hdt
  linarith only [hs, mul_le_mul_of_nonneg_left h₀ he, mul_le_mul_of_nonneg_left h₁ he,
    mul_nonneg he hgs, mul_nonneg hc hxs]

/-- Combined history coefficient with the three physical flux rates. -/
def j6HistoryCE (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) (ε : ℝ) :=
  2*ε + j6HistoryH h (j6HeatRate h reg) (j6VaporRate h reg) (j6WaterRate h reg) ε

theorem j6HistoryCE_nonneg (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex)
    {ε : ℝ} (he : 0 < ε) : 0 ≤ j6HistoryCE h reg ε :=
  add_nonneg (mul_nonneg (by norm_num) he.le) (j6HistoryH_nonneg h _ _ _ he)

/-- Strict history of J6 on an actual tested prefix, including the empty strict
history at `r = 0` and the final flux layer at `r = N-1`. -/
theorem abs_j6History_prefix_closed {h : H1H2H3 m pm} {tb : TruncationBounds} {ex : ExactSolutionData m pm}
    {S : FourVarSolution m pm} {E : ℝ} {r : ℕ} (p : TestedPrefix h tb ex S E r)
    (reg : ExactRegularity m pm ex) (hdx : m.dx < 1) {ε : ℝ} (he : 0 < ε) :
    |m.dt * ∑ k ∈ Finset.range r, (j6History m (j6GT m pm ex S) (errT ex S) k + j6History m (j6GC m pm ex S) (errCa ex S) k
      + j6History m (j6GW m pm ex S) (errW ex S) k)| ≤ ε * (m.dt * ∑ k ∈ Finset.range r, Tdiss m ex S k)
      + j6HistoryCE h reg ε * (m.dt * ∑ k ∈ Finset.range (r+1), (j2Lag (HmacroNext m pm ex S) k + E0 m ex S k)) := by
  apply j6History_sum_reindex m.dt_pos.le he.le (j6HistoryH_nonneg h _ _ _ he) _ _ _ _ r (E0_nonneg ex S)
  · intro k hk
    exact HmacroNext_nonneg h ex S k (p.box hk.le) (fun _ hi => (tested_node_x hi).1) (fun _ hi => (tested_node_x hi).2)
      (mul_nonneg (Nat.cast_nonneg _) m.dt_pos.le) (node_t_le m (hk.trans p.time_lt).le)
  · intro k hk
    exact abs_j6History_three_of_rates h ex S reg (hk.trans p.time_lt).le (p.box hk.le) he
      (j6GT_rate_sq h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh hdx.le p.time_lt hk p.previous)
      (j6GC_rate_sq h tb ex S reg p.ranges p.quad p.energy_nonneg p.mesh hdx.le p.time_lt hk p.previous)
      (j6GW_rate_sq h tb ex S reg p.ranges p.energy_nonneg p.mesh hdx p.time_lt hk p.previous)

end FVMNew.E2E
