import FVMNew.E2E.«10_J6FluxVariationWeight»
import FVMNew.E2E.«09c_CleanJ4»

noncomputable section
open FVM
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def j6VaporScale (h : H1H2H3 m pm) := |(pm.Da/pm.tau)*h.epsSlope|
def j6VaporRange (h : H1H2H3 m pm) := (h.Wmax+h.delta)-(h.Wmin-h.delta)
def j6VaporRate (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  let U := j6VaporScale h
  let V := U * j6VaporRange h
  let W := h.alphaCaMax / (1-pm.eps0)
  U*reg.ECa*W+U*reg.ECaxt*W+(U*|muCTimeA0 h reg|+V*j6WeightSlope (muCTimeACT h) (muCTimeACW h))*reg.ECa

theorem j6GC_rate_sq (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    (hq : ExactCfQuad m pm ex tb) {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx ≤ 1)
    {r k : ℕ} (hrN : r < m.N) (hkr : k < r) (ih : IndHyp m pm ex S E r) :
    m.dx * ∑ j ∈ Finset.range m.M, ((j6GC m pm ex S (k+1) j-j6GC m pm ex S k j)/m.dt)^2 ≤
      2*j6VaporRate h reg ^2 * (E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k) := by
  apply j6RateSq_of_amp
  intro j hj
  have box (n : ℕ) (hn : n ≤ r) := layerInExpanded_of_main h tb ex S hr hq hE hc hdx (by omega : n ≤ m.N) (ih n hn)
  let A := j6Amp ex S k
  let U := j6VaporScale h
  have hU : 0 ≤ U := abs_nonneg _
  have hA : 0 ≤ avg A j := by unfold avg; exact div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have b₀ := box k (by omega)
  have b₁ := box (k+1) (by omega)
  have eq₀ := DeltaDface_eq_avg_errW h ex S hr (by omega : k ≤ m.N) b₀ hj
  have eq₁ := DeltaDface_eq_avg_errW h ex S hr (by omega : k+1 ≤ m.N) b₁ hj
  have hsize : |DeltaDface m pm ex S k j| ≤ U * avg A j := by
    rw [eq₀,abs_mul]; apply mul_le_mul_of_nonneg_left _ hU
    apply (abs_avg_le _ _).trans; unfold avg
    linarith only [(j6Amp_bounds ex S k j).1,(j6Amp_bounds ex S k (j+1)).1]
  have hcap : |DeltaDface m pm ex S k j| ≤ U * j6VaporRange h := by
    rw [eq₀,abs_mul]; apply mul_le_mul_of_nonneg_left _ hU
    have hn (i : ℕ) (hi : i ≤ m.M) : |errW ex S k i| ≤ j6VaporRange h := by
      unfold errW j6VaporRange; rw [abs_le]; have hx := hr.W_mem k (by omega) i hi
      have hpu : S.W k i ≤ h.Wmax+h.delta := b₀.W_high i hi
      have hpl : h.Wmin-h.delta ≤ S.W k i := b₀.W_low i hi
      constructor <;> linarith only [hx.1,hx.2,hpu,hpl,h.delta_pos]
    apply (abs_avg_le _ _).trans; linarith only [hn j hj.le,hn (j+1) hj]
  have hd : |DeltaDface m pm ex S (k+1) j-DeltaDface m pm ex S k j| ≤ m.dt*(U*avg A j) := by
    rw [eq₀,eq₁,← mul_sub,abs_mul]; rw [mul_left_comm]; apply mul_le_mul_of_nonneg_left _ hU
    have hid : avg (errW ex S (k+1)) j-avg (errW ex S k) j = m.dt * avg (dtErrW m ex S k) j := by
      unfold avg dtErrW; field_simp [m.dt_pos.ne']; ring
    rw [hid,abs_mul,abs_of_pos m.dt_pos]; apply mul_le_mul_of_nonneg_left _ m.dt_pos.le
    apply (abs_avg_le _ _).trans; unfold avg
    linarith only [(j6Amp_bounds ex S k j).2.2.2.2.1,(j6Amp_bounds ex S k (j+1)).2.2.2.2.1]
  exact j6_product_increment m.dt_pos.le hA (abs_nonneg _) (by unfold j6WeightSlope; positivity) hsize hcap hd
    (reg.Ca_slope (k+1) (by omega) j hj) (reg.Ca_slope (k+1+1) (by omega) j hj)
    (reg.Ca_slope_time (k+1) (by omega) j hj) (abs_avg_muC_le_max h S (k+1) b₁ hj)
    (j6MuC_inc h ex S reg (by omega) hj b₀ b₁)

end FVMNew.E2E
