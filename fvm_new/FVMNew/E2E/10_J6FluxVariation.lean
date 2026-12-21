import FVMNew.E2E.«10_J6FluxVariationNorm»
import FVMNew.E2E.«09c_J4DiffClosed»

noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

theorem j6_avg_bound (f g : Grid) {j : ℕ} (h0 : |f j| ≤ g j) (h1 : |f (j+1)| ≤ g (j+1)) :
    |avg f j| ≤ avg g j := (abs_avg_le f j).trans (by unfold avg; linarith only [h0,h1])

theorem j6_strict_water_box (hyp : H1H2H3 m pm) (tb : TruncationBounds)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (hrange : ExactInRanges m pm hyp ex)
    {E : ℝ} (hE : 0 ≤ E) {k : ℕ} (hmain : MainH1Bound m pm ex S E k)
    (hcond : AprioriStepCond m pm hyp tb E) (hdx : m.dx < 1) (hk : k ≤ m.N)
    {i : ℕ} (hi : i ≤ m.M) :
    S.W k i ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) ∧
    ex.Wex k i ∈ Set.Ioo (hyp.Wmin - hyp.delta) (hyp.Wmax + hyp.delta) := by
  have he := (apriori_Linf_all hyp tb ex S hE hmain hcond).2.2 i hi
  have hs : Real.sqrt m.dx < 1 := by nlinarith [Real.sq_sqrt m.dx_pos.le]
  have hlt : hyp.delta * Real.sqrt m.dx < hyp.delta := by
    simpa using mul_lt_mul_of_pos_left hs hyp.delta_pos
  change |ex.Wex k i - S.W k i| ≤ hyp.delta * Real.sqrt m.dx at he
  have hx := hrange.W_mem k hk i hi
  have := abs_le.mp he
  exact ⟨⟨by linarith [hx.1, this.2], by linarith [hx.2, this.1]⟩,
    ⟨by linarith [hx.1, hyp.delta_pos], by linarith [hx.2, hyp.delta_pos]⟩⟩

def j6WaterInc (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  dwMeanUpper h + 2 * dwDerivLip h * reg.EWt

theorem j6_dw_node_increment (h : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) {k i : ℕ} (hk : k < m.N) (hi : i ≤ m.M)
    (box : ∀ n ∈ ({k,k+1} : Finset ℕ), S.W n i ∈ Set.Ioo (h.Wmin-h.delta) (h.Wmax+h.delta) ∧
      ex.Wex n i ∈ Set.Ioo (h.Wmin-h.delta) (h.Wmax+h.delta)) :
    |(dwN pm S.W (k+1) i-dwN pm ex.Wex (k+1) i) - (dwN pm S.W k i-dwN pm ex.Wex k i)| ≤
      m.dt * (j6WaterInc h reg * j6Amp ex S k i) := by
  have h0 := box k (by simp)
  have h1 := box (k+1) (by simp)
  let a := dwMean pm (S.W (k+1) i) (S.W k i)
  let b := dwMean pm (ex.Wex (k+1) i) (ex.Wex k i)
  have hs := dwMean_mul_sub h (Set.Ioo_subset_Icc_self h1.1) (Set.Ioo_subset_Icc_self h0.1)
  have he := dwMean_mul_sub h (Set.Ioo_subset_Icc_self h1.2) (Set.Ioo_subset_Icc_self h0.2)
  have hid : (dwN pm S.W (k+1) i-dwN pm ex.Wex (k+1) i) - (dwN pm S.W k i-dwN pm ex.Wex k i) =
      -(a * (m.dt * dtErrW m ex S k i)) + (a-b) * (ex.Wex (k+1) i-ex.Wex k i) := by
    unfold dtErrW errW dwN
    dsimp only [a,b]; field_simp [m.dt_pos.ne']; linarith only [hs, he]
  have H := j6Amp_bounds ex S k i
  have hK := dwDerivLip_nonneg h
  have hM := dwMeanUpper_nonneg h
  have hdt := m.dt_pos.le
  have hab : |a-b| ≤ dwDerivLip h * (2*j6Amp ex S k i) := by
    apply (dwMean_lipschitz_Ioo h h1.1 h0.1 h1.2 h0.2).trans
    apply mul_le_mul_of_nonneg_left _ hK
    rw [abs_sub_comm (S.W (k+1) i),abs_sub_comm (S.W k i)]
    change |errW ex S (k+1) i| + |errW ex S k i| ≤ _
    linarith only [H.1,H.2.1]
  rw [hid]; apply (abs_add_le _ _).trans
  simp only [abs_neg,abs_mul,abs_of_nonneg hdt]
  calc _ ≤ dwMeanUpper h*(m.dt*j6Amp ex S k i)+(dwDerivLip h*(2*j6Amp ex S k i))*(m.dt*reg.EWt) := by
             have ha : |a| ≤ dwMeanUpper h := abs_dwMean_le h h1.1 h0.1
             have hd := H.2.2.2.2.1
             have ht := reg.W_time k hk i hi
             exact add_le_add (mul_le_mul ha (mul_le_mul_of_nonneg_left hd hdt) (mul_nonneg hdt (abs_nonneg _)) hM) (mul_le_mul hab ht (abs_nonneg _) ((abs_nonneg _).trans hab))
       _ = _ := by unfold j6WaterInc; ring

def j6WaterRate (h : H1H2H3 m pm) {ex : ExactSolutionData m pm} (reg : ExactRegularity m pm ex) :=
  j6WaterInc h reg * reg.EW + h.DwLip * reg.EWxt

theorem j6GW_rate_sq (h : H1H2H3 m pm) (tb : TruncationBounds) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (reg : ExactRegularity m pm ex) (hr : ExactInRanges m pm h ex)
    {E : ℝ} (hE : 0 ≤ E) (hc : AprioriStepCond m pm h tb E) (hdx : m.dx < 1)
    {r k : ℕ} (hrN : r < m.N) (hkr : k < r) (ih : IndHyp m pm ex S E r) :
    m.dx * ∑ j ∈ Finset.range m.M, ((j6GW m pm ex S (k+1) j-j6GW m pm ex S k j)/m.dt)^2 ≤
      2*j6WaterRate h reg ^2 * (E0 m ex S k + E0 m ex S (k+1) + Tdiss m ex S k) := by
  apply j6RateSq_of_amp
  intro j hj
  let f := fun n i => dwN pm S.W n i - dwN pm ex.Wex n i
  let A := j6Amp ex S k
  let p := fun n => dxDiff m.dx (ex.Wex (n+1)) j
  have box (n : ℕ) (hn : n ∈ ({k,k+1} : Finset ℕ)) (i : ℕ) (hi : i ≤ m.M) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    exact j6_strict_water_box h tb ex S hr hE (ih n (by omega)) hc hdx (by omega) hi
  have h0 (i : ℕ) (hi : i ≤ m.M) : |f k i| ≤ h.DwLip * A i := by
    have hh := box k (by simp) i hi
    have hl := h.Dw_lip _ _ hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
    apply hl.trans
    rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (j6Amp_bounds ex S k i).1 h.DwLip_nonneg
  have hd (i : ℕ) (hi : i ≤ m.M) : |f (k+1) i - f k i| ≤ m.dt*(j6WaterInc h reg*A i) :=
    j6_dw_node_increment h ex S reg (by omega) hi (fun n hn => box n hn i hi)
  have h0' := j6_avg_bound (f k) (fun i => h.DwLip*A i) (j := j) (h0 j hj.le) (h0 (j+1) hj)
  have hd' := j6_avg_bound (fun i => f (k+1) i - f k i) (fun i => m.dt*(j6WaterInc h reg*A i)) (j := j) (hd j hj.le) (hd (j+1) hj)
  change |DeltaDwFace m pm ex S (k+1) j * p (k+1) - DeltaDwFace m pm ex S k j * p k| ≤ _
  rw [DeltaDwFace_eq_avg,DeltaDwFace_eq_avg]
  change |avg (f (k+1)) j * p (k+1) - avg (f k) j * p k| ≤ _
  have eq : avg (f (k+1)) j * p (k+1) - avg (f k) j * p k =
      avg (fun i => f (k+1) i - f k i) j * p (k+1) + avg (f k) j * (p (k+1)-p k) := by unfold avg; ring
  rw [eq]; apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul]
  have hp : |p (k+1)| ≤ reg.EW := reg.W_slope _ (by omega) _ hj
  have hp' : |p (k+1)-p k| ≤ m.dt*reg.EWxt := reg.W_slope_time _ (by omega) _ hj
  calc _ ≤ avg (fun i => m.dt*(j6WaterInc h reg*A i)) j * reg.EW + avg (fun i => h.DwLip*A i) j * (m.dt*reg.EWxt) := by
            exact add_le_add (mul_le_mul hd' hp (abs_nonneg _) ((abs_nonneg _).trans hd')) (mul_le_mul h0' hp' (abs_nonneg _) ((abs_nonneg _).trans h0'))
       _ = _ := by unfold avg j6WaterRate; dsimp only [A]; ring

end FVMNew.E2E
