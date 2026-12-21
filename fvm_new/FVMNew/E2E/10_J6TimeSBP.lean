import FVMNew.E2E.«10_J6TimeSBPFlux»
import FVMNew.E2E.«09c_CleanJ4»
import FVMNew.E2E.«09d_CleanJ7»
import FVMNew.E2E.«08b_MasterAssembly»
import FVMNew.H3SBP

/-! # Space and time summation by parts on the actual J6Master prefix

Fluxes use the compact numerical-minus-exact coefficient convention. The
outer minus in `J6Master` thus gives a positive terminal pairing, negative
flux history, positive weight-gradient correction and negative vapor endpoint
remainder. The history at index `k` only uses flux layers `k,k+1`; its range
stops one step before the terminal flux. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

/-- Raw terminal face pairing in a single macro equation. -/
def j6Terminal (m : MeshSpec) (G e : ℕ → Grid) (n : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range m.M, G n j * dxDiff m.dx (e (n+1)) j

/-- `k` is the lower layer of the coefficient time difference. -/
def j6History (m : MeshSpec) (G e : ℕ → Grid) (k : ℕ) : ℝ :=
  m.dx * ∑ j ∈ Finset.range m.M, ((G (k+1) j - G k j) / m.dt) * dxDiff m.dx (e (k+1)) j

private def stepPair (m : MeshSpec) (G e : ℕ → Grid) (k : ℕ) :=
  m.dx * ∑ j ∈ Finset.range m.M, G k j * ((dxDiff m.dx (e (k+1)) j - dxDiff m.dx (e k) j) / m.dt)

private theorem commuteSum (m : MeshSpec) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    m.dt * (∑ k ∈ Finset.range n, m.dx * ∑ j ∈ Finset.range m.M, f k j) =
      m.dx * ∑ j ∈ Finset.range m.M, m.dt * ∑ k ∈ Finset.range n, f k j := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; ring

private theorem stepPair_sbp (m : MeshSpec) (G e : ℕ → Grid) (h0 : ∀ j ≤ m.M, e 0 j = 0) (n : ℕ) :
    m.dt * (∑ k ∈ Finset.range (n+1), stepPair m G e k) = j6Terminal m G e n - m.dt * ∑ k ∈ Finset.range n, j6History m G e k := by
  unfold stepPair j6Terminal j6History
  rw [commuteSum, commuteSum, ← mul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (m.dx * ·)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hz : dxDiff m.dx (e 0) j = 0 := by simp [dxDiff,h0 j hj'.le,h0 (j+1) hj']
  simpa only [mul_one,sub_self,zero_div,mul_zero,add_zero] using
    (time_sbp_dt (w := fun k => G k j) (b := fun _ => (1:ℝ)) (v := fun k => dxDiff m.dx (e k) j) m.dt_pos.ne' hz n)

/-- Spatial Leibniz corrections for the two nonconstant multipliers.
There is no corresponding W term, whose multiplier is one. -/
def j6SpatialCorr (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :=
  m.dx * ∑ j ∈ Finset.range m.M,
    (DeltaKeFace m pm ex S k j * dxDiff m.dx (ex.Tex (k+1)) j * avg (dtErrT m ex S k) j * dxDiff m.dx (muT m pm S k) j
    + DeltaDface m pm ex S k j * dxDiff m.dx (ex.Caex (k+1)) j * avg (dtErrCa m ex S k) j * dxDiff m.dx (muC m pm S k) j)

private theorem step_sbp (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    J6Master m pm ex S k = stepPair m (j6GT m pm ex S) (errT ex S) k + stepPair m (j6GC m pm ex S) (errCa ex S) k
      + stepPair m (j6GW m pm ex S) (errW ex S) k + (j6SpatialCorr m pm ex S k - J6bnd m pm ex S k) := by
  rw [J6Master,J6_eq_vol_add_bnd,J6vol_sbp]
  unfold stepPair j6SpatialCorr j6GT j6GC j6GW
  simp only [dxDiff_mul_eq, dxDiff_dtErrT, dxDiff_dtErrCa, dxDiff_dtErrW, mul_add, Finset.sum_add_distrib]
  simp only [← mul_assoc]
  ring

/-- Time prefix of the paper-sign tested J6. No coefficient or identity is supplied
as an input. Initial matching is needed only on physical nodes. -/
theorem J6Master_prefix_sbp (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hi : InitialMatch ex S) (n : ℕ) :
    m.dt * (∑ k ∈ Finset.range (n+1), J6Master m pm ex S k) =
      j6Terminal m (j6GT m pm ex S) (errT ex S) n + j6Terminal m (j6GC m pm ex S) (errCa ex S) n
      + j6Terminal m (j6GW m pm ex S) (errW ex S) n
      - m.dt * (∑ k ∈ Finset.range n, (j6History m (j6GT m pm ex S) (errT ex S) k
        + j6History m (j6GC m pm ex S) (errCa ex S) k + j6History m (j6GW m pm ex S) (errW ex S) k))
      + m.dt * (∑ k ∈ Finset.range (n+1), (j6SpatialCorr m pm ex S k - J6bnd m pm ex S k)) := by
  simp only [step_sbp m pm ex S, Finset.sum_add_distrib, mul_add]
  rw [stepPair_sbp m _ _ (fun _ hj => errT_zero_of_initialMatch hi hj),
    stepPair_sbp m _ _ (fun _ hj => errCa_zero_of_initialMatch hi hj),
    stepPair_sbp m _ _ (fun _ hj => errW_zero_of_initialMatch hi hj)]
  ring

/-- The exact diffusivity in the implemented face coefficient is the arithmetic
average of its two exact nodal values. Hence the formal endpoint identity has
no midpoint consistency term. After the right endpoint orientation is taken
into account both slope products in `J6bnd` have negative sign. -/
theorem J6bnd_eq_endpoint_grad (h : H1H2H3 m pm) (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hr : ExactInRanges m pm h ex) {k : ℕ} (hk : k ≤ m.N) (box : LayerInExpanded m pm h S k) :
    J6bnd m pm ex S k = - ((pm.Da / pm.tau) * h.epsSlope * m.dx / 2) *
      (dxDiff m.dx (errW ex S k) 0 * dxDiff m.dx (ex.Caex (k+1)) 0 * muC m pm S k 0 * dtErrCa m ex S k 0
      + dxDiff m.dx (errW ex S k) (m.M-1) * dxDiff m.dx (ex.Caex (k+1)) (m.M-1) * muC m pm S k m.M * dtErrCa m ex S k m.M) := by
  have hM := m.hM
  have hs : m.M-1+1 = m.M := by omega
  have face (j : ℕ) (hj : j < m.M) : Dface pm S.W k j - Dface pm ex.Wex k j = (pm.Da / pm.tau) * h.epsSlope * avg (errW ex S k) j := DeltaDface_eq_avg_errW h ex S hr hk box hj
  unfold J6bnd
  rw [Dnode_sub_ex_eq h ex S hr hk box (Nat.zero_le _), Dnode_sub_ex_eq h ex S hr hk box le_rfl,
      face 0 (by omega), face (m.M-1) (by omega)]
  unfold avg dxDiff
  rw [hs]
  field_simp [m.dx_pos.ne']
  ring

end FVMNew.E2E
