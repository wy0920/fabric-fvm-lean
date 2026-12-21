import FVMNew.E2E.«11_LocalSchemeRows»

/-! Local-time form of the tested scheme. All constants and time steps refer
to the original mesh; no equations on unconstructed future layers are assumed. -/
set_option maxHeartbeats 1000000
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
namespace PrefixRows
variable {m : MeshSpec} {pm : PhysModel} {r : ℕ}
variable {ex : ExactSolutionData m pm} {S : FourVarSolution m pm}

theorem radial_master_terms_le_J1 (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    (2 / m.Rf ^ 2) * normXRSq m (fun j => dtErrEta m ex S k j)
      + (pm.df / (m.Rf ^ 2 * m.dt)) *
          (normDrXRSq m (fun j => errEta ex S (k + 1) j)
            - normDrXRSq m (fun j => errEta ex S k j))
      ≤ J1flux m pm ex S k + J1rad m pm ex S k := by
  let α : ℝ := 2 / m.Rf ^ 2
  let β : ℝ := pm.df / (m.Rf ^ 2 * m.dt)
  let A : ℕ → ℝ := fun j => normRadSq m (dtErrEta m ex S k j)
  let B : ℕ → ℝ := fun j => normDrRadSq m (errEta ex S (k + 1) j)
  let C : ℕ → ℝ := fun j => normDrRadSq m (errEta ex S k j)
  have hsum := Finset.sum_le_sum (s := Finset.range (m.M + 1)) (fun j hj => by
    have hjle : j ≤ m.M := by
      have := Finset.mem_range.mp hj
      omega
    have h := lemma3_radial_dt_eng (m := m) (pm := pm) S hyp hs ex hk hjle
    exact mul_le_mul_of_nonneg_left h
      (mul_nonneg m.dx_pos.le (FVM.trapW_nonneg m.M j)))
  have hsum' : m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (α * A j + β * (B j - C j)))
      ≤ m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
          + α * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i))) := by
    simpa [α, β, A, B, C, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hsum
  have hEq := range_weighted_combination (m.M + 1) (fun j => FVM.trapW m.M j)
    A B C α β
  have hEqdx := congrArg (fun t => m.dx * t) hEq
  have hEqdx' : m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (α * A j + β * (B j - C j)))
      = α * (m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * A j)
        + β * ((m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * B j)
          - m.dx * ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * C j) := by
    calc
      m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
          * (α * A j + β * (B j - C j)))
          = m.dx * (α * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * A j)
              + β * ((∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * B j)
                - ∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j * C j)) := hEqdx
      _ = _ := by ring
  have hL : α * normXRSq m (fun j => dtErrEta m ex S k j)
        + β * (normDrXRSq m (fun j => errEta ex S (k + 1) j)
            - normDrXRSq m (fun j => errEta ex S k j))
      = m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (α * A j + β * (B j - C j))) := by
    simp only [normXRSq, normDrXRSq, A, B, C]
    exact hEqdx'.symm
  have hsplit : (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
          + α * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)))
      = (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
          * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr))
        + α * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
          * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hR : m.dx * (∑ j ∈ Finset.range (m.M + 1), FVM.trapW m.M j
        * (qEta m pm ex S k j * dtErrEta m ex S k j m.Mr
          + α * (∑ i ∈ Finset.range m.Mr,
              e2eRadW m i * R4exInt m pm ex k j i * dtErrEta m ex S k j i)))
      = J1flux m pm ex S k + J1rad m pm ex S k := by
    unfold J1flux J1rad
    rw [hsplit]
    ring
  change α * normXRSq m (fun j => dtErrEta m ex S k j)
      + β * (normDrXRSq m (fun j => errEta ex S (k + 1) j)
        - normDrXRSq m (fun j => errEta ex S k j)) ≤ _
  rw [hL]
  exact hsum'.trans_eq hR

theorem weighted_energy_interior_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * muT m pm S k j * dtErrT m ex S k j
        * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
            + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                * dtDiff m.dt ex.Tex k j
            + R1ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (muT m pm S k j * dtErrT m ex S k j
              * (cvN m pm S.W S.Cfp k j * dtErrT m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * muT m pm S k j * dtErrT m ex S k j
          * (rhsTInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
              - rhsTInt m pm S.T S.Ca S.W S.Cfp k j
              + (cvN m pm S.W S.Cfp k j - cvN m pm ex.Wex ex.Cfex k j)
                  * dtDiff m.dt ex.Tex k j
              + R1ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [energy_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

theorem weighted_vapor_interior_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * muC m pm S k j * dtErrCa m ex S k j
        * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
            - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
            + (epsN pm S.W k j - epsN pm ex.Wex k j)
                * dtDiff m.dt ex.Caex k j
            + R2ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (muC m pm S k j * dtErrCa m ex S k j
              * (epsN pm S.W k j * dtErrCa m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * muC m pm S k j * dtErrCa m ex S k j
          * (rhsCaInt m pm ex.Tex ex.Caex ex.Wex ex.Cfex k j
              - rhsCaInt m pm S.T S.Ca S.W S.Cfp k j
              + (epsN pm S.W k j - epsN pm ex.Wex k j)
                  * dtDiff m.dt ex.Caex k j
              + R2ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [vapor_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

theorem weighted_water_interior_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * dtErrW m ex S k j
        * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
            - rhsWInt m pm S.T S.Ca S.W k j
            + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                * dtDiff m.dt ex.Wex k j
            + R3ex m pm ex k j) := by
  calc
    m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
        * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
        = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (dtErrW m ex S k j
              * (rhoSN pm S.W k j * dtErrW m ex S k j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * dtErrW m ex S k j
          * (rhsWInt m pm ex.Tex ex.Caex ex.Wex k j
              - rhsWInt m pm S.T S.Ca S.W k j
              + (rhoSN pm S.W k j - rhoSN pm ex.Wex k j)
                  * dtDiff m.dt ex.Wex k j
              + R3ex m pm ex k j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_Icc.mp hj
          rw [free_water_error_interior (m := m) (pm := pm) S hs ex hk hj'.1 hj'.2]
          ring

theorem weighted_energy_left_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx / 2 * (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0
        * (dtErrT m ex S k 0) ^ 2)
      = m.dx / 2 * muT m pm S k 0 * dtErrT m ex S k 0
        * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                * dtDiff m.dt ex.Tex k 0
            + R1Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0 * x)
    (energy_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (cvN m pm S.W S.Cfp k 0 * muT m pm S k 0
        * (dtErrT m ex S k 0) ^ 2)
        = (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0
            * (cvN m pm S.W S.Cfp k 0 * dtErrT m ex S k 0) := by ring
    _ = (m.dx / 2) * muT m pm S k 0 * dtErrT m ex S k 0
          * (rhsTLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsTLeft m pm S.T S.Ca S.W S.Cfp k
              + (cvN m pm S.W S.Cfp k 0 - cvN m pm ex.Wex ex.Cfex k 0)
                  * dtDiff m.dt ex.Tex k 0
              + R1Lex m pm ex k) := h

theorem weighted_energy_right_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx / 2 * (cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M
        * (dtErrT m ex S k m.M) ^ 2)
      = m.dx / 2 * muT m pm S k m.M * dtErrT m ex S k m.M
        * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsTRight m pm S.T S.Ca S.W S.Cfp k
            + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                * dtDiff m.dt ex.Tex k m.M
            + R1Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M * x)
    (energy_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (cvN m pm S.W S.Cfp k m.M * muT m pm S k m.M
        * (dtErrT m ex S k m.M) ^ 2)
        = (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M
            * (cvN m pm S.W S.Cfp k m.M * dtErrT m ex S k m.M) := by ring
    _ = (m.dx / 2) * muT m pm S k m.M * dtErrT m ex S k m.M
          * (rhsTRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsTRight m pm S.T S.Ca S.W S.Cfp k
              + (cvN m pm S.W S.Cfp k m.M - cvN m pm ex.Wex ex.Cfex k m.M)
                  * dtDiff m.dt ex.Tex k m.M
              + R1Rex m pm ex k) := h

theorem weighted_vapor_left_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx / 2 * (epsN pm S.W k 0 * muC m pm S k 0
        * (dtErrCa m ex S k 0) ^ 2)
      = m.dx / 2 * muC m pm S k 0 * dtErrCa m ex S k 0
        * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                * dtDiff m.dt ex.Caex k 0
            + R2Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0 * x)
    (vapor_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (epsN pm S.W k 0 * muC m pm S k 0
        * (dtErrCa m ex S k 0) ^ 2)
        = (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0
            * (epsN pm S.W k 0 * dtErrCa m ex S k 0) := by ring
    _ = (m.dx / 2) * muC m pm S k 0 * dtErrCa m ex S k 0
          * (rhsCaLeft m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsCaLeft m pm S.T S.Ca S.W S.Cfp k
              + (epsN pm S.W k 0 - epsN pm ex.Wex k 0)
                  * dtDiff m.dt ex.Caex k 0
              + R2Lex m pm ex k) := h

theorem weighted_vapor_right_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx / 2 * (epsN pm S.W k m.M * muC m pm S k m.M
        * (dtErrCa m ex S k m.M) ^ 2)
      = m.dx / 2 * muC m pm S k m.M * dtErrCa m ex S k m.M
        * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
            - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
            + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Caex k m.M
            + R2Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M * x)
    (vapor_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (epsN pm S.W k m.M * muC m pm S k m.M
        * (dtErrCa m ex S k m.M) ^ 2)
        = (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M
            * (epsN pm S.W k m.M * dtErrCa m ex S k m.M) := by ring
    _ = (m.dx / 2) * muC m pm S k m.M * dtErrCa m ex S k m.M
          * (rhsCaRight m pm ex.Tex ex.Caex ex.Wex ex.Cfex k
              - rhsCaRight m pm S.T S.Ca S.W S.Cfp k
              + (epsN pm S.W k m.M - epsN pm ex.Wex k m.M)
                  * dtDiff m.dt ex.Caex k m.M
              + R2Rex m pm ex k) := h

theorem weighted_water_left_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx / 2 * (rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2)
      = m.dx / 2 * dtErrW m ex S k 0
        * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
            - rhsWLeft m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                * dtDiff m.dt ex.Wex k 0
            + R3Lex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * dtErrW m ex S k 0 * x)
    (free_water_error_left (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (rhoSN pm S.W k 0 * (dtErrW m ex S k 0) ^ 2)
        = (m.dx / 2) * dtErrW m ex S k 0
            * (rhoSN pm S.W k 0 * dtErrW m ex S k 0) := by ring
    _ = (m.dx / 2) * dtErrW m ex S k 0
          * (rhsWLeft m pm ex.Tex ex.Caex ex.Wex k
              - rhsWLeft m pm S.T S.Ca S.W k
              + (rhoSN pm S.W k 0 - rhoSN pm ex.Wex k 0)
                  * dtDiff m.dt ex.Wex k 0
              + R3Lex m pm ex k) := h

theorem weighted_water_right_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    m.dx / 2 * (rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)
      = m.dx / 2 * dtErrW m ex S k m.M
        * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
            - rhsWRight m pm S.T S.Ca S.W k
            + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                * dtDiff m.dt ex.Wex k m.M
            + R3Rex m pm ex k) := by
  have h := congrArg (fun x : ℝ =>
      (m.dx / 2) * dtErrW m ex S k m.M * x)
    (free_water_error_right (m := m) (pm := pm) S hs ex hk)
  calc
    m.dx / 2 * (rhoSN pm S.W k m.M * (dtErrW m ex S k m.M) ^ 2)
        = (m.dx / 2) * dtErrW m ex S k m.M
            * (rhoSN pm S.W k m.M * dtErrW m ex S k m.M) := by ring
    _ = (m.dx / 2) * dtErrW m ex S k m.M
          * (rhsWRight m pm ex.Tex ex.Caex ex.Wex k
              - rhsWRight m pm S.T S.Ca S.W k
              + (rhoSN pm S.W k m.M - rhoSN pm ex.Wex k m.M)
                  * dtDiff m.dt ex.Wex k m.M
              + R3Rex m pm ex k) := h

/- Fixed-mesh prefix version of 08b_MasterAssembly.storage_raw_eq. -/
theorem storage_raw_eq (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    storageInterior m pm ex S k + storageBoundary m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k := by
  have htw : ∀ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j = 1 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hne : ¬ (j = 0 ∨ j = m.M) := by omega
    unfold FVM.trapW
    rw [ite_eq_right hne]
  have hI : storageInterior m pm ex S k
      = m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
        + m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
        + m.dx * ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
    unfold storageInterior
    have hsum : (∑ j ∈ Finset.Icc 1 (m.M - 1),
          (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2
            + epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2
            + rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2))
        = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
          * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
          + ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
      conv_lhs => rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hA : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (cvN m pm S.W S.Cfp k j * muT m pm S k j * (dtErrT m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      have hB : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (epsN pm S.W k j * muC m pm S k j * (dtErrCa m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      have hC : (∑ j ∈ Finset.Icc 1 (m.M - 1),
            rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2)
          = ∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j
            * (rhoSN pm S.W k j * (dtErrW m ex S k j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htw j hj]
        ring
      rw [hA, hB, hC]
    rw [hsum]
    ring
  have hE := weighted_energy_interior_eq (m := m) (pm := pm) S hs ex hk
  have hC := weighted_vapor_interior_eq (m := m) (pm := pm) S hs ex hk
  have hW := weighted_water_interior_eq (m := m) (pm := pm) S hs ex hk
  have hIraw : storageInterior m pm ex S k = storageInteriorRaw m pm ex S k := by
    rw [hI, hE, hC, hW]
    unfold storageInteriorRaw
    simp_rw [Finset.mul_sum]
    simp_rw [mul_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hB : storageBoundary m pm ex S k = storageBoundaryRaw m pm ex S k := by
    have hEL := weighted_energy_left_eq (m := m) (pm := pm) S hs ex hk
    have hER := weighted_energy_right_eq (m := m) (pm := pm) S hs ex hk
    have hCL := weighted_vapor_left_eq (m := m) (pm := pm) S hs ex hk
    have hCR := weighted_vapor_right_eq (m := m) (pm := pm) S hs ex hk
    have hWL := weighted_water_left_eq (m := m) (pm := pm) S hs ex hk
    have hWR := weighted_water_right_eq (m := m) (pm := pm) S hs ex hk
    unfold storageBoundary storageBoundaryRaw
    linear_combination hEL + hER + hCL + hCR + hWL + hWR
  rw [hIraw, hB]

theorem storageLhs_eq_raw (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) (ex : ExactSolutionData m pm)
    {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    storageLhs m pm ex S k
      = storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k := by
  rw [storageLhs_eq_interior_add_boundary S ex k]
  exact storage_raw_eq S hs ex hk

theorem masterLHS_le_storage_raw_add_J1flux_rad (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    masterLHS m pm ex S k
      ≤ storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + (J1flux m pm ex S k + J1rad m pm ex S k) := by
  have hrad := radial_master_terms_le_J1 (m := m) (pm := pm) hyp ex S hs hk
  rw [masterLHS_eq, storageLhs_eq_raw S hs ex hk]
  linarith

theorem masterLHS_add_J1gam_le_storage_raw_add_J1 (hyp : H1H2H3 m pm)
    (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (hs : SchemeOnPrefix m pm S r) {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    masterLHS m pm ex S k + J1gam m pm ex S k
      ≤ storageInteriorRaw m pm ex S k + storageBoundaryRaw m pm ex S k
        + J1 m pm ex S k := by
  have h := masterLHS_le_storage_raw_add_J1flux_rad (m := m) (pm := pm)
    hyp ex S hs hk
  rw [J1_eq_components]
  linarith

/- Fixed-mesh prefix version of 08b_MasterAssembly.master_tested_ineq. -/
theorem master_tested_ineq (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (hs : SchemeOnPrefix m pm S r) {k : ℕ} (hk : k < m.N) (hkr : k ≤ r := by omega) :
    MasterInequalityTarget m pm ex S k := by
  have h := masterLHS_add_J1gam_le_storage_raw_add_J1 hyp ex S hs hk
  rw [storage_raw_eq_master_terms] at h
  unfold MasterInequalityTarget Jsum7
  linarith only [h]
end PrefixRows
end FVMNew.E2E
