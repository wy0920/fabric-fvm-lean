import FVMNew.E2E.«08a_SBPAndEnergy»
import FVMNew.GronwallFinal
import FVMNew.ZeroInitAbsorb
import FVMNew.EpsLedger
import FVMNew.PreAbsorbGlue

/-!
# E2E 11: Gronwall step

The E2E energy chains feed the same scalar discrete Gronwall lemma that was
verified for the one-scale model.  This module exposes that lemma under the
E2E namespace and will host the final `pre_absorb_step` /
`inductive_step_bound` wrappers.
-/

noncomputable section

namespace FVMNew
namespace E2E

/-- Blueprint choice \(c_0=\min\{c_{\mathrm{mac}},3/4\}\). -/
noncomputable def c0E2E (hyp : H1H2H3 m pm) : ℝ :=
  FVMNew.c0Ledger (cmac hyp)

/-- Blueprint choice \(\epsilon=\min\{1/6,c_0/32\}\). -/
noncomputable def epsE2E (hyp : H1H2H3 m pm) : ℝ :=
  FVMNew.epsLedger (c0E2E hyp)

theorem c0E2E_pos (hyp : H1H2H3 m pm) : 0 < c0E2E hyp :=
  FVMNew.c0Ledger_pos (cmac_pos hyp)

theorem c0E2E_le_one (hyp : H1H2H3 m pm) : c0E2E hyp ≤ 1 :=
  FVMNew.c0Ledger_le_one (cmac hyp)

theorem epsE2E_pos (hyp : H1H2H3 m pm) : 0 < epsE2E hyp :=
  FVMNew.epsLedger_pos (c0E2E_pos hyp)

theorem epsE2E_le_sixth (hyp : H1H2H3 m pm) : epsE2E hyp ≤ 1 / 6 :=
  FVMNew.epsLedger_le_sixth (c0E2E hyp)

theorem epsE2E_le_c0 (hyp : H1H2H3 m pm) : epsE2E hyp ≤ c0E2E hyp / 32 :=
  FVMNew.epsLedger_le_c0 (c0E2E hyp)

theorem epsE2E_ledger (hyp : H1H2H3 m pm) :
    1 - 3 * epsE2E hyp ≥ 1 / 2
      ∧ c0E2E hyp - 11 * epsE2E hyp ≥ 21 / 32 * c0E2E hyp
      ∧ (3 : ℝ) / 4 - 11 * epsE2E hyp ≥ 13 / 32
      ∧ (3 : ℝ) / 8 * c0E2E hyp ≤ 13 / 32 :=
  FVMNew.eps_ledger (c0E2E_pos hyp) (c0E2E_le_one hyp)
    (epsE2E_pos hyp) (epsE2E_le_sixth hyp) (epsE2E_le_c0 hyp)

/-- E2E instantiation of the ledgered pre-absorb implication: once the
summed master inequality is proved with the blueprint constants
`c0E2E`, `epsE2E`, the pre-absorb form follows. -/
theorem preAbsorb_e2e {H E T : ℕ → ℝ} {CE Csum M2 D2 : ℝ} {l : ℕ}
    (hyp : H1H2H3 m pm)
    (hH : ∀ k, 0 ≤ H k) (hT : ∀ k, 0 ≤ T k)
    (hmaster : FVMNew.MasterSummed H E T (c0E2E hyp) CE Csum M2 D2
      (epsE2E hyp) m.dt l) :
    FVMNew.PreAbsorb H E T (c0E2E hyp) CE Csum M2 D2 m.dt l :=
  FVMNew.preAbsorb_of_masterSummed_epsLedger (cmac_pos hyp) (le_of_lt m.dt_pos)
    hH hT hmaster

theorem E0_nonneg (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    0 ≤ E0 m ex S k := by
  unfold E0
  have h1 := normL2Sq_nonneg m (errT ex S k)
  have h2 := normL2Sq_nonneg m (errCa ex S k)
  have h3 := normL2Sq_nonneg m (errW ex S k)
  have h4 := normXRSq_nonneg m (fun j => errEta ex S k j)
  linarith

theorem Tdiss_nonneg_e2e (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    0 ≤ Tdiss m ex S k := by
  unfold Tdiss
  have h1 := normL2Sq_nonneg m (dtErrT m ex S k)
  have h2 := normL2Sq_nonneg m (dtErrCa m ex S k)
  have h3 := normL2Sq_nonneg m (dtErrW m ex S k)
  have h4 := normXRSq_nonneg m (fun j => dtErrEta m ex S k j)
  have hR : 0 ≤ 2 / m.Rf ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have h5 := mul_nonneg hR h4
  linarith

/-- Scalar discrete Gronwall bound used at the end of the E2E induction. -/
theorem gronwall_step_bound {S : ℕ → ℝ} {M0 M2 D2 dt Te : ℝ}
    (hM0 : 0 < M0) (hdt : 0 ≤ dt) (hS : ∀ k, 0 ≤ S k) {l : ℕ}
    (hTe : (l : ℝ) * dt ≤ Te)
    (hS0 : S 0 = 4 * M2 * D2)
    (hrec : ∀ k, k ≤ l → S (k + 1) ≤ (1 + 8 * M0 * dt) * S k) :
    S l ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2 :=
  FVMNew.gronwall_final hM0 hdt hS hTe hS0 hrec

/-- Zero-initial quadratic endpoint absorption reused in the E2E induction. -/
theorem zero_init_L2_absorb_step {v : ℕ → ℝ} {dt eps : ℝ}
    (hdt : 0 < dt) (heps : 0 < eps) (hv0 : v 0 = 0) {m : ℕ} :
    (v m) ^ 2
      ≤ eps * dt * (∑ k ∈ Finset.range m, ((v (k + 1) - v k) / dt) ^ 2)
        + dt / (2 * eps) *
          (∑ k ∈ Finset.range m, ((v (k + 1)) ^ 2 + (v k) ^ 2)) :=
  FVMNew.zero_init_L2_absorb hdt heps hv0

theorem Y_succ_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ Y m pm ex S (k + 1) := by
  unfold Y
  exact add_nonneg (Hnext_nonneg hyp ex S k hbox hx0 hxL ht0 htTe)
    (E0_nonneg ex S (k + 1))

theorem Hnext_le_Y_succ (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) (k : ℕ) :
    Hnext m pm ex S k ≤ Y m pm ex S (k + 1) := by
  unfold Y
  have := E0_nonneg ex S (k + 1)
  linarith

/-- Shifted macroscopic energy: `Hshift 0 = 0`, `Hshift (k+1) = Hnext k`.
This is the indexing used by `sumStep_of_preAbsorb`, so that the resulting
energy sequence is exactly `Y`. -/
def Hshift (m : MeshSpec) (pm : PhysModel) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Hnext m pm ex S k

theorem Y_eq_Hshift_add_E0 (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) :
    Y m pm ex S = fun k => Hshift m pm ex S k + E0 m ex S k := by
  funext k
  cases k with
  | zero => simp [Y, Hshift]
  | succ k => simp [Y, Hshift]

theorem Hshift_zero (ex : ExactSolutionData m pm) (S : FourVarSolution m pm) :
    Hshift m pm ex S 0 = 0 := rfl

theorem Hshift_succ_nonneg (hyp : H1H2H3 m pm) (ex : ExactSolutionData m pm)
    (S : FourVarSolution m pm) (k : ℕ)
    (hbox : LayerInExpanded m pm hyp S k)
    (hx0 : ∀ j ≤ m.M, 0 ≤ (j : ℝ) * m.dx)
    (hxL : ∀ j ≤ m.M, (j : ℝ) * m.dx ≤ m.L)
    (ht0 : 0 ≤ (k : ℝ) * m.dt) (htTe : (k : ℝ) * m.dt ≤ m.Te) :
    0 ≤ Hshift m pm ex S (k + 1) := by
  simpa [Hshift] using Hnext_nonneg hyp ex S k hbox hx0 hxL ht0 htTe

theorem Hshift_le_Y (ex : ExactSolutionData m pm) (S : FourVarSolution m pm)
    (k : ℕ) :
    Hshift m pm ex S k ≤ Y m pm ex S k := by
  cases k with
  | zero => simp [Hshift, Y, E0_nonneg ex S 0]
  | succ k =>
      rw [Y_eq_Hshift_add_E0]
      simp only [Hshift]
      have := E0_nonneg ex S (k + 1)
      linarith

end E2E
end FVMNew
