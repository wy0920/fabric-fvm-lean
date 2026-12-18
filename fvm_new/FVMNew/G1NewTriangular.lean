import FVMNew.G1NewBridge

/-!
# A triangular `CoupledSchemeNew` existence case

This file extends the frozen bridge by allowing an arbitrary `co.dTGam`
term, while keeping `nc.kappa = 0` and `co.H = 0`.  In that case the new
temperature equation is still an old-scheme temperature row; after its
sequence `T` is chosen, the `Ca` and `W` equations are again old-scheme
rows for coefficient records whose `Gam0`/`Gam` are evaluated at `T`.
Thus `tSeq`, `caSeq`, and `wSeq` from the decoupled G1 recursion give a
`CoupledSchemeNew` solution.  This is a genuine existence extension beyond
the fully frozen bridge, but still a special case (no `H` or `kappa`
coupling and matched boundary diffusion factors); uniqueness is not
proved here.
-/

noncomputable section

namespace FVMNew

open FVM

set_option maxHeartbeats 2000000

private lemma boundary_left_flux_eq_tri (dx D x y : ℝ) (hD : D ≠ 0) :
    (2 * D / dx) * (x - (1 / D) * y) = (2 / dx) * (D * x - y) := by
  field_simp [hD]

private lemma boundary_right_flux_eq_tri (dx D x y : ℝ) (hD : D ≠ 0) :
    (2 * D / dx) * ((1 / D) * y - x) = (2 / dx) * (y - D * x) := by
  field_simp [hD]

theorem coupledSchemeNew_exists_of_kappa_zero_H_zero
    {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T0 Ca0 W0 : Grid}
    (hb : CoupledUniformBounds p dx dt (frozenOldCoeffs co nc))
    (hH : ∀ k j, co.H k j = 0)
    (hKappa : ∀ k j, nc.kappa k j = 0)
    (hD0eq : ∀ k, co.D_half k 0 = co.D_node k 0)
    (hDMeq : ∀ k, co.D_half k (M - 1) = co.D_node k M) :
    ∃ T Ca W, CoupledSchemeNew p M N dx dt co nc T Ca W ∧
      CoupledInitial M T Ca W T0 Ca0 W0 := by
  let co0 : DiscCoeffs M N := frozenOldCoeffs co nc
  have hc0 : CoupledStepConditions p dx dt co0 := hb.toStepConditions
  let T : ℕ → Grid := tSeq hc0 T0
  let g : ℕ → Grid := fun k j =>
    co.Gam k j + co.dTGam k j * (T (k + 1) j - T k j)
  let coCa : DiscCoeffs M N := { co0 with Gam0 := g }
  let coW : DiscCoeffs M N := { co0 with Gam := g }
  have hcCa : CoupledStepConditions p dx dt coCa :=
    { hM := hc0.hM
      hdx := hc0.hdx
      hdt := hc0.hdt
      hTdiag := by intro k j hk hj; simpa [coCa] using hc0.hTdiag k j hk hj
      hTpeclet := by intro k i hk hi; simpa [coCa] using hc0.hTpeclet k i hk hi
      hCadiag := by intro k j hk hj; simpa [coCa] using hc0.hCadiag k j hk hj
      hCapeclet := by intro k i hk hi; simpa [coCa] using hc0.hCapeclet k i hk hi
      hDnode0 := by intro k hk; simpa [coCa] using hc0.hDnode0 k hk
      hDnodeM := by intro k hk; simpa [coCa] using hc0.hDnodeM k hk
      hWcoeff := by intro k j hk hj; simpa [coCa] using hc0.hWcoeff k j hk hj
      hDw := by intro k i hk hi; simpa [coCa] using hc0.hDw k i hk hi }
  have hcW : CoupledStepConditions p dx dt coW :=
    { hM := hc0.hM
      hdx := hc0.hdx
      hdt := hc0.hdt
      hTdiag := by intro k j hk hj; simpa [coW] using hc0.hTdiag k j hk hj
      hTpeclet := by intro k i hk hi; simpa [coW] using hc0.hTpeclet k i hk hi
      hCadiag := by intro k j hk hj; simpa [coW] using hc0.hCadiag k j hk hj
      hCapeclet := by intro k i hk hi; simpa [coW] using hc0.hCapeclet k i hk hi
      hDnode0 := by intro k hk; simpa [coW] using hc0.hDnode0 k hk
      hDnodeM := by intro k hk; simpa [coW] using hc0.hDnodeM k hk
      hWcoeff := by intro k j hk hj; simpa [coW] using hc0.hWcoeff k j hk hj
      hDw := by intro k i hk hi; simpa [coW] using hc0.hDw k i hk hi }
  let Ca : ℕ → Grid := caSeq hcCa Ca0
  let W : ℕ → Grid := wSeq hcW W0
  refine ⟨T, Ca, W, ?_, ?_⟩
  · constructor
    · intro k j hk hj1 hjle
      have hjM : j < M := by omega
      have hspec := tNext_int_spec hc0 hk (T k) hj1 hjM
      have hsucc : T (k + 1) = tNext hc0 k (T k) := by simp [T, tSeq]
      have hce : gamCE co k j T Ca = g k j := by
        unfold gamCE g
        rw [hH k j]
        ring
      have hgs : gamS p nc co k j T Ca = co0.GamS k j := by
        rw [gamS_eq_of_kappa_zero (p := p) (co := co) (nc := nc) (hKappa k j)]
        simp [co0, frozenOldCoeffs]
      rw [← hsucc] at hspec
      rw [hce, hgs]
      simp only [co0, frozenOldCoeffs, g] at hspec ⊢
      simp only [dtDiff]
      ring_nf at hspec ⊢
      simp only [mul_assoc, mul_comm, mul_left_comm] at hspec ⊢
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k j hk hj1 hjle
      have hjM : j < M := by omega
      have hspec := caNext_int_spec hcCa hk (Ca k) hj1 hjM
      have hsucc : Ca (k + 1) = caNext hcCa k (Ca k) := by simp [Ca, caSeq]
      have hce : gamCE co k j T Ca = g k j := by
        unfold gamCE g
        rw [hH k j]
        ring
      have hgs : gamS p nc co k j T Ca = co0.GamS k j := by
        rw [gamS_eq_of_kappa_zero (p := p) (co := co) (nc := nc) (hKappa k j)]
        simp [co0, frozenOldCoeffs]
      rw [← hsucc] at hspec
      rw [hce, hgs]
      simp only [coCa, co0, frozenOldCoeffs, g, hH k j] at hspec ⊢
      simp only [dtDiff]
      ring_nf at hspec ⊢
      simp only [mul_assoc, mul_comm, mul_left_comm] at hspec ⊢
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k j hk hj1 hjle
      have hjM : j < M := by omega
      have hspec := wNext_int_spec hcW hk (W k) hj1 hjM
      have hsucc : W (k + 1) = wNext hcW k (W k) := by simp [W, wSeq]
      have hce : gamCE co k j T Ca = g k j := by
        unfold gamCE g
        rw [hH k j]
        ring
      rw [← hsucc] at hspec
      rw [hce]
      simp only [coW, co0, frozenOldCoeffs, g] at hspec ⊢
      simp only [dtDiff]
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k hk
      have hspec := tNext_b0_spec hc0 hk (T k)
      have hsucc : T (k + 1) = tNext hc0 k (T k) := by simp [T, tSeq]
      have hce : gamCE co k 0 T Ca = g k 0 := by
        unfold gamCE g
        rw [hH k 0]
        ring
      have hgs : gamS p nc co k 0 T Ca = co0.GamS k 0 := by
        rw [gamS_eq_of_kappa_zero (p := p) (co := co) (nc := nc) (hKappa k 0)]
        simp [co0, frozenOldCoeffs]
      rw [← hsucc] at hspec
      rw [hce, hgs]
      simp only [co0, frozenOldCoeffs, g] at hspec ⊢
      simp only [dtDiff]
      ring_nf at hspec ⊢
      simp only [mul_assoc, mul_comm, mul_left_comm] at hspec ⊢
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k hk
      have hspec := tNext_bM_spec hc0 hk (T k)
      have hsucc : T (k + 1) = tNext hc0 k (T k) := by simp [T, tSeq]
      have hce : gamCE co k M T Ca = g k M := by
        unfold gamCE g
        rw [hH k M]
        ring
      have hgs : gamS p nc co k M T Ca = co0.GamS k M := by
        rw [gamS_eq_of_kappa_zero (p := p) (co := co) (nc := nc) (hKappa k M)]
        simp [co0, frozenOldCoeffs]
      rw [← hsucc] at hspec
      rw [hce, hgs]
      simp only [co0, frozenOldCoeffs, g] at hspec ⊢
      simp only [dtDiff]
      ring_nf at hspec ⊢
      simp only [mul_assoc, mul_comm, mul_left_comm] at hspec ⊢
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k hk
      have hspec := caNext_b0_spec hcCa hk (Ca k)
      have hsucc : Ca (k + 1) = caNext hcCa k (Ca k) := by simp [Ca, caSeq]
      have hce : gamCE co k 0 T Ca = g k 0 := by
        unfold gamCE g
        rw [hH k 0]
        ring
      have hgs : gamS p nc co k 0 T Ca = co0.GamS k 0 := by
        rw [gamS_eq_of_kappa_zero (p := p) (co := co) (nc := nc) (hKappa k 0)]
        simp [co0, frozenOldCoeffs]
      have hD : coCa.D_half k 0 = co.D_node k 0 := by
        simpa [coCa, co0, frozenOldCoeffs] using hD0eq k
      have hDne : co.D_node k 0 ≠ 0 := (hb.hDnode0 k hk).ne'
      have hb0alg : (2 * co.D_half k 0 / dx) *
          (dxDiff dx (Ca (k + 1)) 0 - (1 / co.D_node k 0) *
            ((Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0)) =
          (2 / dx) * (co.D_node k 0 * dxDiff dx (Ca (k + 1)) 0 -
            ((Ca (k + 1) 0 - co.Cain (k + 1)) / p.Rd0)) := by
        rw [hD0eq k]
        field_simp [hDne]
      rw [← hsucc] at hspec
      rw [hce, hgs]
      simp only [coCa, co0, frozenOldCoeffs, g, hH k 0] at hspec ⊢
      simp only [dtDiff] at hspec ⊢
      rw [hb0alg] at hspec
      ring_nf at hspec ⊢
      simp only [mul_assoc, mul_comm, mul_left_comm] at hspec ⊢
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k hk
      have hspec := caNext_bM_spec hcCa hk (Ca k)
      have hsucc : Ca (k + 1) = caNext hcCa k (Ca k) := by simp [Ca, caSeq]
      have hce : gamCE co k M T Ca = g k M := by
        unfold gamCE g
        rw [hH k M]
        ring
      have hgs : gamS p nc co k M T Ca = co0.GamS k M := by
        rw [gamS_eq_of_kappa_zero (p := p) (co := co) (nc := nc) (hKappa k M)]
        simp [co0, frozenOldCoeffs]
      have hD : coCa.D_half k (M - 1) = co.D_node k M := by
        simpa [coCa, co0, frozenOldCoeffs] using hDMeq k
      have hDne : co.D_node k M ≠ 0 := (hb.hDnodeM k hk).ne'
      have hbMalg : (2 * co.D_half k (M - 1) / dx) *
          ((1 / co.D_node k M) *
            ((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p) -
            dxDiff dx (Ca (k + 1)) (M - 1)) =
          (2 / dx) * (((co.Caenv (k + 1) - Ca (k + 1) M) / RdM p) -
            co.D_node k M * dxDiff dx (Ca (k + 1)) (M - 1)) := by
        rw [hDMeq k]
        field_simp [hDne]
      rw [← hsucc] at hspec
      rw [hce, hgs]
      simp only [coCa, co0, frozenOldCoeffs, g, hH k M] at hspec ⊢
      simp only [dtDiff] at hspec ⊢
      rw [hbMalg] at hspec
      ring_nf at hspec ⊢
      simp only [mul_assoc, mul_comm, mul_left_comm] at hspec ⊢
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k hk
      have hspec := wNext_b0_spec hcW hk (W k)
      have hsucc : W (k + 1) = wNext hcW k (W k) := by simp [W, wSeq]
      have hce : gamCE co k 0 T Ca = g k 0 := by
        unfold gamCE g
        rw [hH k 0]
        ring
      rw [← hsucc] at hspec
      rw [hce]
      simp only [coW, co0, frozenOldCoeffs, g] at hspec ⊢
      simp only [dtDiff]
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
    · intro k hk
      have hspec := wNext_bM_spec hcW hk (W k)
      have hsucc : W (k + 1) = wNext hcW k (W k) := by simp [W, wSeq]
      have hce : gamCE co k M T Ca = g k M := by
        unfold gamCE g
        rw [hH k M]
        ring
      rw [← hsucc] at hspec
      rw [hce]
      simp only [coW, co0, frozenOldCoeffs, g] at hspec ⊢
      simp only [dtDiff]
      linear_combination hspec
      all_goals
        congr 1
        funext i
        ring
  · refine ⟨?_, ?_, ?_⟩
    · intro j _
      simp [T, tSeq]
    · intro j _
      simp [Ca, caSeq]
    · intro j _
      simp [W, wSeq]

end FVMNew
