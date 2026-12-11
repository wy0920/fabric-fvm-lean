import FVMNew.Monotone2

/-!
# Module D.4：凝聚刚度 `κ_r` 的等价式与双边界

`κ_r := (2/R_f²)(d_f r_{M_r−1/2}(1−φ_{M_r−1})/Δr + w_{r,M_r}/Δt)`。

由 D.2 在 `m = M_r−1` 处的恒等式（需要 `FluxLastStep`）得
`d_f r_{M_r−1/2}(1−φ_{M_r−1})/Δr = (1/Δt)Σ_{i<M_r} w_{r,i}φ_i`，故
`κ_r = (2/(R_f²Δt))(Σ_{i<M_r} w_{r,i}φ_i + w_{r,M_r})`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 凝聚刚度。 -/
def kappaR (Mr : ℕ) (df dt dr : ℝ) (phi : Grid) : ℝ :=
  (2 / ((Mr : ℝ) * dr) ^ 2)
    * (df * (((Mr : ℝ) - 1 / 2) * dr) * (1 - phi (Mr - 1)) / dr
      + radW Mr dr Mr * dr / dt)

/-- 逐步恒等式的合并（内点用 `flux_step_mid`，末行用 `FluxLastStep`）。 -/
theorem flux_step_all {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr phi i = 0)
    (hstep_last : FluxLastStep Mr df dt dr phi) :
    ∀ m, 1 ≤ m → m ≤ Mr - 1 →
      dr * radW Mr dr m * phi m = Fflux df dt dr phi m - Fflux df dt dr phi (m - 1) := by
  intro m hm1 hmM
  rcases eq_or_lt_of_le hmM with h | h
  · subst h
    exact hstep_last
  · exact flux_step_mid (Mr := Mr) (df := df) (dt := dt) (dr := dr) (phi := phi)
      hdf hdt hdr hm1 (by omega) (hrow m hm1 (by omega))

/-- **D.4（等价式）**：`κ_r = (2/(R_f²Δt))(Σ_{i<M_r} w_iφ_i + w_{M_r})`。 -/
theorem kappaR_eq {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hphi : phi Mr = 1)
    (hrow0 : Ar Mr df dt dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr phi i = 0)
    (hstep_last : FluxLastStep Mr df dt dr phi) :
    kappaR Mr df dt dr phi
      = (2 / (((Mr : ℝ) * dr) ^ 2 * dt))
        * (dr * ((∑ i ∈ Finset.range Mr, radW Mr dr i * phi i) + radW Mr dr Mr)) := by
  have hbase := flux_step_zero hMr hdf hdt hdr hrow0
  have hstep := flux_step_all hMr hdf hdt hdr hrow hstep_last
  have hrec := flux_recursion_of_steps (Mr := Mr) (df := df) (dt := dt) (dr := dr)
    (phi := phi) hbase hstep (Mr - 1) (by omega)
  -- `hrec : Fflux (Mr−1) = Δr·Σ_{i<Mr}`
  unfold Fflux at hrec
  have hsum1 : Mr - 1 + 1 = Mr := by omega
  rw [hsum1, hphi] at hrec
  -- `(df·dt/Δr)·((Mr−1/2)Δr)·(1−φ_{Mr−1}) = Δr·Σ`
  have hdr0 : dr ≠ 0 := ne_of_gt hdr
  unfold kappaR
  have hcast : ((Mr - 1 : ℕ) : ℝ) = (Mr : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Mr)]
    norm_num
  rw [hcast] at hrec
  have hfl : (df * dt / dr) * (((Mr : ℝ) - 1 + 1 / 2) * dr) = df * dt * ((Mr : ℝ) - 1 / 2) := by
    field_simp <;> ring
  rw [hfl] at hrec
  have hkey : df * (((Mr : ℝ) - 1 / 2) * dr) * (1 - phi (Mr - 1)) / dr
      = dr * (∑ i ∈ Finset.range Mr, radW Mr dr i * phi i) / dt := by
    have h := hrec
    field_simp at h ⊢
    nlinarith [h]
  rw [hkey]
  field_simp <;> ring

/-- **D.4（等价式，无假设版）**：末行恒等式由末行方程 `hlast` 直接给出（`flux_last_step`）。 -/
theorem kappaR_eq' {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hMr : 2 ≤ Mr) (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hphi : phi Mr = 1)
    (hrow0 : Ar Mr df dt dr phi 0 = 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ Mr - 2 → Ar Mr df dt dr phi i = 0)
    (hlast : Ar Mr df dt dr phi (Mr - 1) = betaR df dt dr (Mr - 1)) :
    kappaR Mr df dt dr phi
      = (2 / (((Mr : ℝ) * dr) ^ 2 * dt))
        * (dr * ((∑ i ∈ Finset.range Mr, radW Mr dr i * phi i) + radW Mr dr Mr)) :=
  kappaR_eq hMr hdf hdt hdr hphi hrow0 hrow (flux_last_step hMr hdf hdt hdr hphi hlast)

end FVMNew
