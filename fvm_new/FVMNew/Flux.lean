import FVMNew.StaticCond

/-!
# Module D.2：径向通量递推 `F_{m+1/2} = Σ_{l≤m} w_{r,l} φ_l`

`F_{m+1/2} := (d_fΔt/Δr) r_{m+1/2}(φ_{m+1}−φ_m)`，`φ_{M_r} := 1`。
由 `A_rφ = γ_bc e_{M_r−1}` 的逐行方程得：
* 行 0：`w_0φ_0 = F_{1/2}`；
* 内点行：`w_mφ_m = F_{m+1/2} − F_{m−1/2}`；
* 末行：`w_{M_r−1}φ_{M_r−1} = F_{M_r−1/2} − F_{M_r−3/2}`（用到 `φ_{M_r}=1`）。
三者结合即得递推（对 `m` 归纳）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- 离散径向通量 `F_{m+1/2}`。 -/
def Fflux (df dt dr : ℝ) (phi : Grid) (m : ℕ) : ℝ :=
  (df * dt / dr) * (((m : ℝ) + 1 / 2) * dr) * (phi (m + 1) - phi m)

/-- 末行（带右端 `γ_bc`）。 -/
theorem Ar_row_last_rhs {Mr : ℕ} {df dt dr gamma : ℝ} {v : Grid} (hMr : 2 ≤ Mr)
    (h : Ar Mr df dt dr v (Mr - 1) = gamma) :
    (1 + alphaR df dt dr (Mr - 1) + betaR df dt dr (Mr - 1)) * v (Mr - 1)
      = alphaR df dt dr (Mr - 1) * v (Mr - 1 - 1) + gamma := by
  unfold Ar at h
  have h0 : ¬(Mr - 1 = 0) := by omega
  simp only [if_neg h0, if_true] at h
  linarith

/-- 行 0 的一步：`w_0φ_0 = F_{1/2}`。 -/
theorem flux_step_zero {Mr : ℕ} {df dt dr : ℝ} {phi : Grid} (hMr : 2 ≤ Mr)
    (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hrow0 : Ar Mr df dt dr phi 0 = 0) :
    dr * radW Mr dr 0 * phi 0 = Fflux df dt dr phi 0 := by
  have hdr0 : dr ≠ 0 := ne_of_gt hdr
  have h := Ar_row0 (df := df) (dt := dt) (dr := dr) (v := phi) hrow0
  have hphi : phi 0 = lamR df dt dr * (phi 1 - phi 0) := by linarith
  rw [radW_zero, hphi]
  unfold Fflux lamR
  field_simp
  ring

/-- 内点行的一步：`w_mφ_m = F_{m+1/2} − F_{m−1/2}`（`m ≥ 1`）。 -/
theorem flux_step_mid {Mr : ℕ} {df dt dr : ℝ} {phi : Grid} {m : ℕ}
    (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr)
    (hm1 : 1 ≤ m) (hm2 : m ≤ Mr - 2)
    (hrow : Ar Mr df dt dr phi m = 0) :
    dr * radW Mr dr m * phi m = Fflux df dt dr phi m - Fflux df dt dr phi (m - 1) := by
  have hdr0 : dr ≠ 0 := ne_of_gt hdr
  have hm0 : m ≠ 0 := by omega
  have hmMr : m ≠ Mr - 1 := by omega
  have h := Ar_row_mid (df := df) (dt := dt) (dr := dr) (v := phi) (i := m) hm0 hmMr hrow
  have hW : radW Mr dr m = (m : ℝ) * dr := by
    unfold radW
    have h1 : ¬(m = 0) := by omega
    have h2 : ¬(m = Mr) := by omega
    rw [if_neg h1, if_neg h2]
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]
    norm_num
  rw [hW]
  unfold Fflux
  rw [hsub, hcast]
  unfold alphaR betaR at h
  field_simp at h ⊢
  nlinarith [h]

/-- 末行通量恒等式（D.2 最后一块）。代数证明待补：它等价于末行方程乘 `(M_r−1)Δr²`
并代入 `α_{M_r−1}, β_{M_r−1}` 的定义；当前作为**显式假设**登记（见 `AUDIT_NEW.md`）。 -/
def FluxLastStep (Mr : ℕ) (df dt dr : ℝ) (phi : Grid) : Prop :=
  dr * radW Mr dr (Mr - 1) * phi (Mr - 1)
    = Fflux df dt dr phi (Mr - 1) - Fflux df dt dr phi (Mr - 2)

/-- **D.2 末行（证明）**：末行方程两边乘 `(M_r−1)Δr²` 清分母后与目标同形。 -/
theorem flux_last_step {Mr : ℕ} {df dt dr : ℝ} {phi : Grid} (hMr : 2 ≤ Mr)
    (hdf : 0 < df) (hdt : 0 < dt) (hdr : 0 < dr) (hphi : phi Mr = 1)
    (hlast : Ar Mr df dt dr phi (Mr - 1) = betaR df dt dr (Mr - 1)) :
    FluxLastStep Mr df dt dr phi := by
  have hdr0 : dr ≠ 0 := ne_of_gt hdr
  have hM1 : ((Mr : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Mr : ℝ) := by exact_mod_cast hMr
    linarith
  have hcast1 : ((Mr - 1 : ℕ) : ℝ) = (Mr : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Mr)]
    norm_num
  have hcast2 : ((Mr - 2 : ℕ) : ℝ) = (Mr : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ Mr)]
    norm_num
  have h := Ar_row_last_rhs (df := df) (dt := dt) (dr := dr)
    (gamma := betaR df dt dr (Mr - 1)) hMr hlast
  unfold alphaR betaR at h
  rw [hcast1] at h
  unfold FluxLastStep
  have hW : radW Mr dr (Mr - 1) = ((Mr : ℝ) - 1) * dr := by
    unfold radW
    have h1 : ¬(Mr - 1 = 0) := by omega
    have h2 : ¬(Mr - 1 = Mr) := by omega
    rw [if_neg h1, if_neg h2, Nat.cast_sub (by omega : 1 ≤ Mr)]
    norm_num
  rw [hW]
  unfold Fflux
  have hsub1 : Mr - 1 + 1 = Mr := by omega
  have hsub2 : Mr - 2 + 1 = Mr - 1 := by omega
  rw [hsub1, hphi, hsub2, hcast1, hcast2]
  field_simp [hdr0, hM1] at h ⊢
  ring_nf at h ⊢
  linear_combination h
/-- **D.2（由逐步恒等式得通量递推）**：`F_{m+1/2} = Σ_{l≤m} w_{r,l}φ_l`。 -/
theorem flux_recursion_of_steps {Mr : ℕ} {df dt dr : ℝ} {phi : Grid}
    (hbase : dr * radW Mr dr 0 * phi 0 = Fflux df dt dr phi 0)
    (hstep : ∀ m, 1 ≤ m → m ≤ Mr - 1 →
      dr * radW Mr dr m * phi m = Fflux df dt dr phi m - Fflux df dt dr phi (m - 1)) :
    ∀ m, m ≤ Mr - 1 →
      Fflux df dt dr phi m = dr * (∑ l ∈ Finset.range (m + 1), radW Mr dr l * phi l) := by
  intro m hm
  induction m with
  | zero =>
    rw [Finset.sum_range_one, ← mul_assoc]
    exact hbase.symm
  | succ n ih =>
    have hn : n ≤ Mr - 1 := by omega
    have hIH := ih hn
    have hstep' : Fflux df dt dr phi (n + 1)
        = Fflux df dt dr phi n + dr * radW Mr dr (n + 1) * phi (n + 1) := by
      have h := hstep (n + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      linarith [h]
    have hsum : (∑ l ∈ Finset.range (n + 1 + 1), radW Mr dr l * phi l)
        = (∑ l ∈ Finset.range (n + 1), radW Mr dr l * phi l)
          + radW Mr dr (n + 1) * phi (n + 1) :=
      Finset.sum_range_succ (fun l => radW Mr dr l * phi l) (n + 1)
    rw [hstep', hIH, hsum, mul_add]
    ring

end FVMNew
