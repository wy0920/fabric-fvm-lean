import FVMNew.EnergyTelescope
import FVMNew.PreAbsorbGlue

/-!
# 由能量不等式得到 `RawMaster`

`rawMaster_of_energy` 把 `energy_inequality_of_master_and_J2` 得到的
`Hglob(m+1) + c₀ Δt Σ𝓣 ≤ Δt Σ(J₁+J₂RHS+J₃+…+J₇) + Δt·C·ΣHbdy` 整理成
`RawMaster` 的形式：取 `H := Hglob`、`E := 0`、`J₆/J₇` 为时间求和序列，并把
`C·ΣHbdy j(j+1)` 吸收进 `Csum Δt Σ(H+E)`。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **由能量不等式得到 `RawMaster`**（`H := Hglob`、`E := 0`，`J₆`/`J₇` 为时间求和）。 -/
theorem rawMaster_of_energy {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {l : ℕ}
    {dtEtaSq J1 J2RHS J3 J4 J5 J6 J7 : ℕ → ℝ} {c0 Cvar : ℝ}
    (hdt : 0 ≤ dt) (hCvar : 0 ≤ Cvar)
    (hHnn : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hEn : ∀ m ≤ l,
      Hglob p dx co nc Tex T Caex Ca Wex W (m + 1)
        + c0 * dt * (∑ k ∈ Finset.range (m + 1), Tseq M dx Rf
            (fun i => dtDiff dt (sub2 Tex T) i)
            (fun i => dtDiff dt (sub2 Caex Ca) i)
            (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      ≤ dt * (∑ k ∈ Finset.range (m + 1),
            (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
        + dt * Cvar * (∑ j ∈ Finset.range m,
            Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))) :
    RawMaster (fun k => Hglob p dx co nc Tex T Caex Ca Wex W k) (fun _ => 0)
      (fun k => Tseq M dx Rf (fun i => dtDiff dt (sub2 Tex T) i)
          (fun i => dtDiff dt (sub2 Caex Ca) i)
          (fun i => dtDiff dt (sub2 Wex W) i) dtEtaSq k)
      J1 J2RHS J3 J4 J5
      (fun m => dt * ∑ k ∈ Finset.range (m + 1), J6 k)
      (fun m => dt * ∑ k ∈ Finset.range (m + 1), J7 k)
      c0 0 (max Cvar 0) 0 0 dt l := by
  unfold RawMaster
  intro m hm
  have h := hEn m hm
  have hsum_split : (∑ k ∈ Finset.range (m + 1),
        (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
      = (∑ k ∈ Finset.range (m + 1),
          (J1 k + J2RHS k + J3 k + J4 k + J5 k))
        + (∑ k ∈ Finset.range (m + 1), J6 k)
        + (∑ k ∈ Finset.range (m + 1), J7 k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hHsum : (∑ j ∈ Finset.range m,
        Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
      ≤ ∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k) := by
    have hEq : (∑ j ∈ Finset.range m,
          Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
        = ∑ j ∈ Finset.range m,
            Hglob p dx co nc Tex T Caex Ca Wex W (j + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (Hglob_succ j).symm
    rw [hEq]
    have h1 : (∑ j ∈ Finset.range m, Hglob p dx co nc Tex T Caex Ca Wex W (j + 1))
        ≤ ∑ k ∈ Finset.range (m + 1),
            Hglob p dx co nc Tex T Caex Ca Wex W (k + 1) := by
      have hsucc : (∑ k ∈ Finset.range (m + 1),
            Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
          = (∑ k ∈ Finset.range m, Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
            + Hglob p dx co nc Tex T Caex Ca Wex W (m + 1) := by
        rw [Finset.sum_range_succ]
      rw [hsucc]
      linarith [hHnn (m + 1)]
    have h2 : (∑ k ∈ Finset.range (m + 1),
          Hglob p dx co nc Tex T Caex Ca Wex W (k + 1))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k) := by
      apply Finset.sum_le_sum
      intro k _
      linarith [hHnn k]
    exact le_trans h1 h2
  have hCsum : dt * Cvar * (∑ j ∈ Finset.range m,
        Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
      ≤ (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by
    have hSnn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
        (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
          + Hglob p dx co nc Tex T Caex Ca Wex W k) :=
      Finset.sum_nonneg (fun k _ => by linarith [hHnn (k + 1), hHnn k])
    have h1 : dt * Cvar * (∑ j ∈ Finset.range m,
          Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1))
        ≤ dt * Cvar * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by
      apply mul_le_mul_of_nonneg_left hHsum
      exact mul_nonneg hdt hCvar
    have h2 : dt * Cvar * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k))
        ≤ (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by
      have hle : Cvar ≤ max Cvar 0 := le_max_left _ _
      have hdtSnn : 0 ≤ dt * (∑ k ∈ Finset.range (m + 1),
          (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
            + Hglob p dx co nc Tex T Caex Ca Wex W k)) := mul_nonneg hdt hSnn
      have := mul_le_mul_of_nonneg_right hle hdtSnn
      have heq1 : Cvar * (dt * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)))
          = dt * Cvar * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by ring
      have heq2 : (max Cvar 0) * (dt * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)))
          = (max Cvar 0) * dt * (∑ k ∈ Finset.range (m + 1),
            (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k)) := by ring
      linarith [this, heq1.le, heq1.ge, heq2.le, heq2.ge]
    exact le_trans h1 h2
  have hR : dt * (∑ k ∈ Finset.range (m + 1),
        (J1 k + J2RHS k + J3 k + J4 k + J5 k + J6 k + J7 k))
      = dt * (∑ k ∈ Finset.range (m + 1),
          (J1 k + J2RHS k + J3 k + J4 k + J5 k))
        + dt * (∑ k ∈ Finset.range (m + 1), J6 k)
        + dt * (∑ k ∈ Finset.range (m + 1), J7 k) := by
    rw [hsum_split]
    ring
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  linarith [h, hR, hCsum]

end FVMNew
