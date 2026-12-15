import FVMNew.EnergyStepW

/-!
# Stage D2e-4（`W_int` 行的能量步）

由 `test_W_int`（测试后的误差方程）与 `weighted_time_ge`（加权 `a(a−b) ≥ ½(a²−b²)`），
在内部孔隙率 `co.eps k j = e0`（常数）时，得**内部能量增量不等式**：

`ρ(1−e0)·(Wenergy^{k+1} − Wenergy^k)/(2Δt)
   ≤ Σ_{j∈Ico 1 M} w_j ζ^{k+1}_j·(diffDiv − divX·Δ_x + gamCEerr + RT)`，

其中 `Wenergy^m := Σ_{j∈Ico 1 M} w_j (ζ^m_j)²`（内部节点上的梯形权加权能量）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- `W_int` 行的内部能量 `Σ_{j∈Ico 1 M} w_j (ζ^m_j)²`。 -/
def WenergyI (M : ℕ) (dx : ℝ) (Wex W : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W m j ^ 2

/-- **D2e-4（`W_int`）**：内部能量增量不等式。 -/
theorem energy_step_W_int {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ} {RT : ℕ → ℝ} {e0 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hrho : 0 < p.rho) (he0 : e0 < 1)
    (hε : ∀ j, 1 ≤ j → j ≤ M - 1 → co.eps k j = e0)
    (h : ∀ j, 1 ≤ j → j ≤ M - 1 →
      p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j
        = diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
          - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
          + gamCEerr co k j Tex T Caex Ca + RT j) :
    p.rho * (1 - e0)
        * ((WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / (2 * dt))
      ≤ ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * (diffDiv dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)) j
            - divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            + gamCEerr co k j Tex T Caex Ca + RT j) := by
  have htest := test_W_int (nc := nc) (k := k) h
  have hw : ∀ j ∈ Finset.Ico 1 M, 0 ≤ wMac M dx j :=
    fun j _ => le_trans (by linarith : (0 : ℝ) ≤ dx / 2) (wMac_ge hdx j)
  have htime := weighted_time_ge (s := Finset.Ico 1 M) (w := fun j => wMac M dx j) hw
    (a := fun j => sub2 Wex W (k + 1) j) (b := fun j => sub2 Wex W k j)
  -- dt 形式
  have hdtstep : (WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / (2 * dt)
      ≤ ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * dtDiff dt (sub2 Wex W) k j := by
    have hsum : (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * (sub2 Wex W (k + 1) j - sub2 Wex W k j))
        = dt * (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * dtDiff dt (sub2 Wex W) k j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold dtDiff
      field_simp
    have h2 : (WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / 2
        ≤ ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
            * (sub2 Wex W (k + 1) j - sub2 Wex W k j) := htime
    have h3 : ((WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / 2) / dt
        ≤ (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
            * (sub2 Wex W (k + 1) j - sub2 Wex W k j)) / dt :=
      div_le_div_of_nonneg_right h2 hdt.le
    have h4 : ((WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / 2) / dt
        = (WenergyI M dx Wex W (k + 1) - WenergyI M dx Wex W k) / (2 * dt) := by
      field_simp
    rw [h4, hsum] at h3
    have h5 : (dt * (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * dtDiff dt (sub2 Wex W) k j)) / dt
        = ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * dtDiff dt (sub2 Wex W) k j := by
      field_simp
    rw [h5] at h3
    exact h3
  -- 乘 `ρ(1−e0) ≥ 0`
  have hρ : 0 ≤ p.rho * (1 - e0) := by
    have : 0 < 1 - e0 := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hdtstep hρ
  -- 把 `ρ(1−e0)` 与 `ρ(1−co.eps k j)` 互换，并用 `htest`
  have hstep2 : p.rho * (1 - e0)
        * (∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
            * dtDiff dt (sub2 Wex W) k j)
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j * sub2 Wex W (k + 1) j
          * (p.rho * (1 - co.eps k j) * dtDiff dt (sub2 Wex W) k j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [hε j hj.1 (by omega)]
    ring
  rw [hstep2] at hmul
  rw [htest] at hmul
  exact hmul

end FVMNew
