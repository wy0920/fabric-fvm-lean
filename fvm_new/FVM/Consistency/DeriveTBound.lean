import FVM.Consistency.DeriveT

/-!
# `R̂₁` 的五组分解与合并界

记 `A = divX(a·Thalf)`、`B = divX(a·avg T)`、`C = T·divX(−a)`、`D = diffDiv K_e T`、
`E = λ∂_TΓΔT + λΓ + λΓ_s`、`F = λΓ(ex)`、`PDEres = C_v∂_tT − a∂_xT − ∂_x(K_e∂_xT) − F`。
则 `TresExact = (C_vδ_tT − C_v∂_tT) + (B−A) + (a∂_xT − B − C) + (∂_x(K_e∂_xT) − D) + (F−E) + PDEres`。
-/

noncomputable section

namespace FVM

/-- 六项三角不等式。 -/
theorem abs_six_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have b1 := abs_add_le a b
  have b2 := abs_add_le (a + b) c
  have b3 := abs_add_le (a + b + c) d
  have b4 := abs_add_le (a + b + c + d) e
  have b5 := abs_add_le (a + b + c + d + e) f
  have n1 := abs_nonneg a
  have n2 := abs_nonneg b
  have n3 := abs_nonneg c
  have n4 := abs_nonneg d
  have n5 := abs_nonneg e
  have n6 := abs_nonneg f
  linarith

/-- **五组 + PDE 残差的恒等分解**（"PDE 项 − 离散项"的符号约定）。 -/
theorem tres_split {M N : ℕ} (ex : ExactCoeffs M N) (dx dt : ℝ) (k j : ℕ)
    {PT PX PD Gex aNode : ℝ} :
    TresExact ex dx dt k j
      = (ex.Cv k j * dtDiff dt ex.T k j - ex.Cv k j * PT)
        + (divX dx (fun i => ex.a k i * avg (ex.T (k + 1)) i) j
            - divX dx (fun i => ex.a k i * ex.Thalf (k + 1) i) j)
        + (aNode * PX
            - divX dx (fun i => ex.a k i * avg (ex.T (k + 1)) i) j
            - ex.T (k + 1) j * divX dx (fun i => -(ex.a k i)) j)
        + (PD - diffDiv dx (fun i => ex.Ke k i) (fun i => ex.T (k + 1) i) j)
        + (ex.lam k j * Gex
            - (ex.lam k j * ex.dTGam k j * (ex.T (k + 1) j - ex.T k j)
                + ex.lam k j * ex.Gam k j + ex.lam k j * ex.GamS k j))
        + (ex.Cv k j * PT - aNode * PX - PD - ex.lam k j * Gex) := by
  unfold TresExact
  ring

/-- **`R̂₁` 的合并界**：五组界 + PDE 残差为 0。 -/
theorem R1_bound {M N : ℕ} {ex : ExactCoeffs M N} {dx dt c1 : ℝ} {k j : ℕ}
    {PT PX PD Gex aNode : ℝ}
    (hpde : ex.Cv k j * PT - aNode * PX - PD - ex.lam k j * Gex = 0)
    (hc1 : 0 ≤ c1) (_hdx : 0 ≤ dx) (hdt : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (h1 : |ex.Cv k j * dtDiff dt ex.T k j - ex.Cv k j * PT| ≤ c1 * dt / 4)
    (h2 : |divX dx (fun i => ex.a k i * avg (ex.T (k + 1)) i) j
          - divX dx (fun i => ex.a k i * ex.Thalf (k + 1) i) j| ≤ c1 * dx ^ 2 / 4)
    (h3 : |aNode * PX
          - divX dx (fun i => ex.a k i * avg (ex.T (k + 1)) i) j
          - ex.T (k + 1) j * divX dx (fun i => -(ex.a k i)) j| ≤ c1 * dx ^ 2 / 4)
    (h4 : |PD - diffDiv dx (fun i => ex.Ke k i) (fun i => ex.T (k + 1) i) j|
          ≤ c1 * dx ^ 2 / 4)
    (h5 : |ex.lam k j * Gex
          - (ex.lam k j * ex.dTGam k j * (ex.T (k + 1) j - ex.T k j)
              + ex.lam k j * ex.Gam k j + ex.lam k j * ex.GamS k j)| ≤ c1 * dt ^ 2 / 4) :
    |TresExact ex dx dt k j| ≤ c1 * (dx ^ 2 + dt) := by
  rw [tres_split ex dx dt k j]
  rw [hpde, add_zero]
  have hsum := abs_six_le
    (ex.Cv k j * dtDiff dt ex.T k j - ex.Cv k j * PT)
    (divX dx (fun i => ex.a k i * avg (ex.T (k + 1)) i) j
      - divX dx (fun i => ex.a k i * ex.Thalf (k + 1) i) j)
    (aNode * PX - divX dx (fun i => ex.a k i * avg (ex.T (k + 1)) i) j
      - ex.T (k + 1) j * divX dx (fun i => -(ex.a k i)) j)
    (PD - diffDiv dx (fun i => ex.Ke k i) (fun i => ex.T (k + 1) i) j)
    (ex.lam k j * Gex
      - (ex.lam k j * ex.dTGam k j * (ex.T (k + 1) j - ex.T k j)
          + ex.lam k j * ex.Gam k j + ex.lam k j * ex.GamS k j))
    (ex.Cv k j * PT - aNode * PX - PD - ex.lam k j * Gex)
  rw [hpde, abs_zero, add_zero] at hsum
  have hkey : c1 * dt ^ 2 / 4 ≤ c1 * dt / 2 := by
    nlinarith [hc1, hdt, hdt1, mul_nonneg hc1 hdt, sq_nonneg dt]
  have hkey2 : c1 * dt / 4 + c1 * dt / 2 ≤ c1 * dt := by
    nlinarith [hc1, hdt]
  have hdist : c1 * (dx ^ 2 + dt) = c1 * dx ^ 2 + c1 * dt := by ring
  have hdx2 : 0 ≤ c1 * dx ^ 2 := mul_nonneg hc1 (sq_nonneg dx)
  rw [hdist]
  linarith [hsum, h1, h2, h3, h4, h5, hkey, hkey2, hdx2]

end FVM
