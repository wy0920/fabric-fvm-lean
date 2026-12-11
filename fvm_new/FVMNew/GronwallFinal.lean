import FVMNew.MainAssembly

/-!
# `section_4_lean_4.md` · §4.3 第 3 步末：`eq:gronwall_final` 与主定理结论侧

md 第 352–354 行：

`S_l ≤ S_0·e^{8M_0 lΔt} = 4M_2D²·e^{8M_0 lΔt} ≤ 4M_2D²·e^{8M_0T_e}`（用 `lΔt ≤ T_e`）。

以及主定理的 `L^∞` 结论（`eq:main_Linf_bound`）由 `sobolev_linf` 给出。
-/

noncomputable section

open FVM

namespace FVMNew

/-- **`eq:gronwall_final`**：`S_l ≤ 4M_2e^{8M_0T_e}D²`。 -/
theorem gronwall_final {S : ℕ → ℝ} {M0 M2 D2 dt Te : ℝ} (hM0 : 0 < M0) (hdt : 0 ≤ dt)
    (hS : ∀ k, 0 ≤ S k) {l : ℕ} (hTe : (l : ℝ) * dt ≤ Te)
    (hS0 : S 0 = 4 * M2 * D2) (hrec : ∀ k, k ≤ l → S (k + 1) ≤ (1 + 8 * M0 * dt) * S k) :
    S l ≤ 4 * M2 * Real.exp (8 * M0 * Te) * D2 := by
  have h1 := gronwall_bound_form (S := S) (M0 := M0) (dt := dt) hM0 hdt hS hrec
  have hexp : Real.exp (8 * M0 * (l : ℝ) * dt) ≤ Real.exp (8 * M0 * Te) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hTe, hM0]
  have hS0' : 0 ≤ S 0 := hS 0
  calc S l ≤ Real.exp (8 * M0 * (l : ℝ) * dt) * S 0 := h1
    _ ≤ Real.exp (8 * M0 * Te) * S 0 := mul_le_mul_of_nonneg_right hexp hS0'
    _ = 4 * M2 * Real.exp (8 * M0 * Te) * D2 := by rw [hS0]; ring

end FVMNew
