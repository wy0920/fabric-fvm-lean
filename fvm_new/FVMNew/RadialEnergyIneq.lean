import FVMNew.RadialEnergy

/-!
# `section_4_lean_4.md` · Module 2.4 / Lemma 3(i)：径向 `δ_t`-能量不等式

拼装 md 第 32–42 行的推导：

* 记 `a_i := δ_tη_i`、`g_i := δ_rη_{i+1/2}^{k+1}`、`h_i := δ_rη_{i+1/2}^{k}`、
  `R_i := R̂_{4,i}`、`w_i := w_{r,i}`、`ω_i := Δr·r_{i+1/2}`；
* 径向格式逐行 `a_i = radLap_i + R_i` 乘 `w_i a_i` 求和，再用**带表面项的径向 SBP**
  取 `z := a`，得关键恒等式 `hident`（本文件作为假设传入，它由
  `sbp_radial_surface` 与格式逐行方程给出）；
* 再用 `sum_two_mul_sub`（`2a(a−b) ≥ a²−b²` 的求和版）把
  `−(2d_f/(R_f²Δt))Σ ω_i g_i(g_i−h_i)` 换成 `−(d_f/(R_f²Δt))(‖g‖²−‖h‖²)`，
  即得结论。

结论与原式一致：

`(2/R_f²)‖δ_tη‖_r² + (d_f/(R_f²Δt))(‖δ_rη^{k+1}‖_r² − ‖δ_rη^k‖_r²)
  ≤ q̂_η·δ_tη_{M_r} + (2/R_f²)Σ_{i<M_r} w_{r,i}R̂_{4,i}δ_tη_i`。
-/

noncomputable section

namespace FVMNew

/-- **Lemma 3(i)（径向 `δ_t`-能量不等式）**。 -/
theorem lemma3_radial_energy {Rf df dt Q : ℝ} {Mr : ℕ}
    {w om R a g h : ℕ → ℝ}
    (hRf : 0 < Rf) (hdt : 0 < dt) (hdf : 0 ≤ df)
    (hW : ∀ i, 0 ≤ w i) (hOm : ∀ i, 0 ≤ om i)
    (hident : (2 / Rf ^ 2) * ((∑ i ∈ Finset.range Mr, w i * (a i) ^ 2) + w Mr * (a Mr) ^ 2)
      = Q * a Mr + (2 / Rf ^ 2) * (∑ i ∈ Finset.range Mr, w i * R i * a i)
        - (2 * df / (Rf ^ 2 * dt))
            * (∑ i ∈ Finset.range Mr, om i * g i * (g i - h i))) :
    (2 / Rf ^ 2) * ((∑ i ∈ Finset.range Mr, w i * (a i) ^ 2) + w Mr * (a Mr) ^ 2)
        + (df / (Rf ^ 2 * dt))
            * ((∑ i ∈ Finset.range Mr, om i * (g i) ^ 2)
                - (∑ i ∈ Finset.range Mr, om i * (h i) ^ 2))
      ≤ Q * a Mr + (2 / Rf ^ 2) * (∑ i ∈ Finset.range Mr, w i * R i * a i) := by
  have hstep := sum_two_mul_sub (Finset.range Mr) om g h (fun i _ => hOm i)
  have hfac : (0 : ℝ) ≤ df / (Rf ^ 2 * dt) := by positivity
  -- `Σ om g² − Σ om h² ≤ 2Σ om g(g−h)` 乘上系数后取负
  have hneg : -((2 * df / (Rf ^ 2 * dt))
        * (∑ i ∈ Finset.range Mr, om i * g i * (g i - h i)))
      ≤ -((df / (Rf ^ 2 * dt))
        * ((∑ i ∈ Finset.range Mr, om i * (g i) ^ 2)
            - (∑ i ∈ Finset.range Mr, om i * (h i) ^ 2))) := by
    have h1 : (df / (Rf ^ 2 * dt))
        * ((∑ i ∈ Finset.range Mr, om i * (g i) ^ 2)
            - (∑ i ∈ Finset.range Mr, om i * (h i) ^ 2))
        ≤ (df / (Rf ^ 2 * dt))
          * (2 * (∑ i ∈ Finset.range Mr, om i * g i * (g i - h i))) :=
      mul_le_mul_of_nonneg_left hstep hfac
    have h2 : (df / (Rf ^ 2 * dt))
          * (2 * (∑ i ∈ Finset.range Mr, om i * g i * (g i - h i)))
        = (2 * df / (Rf ^ 2 * dt))
          * (∑ i ∈ Finset.range Mr, om i * g i * (g i - h i)) := by
      ring
    linarith [h1, h2.le, h2.ge]
  linarith [hident, hneg]

end FVMNew
