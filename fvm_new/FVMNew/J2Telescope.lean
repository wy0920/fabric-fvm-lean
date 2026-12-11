import FVMNew.GronwallFinal

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_2`：加权扩散的 `𝓗` 望远镜

md §4.1(2)：三大宏观扩散项经 `sbp_macro` 与离散乘积法则后，主部满足
`a(a−b) ≥ ½(a²−b²)`，望远镜成 `−(1/Δt)(𝓗_mac^{k+1} − 𝓗_mac^k)`。

本文件给出：

* `Hsq`：`𝓗` 的离散形态 `½Σ w_j a_j²`；
* `Hsq_sub`：`𝓗(a) − 𝓗(b) = ½Σ w(a²−b²)`；
* `Hsq_step`：**`𝓗(a) − 𝓗(b) ≤ Σ w a(a−b)`**（`w ≥ 0`），即 `a(a−b) ≥ ½(a²−b²)` 的求和版。
-/

noncomputable section

namespace FVMNew

/-- `𝓗` 的离散形态：`½Σ_j w_j a_j²`。 -/
def Hsq {ι : Type*} (s : Finset ι) (w a : ι → ℝ) : ℝ :=
  1 / 2 * ∑ i ∈ s, w i * (a i) ^ 2

/-- `𝓗` 的差：`𝓗(a) − 𝓗(b) = ½Σ w(a²−b²)`。 -/
theorem Hsq_sub {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) :
    Hsq s w a - Hsq s w b = 1 / 2 * ∑ i ∈ s, w i * ((a i) ^ 2 - (b i) ^ 2) := by
  unfold Hsq
  have h1 : (∑ i ∈ s, w i * (a i) ^ 2) - (∑ i ∈ s, w i * (b i) ^ 2)
      = ∑ i ∈ s, w i * ((a i) ^ 2 - (b i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith [h1]

/-- **`𝓗` 的望远镜步**：`𝓗(a) − 𝓗(b) ≤ Σ w a(a−b)`（`w ≥ 0`）。 -/
theorem Hsq_step {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    Hsq s w a - Hsq s w b ≤ ∑ i ∈ s, w i * a i * (a i - b i) := by
  rw [Hsq_sub]
  have h := sum_two_mul_sub s w a b hw
  have h1 : (∑ i ∈ s, w i * (a i) ^ 2) - (∑ i ∈ s, w i * (b i) ^ 2)
      = ∑ i ∈ s, w i * ((a i) ^ 2 - (b i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith [h, h1]

/-- **乘上 `1/Δt`（`Δt > 0`）的形式**：`(1/Δt)(𝓗(a)−𝓗(b)) ≤ (1/Δt)Σ w a(a−b)`。 -/
theorem Hsq_step_div {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    1 / dt * (Hsq s w a - Hsq s w b) ≤ 1 / dt * (∑ i ∈ s, w i * a i * (a i - b i)) := by
  have h := Hsq_step s w a b hw
  have hpos : (0 : ℝ) < 1 / dt := by positivity
  exact mul_le_mul_of_nonneg_left h (le_of_lt hpos)

end FVMNew
