import FVMNew.MainTheorem

/-!
# Stage D1：从"求和后的逐层不等式"到 `PerStep`

md §4.3 第 3 步（求和 `J_1^k`–`J_7^k` 之后的产物，`0 ≤ m ≤ l`）：

`𝓨^{m+1}/2 + (c_0/4)Δt Σ_{k≤m}𝓣^{k+1/2} ≤ M_0Δt Σ_{k≤m}(𝓨^{k+1}+𝓨^k) + M_2 D²`.  （`SumStep`）

在 `𝓨^0 = 0`、`M_0Δt ≤ 1/4` 下，这等价于 `PerStep`：

`𝓨^{m+1} + c_0Δt Σ_{k≤m}𝓣 ≤ 8M_0Δt Σ_{k≤m}𝓨^k + 4M_2 D²`.

本文件：`SumStep` 的定义与 `perStep_of_sumStep`（机器验证的代数）。
**Stage D2** 的任务就是证明 `SumStep` 对 `Yseq`/`Tseq` 成立。
-/

noncomputable section

namespace FVMNew

/-- **§4.4 求和后的逐层不等式**（`D2` 的形式化目标）。 -/
def SumStep (Y Td : ℕ → ℝ) (M0 M2 D2 c0 dt : ℝ) (l : ℕ) : Prop :=
  ∀ m, m ≤ l →
    (1 / 2) * Y (m + 1) + (c0 / 4) * dt * (∑ k ∈ Finset.range (m + 1), Td k)
      ≤ M0 * dt * (∑ k ∈ Finset.range (m + 1), (Y (k + 1) + Y k)) + M2 * D2

/-- 求和移位：`Σ_{k≤m} Y(k+1) = Σ_{k≤m} Y k + Y(m+1) − Y 0`。 -/
theorem sum_range_succ_shift (Y : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), Y (k + 1))
      = (∑ k ∈ Finset.range (m + 1), Y k) + Y (m + 1) - Y 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ (fun k => Y (k + 1)) (n + 1),
        Finset.sum_range_succ Y (n + 1), ih]
      ring

/-- **D1（主引理）**：`SumStep` + `𝓨^0 = 0` + `M_0Δt ≤ 1/4` ⟹ `PerStep`。 -/
theorem perStep_of_sumStep {Y Td : ℕ → ℝ} {M0 M2 D2 c0 dt : ℝ} {l : ℕ}
    (hY0 : Y 0 = 0) (hYnn : ∀ k, 0 ≤ Y k) (hM0 : 0 < M0) (hdt : 0 < dt)
    (hsmall : M0 * dt ≤ 1 / 4) (hS : SumStep Y Td M0 M2 D2 c0 dt l) :
    PerStep Y Td M0 M2 D2 c0 dt l := by
  intro m hm
  have h1 := hS m hm
  -- 求和恒等式
  have hsum : (∑ k ∈ Finset.range (m + 1), (Y (k + 1) + Y k))
      = Y (m + 1) + 2 * (∑ k ∈ Finset.range (m + 1), Y k) - Y 0 := by
    rw [Finset.sum_add_distrib, sum_range_succ_shift]
    ring
  rw [hsum, hY0] at h1
  -- 乘以 4：`(2 − 4M₀Δt)·𝓨^{m+1} + c₀Δt Σ𝓣 ≤ 8M₀Δt Σ𝓨 + 4M₂D²`
  have key : (2 - 4 * M0 * dt) * Y (m + 1)
      + c0 * dt * (∑ k ∈ Finset.range (m + 1), Td k)
      ≤ 8 * M0 * dt * (∑ k ∈ Finset.range (m + 1), Y k) + 4 * M2 * D2 := by
    nlinarith [h1]
  have hcoef : 1 ≤ 2 - 4 * M0 * dt := by linarith [hsmall]
  have hYnn' : 0 ≤ Y (m + 1) := hYnn (m + 1)
  have hstep : Y (m + 1) ≤ (2 - 4 * M0 * dt) * Y (m + 1) := by nlinarith [hcoef, hYnn']
  linarith [key, hstep]

end FVMNew
