import FVMNew.J3Convection

/-!
# `section_4_lean_4.md` · Module 4.1 / `J_4`：系数误差项的消去

md 第 254–258 行：

* `‖ΔA^k‖_{1/2} ≤ C_{AB}(Δx² + √𝓔₀^k + √𝓗^k)`；
* 交叉项 `⟨ΔA·δ_xe, μ_Tδ_te⟩` 用 Young 吸收到 `ε‖δ_te‖² + C(ε)(𝓗 + 𝓔₀ + Δx⁴)`。

本文件给出两个代数零件：

1. `sqrt_sum_sq_le`：`(C(Δx² + √E₀ + √H))² ≤ 3C²(Δx⁴ + E₀ + H)`（`(x+y+z)² ≤ 3(x²+y²+z²)`）；
2. `j4_coeff`：`ΔA² ≤ K` 时 `|ΔA·g·(μ·d)| ≤ εd² + K(μg)²/(4ε)`；
3. `j4_coeff_sum`：求和版。
-/

noncomputable section

namespace FVMNew

/-- **`(x+y+z)²` 的三倍展开**：`(C(Δx²+√E₀+√H))² ≤ 3C²(Δx⁴+E₀+H)`。 -/
theorem sqrt_sum_sq_le {C dx2 E0 H : ℝ} (hC : 0 ≤ C) (hE0 : 0 ≤ E0) (hH : 0 ≤ H) :
    (C * (dx2 ^ 2 + Real.sqrt E0 + Real.sqrt H)) ^ 2 ≤ 3 * C ^ 2 * (dx2 ^ 4 + E0 + H) := by
  have hs1 : (Real.sqrt E0) ^ 2 = E0 := Real.sq_sqrt hE0
  have hs2 : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH
  have hsum : (dx2 ^ 2 + Real.sqrt E0 + Real.sqrt H) ^ 2
      ≤ 3 * (dx2 ^ 4 + E0 + H) := by
    nlinarith [sq_nonneg (dx2 ^ 2 - Real.sqrt E0), sq_nonneg (dx2 ^ 2 - Real.sqrt H),
      sq_nonneg (Real.sqrt E0 - Real.sqrt H), hs1, hs2,
      Real.sqrt_nonneg E0, Real.sqrt_nonneg H, sq_nonneg (dx2 ^ 2)]
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  calc (C * (dx2 ^ 2 + Real.sqrt E0 + Real.sqrt H)) ^ 2
      = C ^ 2 * (dx2 ^ 2 + Real.sqrt E0 + Real.sqrt H) ^ 2 := by ring
    _ ≤ C ^ 2 * (3 * (dx2 ^ 4 + E0 + H)) := mul_le_mul_of_nonneg_left hsum hC2
    _ = 3 * C ^ 2 * (dx2 ^ 4 + E0 + H) := by ring

/-- **`J_4` 逐点消去**：`ΔA² ≤ K` ⟹ `|ΔA·g·(μ·d)| ≤ εd² + K(μg)²/(4ε)`。 -/
theorem j4_coeff {dA g mu d eps K : ℝ} (heps : 0 < eps) (hK : 0 ≤ K)
    (hdA2 : dA ^ 2 ≤ K) :
    |dA * g * (mu * d)| ≤ eps * d ^ 2 + K * (mu ^ 2 * g ^ 2) / (4 * eps) := by
  have hdA : |dA| ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq_eq_abs dA]
    exact Real.sqrt_le_sqrt hdA2
  have hAB : |dA * g| = |dA| * |g| := abs_mul _ _
  have hCD : |mu * d| = |mu| * |d| := abs_mul _ _
  have step1 : |dA * g * (mu * d)| = |dA| * (|g| * (|mu| * |d|)) := by
    rw [abs_mul, hAB, hCD]
    ring
  have step2 : |dA| * (|g| * (|mu| * |d|)) ≤ Real.sqrt K * (|g| * (|mu| * |d|)) :=
    mul_le_mul_of_nonneg_right hdA (by positivity)
  have hre : Real.sqrt K * (|g| * (|mu| * |d|)) = |d| * (Real.sqrt K * (|g| * |mu|)) := by ring
  have hy := abs_mul_le_young (q := |d|) (R := Real.sqrt K * (|g| * |mu|)) heps
  have habs : abs (|d| * (Real.sqrt K * (|g| * |mu|)))
      = |d| * (Real.sqrt K * (|g| * |mu|)) := abs_of_nonneg (by positivity)
  rw [habs] at hy
  have hK2 : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK
  have h4 : (Real.sqrt K * (|g| * |mu|)) ^ 2 / (4 * eps) = K * (mu ^ 2 * g ^ 2) / (4 * eps) := by
    have hgu : |g| ^ 2 = g ^ 2 := sq_abs g
    have hmu2 : |mu| ^ 2 = mu ^ 2 := sq_abs mu
    rw [mul_pow, mul_pow, hgu, hmu2]
    rw [hK2]
    ring
  have h5 : |d| ^ 2 = d ^ 2 := sq_abs d
  calc |dA * g * (mu * d)| = |dA| * (|g| * (|mu| * |d|)) := step1
    _ ≤ Real.sqrt K * (|g| * (|mu| * |d|)) := step2
    _ = |d| * (Real.sqrt K * (|g| * |mu|)) := hre
    _ ≤ eps * |d| ^ 2 + (Real.sqrt K * (|g| * |mu|)) ^ 2 / (4 * eps) := hy
    _ = eps * d ^ 2 + K * (mu ^ 2 * g ^ 2) / (4 * eps) := by rw [h5, h4]

/-- **`J_4` 求和版**。 -/
theorem j4_coeff_sum {ι : Type*} (s : Finset ι) (dA g mu d : ι → ℝ)
    {eps K : ℝ} (heps : 0 < eps) (hK : 0 ≤ K)
    (h2 : ∀ i ∈ s, (dA i) ^ 2 ≤ K) :
    |∑ i ∈ s, dA i * g i * (mu i * d i)|
      ≤ eps * (∑ i ∈ s, (d i) ^ 2)
        + K / (4 * eps) * (∑ i ∈ s, (mu i) ^ 2 * (g i) ^ 2) := by
  have h1 : |∑ i ∈ s, dA i * g i * (mu i * d i)|
      ≤ ∑ i ∈ s, |dA i * g i * (mu i * d i)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hstep : (∑ i ∈ s, |dA i * g i * (mu i * d i)|)
      ≤ ∑ i ∈ s, (eps * (d i) ^ 2 + K * ((mu i) ^ 2 * (g i) ^ 2) / (4 * eps)) :=
    Finset.sum_le_sum (fun i hi => j4_coeff heps hK (h2 i hi))
  have hsplit : (∑ i ∈ s, (eps * (d i) ^ 2 + K * ((mu i) ^ 2 * (g i) ^ 2) / (4 * eps)))
      = eps * (∑ i ∈ s, (d i) ^ 2)
        + K / (4 * eps) * (∑ i ∈ s, (mu i) ^ 2 * (g i) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  linarith [h1, hstep, hsplit.le, hsplit.ge]

end FVMNew
