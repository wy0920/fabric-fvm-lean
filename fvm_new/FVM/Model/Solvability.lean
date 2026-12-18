import FVM.Model.CoupledScheme
import FVM.Model.RadialScheme

/-!
# 数值解的存在唯一性（缺口 G1）

论文（261125 L532 起）直接假设三个格式的解存在，然后做误差估计；**存在唯一性未证**。
本文件把它显式化为：

* `tDiag` / `caDiag` / `wDiag`：三个格式移到左端后的**对角系数**；
* 充分条件（论文**未列**）：
  - T 方程：`λ·∂_TΓ_ce ≤ 0` ⇒ 对角被增强 `C_v/Δt − λ∂_TΓ_ce ≥ C_v/Δt > 0`；
  - Ca 方程：`H ≥ 0` ⇒ 对角 `ε/Δt + H ≥ ε/Δt > 0`；
  - W 方程：`ρ(1−ε) > 0` ⇒ 对角 `ρ(1−ε)/Δt + 扩散正项 > 0`；
* `NumericalSolution`：把"解存在且满足格式"作为**显式假设**（G1），供 Phase 6 使用。

注意：`λ·∂_TΓ_ce ≤ 0` 不在 (H1)–(H3) 中；若 `∂_TΓ_ce > 0`，T 系统可能失去 M-矩阵结构，
论文的存在性论证需要补这一条（或换成 `Δt` 足够小的条件）。
-/

noncomputable section

namespace FVM

/-- T 方程左端的对角系数：`C_v/Δt − λ∂_TΓ_ce`。 -/
def tDiag (Cv lam dTGam dt : ℝ) : ℝ := Cv / dt - lam * dTGam

/-- Ca 方程左端的对角系数：`ε/Δt + H`（来自 `−Γ_ce^{k+1} = −Γ_0 − H·C_a^{k+1}`）。 -/
def caDiag (eps H dt : ℝ) : ℝ := eps / dt + H

/-- W 方程左端的对角系数（只算时间项与 `+扩散正项` 的下界）：`ρ(1−ε)/Δt`。 -/
def wDiag (rho eps dt : ℝ) : ℝ := rho * (1 - eps) / dt

/-- 若 `λ∂_TΓ_ce ≤ 0`，T 方程的对角被增强。 -/
theorem tDiag_ge {Cv lam dTGam dt : ℝ} (_hdt : 0 < dt) (_hCv : 0 < Cv)
    (hsign : lam * dTGam ≤ 0) : Cv / dt ≤ tDiag Cv lam dTGam dt := by
  unfold tDiag
  linarith

/-- Under the sign condition, the T diagonal is strictly positive. -/
theorem tDiag_pos {Cv lam dTGam dt : ℝ} (hdt : 0 < dt) (hCv : 0 < Cv)
    (hsign : lam * dTGam ≤ 0) : 0 < tDiag Cv lam dTGam dt :=
  lt_of_lt_of_le (div_pos hCv hdt) (tDiag_ge hdt hCv hsign)

/-- 若 `H ≥ 0`，Ca 方程的对角被增强。 -/
theorem caDiag_ge {eps H dt : ℝ} (_hdt : 0 < dt) (_heps : 0 < eps) (hH : 0 ≤ H) :
    eps / dt ≤ caDiag eps H dt := by
  unfold caDiag
  linarith

/-- Under `H ≥ 0`, the Ca diagonal is strictly positive. -/
theorem caDiag_pos {eps H dt : ℝ} (hdt : 0 < dt) (heps : 0 < eps) (hH : 0 ≤ H) :
    0 < caDiag eps H dt :=
  lt_of_lt_of_le (div_pos heps hdt) (caDiag_ge hdt heps hH)

/-- 若 `ρ>0`、`ε<1`，W 方程的时间项对角为正。 -/
theorem wDiag_pos {rho eps dt : ℝ} (hdt : 0 < dt) (hrho : 0 < rho) (heps : eps < 1) :
    0 < wDiag rho eps dt := by
  unfold wDiag
  apply div_pos _ hdt
  exact mul_pos hrho (by linarith)

/-- **G1（显式假设）**：数值解存在且满足径向与宏观格式及初值。 -/
structure NumericalSolution (p : Params) (M N Mr : ℕ) (dx dt dr : ℝ)
    (co : DiscCoeffs M N) (T0 Ca0 W0 : ℕ → ℝ) where
  T : ℕ → ℕ → ℝ
  Ca : ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  C : ℕ → ℕ → ℝ
  radial : RadialScheme p Mr dr dt C
  coupled : CoupledScheme p M N dx dt co T Ca W
  initial : CoupledInitial M T Ca W T0 Ca0 W0

/-- Discrete maximum principle at an interior radial node: at a local maximum
the radial Laplacian is nonpositive. -/
theorem radLap_interior_nonpos {df dr : ℝ} (hdf : 0 < df) (hdr : 0 < dr)
    {v : Grid} {i : ℕ} (hi : 1 ≤ i)
    (hmax : v (i + 1) ≤ v i) (hmaxm : v (i - 1) ≤ v i) :
    radLap df dr v i ≤ 0 := by
  have hi0 : i ≠ 0 := by omega
  have hii : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hi)
  simp only [radLap, if_neg hi0]
  have hd1 : radDiff dr v i ≤ 0 := by
    unfold radDiff
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
  have hd0 : 0 ≤ radDiff dr v (i - 1) := by
    unfold radDiff
    have hsub : i - 1 + 1 = i := by omega
    rw [hsub]
    exact div_nonneg (by linarith) hdr.le
  have hdiv : radDiv dr v i ≤ 0 := by
    unfold radDiv
    have hnonneg1 : 0 ≤ ((i : ℝ) + 1 / 2) * dr := by positivity
    have hnonneg2 : 0 ≤ ((i : ℝ) - 1 / 2) * dr := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      nlinarith [hdr]
    have h1 : ((i : ℝ) + 1 / 2) * dr * radDiff dr v i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg1 hd1
    have h2 : 0 ≤ ((i : ℝ) - 1 / 2) * dr * radDiff dr v (i - 1) :=
      mul_nonneg hnonneg2 hd0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
  have hcoef : 0 ≤ df / ((i : ℝ) * dr) :=
    (div_pos hdf (mul_pos hii hdr)).le
  exact mul_nonpos_of_nonneg_of_nonpos hcoef hdiv

/-- Discrete maximum principle at the radial centre `i=0`. -/
theorem radLap_zero_nonpos {df dr : ℝ} (hdf : 0 < df) (hdr : 0 < dr)
    {v : Grid} (hmax : v 1 ≤ v 0) :
    radLap df dr v 0 ≤ 0 := by
  simp only [radLap, if_pos rfl, radOp0, radDiff]
  have h4 : 0 < 4 * df := by positivity
  have hcoef : 0 ≤ 4 * df / dr := (div_pos h4 hdr).le
  have hdiff : (v (0 + 1) - v 0) / dr ≤ 0 := by
    simp only [zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
  exact mul_nonpos_of_nonneg_of_nonpos hcoef hdiff

/-- One-step maximum principle for the homogeneous implicit radial step:
if a grid `D` satisfies the interior and centre equations with zero surface
value, then every node is nonpositive. -/
theorem radial_step_nonpos {Mr : ℕ} (hMr : 1 ≤ Mr) {df dr dt : ℝ}
    (hdf : 0 < df) (hdr : 0 < dr) (hdt : 0 < dt) {D : Grid}
    (hint : ∀ i, 1 ≤ i → i ≤ Mr - 1 → D i / dt = radLap df dr D i)
    (hcenter : D 0 / dt = radOp0 df dr D)
    (hbd : D Mr = 0) :
    ∀ i, i ≤ Mr → D i ≤ 0 := by
  intro j hj
  by_contra hnot
  push_neg at hnot
  have hne : (Finset.range (Mr + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (Mr + 1)) D hne
  have hi_le : i ≤ Mr := by simpa using hi
  have hposi : 0 < D i := lt_of_lt_of_le hnot (hmax j (by simpa using hj))
  have hmax_mem : ∀ k, k ≤ Mr → D k ≤ D i := by
    intro k hk
    exact hmax k (by simpa using hk)
  by_cases hiM : i = Mr
  · rw [hiM, hbd] at hposi
    exact lt_irrefl 0 hposi
  · have hi_lt : i < Mr := lt_of_le_of_ne hi_le hiM
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : D 1 ≤ D 0 := hmax_mem 1 (by omega)
      have hz := radLap_zero_nonpos (df := df) (dr := dr) hdf hdr h1
      have hz' : radOp0 df dr D ≤ 0 := by simpa [radLap] using hz
      have hleft : 0 < D 0 / dt := div_pos hposi hdt
      have heq := hcenter
      linarith
    · have hi1 : 1 ≤ i := by omega
      have hint_i := hint i hi1 (by omega)
      have hp : D (i + 1) ≤ D i := hmax_mem (i + 1) (by omega)
      have hm : D (i - 1) ≤ D i := hmax_mem (i - 1) (by omega)
      have hz := radLap_interior_nonpos (df := df) (dr := dr) hdf hdr hi1 hp hm
      have hleft : 0 < D i / dt := div_pos hposi hdt
      linarith

/-- The radial Laplacian is odd. -/
theorem radLap_neg (df dr : ℝ) (D : Grid) (i : ℕ) :
    radLap df dr (fun k : ℕ => -D k) i = - radLap df dr D i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [radLap, if_true, radOp0, radDiff]
    ring
  · simp only [radLap, if_neg hi0, radDiv, radDiff]
    ring

/-- The radial Laplacian is additive. -/
theorem radLap_sub (df dr : ℝ) (A B : Grid) (i : ℕ) :
    radLap df dr (fun k : ℕ => A k - B k) i
      = radLap df dr A i - radLap df dr B i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [radLap, if_true, radOp0, radDiff]
    ring
  · simp only [radLap, if_neg hi0, radDiv, radDiff]
    ring

/-- The centre radial operator is additive. -/
theorem radOp0_sub (df dr : ℝ) (A B : Grid) :
    radOp0 df dr (fun k : ℕ => A k - B k)
      = radOp0 df dr A - radOp0 df dr B := by
  unfold radOp0 radDiff
  ring

/-- Homogeneous implicit radial step with zero surface value is zero, provided
the diagonal positivity hypotheses on `df, dr, dt` hold. -/
theorem radial_step_zero {Mr : ℕ} (hMr : 1 ≤ Mr) {df dr dt : ℝ}
    (hdf : 0 < df) (hdr : 0 < dr) (hdt : 0 < dt) {D : Grid}
    (hint : ∀ i, 1 ≤ i → i ≤ Mr - 1 → D i / dt = radLap df dr D i)
    (hcenter : D 0 / dt = radOp0 df dr D)
    (hbd : D Mr = 0) :
    ∀ i, i ≤ Mr → D i = 0 := by
  have hnonpos := radial_step_nonpos (Mr := Mr) hMr (df := df) (dr := dr) (dt := dt)
    hdf hdr hdt hint hcenter hbd
  have hintn : ∀ i, 1 ≤ i → i ≤ Mr - 1 →
      (fun k : ℕ => -D k) i / dt = radLap df dr (fun k : ℕ => -D k) i := by
    intro i hi hle
    change (-D i) / dt = radLap df dr (fun k : ℕ => -D k) i
    rw [radLap_neg, neg_div, hint i hi hle]
  have hcentern : (fun k : ℕ => -D k) 0 / dt = radOp0 df dr (fun k : ℕ => -D k) := by
    change (-D 0) / dt = radOp0 df dr (fun k : ℕ => -D k)
    have hradn : radLap df dr (fun k : ℕ => -D k) 0 = radOp0 df dr (fun k : ℕ => -D k) := by
      simp [radLap]
    have hrad : radLap df dr D 0 = radOp0 df dr D := by simp [radLap]
    rw [← hradn, radLap_neg, neg_div, hcenter, ← hrad]
  have hbdn : (fun k : ℕ => -D k) Mr = 0 := by simp [hbd]
  have hnonneg := radial_step_nonpos (Mr := Mr) hMr (df := df) (dr := dr) (dt := dt)
    hdf hdr hdt hintn hcentern hbdn
  intro i hi
  have h1 : D i ≤ 0 := hnonpos i hi
  have h2 : -D i ≤ 0 := hnonneg i hi
  linarith

/-- Uniqueness of the radial scheme on all considered nodes: two solutions
with the same boundary data and zero initial value coincide. -/
theorem radialScheme_unique_on {p : Params} {Mr : ℕ} {dr dt : ℝ}
    (hMr : 1 ≤ Mr) (hdf : 0 < p.df) (hdr : 0 < dr) (hdt : 0 < dt)
    {C C' : ℕ → ℕ → ℝ}
    (hC : RadialScheme p Mr dr dt C) (hC' : RadialScheme p Mr dr dt C') :
    ∀ k i, i ≤ Mr → C k i = C' k i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [hC.initial i hi, hC'.initial i hi]
  | succ k ih =>
    let D : Grid := fun i => C (k + 1) i - C' (k + 1) i
    have hDzero : ∀ i, i ≤ Mr → D i = 0 := by
      apply radial_step_zero hMr hdf hdr hdt
      · intro i hi hle
        have h1 := hC.interior k i hi hle
        have h2 := hC'.interior k i hi hle
        have hRs := radLap_sub p.df dr (C (k + 1)) (C' (k + 1)) i
        have hik := ih i (by omega)
        dsimp [D]
        have hcalc : (C (k + 1) i - C' (k + 1) i) / dt
            = (C (k + 1) i - C k i) / dt - (C' (k + 1) i - C' k i) / dt
              + (C k i - C' k i) / dt := by ring
        rw [hcalc, h1, h2, hik, ← hRs]
        ring
      · have h1 := hC.center k
        have h2 := hC'.center k
        have hRs := radOp0_sub p.df dr (C (k + 1)) (C' (k + 1))
        have hik := ih 0 (by omega)
        dsimp [D]
        have hcalc : (C (k + 1) 0 - C' (k + 1) 0) / dt
            = (C (k + 1) 0 - C k 0) / dt - (C' (k + 1) 0 - C' k 0) / dt
              + (C k 0 - C' k 0) / dt := by ring
        rw [hcalc, h1, h2, hik, ← hRs]
        ring
      · have h1 := hC.surface k
        have h2 := hC'.surface k
        dsimp [D]
        rw [h1, h2]
        ring
    intro i hi
    have hz := hDzero i hi
    dsimp [D] at hz
    exact sub_eq_zero.mp hz

/-- Existence for the special radial grid `Mr = 1`: the centre value follows
the explicit geometric recurrence `a_{k+1} = r*a_k + (1-r)`, `a_0 = 0`. -/
theorem radialScheme_exists_one {p : Params} {dr dt : ℝ}
    (hdf : 0 < p.df) (hdr : 0 < dr) (hdt : 0 < dt) :
    ∃ C : ℕ → ℕ → ℝ, RadialScheme p 1 dr dt C := by
  let Den : ℝ := dr ^ 2 + 4 * p.df * dt
  let r : ℝ := dr ^ 2 / Den
  let C : ℕ → ℕ → ℝ := fun k i =>
    if k = 0 then 0 else if i = 0 then 1 - r ^ k else 1
  have hDen : 0 < Den := by
    dsimp [Den]
    positivity
  have hC0 : ∀ k, C k 0 = 1 - r ^ k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [C]
    · simp [C, hk]
  have hC1 : ∀ k, C (k + 1) 1 = 1 := by
    intro k
    simp [C]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro k i hi hle
    omega
  · intro k
    have hck := hC0 k
    have hck1 := hC0 (k + 1)
    rw [hck, hck1]
    unfold radOp0 radDiff
    rw [hC1 k, hck1]
    rw [pow_succ]
    dsimp [r, Den] at *
    field_simp [hdr.ne', hdt.ne']
    ring
  · intro k
    exact hC1 k
  · intro i hi
    simp [C]

/-- The variable-coefficient W-operator `diffDiv - divX*DeltaX` is the
symmetric average-coefficient second difference. -/
theorem diffDiv_sub_divX_mul_DeltaX {dx : ℝ} (hdx : dx ≠ 0) (K v : Grid)
    {j : ℕ} (hj : 1 ≤ j) :
    diffDiv dx K v j - divX dx K j * DeltaX dx v j
      = ((K j + K (j - 1)) / 2)
          * (v (j + 1) - 2 * v j + v (j - 1)) / dx ^ 2 := by
  have hjm : j - 1 + 1 = j := by omega
  unfold diffDiv divX dxDiff DeltaX
  simp only [hjm]
  field_simp [hdx]
  ring

/-- Local maximum principle for the W diffusion operator: if
`v(j±1) ≤ v j` and `K j + K (j-1) ≥ 0`, the operator is nonpositive. -/
theorem WOp_nonpos_of_local_max {dx : ℝ} (hdx : 0 < dx) {K v : Grid}
    {j : ℕ} (hj : 1 ≤ j) (hK : 0 ≤ K j + K (j - 1))
    (hmax : v (j + 1) ≤ v j) (hmaxm : v (j - 1) ≤ v j) :
    diffDiv dx K v j - divX dx K j * DeltaX dx v j ≤ 0 := by
  rw [diffDiv_sub_divX_mul_DeltaX (ne_of_gt hdx) K v hj]
  have hKavg : 0 ≤ (K j + K (j - 1)) / 2 := by linarith
  have hsecond : v (j + 1) - 2 * v j + v (j - 1) ≤ 0 := by linarith
  have hmul : (K j + K (j - 1)) / 2
      * (v (j + 1) - 2 * v j + v (j - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hKavg hsecond
  exact div_nonpos_of_nonpos_of_nonneg hmul (pow_pos hdx 2).le

/-- At a local maximum at the left boundary, the W boundary flux
`(2/dx)*K0*dxDiff 0` is nonpositive when `K0 ≥ 0`. -/
theorem W_boundary_left_nonpos {dx : ℝ} (hdx : 0 < dx) {K0 : ℝ} (hK : 0 ≤ K0)
    {v : Grid} (hmax : v 1 ≤ v 0) :
    (2 / dx) * K0 * dxDiff dx v 0 ≤ 0 := by
  unfold dxDiff
  have hcoef : 0 ≤ (2 / dx) * K0 := by positivity
  have hdiff : (v (0 + 1) - v 0) / dx ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simpa using sub_nonpos.mpr hmax) hdx.le
  exact mul_nonpos_of_nonneg_of_nonpos hcoef hdiff

/-- At a local maximum at the right boundary (`M ≥ 1`), the W boundary flux
`-(2/dx)*Kl*dxDiff (M-1)` is nonpositive when `Kl ≥ 0`. -/
theorem W_boundary_right_nonpos {dx : ℝ} (hdx : 0 < dx) {Kl : ℝ} (hK : 0 ≤ Kl)
    {v : Grid} {M : ℕ} (hM : 1 ≤ M) (hmax : v (M - 1) ≤ v M) :
    -((2 / dx) * Kl * dxDiff dx v (M - 1)) ≤ 0 := by
  unfold dxDiff
  rw [Nat.sub_add_cancel hM]
  have hnonneg : 0 ≤ (2 / dx) * Kl * ((v M - v (M - 1)) / dx) := by
    have hcoef : 0 ≤ (2 / dx) * Kl := by positivity
    exact mul_nonneg hcoef (div_nonneg (by linarith) hdx.le)
  exact neg_nonpos.mpr hnonneg

/-- Homogeneous one-step W maximum principle: nonpositive time coefficient
`a`, nonnegative diffusion `K`, and the homogeneous interior/left/right
equations force every node `0..M` to be nonpositive. -/
theorem W_step_nonpos {M : ℕ} (hM : 1 ≤ M) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {a K v : Grid}
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j)
    (hint : ∀ j, 1 ≤ j → j ≤ M - 1 →
      a j * (v j / dt) = diffDiv dx K v j - divX dx K j * DeltaX dx v j)
    (hleft : a 0 * (v 0 / dt) = (2 / dx) * K 0 * dxDiff dx v 0)
    (hright : a M * (v M / dt)
      = -((2 / dx) * K (M - 1) * dxDiff dx v (M - 1))) :
    ∀ j, j ≤ M → v j ≤ 0 := by
  intro j hj
  by_contra hnot
  push_neg at hnot
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (M + 1)) v hne
  have hi_le : i ≤ M := by simpa using hi
  have hmax_mem : ∀ k, k ≤ M → v k ≤ v i := by
    intro k hk
    exact hmax k (by simpa using hk)
  have hposi : 0 < v i := lt_of_lt_of_le hnot (hmax_mem j hj)
  have hleftpos : 0 < a i * (v i / dt) := mul_pos (ha i) (div_pos hposi hdt)
  by_cases hiM : i = M
  · subst i
    have hR := W_boundary_right_nonpos (dx := dx) hdx (hK (M - 1)) hM
      (hmax_mem (M - 1) (by omega))
    linarith
  · by_cases hi0 : i = 0
    · subst hi0
      have hR := W_boundary_left_nonpos (dx := dx) hdx (hK 0)
        (hmax_mem 1 (by omega))
      linarith
    · have hi1 : 1 ≤ i := by omega
      have hle : i ≤ M - 1 := by omega
      have hL := hint i hi1 hle
      have hKsum : 0 ≤ K i + K (i - 1) := by
        have := hK i
        have := hK (i - 1)
        linarith
      have hR := WOp_nonpos_of_local_max (dx := dx) hdx (K := K) (v := v)
        hi1 hKsum (hmax_mem (i + 1) (by omega)) (hmax_mem (i - 1) (by omega))
      linarith

/-- The W diffusion operator is odd. -/
theorem WOp_neg {dx : ℝ} (hdx : dx ≠ 0) (K v : Grid) {j : ℕ} (hj : 1 ≤ j) :
    diffDiv dx K (fun k : ℕ => -v k) j
        - divX dx K j * DeltaX dx (fun k : ℕ => -v k) j
      = -(diffDiv dx K v j - divX dx K j * DeltaX dx v j) := by
  rw [diffDiv_sub_divX_mul_DeltaX hdx K (fun k : ℕ => -v k) hj,
    diffDiv_sub_divX_mul_DeltaX hdx K v hj]
  ring

theorem WOp_add {dx : ℝ} (hdx : dx ≠ 0) (K : Grid) (A B : Grid) {j : ℕ}
    (hj : 1 ≤ j) :
    diffDiv dx K (fun k : ℕ => A k + B k) j
        - divX dx K j * DeltaX dx (fun k : ℕ => A k + B k) j
      = (diffDiv dx K A j - divX dx K j * DeltaX dx A j)
        + (diffDiv dx K B j - divX dx K j * DeltaX dx B j) := by
  rw [diffDiv_sub_divX_mul_DeltaX hdx K (fun k : ℕ => A k + B k) hj,
    diffDiv_sub_divX_mul_DeltaX hdx K A hj,
    diffDiv_sub_divX_mul_DeltaX hdx K B hj]
  ring

theorem WOp_smul {dx : ℝ} (hdx : dx ≠ 0) (K : Grid) (c : ℝ) (A : Grid) {j : ℕ}
    (hj : 1 ≤ j) :
    diffDiv dx K (fun k : ℕ => c * A k) j
        - divX dx K j * DeltaX dx (fun k : ℕ => c * A k) j
      = c * (diffDiv dx K A j - divX dx K j * DeltaX dx A j) := by
  rw [diffDiv_sub_divX_mul_DeltaX hdx K (fun k : ℕ => c * A k) hj,
    diffDiv_sub_divX_mul_DeltaX hdx K A hj]
  ring

/-- Homogeneous one-step W problem with zero old layer has only the zero
new layer (under the positivity assumptions of `W_step_nonpos`). -/
theorem W_step_zero {M : ℕ} (hM : 1 ≤ M) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {a K v : Grid}
    (ha : ∀ j, 0 < a j) (hK : ∀ j, 0 ≤ K j)
    (hint : ∀ j, 1 ≤ j → j ≤ M - 1 →
      a j * (v j / dt) = diffDiv dx K v j - divX dx K j * DeltaX dx v j)
    (hleft : a 0 * (v 0 / dt) = (2 / dx) * K 0 * dxDiff dx v 0)
    (hright : a M * (v M / dt)
      = -((2 / dx) * K (M - 1) * dxDiff dx v (M - 1))) :
    ∀ j, j ≤ M → v j = 0 := by
  have hnonpos := W_step_nonpos hM hdx hdt ha hK hint hleft hright
  have hintn : ∀ j, 1 ≤ j → j ≤ M - 1 →
      a j * ((fun k : ℕ => -v k) j / dt)
        = diffDiv dx K (fun k : ℕ => -v k) j
          - divX dx K j * DeltaX dx (fun k : ℕ => -v k) j := by
    intro j hj hle
    have h := hint j hj hle
    have ho := WOp_neg (ne_of_gt hdx) K v hj
    have hneg : a j * ((fun k : ℕ => -v k) j / dt)
        = -(a j * (v j / dt)) := by ring
    rw [hneg, h, ho]
  have hleftn : a 0 * ((fun k : ℕ => -v k) 0 / dt)
      = (2 / dx) * K 0 * dxDiff dx (fun k : ℕ => -v k) 0 := by
    have hneg : a 0 * ((fun k : ℕ => -v k) 0 / dt)
        = -(a 0 * (v 0 / dt)) := by ring
    rw [hneg, hleft]
    unfold dxDiff
    ring
  have hrightn : a M * ((fun k : ℕ => -v k) M / dt)
      = -((2 / dx) * K (M - 1)
          * dxDiff dx (fun k : ℕ => -v k) (M - 1)) := by
    have hneg : a M * ((fun k : ℕ => -v k) M / dt)
        = -(a M * (v M / dt)) := by ring
    rw [hneg, hright]
    unfold dxDiff
    ring
  have hnonneg := W_step_nonpos hM hdx hdt ha hK hintn hleftn hrightn
  intro j hj
  have h1 : v j ≤ 0 := hnonpos j hj
  have h2 : -v j ≤ 0 := hnonneg j hj
  linarith

end FVM
