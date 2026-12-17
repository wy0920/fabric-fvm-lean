import FVMNew.ExactInterior

/-!
# 显式 RT 的 budget 分解（T 行，按分量）

本文件把 `ExactInterior.exactRT_T` 的 tested 项按论文分成四个分量，并分别
识别为 `J₄` 的对流项、`J₆` 的扩散项、`J₅rest` 的储存项与 `J₇` 的边界余项。
-/

noncomputable section

open FVM

namespace FVMNew

/-- T 行系数误差 `ΔA = A^E − A`（半节点）。 -/
def dAT {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => exactA p h.epsHE h.uE j - (-(co.epsH k j * co.u k j * p.Cva))

/-- T 行系数误差 `ΔK_e = K_e^E − K_e`（半节点）。 -/
def dKeT {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => h.KeE j - co.Ke k j

/-- T 行测试权 `μ_T^k δ_t e`。 -/
def testT {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j

def rtTconv {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => fluxDiv dx (dAT h) (h.Tex (k + 1)) j
    + h.Tex (k + 1) j * divX dx (fun i => -dAT h i) j
def rt0Tconv {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  dAT h 0 * dxDiff dx (h.Tex (k + 1)) 0
def rtMTconv {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  dAT h (M - 1) * dxDiff dx (h.Tex (k + 1)) (M - 1)

def rtTdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => diffDiv dx (dKeT h) (h.Tex (k + 1)) j
def rt0Tdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (2 / dx) * dKeT h 0 * dxDiff dx (h.Tex (k + 1)) 0
def rtMTdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  -(2 / dx) * dKeT h (M - 1) * dxDiff dx (h.Tex (k + 1)) (M - 1)

def rtTstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => (co.Cv k j - h.CvE j) * dtDiff dt h.Tex k j
def rt0Tstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (co.Cv k 0 - h.CvE 0) * dtDiff dt h.Tex k 0
def rtMTstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (co.Cv k M - h.CvE M) * dtDiff dt h.Tex k M

def rtTR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => h.R1 j
def rt0TR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ := h.R1 0
def rtMTR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ := h.R1 M

/-- T 行对流系数误差 tested 项 = `J₄` 的 T 对流项。 -/
theorem TrtComp_Tconv_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := rtTconv h)
        (rt0Tconv h) (rtMTconv h) (T := T) (Tex := h.Tex) k
      = dx * (∑ j ∈ Finset.range M,
            dAT h j * dxDiff dx (h.Tex (k + 1)) j
              * avg (fun i => muT co nc k i * dtDiff dt (sub2 h.Tex T) k i) j) := by
  have hc := conv_comp_eq (M := M) (dx := dx) hdx hM
    (A := fun j => -dAT h j) (e := h.Tex (k + 1))
    (v := fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j)
  unfold TrtComp
  simpa only [rtTconv, rt0Tconv, rtMTconv, neg_neg] using hc

/-- T 行扩散系数误差 tested 项 = `J₆` 的 T 扩散项 `⟨Lx(ΔKe,Tex), μTδte⟩`。 -/
theorem ip_Lx_eq {M : ℕ} {dx : ℝ} (hM : 1 ≤ M) (a : ℕ → ℝ) (v w : Grid) :
    ip M dx (Lx M dx a v) w
      = (∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx a v j * w j)
        + wMac M dx 0 * ((2 / dx) * a 0 * dxDiff dx v 0) * w 0
        + wMac M dx M * (-((2 / dx) * a (M - 1) * dxDiff dx v (M - 1))) * w M := by
  unfold ip Lx
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j *
    (if j = 0 then (2 / dx) * a 0 * dxDiff dx v 0
     else if j = M then -((2 / dx) * a (M - 1) * dxDiff dx v (M - 1))
     else diffDiv dx a v j) * w j)]
  have hsum : (∑ j ∈ Finset.Ico 1 M, wMac M dx j *
      (if j = 0 then (2 / dx) * a 0 * dxDiff dx v 0
       else if j = M then -((2 / dx) * a (M - 1) * dxDiff dx v (M - 1))
       else diffDiv dx a v j) * w j)
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j * diffDiv dx a v j * w j := by
    apply Finset.sum_congr rfl
    intro j hj
    have h1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
    have h2 : j ≠ M := by have := (Finset.mem_Ico.mp hj).2; omega
    simp [h1, h2]
  rw [hsum]
  have hM0 : M ≠ 0 := by omega
  simp [hM0, Ne.symm hM0]
  ring

theorem TrtComp_Tdiff_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := rtTdiff h)
        (rt0Tdiff h) (rtMTdiff h) (T := T) (Tex := h.Tex) k
      = ip M dx (Lx M dx (dKeT h) (h.Tex (k + 1)))
          (fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j) := by
  unfold TrtComp rtTdiff rt0Tdiff rtMTdiff
  rw [ip_Lx_eq (M := M) (dx := dx) hM (dKeT h) (h.Tex (k + 1))
    (fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j)]
  repeat rw [add_left_cancel_iff]
  ring

/-- T 行储存系数误差 tested 项（内点 + 边界）= `J₅rest` 的 `C_v` 项（全节点 ip）。 -/
theorem TrtComp_Tstor_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := rtTstor h)
        (rt0Tstor h) (rtMTstor h) (T := T) (Tex := h.Tex) k
      = ip M dx (fun j => (co.Cv k j - h.CvE j) * dtDiff dt h.Tex k j)
          (fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j) := by
  unfold TrtComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
    * ((co.Cv k j - h.CvE j) * dtDiff dt h.Tex k j)
    * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j))]
  simp only [rtTstor, rt0Tstor, rtMTstor]
  ring

/-- T 行内点余项 tested 项 = `J₅rest` 的 `R₁` 内点部分。 -/
theorem TrtComp_TR_int_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * h.R1 j
        * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j))
      = dx * (∑ j ∈ Finset.Ico 1 M, h.R1 j
          * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjM : j ≠ M := by have := (Finset.mem_Ico.mp hj).2; omega
  rw [wMac_eq (M := M) (dx := dx) hj1 hjM]
  ring

/-- T 行边界余项 tested 项 = `J₇` 的 T 边界部分（`rT0 = (dx/2)R₁0` 等）。 -/
theorem TrtComp_TR_bdry_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    wMac M dx 0 * h.R1 0
        * (muT co nc k 0 * dtDiff dt (sub2 h.Tex T) k 0)
      + wMac M dx M * h.R1 M
        * (muT co nc k M * dtDiff dt (sub2 h.Tex T) k M)
      = muT co nc k 0 * (dx / 2 * h.R1 0)
          * dtDiff dt (sub2 h.Tex T) k 0
        + muT co nc k M * (dx / 2 * h.R1 M)
          * dtDiff dt (sub2 h.Tex T) k M := by
  rw [wMac_zero M dx, wMac_last M dx]
  ring

/-- 逐点：`exactRT_T = 对流 + 扩散 + 储存 + R₁`。 -/
theorem exactRT_T_pointwise {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {k : ℕ} (h : ExactInteriorData p M N dx dt co k) (j : ℕ) :
    exactRT_T h j
      = rtTconv h j + rtTdiff h j + rtTstor h j + rtTR h j := by
  have hflux : fluxDiv dx (dAT h) (h.Tex (k + 1)) j
      = fluxDiv dx (exactA p h.epsHE h.uE) (h.Tex (k + 1)) j
        - fluxDiv dx (fun i => -(co.epsH k i * co.u k i * p.Cva))
            (h.Tex (k + 1)) j := by
    unfold dAT
    exact fluxDiv_sub_left dx (exactA p h.epsHE h.uE)
      (fun i => -(co.epsH k i * co.u k i * p.Cva)) (h.Tex (k + 1)) j
  have hdiv : h.Tex (k + 1) j * divX dx (fun i => -dAT h i) j
      = h.Tex (k + 1) j * divX dx (fun i => h.epsHE i * h.uE i * p.Cva) j
        - h.Tex (k + 1) j * divX dx (fun i => co.epsH k i * co.u k i * p.Cva) j := by
    have h1 : (fun i => -dAT h i)
        = fun i => h.epsHE i * h.uE i * p.Cva
            - co.epsH k i * co.u k i * p.Cva := by
      funext i
      unfold dAT exactA
      ring
    rw [h1, divX_sub]
    ring
  have hdiff : diffDiv dx (dKeT h) (h.Tex (k + 1)) j
      = diffDiv dx h.KeE (h.Tex (k + 1)) j
        - diffDiv dx (fun i => co.Ke k i) (h.Tex (k + 1)) j := by
    unfold dKeT
    exact diffDiv_sub_left dx h.KeE (fun i => co.Ke k i) (h.Tex (k + 1)) j
  unfold exactRT_T rtTconv rtTdiff rtTstor rtTR
  rw [hflux, hdiv, hdiff]
  ring

theorem exactRT0_T_pointwise {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {k : ℕ} (h : ExactInteriorData p M N dx dt co k) :
    exactRT0_T h = rt0Tconv h + rt0Tdiff h + rt0Tstor h + rt0TR h := by
  unfold exactRT0_T rt0Tconv rt0Tdiff rt0Tstor rt0TR dAT dKeT
  ring

theorem exactRTM_T_pointwise {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {k : ℕ} (h : ExactInteriorData p M N dx dt co k) :
    exactRTM_T h = rtMTconv h + rtMTdiff h + rtMTstor h + rtMTR h := by
  unfold exactRTM_T rtMTconv rtMTdiff rtMTstor rtMTR dAT dKeT
  ring

/-- `exactRT_T` 的 tested 值 = 四个分量 tested 值之和。 -/
theorem TrtComp_exactRT_T_decomp {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := exactRT_T h)
        (exactRT0_T h) (exactRTM_T h) (T := T) (Tex := h.Tex) k
      = TrtComp (M := M) (dx := dx) dt co nc (RT := rtTconv h)
            (rt0Tconv h) (rtMTconv h) (T := T) (Tex := h.Tex) k
        + TrtComp (M := M) (dx := dx) dt co nc (RT := rtTdiff h)
            (rt0Tdiff h) (rtMTdiff h) (T := T) (Tex := h.Tex) k
        + TrtComp (M := M) (dx := dx) dt co nc (RT := rtTstor h)
            (rt0Tstor h) (rtMTstor h) (T := T) (Tex := h.Tex) k
        + (∑ j ∈ Finset.Ico 1 M, wMac M dx j * h.R1 j
            * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j))
        + wMac M dx 0 * h.R1 0
            * (muT co nc k 0 * dtDiff dt (sub2 h.Tex T) k 0)
        + wMac M dx M * h.R1 M
            * (muT co nc k M * dtDiff dt (sub2 h.Tex T) k M) := by
  unfold TrtComp
  rw [exactRT0_T_pointwise h, exactRTM_T_pointwise h]
  have hsum : (∑ j ∈ Finset.Ico 1 M, wMac M dx j * exactRT_T h j
        * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j))
      = ∑ j ∈ Finset.Ico 1 M, wMac M dx j
          * (rtTconv h j + rtTdiff h j + rtTstor h j + rtTR h j)
          * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [exactRT_T_pointwise h j]
  rw [hsum]
  simp only [rtTR, rt0TR, rtMTR, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- T 行完整 budget 恒等式：`TrtComp(exactRT_T)` 等于 `J₄_T + J₆_T + J₅rest_T + J₇_T`。 -/
theorem TrtComp_exactRT_T_eq_budget {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    TrtComp (M := M) (dx := dx) dt co nc (RT := exactRT_T h)
        (exactRT0_T h) (exactRTM_T h) (T := T) (Tex := h.Tex) k
      = dx * (∑ j ∈ Finset.range M,
            dAT h j * dxDiff dx (h.Tex (k + 1)) j
              * avg (fun i => muT co nc k i * dtDiff dt (sub2 h.Tex T) k i) j)
        + ip M dx (Lx M dx (dKeT h) (h.Tex (k + 1)))
            (fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j)
        + ip M dx (fun j => (co.Cv k j - h.CvE j) * dtDiff dt h.Tex k j)
            (fun j => muT co nc k j * dtDiff dt (sub2 h.Tex T) k j)
        + dx * (∑ j ∈ Finset.Ico 1 M, h.R1 j
            * (muT co nc k j * dtDiff dt (sub2 h.Tex T) k j))
        + muT co nc k 0 * (dx / 2 * h.R1 0)
            * dtDiff dt (sub2 h.Tex T) k 0
        + muT co nc k M * (dx / 2 * h.R1 M)
            * dtDiff dt (sub2 h.Tex T) k M := by
  rw [TrtComp_exactRT_T_decomp h, TrtComp_Tconv_eq h hdx hM,
    TrtComp_Tdiff_eq h hM, TrtComp_Tstor_eq h hM]
  have hi := TrtComp_TR_int_eq (T := T) (nc := nc) h
  have hb := TrtComp_TR_bdry_eq (T := T) (nc := nc) h
  linarith [hi, hb]

end FVMNew
