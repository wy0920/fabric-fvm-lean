import FVMNew.ExactBudget

/-!
# Ca 行显式 RT 的 budget 分量

把 `ExactInterior.exactRT_C` 的 tested 项分成：
`ΔB` 对流（`J₄`）、`ΔD` 非保守项（`J₄`）、`ΔD` 保守项 + 边界拆分（`J₆`）、
`ε` 储存项（`J₅rest`）、`R₂` 内点/边界（`J₅rest`/`J₇`）。
-/

noncomputable section

open FVM

namespace FVMNew

def dBCa {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => exactB h.epsHE h.uE j - (-(co.epsH k j * co.u k j))
def dDCa {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => h.DHalfE j - co.D_half k j
def dDnodeCa {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => h.DnodeE j - co.D_node k j
def testC {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {nc : NewCoeffs M N} {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j

def rtCconv {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => fluxDiv dx (dBCa h) (h.Caex (k + 1)) j
    + h.Caex (k + 1) j * divX dx (fun i => -dBCa h i) j
def rt0Cconv {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  dBCa h 0 * dxDiff dx (h.Caex (k + 1)) 0
def rtMCconv {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  dBCa h (M - 1) * dxDiff dx (h.Caex (k + 1)) (M - 1)

def rtCnc {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => - divX dx (dDCa h) j * DeltaX dx (h.Caex (k + 1)) j

def rtCdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => diffDiv dx (dDCa h) (h.Caex (k + 1)) j
def rt0Cdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (2 / dx) * dDnodeCa h 0 * dxDiff dx (h.Caex (k + 1)) 0
def rtMCdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  -(2 / dx) * dDnodeCa h M * dxDiff dx (h.Caex (k + 1)) (M - 1)

def rtCstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => (co.eps k j - h.epsE j) * dtDiff dt h.Caex k j
def rt0Cstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (co.eps k 0 - h.epsE 0) * dtDiff dt h.Caex k 0
def rtMCstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (co.eps k M - h.epsE M) * dtDiff dt h.Caex k M

def rtCR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ := fun j => h.R2 j
def rt0CR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ := h.R2 0
def rtMCR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ := h.R2 M

/-- Ca 对流系数误差 tested 项 = `J₄` 的 Ca 对流项。 -/
theorem CartComp_Cconv_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    CartComp (M := M) (dx := dx) dt co nc (RT := rtCconv h)
        (rt0Cconv h) (rtMCconv h) (Ca := Ca) (Caex := h.Caex) k
      = dx * (∑ j ∈ Finset.range M,
            dBCa h j * dxDiff dx (h.Caex (k + 1)) j
              * avg (fun i => muC co nc k i * dtDiff dt (sub2 h.Caex Ca) k i) j) := by
  have hc := conv_comp_eq (M := M) (dx := dx) hdx hM
    (A := fun j => -dBCa h j) (e := h.Caex (k + 1))
    (v := fun j => muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j)
  unfold CartComp
  simpa only [rtCconv, rt0Cconv, rtMCconv, neg_neg] using hc

/-- Ca 扩散系数误差的非保守 tested 项 = `J₄` 的 `δ̄_x(ΔD)Δ_xC_a` 项。 -/
theorem CartComp_Cnc_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    CartComp (M := M) (dx := dx) dt co nc (RT := rtCnc h) 0 0
        (Ca := Ca) (Caex := h.Caex) k
      = - dx * (∑ j ∈ Finset.Ico 1 M,
            divX dx (dDCa h) j * DeltaX dx (h.Caex (k + 1)) j
              * muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j) := by
  unfold CartComp rtCnc
  simp only [mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjM : j ≠ M := by have := (Finset.mem_Ico.mp hj).2; omega
  rw [wMac_eq (M := M) (dx := dx) hj1 hjM]
  ring

/-- Ca 保守扩散 + 边界拆分 tested 项 = `J₆` 的 Ca 部分。 -/
theorem CartComp_Cdiff_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    CartComp (M := M) (dx := dx) dt co nc (RT := rtCdiff h)
        (rt0Cdiff h) (rtMCdiff h) (Ca := Ca) (Caex := h.Caex) k
      = ip M dx (Lx M dx (dDCa h) (h.Caex (k + 1)))
          (fun j => muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j)
        + (dDnodeCa h 0 - dDCa h 0) * dxDiff dx (h.Caex (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 h.Caex Ca) k 0
        - (dDnodeCa h M - dDCa h (M - 1)) * dxDiff dx (h.Caex (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 h.Caex Ca) k M := by
  unfold CartComp rtCdiff rt0Cdiff rtMCdiff
  rw [ip_Lx_eq (M := M) (dx := dx) hM (dDCa h) (h.Caex (k + 1))
    (fun j => muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j)]
  rw [wMac_zero M dx, wMac_last M dx]
  field_simp [hdx]
  ring

/-- Ca 储存系数误差 tested 项 = `J₅rest` 的 `ε` 项（全节点 ip）。 -/
theorem CartComp_Cstor_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    CartComp (M := M) (dx := dx) dt co nc (RT := rtCstor h)
        (rt0Cstor h) (rtMCstor h) (Ca := Ca) (Caex := h.Caex) k
      = ip M dx (fun j => (co.eps k j - h.epsE j) * dtDiff dt h.Caex k j)
          (fun j => muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j) := by
  unfold CartComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
    * ((co.eps k j - h.epsE j) * dtDiff dt h.Caex k j)
    * (muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j))]
  simp only [rtCstor, rt0Cstor, rtMCstor]
  ring

/-- Ca 内点 `R₂` tested 项 = `J₅rest` 的 `R₂` 内点部分。 -/
theorem CartComp_CR_int_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * h.R2 j
        * (muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j))
      = dx * (∑ j ∈ Finset.Ico 1 M, h.R2 j
          * (muC co nc k j * dtDiff dt (sub2 h.Caex Ca) k j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjM : j ≠ M := by have := (Finset.mem_Ico.mp hj).2; omega
  rw [wMac_eq (M := M) (dx := dx) hj1 hjM]
  ring

/-- Ca 边界 `R₂` tested 项 = `J₇` 的 Ca 边界部分。 -/
theorem CartComp_CR_bdry_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Ca : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    wMac M dx 0 * h.R2 0
        * (muC co nc k 0 * dtDiff dt (sub2 h.Caex Ca) k 0)
      + wMac M dx M * h.R2 M
        * (muC co nc k M * dtDiff dt (sub2 h.Caex Ca) k M)
      = muC co nc k 0 * (dx / 2 * h.R2 0)
          * dtDiff dt (sub2 h.Caex Ca) k 0
        + muC co nc k M * (dx / 2 * h.R2 M)
          * dtDiff dt (sub2 h.Caex Ca) k M := by
  rw [wMac_zero M dx, wMac_last M dx]
  ring

/-! ## W 行分量 -/

def dDwW {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => h.DwE j - co.Dw k j
def testW {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N}
    {W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => dtDiff dt (sub2 h.Wex W) k j

def rtWdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => diffDiv dx (dDwW h) (h.Wex (k + 1)) j
def rt0Wdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  (2 / dx) * dDwW h 0 * dxDiff dx (h.Wex (k + 1)) 0
def rtMWdiff {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  -(2 / dx) * dDwW h (M - 1) * dxDiff dx (h.Wex (k + 1)) (M - 1)

def rtWnc {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => - divX dx (dDwW h) j * DeltaX dx (h.Wex (k + 1)) j

def rtWstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ :=
  fun j => p.rho * (h.epsE j - co.eps k j) * dtDiff dt h.Wex k j
def rt0Wstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  p.rho * (h.epsE 0 - co.eps k 0) * dtDiff dt h.Wex k 0
def rtMWstor {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ :=
  p.rho * (h.epsE M - co.eps k M) * dtDiff dt h.Wex k M

def rtWR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℕ → ℝ := fun j => h.R3 j
def rt0WR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ := h.R3 0
def rtMWR {p : Params} {M N : ℕ} {dx dt : ℝ} {co : DiscCoeffs M N} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) : ℝ := h.R3 M

/-- W 行保守扩散系数误差 tested 项 = `J₆` 的 W 部分 `⟨Lx(ΔDw,Wex), δ_tζ⟩`。 -/
theorem WrtComp_Wdiff_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    WrtComp (M := M) (dx := dx) dt (RT := rtWdiff h)
        (rt0Wdiff h) (rtMWdiff h) (W := W) (Wex := h.Wex) k
      = ip M dx (Lx M dx (dDwW h) (h.Wex (k + 1))) (fun j => dtDiff dt (sub2 h.Wex W) k j) := by
  unfold WrtComp rtWdiff rt0Wdiff rtMWdiff
  rw [ip_Lx_eq (M := M) (dx := dx) hM (dDwW h) (h.Wex (k + 1))
    (fun j => dtDiff dt (sub2 h.Wex W) k j)]
  repeat rw [add_left_cancel_iff]
  ring

/-- W 行非保守扩散系数误差 tested 项 = `J₄` 的 `δ̄_x(ΔD_w)Δ_xW_ex` 项。 -/
theorem WrtComp_Wnc_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    WrtComp (M := M) (dx := dx) dt (RT := rtWnc h) 0 0 (W := W) (Wex := h.Wex) k
      = - dx * (∑ j ∈ Finset.Ico 1 M,
            divX dx (dDwW h) j * DeltaX dx (h.Wex (k + 1)) j
              * dtDiff dt (sub2 h.Wex W) k j) := by
  unfold WrtComp rtWnc
  simp only [mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjM : j ≠ M := by have := (Finset.mem_Ico.mp hj).2; omega
  rw [wMac_eq (M := M) (dx := dx) hj1 hjM]
  ring

/-- W 行储存系数误差 tested 项 = `J₅rest` 的 `ρ_s` 项。 -/
theorem WrtComp_Wstor_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) (hM : 1 ≤ M) :
    WrtComp (M := M) (dx := dx) dt (RT := rtWstor h)
        (rt0Wstor h) (rtMWstor h) (W := W) (Wex := h.Wex) k
      = ip M dx (fun j => p.rho * (h.epsE j - co.eps k j) * dtDiff dt h.Wex k j)
          (fun j => dtDiff dt (sub2 h.Wex W) k j) := by
  unfold WrtComp ip
  rw [sum_range_eq_zero_Ico_last hM (fun j => wMac M dx j
    * (p.rho * (h.epsE j - co.eps k j) * dtDiff dt h.Wex k j)
    * dtDiff dt (sub2 h.Wex W) k j)]
  simp only [rtWstor, rt0Wstor, rtMWstor]
  ring

/-- W 行内点 `R₃` tested 项 = `J₅rest` 的 `R₃` 内点部分。 -/
theorem WrtComp_WR_int_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    (∑ j ∈ Finset.Ico 1 M, wMac M dx j * h.R3 j
        * dtDiff dt (sub2 h.Wex W) k j)
      = dx * (∑ j ∈ Finset.Ico 1 M, h.R3 j
          * dtDiff dt (sub2 h.Wex W) k j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjM : j ≠ M := by have := (Finset.mem_Ico.mp hj).2; omega
  rw [wMac_eq (M := M) (dx := dx) hj1 hjM]
  ring

/-- W 行边界 `R₃` tested 项 = `J₇` 的 W 边界部分（`r_W = (dx/2)R₃`）。 -/
theorem WrtComp_WR_bdry_eq {p : Params} {M N : ℕ} {dx dt : ℝ}
    {co : DiscCoeffs M N} {W : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ExactInteriorData p M N dx dt co k) :
    wMac M dx 0 * h.R3 0 * dtDiff dt (sub2 h.Wex W) k 0
      + wMac M dx M * h.R3 M * dtDiff dt (sub2 h.Wex W) k M
      = dx / 2 * h.R3 0 * dtDiff dt (sub2 h.Wex W) k 0
        + dx / 2 * h.R3 M * dtDiff dt (sub2 h.Wex W) k M := by
  rw [wMac_zero M dx, wMac_last M dx]

end FVMNew
