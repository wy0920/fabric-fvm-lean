import FVMNew.LxOp

/-!
# 第 3 步：`J_2^k` 的网格层定义（tex 764–772）

`J_2^k := ⟨L_x(K_e^k, e^{k+1}), μ_T^k δ_t e⟩ + ⟨L_x(D^k, ξ^{k+1}), μ_C^k δ_t ξ⟩
        + ⟨L_x(D_w^k, ζ^{k+1}), δ_t ζ⟩
        − (μ_{T,0}^k/R_{t0}) e_0^{k+1} δ_t e_0 − (μ_{T,M}^k/R_{t,out}) e_M^{k+1} δ_t e_M
        − (μ_{C,0}^k/R_{d0}) ξ_0^{k+1} δ_t ξ_0 − (μ_{C,M}^k/R_{d,out}) ξ_M^{k+1} δ_t ξ_M
        + (D_0^k − D_{1/2}^k) δ_x ξ_{1/2}^{k+1} μ_{C,0}^k δ_t ξ_0
        − (D_M^k − D_{M−1/2}^k) δ_x ξ_{M−1/2}^{k+1} μ_{C,M}^k δ_t ξ_M`。

其中 `D_0^k := co.D_node k 0`、`D_{1/2}^k := co.D_half k 0`（同理 `D_M`、`D_{M−1/2}`），
`μ_T`、`μ_C` 见 `MuCoeff.lean`（tex 425）。
-/

noncomputable section

open FVM

namespace FVMNew

/-- tex 764–772 的 `J_2^k`（网格层）。 -/
def J2 (p : Params) {M N : ℕ} (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  ip M dx (Lx M dx (fun i => co.Ke k i) (sub2 Tex T (k + 1)))
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    + ip M dx (Lx M dx (fun i => co.D_half k i) (sub2 Caex Ca (k + 1)))
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    + ip M dx (Lx M dx (fun i => co.Dw k i) (sub2 Wex W (k + 1)))
      (fun j => dtDiff dt (sub2 Wex W) k j)
    - (muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0
    - (muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M
    - (muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0
    - (muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M
    + (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
        * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
    - (co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
        * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M

/-- **`J_2` 的显式形式**（用 `sbp_Lx` 把三个 `⟨L_x(...),·⟩` 展开为 −梯度项）。 -/
theorem J2_eq {M N : ℕ} {dx dt : ℝ} {p : Params}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} {k : ℕ}
    (hdx : dx ≠ 0) (hM : 1 ≤ M) :
    J2 p dx dt co nc (T := T) (Ca := Ca) (W := W) (Tex := Tex) (Caex := Caex) (Wex := Wex) k
      = - (∑ j ∈ Finset.range M, co.Ke k j * dxDiff dx (sub2 Tex T (k + 1)) j
            * dxDiff dx (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j * dx)
        - (∑ j ∈ Finset.range M, co.D_half k j * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * dxDiff dx (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j * dx)
        - (∑ j ∈ Finset.range M, co.Dw k j * dxDiff dx (sub2 Wex W (k + 1)) j
            * dxDiff dx (fun i => dtDiff dt (sub2 Wex W) k i) j * dx)
        - (muT co nc k 0 / p.Rt0) * sub2 Tex T (k + 1) 0 * dtDiff dt (sub2 Tex T) k 0
        - (muT co nc k M / RtM p) * sub2 Tex T (k + 1) M * dtDiff dt (sub2 Tex T) k M
        - (muC co nc k 0 / p.Rd0) * sub2 Caex Ca (k + 1) 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (muC co nc k M / RdM p) * sub2 Caex Ca (k + 1) M * dtDiff dt (sub2 Caex Ca) k M
        + (co.D_node k 0 - co.D_half k 0) * dxDiff dx (sub2 Caex Ca (k + 1)) 0
            * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
        - (co.D_node k M - co.D_half k (M - 1)) * dxDiff dx (sub2 Caex Ca (k + 1)) (M - 1)
            * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M := by
  unfold J2
  rw [sbp_Lx hdx hM (fun i => co.Ke k i) (sub2 Tex T (k + 1))
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)]
  rw [sbp_Lx hdx hM (fun i => co.D_half k i) (sub2 Caex Ca (k + 1))
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)]
  rw [sbp_Lx hdx hM (fun i => co.Dw k i) (sub2 Wex W (k + 1))
        (fun j => dtDiff dt (sub2 Wex W) k j)]
  ring

/-- tex 773–778 的 `J_3^k`（网格层）：

`Δx Σ_{j<M} (A δ_x e^{k+1} (μ_T δ_t e)_{j+1/2} + B δ_x ξ^{k+1} (μ_C δ_t ξ)_{j+1/2})
 − Δx Σ_{j∈Ico 1 M} (δ̄_x(D^k) Δ_x ξ^{k+1} μ_C δ_t ξ + δ̄_x(D_w^k) Δ_x ζ^{k+1} δ_t ζ)`，

其中 `A := −εuC_{v,a}`、`B := −εu`，半节点值用 `avg`（`(f_j+f_{j+1})/2`），
`δ̄_x` 用 `divX`，`Δ_x` 用 `DeltaX`。 -/
def J3 {M N : ℕ} (p : Params) (dx dt : ℝ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ) : ℝ :=
  dx * (∑ j ∈ Finset.range M,
        ((-(co.epsH k j * co.u k j * p.Cva)) * dxDiff dx (sub2 Tex T (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j
          + (-(co.epsH k j * co.u k j)) * dxDiff dx (sub2 Caex Ca (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j))
    - dx * (∑ j ∈ Finset.Ico 1 M,
        (divX dx (fun i => co.D_half k i) j * DeltaX dx (sub2 Caex Ca (k + 1)) j
            * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
          + divX dx (fun i => co.Dw k i) j * DeltaX dx (sub2 Wex W (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j))

/-- tex 798–803 的 `J_7^k`（边界半单元截断余项项）：

`μ_{T,0} \tilde r_{1,0} δ_t e_0 + μ_{T,M} \tilde r_{1,M} δ_t e_M
 + μ_{C,0} \tilde r_{2,0} δ_t ξ_0 + μ_{C,M} \tilde r_{2,M} δ_t ξ_M
 + \tilde r_{3,0} δ_t ζ_0 + \tilde r_{3,M} δ_t ζ_M`，

其中 `\tilde r_{m,j}^k = (Δx/2)\hat R_{m,j}^k`（`j=0,M`，`m=1,2,3`）。
Lean 模型未定义截断余项 `\hat R`，故这里把六个 `\tilde r` 作为参数传入。 -/
def J7 (dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ)
    (rT0 rTM rC0 rCM rW0 rWM : ℝ) : ℝ :=
  muT co nc k 0 * rT0 * dtDiff dt (sub2 Tex T) k 0
    + muT co nc k M * rTM * dtDiff dt (sub2 Tex T) k M
    + muC co nc k 0 * rC0 * dtDiff dt (sub2 Caex Ca) k 0
    + muC co nc k M * rCM * dtDiff dt (sub2 Caex Ca) k M
    + rW0 * dtDiff dt (sub2 Wex W) k 0
    + rWM * dtDiff dt (sub2 Wex W) k M

/-- tex 779–784 的 `J_4^k`（系数误差项）：

`Δx Σ_{j<M} (ΔA δ_x T(x,t_{k+1}) (μ_T δ_t e)_{j+1/2}
             + ΔB δ_x C_a(x,t_{k+1}) (μ_C δ_t ξ)_{j+1/2})
 − Δx Σ_{j∈Ico 1 M} (δ̄_x(ΔD) Δ_x C_a(x,t_{k+1}) μ_C δ_t ξ
                     + δ̄_x(ΔD_w) Δ_x \tilde W(x,t_{k+1}) δ_t ζ)`，

其中 `ΔA, ΔB`（半节点）、`ΔD, ΔD_w`（节点）为**系数误差**（论文 `Δf := f(x,t_k) − f^k`），
精确解用 `Tex, Caex, Wex`；Lean 模型未定义这些系数误差，故作为参数传入。 -/
def J4 (dx dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ)
    (dA dB dD dDw : ℕ → ℝ) : ℝ :=
  dx * (∑ j ∈ Finset.range M,
        (dA j * dxDiff dx (Tex (k + 1)) j
            * avg (fun i => muT co nc k i * dtDiff dt (sub2 Tex T) k i) j
          + dB j * dxDiff dx (Caex (k + 1)) j
            * avg (fun i => muC co nc k i * dtDiff dt (sub2 Caex Ca) k i) j))
    - dx * (∑ j ∈ Finset.Ico 1 M,
        (divX dx dD j * DeltaX dx (Caex (k + 1)) j * muC co nc k j
            * dtDiff dt (sub2 Caex Ca) k j
          + divX dx dDw j * DeltaX dx (Wex (k + 1)) j
            * dtDiff dt (sub2 Wex W) k j))

/-- tex 785–792 的 `J_5^k`：

`⟨ΔΓ_ce^{k+1}, λ^kμ_T^kδ_t e − μ_C^kδ_t ξ + δ_t ζ⟩
 + ⟨[C_v^k − C_v(t_k)]δ_t T(t_{k+1/2}), μ_T^kδ_t e⟩
 + ⟨[ε^k − ε(t_k)]δ_t C_a(t_{k+1/2}), μ_C^kδ_t ξ⟩
 + ⟨[ρ_s^k − ρ_s(t_k)]δ_t \tilde W(t_{k+1/2}), δ_t ζ⟩
 + Δx Σ_{j∈Ico 1 M}(R̂_{1,j} μ_{T,j} δ_t e_j + R̂_{2,j} μ_{C,j} δ_t ξ_j + R̂_{3,j} δ_t ζ_j)`。

Lean 未定义的对象（`ΔΓ_ce`、`C_v(t_k)`、`ε(t_k)`、`ρ_s(t_k)`、精确解的时间差商、`R̂_{1,2,3}`）
全部作为参数传入；`J5Lag.lean` 另用 `GamEx dTGamEx HEx` 显式定义完整
`dGamCE = gamCEerr + gamCElag`。`ρ_s^k := p.rho * (1 − co.eps k j)`。 -/
def J5 (p : Params) (dx dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ)
    (dGam : ℕ → ℝ)
    (CvEx dTEx epsEx dCaEx rhosEx dWEx R1 R2 R3 : ℕ → ℝ) : ℝ :=
  ip M dx dGam (fun j => co.lam k j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
      - muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
      + dtDiff dt (sub2 Wex W) k j)
    + ip M dx (fun j => (co.Cv k j - CvEx j) * dTEx j)
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    + ip M dx (fun j => (co.eps k j - epsEx j) * dCaEx j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    + ip M dx (fun j => (p.rho * (1 - co.eps k j) - rhosEx j) * dWEx j)
        (fun j => dtDiff dt (sub2 Wex W) k j)
    + dx * (∑ j ∈ Finset.Ico 1 M,
        (R1 j * muT co nc k j * dtDiff dt (sub2 Tex T) k j
          + R2 j * muC co nc k j * dtDiff dt (sub2 Caex Ca) k j
          + R3 j * dtDiff dt (sub2 Wex W) k j))

/-- tex 793–797 的 `J_6^k`：

`⟨L_x(ΔK_e^k, T(t_{k+1})), μ_T^kδ_t e⟩
 + ⟨L_x(ΔD^k, C_a(t_{k+1})), μ_C^kδ_t ξ⟩
 + ⟨L_x(ΔD_w^k, \tilde W(t_{k+1})), δ_t ζ⟩
 + (ΔD_0^k − ΔD_{1/2}^k) δ_x C_a(x_{1/2},t_{k+1}) μ_{C,0}^k δ_t ξ_0
 − (ΔD_M^k − ΔD_{M−1/2}^k) δ_x C_a(x_{M−1/2},t_{k+1}) μ_{C,M}^k δ_t ξ_M`。

`ΔK_e, ΔD, ΔD_w`（半节点系数误差）与 `dDn, dDwn`（节点处的系数误差，用于边界分裂项）
作为参数；精确解 `T(t_{k+1})` 等用 `Tex (k+1)` 等。 -/
def J6 (p : Params) (dx dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca W Tex Caex Wex : ℕ → ℕ → ℝ} (k : ℕ)
    (dKe dD dDw dDn dDwn : ℕ → ℝ) : ℝ :=
  ip M dx (Lx M dx dKe (Tex (k + 1)))
      (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    + ip M dx (Lx M dx dD (Caex (k + 1)))
      (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)
    + ip M dx (Lx M dx dDw (Wex (k + 1)))
      (fun j => dtDiff dt (sub2 Wex W) k j)
    + (dDn 0 - dD 0) * dxDiff dx (Caex (k + 1)) 0
        * muC co nc k 0 * dtDiff dt (sub2 Caex Ca) k 0
    - (dDn M - dD (M - 1)) * dxDiff dx (Caex (k + 1)) (M - 1)
        * muC co nc k M * dtDiff dt (sub2 Caex Ca) k M

/-- tex 760–763 的 `J_1^k`（跨尺度吸湿–解吸抵消 + 切线余项 + 径向截断）：

`⟨q̂_η^{k+1}, δ_t η_{·,M_r}^{k+1/2}⟩ + (2/R_f^2)⟨R̂_4^k, δ_t η^{k+1/2}⟩_{x,r,int}
 + ⟨λ^k[Γ_s(t_{k+1}) − Γ_s^{k+1}], μ_T^k δ_t e⟩
 − ⟨Γ_s(t_{k+1}) − Γ_s^{k+1}, μ_C^k δ_t ξ⟩`。

Lean 未定义径向量（`q̂_η`、`R̂_4`、`‖·‖_{x,r}` 内积）与精确 `Γ_s(t_{k+1})`，故前者用标量参数
`tq`、`tR`，后者用 x 节点函数参数 `GamSEx`（精确）与 `GamS`（离散）。 -/
def J1 (p : Params) (dx dt : ℝ) (M : ℕ) (co : DiscCoeffs M N) (nc : NewCoeffs M N)
    {T Ca Tex Caex : ℕ → ℕ → ℝ} (k : ℕ)
    (tq tR : ℝ) (GamSEx GamS : ℕ → ℝ) : ℝ :=
  tq + tR
    + ip M dx (fun j => co.lam k j * (GamSEx j - GamS j))
        (fun j => muT co nc k j * dtDiff dt (sub2 Tex T) k j)
    - ip M dx (fun j => GamSEx j - GamS j)
        (fun j => muC co nc k j * dtDiff dt (sub2 Caex Ca) k j)

end FVMNew
