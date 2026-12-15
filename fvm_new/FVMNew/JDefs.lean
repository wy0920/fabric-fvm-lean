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

end FVMNew