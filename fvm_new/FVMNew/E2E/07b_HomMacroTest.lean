import FVMNew.E2E.«07a_HomogeneousMacro»
import FVMNew.E2E.«08b_MasterAssembly»

/-! Actual homogeneous macro rows tested by `mu*u` (the paper's normalization
multiplied by `dt`). Keep both Robin losses, and distinguish the node and face
vapor diffusivities in the two half-cell corrections. -/
noncomputable section
open FVM
open scoped BigOperators
namespace FVMNew.E2E
variable {m : MeshSpec} {pm : PhysModel}

def homAdv (m : MeshSpec) (a mu u : Grid) := m.dx * ∑ j ∈ Finset.range m.M, a j * dxDiff m.dx u j * avg (fun i => mu i * u i) j
def homGrad (m : MeshSpec) (K mu u : Grid) := m.dx * ∑ j ∈ Finset.range m.M, K j * avg mu j * (dxDiff m.dx u j)^2
def homWeight (m : MeshSpec) (K mu u : Grid) := m.dx * ∑ j ∈ Finset.range m.M, K j * dxDiff m.dx u j * dxDiff m.dx mu j * avg u j
def homDInt (m : MeshSpec) (D mu u : Grid) := m.dx * ∑ j ∈ Finset.Icc 1 (m.M-1), divX m.dx D j * DeltaX m.dx u j * (mu j*u j)
def homDBnd (m : MeshSpec) (D Dn mu u : Grid) := (Dn 0-D 0)*dxDiff m.dx u 0*(mu 0*u 0) - (Dn m.M-D (m.M-1))*dxDiff m.dx u (m.M-1)*(mu m.M*u m.M)
def homRobin (m : MeshSpec) (mu u : Grid) (r0 r1 : ℝ) := (u 0/r0)*(mu 0*u 0) + (u m.M/r1)*(mu m.M*u m.M)
def homStore (m : MeshSpec) (c mu u : Grid) := FVM.ip m.M m.dx (fun j => c j*(u j/m.dt)) (fun j => mu j*u j)
def homTestGap (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (l : ℕ) (Z : HomogeneousMacro m pm S l) (j : ℕ) :=
  pm.lam ((j:ℝ)*m.dx) ((l:ℝ)*m.dt)*muT m pm S l j*Z.dT j - muC m pm S l j*Z.dCa j
def homPhase (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (l : ℕ) (Z : HomogeneousMacro m pm S l) :=
  FVM.ip m.M m.dx (fun j => hatGam pm S l j Z.dT Z.dCa) (homTestGap m pm S l Z)
def homSorption (m : MeshSpec) (pm : PhysModel) (S : FourVarSolution m pm) (l : ℕ) (Z : HomogeneousMacro m pm S l) :=
  FVM.ip m.M m.dx (fun j => hatGamS m pm S l j Z.dCfp) (homTestGap m pm S l Z)

private theorem ipSplit (m : MeshSpec) (f w : Grid) : FVM.ip m.M m.dx f w =
    m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), f j*w j) + m.dx/2*(f 0*w 0 + f m.M*w m.M) := by
  have hM := m.hM
  have hset : Finset.range (m.M + 1) = insert 0 (insert m.M (Finset.Icc 1 (m.M - 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hz : 0 ∉ insert m.M (Finset.Icc 1 (m.M - 1)) := by simp; omega
  have hm : m.M ∉ Finset.Icc 1 (m.M - 1) := by simp; omega
  unfold FVM.ip; rw [hset, Finset.sum_insert hz, Finset.sum_insert hm]
  have hi : (∑ j ∈ Finset.Icc 1 (m.M - 1), FVM.trapW m.M j * f j*w j) = ∑ j ∈ Finset.Icc 1 (m.M - 1), f j*w j := by
    apply Finset.sum_congr rfl; intro j hj; obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    simp [FVM.trapW, show j ≠ 0 by omega, show j ≠ m.M by omega]
  rw [hi]; simp only [FVM.trapW, true_or, or_true, ite_true]; ring

/-- Row-to-test identity for one channel with general boundary residuals. `p`
is an interior-only rate; the one-sided endpoint rows do not contain it. -/
private theorem tested (m : MeshSpec) (a K u mu c p src : Grid) (b0 bM : ℝ)
    (h0 : c 0*(u 0/m.dt) = a 0*dxDiff m.dx u 0 + (2/m.dx)*(K 0*dxDiff m.dx u 0 + b0) + src 0)
    (hM : c m.M*(u m.M/m.dt) = a (m.M-1)*dxDiff m.dx u (m.M-1) + (2/m.dx)*(-K (m.M-1)*dxDiff m.dx u (m.M-1)+bM) + src m.M)
    (hi : ∀ j ∈ Finset.Icc 1 (m.M-1), c j*(u j/m.dt) = (fluxDiv m.dx a u j-u j*divX m.dx a j) + diffDiv m.dx K u j - p j + src j) :
    homStore m c mu u + homGrad m K mu u = homAdv m a mu u - homWeight m K mu u +
      b0*(mu 0*u 0) + bM*(mu m.M*u m.M) - m.dx*(∑ j ∈ Finset.Icc 1 (m.M-1), p j*(mu j*u j)) + FVM.ip m.M m.dx src (fun j => mu j*u j) := by
  let w : Grid := fun j => mu j*u j
  let v := fun j => c j*(u j/m.dt)
  have hinter : (∑ j ∈ Finset.Icc 1 (m.M-1), v j*w j) =
      (∑ j ∈ Finset.Icc 1 (m.M-1), (fluxDiv m.dx a u j-u j*divX m.dx a j)*w j) +
      (∑ j ∈ Finset.Icc 1 (m.M-1), LxDiff m K u j*w j) - (∑ j ∈ Finset.Icc 1 (m.M-1), p j*w j) + ∑ j ∈ Finset.Icc 1 (m.M-1), src j*w j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj; obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    rw [LxDiff_interior _ _ _ hl (by have := m.hM; omega)]; dsimp only [v]; rw [hi j hj]; ring
  have raw : FVM.ip m.M m.dx v w = convTestRaw m a u w + FVM.ip m.M m.dx (LxDiff m K u) w + b0*w 0 + bM*w m.M - m.dx * (∑ j ∈ Finset.Icc 1 (m.M-1), p j*w j) + FVM.ip m.M m.dx src w := by
    simp only [ipSplit, convTestRaw, LxDiff_zero, LxDiff_top]; rw [hinter]; dsimp only [v]; rw [h0,hM]; field_simp [m.dx_pos.ne']; ring
  have dif : FVM.ip m.M m.dx (LxDiff m K u) w = -(homGrad m K mu u + homWeight m K mu u) := by
    unfold FVM.ip; rw [LxDiff_sbp]; unfold homGrad homWeight; rw [← mul_add, ← Finset.sum_add_distrib, neg_mul]; apply congrArg Neg.neg; congr 1
    apply Finset.sum_congr rfl; intro j _; dsimp only [w]; rw [dxDiff_mul_eq]; ring
  rw [dif,convTestRaw_eq_faces] at raw
  change FVM.ip m.M m.dx v w + homGrad m K mu u = _
  unfold homAdv; dsimp only [w] at raw ⊢; linarith only [raw]

variable {S : FourVarSolution m pm} {l : ℕ}

private abbrev rate (Z : HomogeneousMacro m pm S l) (j : ℕ) := hatGam pm S l j Z.dT Z.dCa + hatGamS m pm S l j Z.dCfp

/-- Exact temperature-channel identity, including its two Robin losses. -/
theorem HomogeneousMacro.temperature_test (Z : HomogeneousMacro m pm S l) :
    let u := Z.dT; let mu := muT m pm S l; let K := keFace m pm S.W S.Cfp l
    homStore m (cvN m pm S.W S.Cfp l) mu u + homGrad m K mu u + homRobin m mu u pm.Rt0 (pm.Rt1+1/pm.ht) =
    homAdv m (Acoef m pm S.T S.Ca S.W S.Cfp l) mu u - homWeight m K mu u +
    FVM.ip m.M m.dx (fun j => pm.lam ((j:ℝ)*m.dx) ((l:ℝ)*m.dt)*(hatGam pm S l j Z.dT Z.dCa + hatGamS m pm S l j Z.dCfp)) (fun j => mu j*u j) := by
  dsimp only
  have h := tested m (Acoef m pm S.T S.Ca S.W S.Cfp l) (keFace m pm S.W S.Cfp l) Z.dT (muT m pm S l) (cvN m pm S.W S.Cfp l)
    (fun _ => 0) (fun j => pm.lam ((j:ℝ)*m.dx) ((l:ℝ)*m.dt)*rate Z j) (-(Z.dT 0/pm.Rt0)) (-(Z.dT m.M/(pm.Rt1+1/pm.ht)))
    (by simpa [rate,sub_eq_add_neg] using Z.energy_left)
    (by
      convert Z.energy_right using 1
      dsimp only [rate]
      ring)
    (fun j hj => by simpa [rate] using Z.energy_interior j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, rate] at h
  unfold homRobin; linarith only [h]

/-- Exact vapor-channel identity; endpoint diffusivities are nodal. -/
theorem HomogeneousMacro.vapor_test (Z : HomogeneousMacro m pm S l) :
    let u := Z.dCa; let mu := muC m pm S l; let K := Dface pm S.W l
    homStore m (epsN pm S.W l) mu u + homGrad m K mu u + homRobin m mu u pm.Rd0 (pm.Rd1+1/pm.hc) =
    homAdv m (Bcoef m pm S.T S.Ca S.W l) mu u - homWeight m K mu u + homDBnd m K (Dnode pm S.W l) mu u - homDInt m K mu u +
    FVM.ip m.M m.dx (fun j => -(hatGam pm S l j Z.dT Z.dCa + hatGamS m pm S l j Z.dCfp)) (fun j => mu j*u j) := by
  dsimp only
  let K := Dface pm S.W l
  let D := Dnode pm S.W l
  let u := Z.dCa
  have h := tested m (Bcoef m pm S.T S.Ca S.W l) K u (muC m pm S l) (epsN pm S.W l)
    (fun j => divX m.dx K j*DeltaX m.dx u j) (fun j => -rate Z j)
    ((D 0-K 0)*dxDiff m.dx u 0-u 0/pm.Rd0) (-(D m.M-K (m.M-1))*dxDiff m.dx u (m.M-1)-u m.M/(pm.Rd1+1/pm.hc))
    (by
      convert Z.vapor_left using 1
      dsimp only [rate, K, D, u]
      ring)
    (by
      convert Z.vapor_right using 1
      dsimp only [rate, K, D, u]
      ring)
    (fun j hj => by simpa [rate,K,u,sub_eq_add_neg] using Z.vapor_interior j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  unfold homRobin homDBnd homDInt; dsimp only [K,D,u,rate] at h; linarith only [h]

/-- Tested macro sum in paper order. The sorption term is left as its own
pairing so it can cancel against the separately tested radial block. -/
theorem HomogeneousMacro.macro_test (Z : HomogeneousMacro m pm S l) :
    let u := Z.dT; let v := Z.dCa; let t := muT m pm S l; let c := muC m pm S l
    let K := keFace m pm S.W S.Cfp l; let D := Dface pm S.W l
    homStore m (cvN m pm S.W S.Cfp l) t u + homStore m (epsN pm S.W l) c v + homGrad m K t u + homGrad m D c v +
      homRobin m t u pm.Rt0 (pm.Rt1+1/pm.ht) + homRobin m c v pm.Rd0 (pm.Rd1+1/pm.hc) =
    homAdv m (Acoef m pm S.T S.Ca S.W S.Cfp l) t u + homAdv m (Bcoef m pm S.T S.Ca S.W l) c v -
      homWeight m K t u - homWeight m D c v + homDBnd m D (Dnode pm S.W l) c v - homDInt m D c v +
      homPhase m pm S l Z + homSorption m pm S l Z := by
  dsimp only
  have T := Z.temperature_test; have C := Z.vapor_test; dsimp only at T C
  have src : FVM.ip m.M m.dx (fun j => pm.lam ((j:ℝ)*m.dx) ((l:ℝ)*m.dt)*rate Z j) (fun j => muT m pm S l j*Z.dT j) +
      FVM.ip m.M m.dx (fun j => -rate Z j) (fun j => muC m pm S l j*Z.dCa j) = homPhase m pm S l Z + homSorption m pm S l Z := by
    unfold homPhase homSorption FVM.ip; rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro j _; unfold rate homTestGap; ring
  dsimp only [rate] at src; linarith only [T,C,src]

/-- Macro sorption is the negative of the radial power for the same
perturbation. Nonvanishing is used only at physical macro nodes. -/
theorem HomogeneousMacro.sorption_cancel (Z : HomogeneousMacro m pm S l)
    (hlam : ∀ j ≤ m.M, pm.lam ((j:ℝ)*m.dx) ((l:ℝ)*m.dt) ≠ 0)
    (hpor : ∀ j ≤ m.M, 1 - epsN pm S.W l j ≠ 0) :
    homSorption m pm S l Z = -FVM.ip m.M m.dx (fun j => hatQ m pm S l j Z.dCfp)
      (fun j => pm.alphaCa (S.T l j) (S.Ca l j)*Z.dCa j - pm.alphaT (S.T l j) (S.Ca l j)*Z.dT j) := by
  unfold homSorption FVM.ip; rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
  apply Finset.sum_congr rfl; intro j hj; have hj' : j ≤ m.M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold homTestGap hatGamS muT muC
  field_simp [hlam j hj', hpor j hj']; ring

end FVMNew.E2E
