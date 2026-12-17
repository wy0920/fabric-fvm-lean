import FVMNew.PreAbsorbGlue
import FVMNew.EnergyAssembly
import FVMNew.MainTheorem

/-!
# Theorem 1 的原始 master 不等式闭环

把以下已证链段串起来：

`RawMaster` + `J₁–J₇` 估计 + 常数吸收
  → `MasterSummed`
  → `PreAbsorb`
  → （与 `H2Absorb` 合并）`SumStep`
  → `PerStep`
  → `theorem1_of_perStep`（Gronwall 闭合）。

因此整个 Theorem 1 的剩余分析输入归结为 `RawMaster` 及其上游的 RT 分解/radial 项。
-/

noncomputable section

namespace FVMNew

/-- **Theorem 1 闭环（条件于 `RawMaster` 与 `J₁–J₇` 估计）**。 -/
theorem theorem1_of_rawMaster {H E T1 T2 J1 J2 J3 J4 J5 J6 J7
    C1 C2 C3 C4 C5 C6 C7 : ℕ → ℝ}
    {c0 CE Csum M2 D2 eps dt Te K CE' Csum' M2' : ℝ} {l : ℕ}
    (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (heps : 0 < eps) (heps6 : eps ≤ 1 / 6)
    (heps32 : eps ≤ c0 / 32) (hdt : 0 < dt) (hTe : (l : ℝ) * dt ≤ Te)
    (hM2 : 0 ≤ M2) (hM2' : 0 ≤ M2') (hD2 : 0 ≤ D2)
    (hCsum : 0 ≤ Csum) (hCsum' : 0 ≤ Csum') (hK : 0 ≤ K)
    (hM0pos : 0 < (Csum + Csum') + K)
    (hsmall : ((Csum + Csum') + K) * dt ≤ 1 / 4)
    (hHnn : ∀ k, 0 ≤ H k) (hEnn : ∀ k, 0 ≤ E k) (hT1nn : ∀ k, 0 ≤ T1 k)
    (hY0 : H 0 + E 0 = 0)
    (hraw : RawMaster H E T1 J1 J2 J3 J4 J5 J6 J7 c0 CE Csum M2 D2 dt l)
    (hT2le : ∀ m, m ≤ l → dt * (∑ k ∈ Finset.range (m + 1), T2 k)
      ≤ dt * (∑ k ∈ Finset.range (m + 1), T1 k))
    (h1 : ∀ k ≤ l, J1 k ≤ eps * (T1 k + T2 k) + C1 k)
    (h2 : ∀ k ≤ l, J2 k ≤ eps * (T1 k + T2 k) + C2 k)
    (h3 : ∀ k ≤ l, J3 k ≤ eps * T1 k + C3 k)
    (h4 : ∀ k ≤ l, J4 k ≤ eps * T1 k + C4 k)
    (h5 : ∀ k ≤ l, J5 k ≤ 2 * eps * T1 k + C5 k)
    (h6 : ∀ m ≤ l, J6 m ≤ eps * (dt * ((∑ k ∈ Finset.range (m + 1), T1 k)
          + (∑ k ∈ Finset.range (m + 1), T2 k))) + eps * H (m + 1) + C6 m)
    (h7 : ∀ m ≤ l, J7 m ≤ 2 * eps * H (m + 1)
          + eps * (dt * (∑ k ∈ Finset.range (m + 1), T2 k)) + C7 m)
    (hC : ∀ m ≤ l, dt * (∑ k ∈ Finset.range (m + 1),
            (C1 k + C2 k + C3 k + C4 k + C5 k)) + C6 m + C7 m
          ≤ CE' * (E (m + 1) + E m)
            + Csum' * dt * (∑ k ∈ Finset.range (m + 1), (H (k + 1) + H k + E k))
            + M2' * D2)
    (hH2 : H2Absorb E T1 c0 (CE + CE') K dt l) :
    H (l + 1) + E (l + 1) + c0 * dt * (∑ k ∈ Finset.range (l + 1), T1 k)
      ≤ 4 * (M2 + M2') * Real.exp (8 * ((Csum + Csum') + K) * Te) * D2 := by
  have hMS := masterSummed_of_raw (H := H) (E := E) (T1 := T1) (T2 := T2)
    (J1 := J1) (J2 := J2) (J3 := J3) (J4 := J4) (J5 := J5) (J6 := J6) (J7 := J7)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (C5 := C5) (C6 := C6) (C7 := C7)
    (c0 := c0) (CE := CE) (Csum := Csum) (M2 := M2) (D2 := D2) (eps := eps)
    (dt := dt) (CE' := CE') (Csum' := Csum') (M2' := M2')
    (le_of_lt hdt) heps hT2le hraw h1 h2 h3 h4 h5 h6 h7 hC
  have hpre := preAbsorb_of_masterSummed (H := H) (E := E) (T := T1)
    (c0 := c0) (CE := CE + CE') (Csum := Csum + Csum') (M2 := M2 + M2')
    (D2 := D2) (eps := eps) (dt := dt) (l := l)
    hc0 hc01 heps heps6 heps32 (le_of_lt hdt) hHnn hT1nn hMS
  have hsumstep := sumStep_of_preAbsorb (H := H) (E := E) (T := T1)
    (c0 := c0) (CE := CE + CE') (Csum := Csum + Csum') (K := K)
    (M2 := M2 + M2') (D2 := D2) (dt := dt) (l := l)
    (le_of_lt hc0) (le_of_lt hdt) (add_nonneg hCsum hCsum') hK
    hHnn hEnn hT1nn hpre hH2
  have hY0' : (fun k => H k + E k) 0 = 0 := by simpa using hY0
  have hYnn' : ∀ k, 0 ≤ (fun k => H k + E k) k := fun k =>
    add_nonneg (hHnn k) (hEnn k)
  have hper := perStep_of_sumStep (Y := fun k => H k + E k) (Td := T1)
    (M0 := (Csum + Csum') + K) (M2 := M2 + M2') (D2 := D2)
    (c0 := c0) (dt := dt) (l := l) hY0' hYnn' hM0pos hdt hsmall hsumstep
  have hfinal := theorem1_of_perStep (Y := fun k => H k + E k) (Td := T1)
    (M0 := (Csum + Csum') + K) (M2 := M2 + M2') (D2 := D2)
    (c0 := c0) (dt := dt) (Te := Te) (l := l)
    hM0pos hc0 hdt (add_nonneg hM2 hM2') hD2 hT1nn hYnn' hY0' hTe hper
  simpa [add_assoc] using hfinal

end FVMNew
