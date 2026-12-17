import FVMNew.HLedgerReduction

/-!
# Final all-slot `hC` assembly

This file instantiates the seven `hC` slots of
`hC_of_named_component_bounds_hvar_C2expr_named` with the concrete sequences
`C1expr ... C5expr`, `C6seq`, `C7seq` and the constant bounds
`C1const`, `C3K`, `C4K`, `C5K`, `C6K`, `C7const`, using the proved slot bounds.
-/

namespace FVMNew

open FVM

/-- **All-slot `hC` theorem.**  Under the concrete analytic hypotheses behind the
seven slot bounds (`C1_slot_bound`, `C3_slot_bound`, `C4_slot_bound`,
`C5_slot_bound`, `C6_slot_bound_l`, `C7_slot_bound`, plus `C2_variable_absorption`
via `hvar` and `C2expr_eq`), the assembled `hC` estimate holds with the named
sequences `C1expr..C5expr`, `C6seq`, `C7seq` and the named constants
`hCCE`, `hCCsum`, `hCM2`. -/
theorem hC_of_all_slots {M N : ℕ} {p : Params} {dx dt Rf : ℝ}
    {co : DiscCoeffs M N} {nc : NewCoeffs M N}
    {Tex T Caex Ca Wex W : ℕ → ℕ → ℝ} {etaSq : ℕ → ℝ} {l : ℕ}
    {eps CG cTm cC Ec cT C Cvar Cb S D n1 n2 : ℝ}
    {AmaxT AmaxC KCa KW KA KB KD CD : ℝ}
    {K1s K2s K3s K4s K5s ST SC SW SB0 SBM Sa Sw : ℝ}
    {c7 Te D2 : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hRf : 0 < Rf) (heps : 0 < eps) (hM : 1 ≤ M)
    (hTe : (l : ℝ) * dt ≤ Te) (hD2pos : 0 < D2)
    (hC : 0 ≤ C) (hCvar : 0 ≤ Cvar)
    (hCG : 0 ≤ CG) (hCb : 0 ≤ Cb) (hcTm : 0 ≤ cTm) (hcC : 0 ≤ cC)
    (hcT : 0 ≤ cT) (hEc : 0 ≤ Ec) (hCD : 0 ≤ CD) (hc7 : 0 ≤ c7)
    (hAmaxT : 0 ≤ AmaxT) (hAmaxC : 0 ≤ AmaxC) (hKCa : 0 ≤ KCa) (hKW : 0 ≤ KW)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD)
    (hK1s : 0 ≤ K1s) (hK2s : 0 ≤ K2s) (hK3s : 0 ≤ K3s) (hK4s : 0 ≤ K4s)
    (hK5s : 0 ≤ K5s)
    (hST : 0 ≤ ST) (hSC : 0 ≤ SC) (hSW : 0 ≤ SW) (hSB0 : 0 ≤ SB0)
    (hSBM : 0 ≤ SBM) (hSa_nn : 0 ≤ Sa) (hSw_nn : 0 ≤ Sw)
    (hE0 : ∀ k, 0 ≤ E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (hH : ∀ k, 0 ≤ Hglob p dx co nc Tex T Caex Ca Wex W k)
    (hmuT : ∀ k j, |muT co nc k j| ≤ cTm)
    (hmu : ∀ k j, |muC co nc k j| ≤ cC)
    (hwT : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.Ke k j * ((muT co nc k j + muT co nc k (j + 1)) / 2))
    (hwC : ∀ k, ∀ j ∈ Finset.range M,
      1 ≤ co.D_half k j * ((muC co nc k j + muC co nc k (j + 1)) / 2))
    (hwW : ∀ k, ∀ j ∈ Finset.range M, 1 ≤ co.Dw k j)
    (hgradT : ∀ k, 0 ≤ gradT dx co nc Tex T k (k + 1))
    (hgradC : ∀ k, 0 ≤ gradC dx co nc Caex Ca k (k + 1))
    (hgradW : ∀ k, 0 ≤ gradW dx co Wex W k (k + 1))
    (hbnd : ∀ k, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k (k + 1))
    (hbnd0 : ∀ k, 0 ≤ Bnd (p := p) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (T := T) (Ca := Ca) k k)
    (hslopeT : ∀ k ≤ l, slopeSq M dx (Tex (k + 1)) ≤ ST)
    (hslopeC : ∀ k ≤ l, slopeSq M dx (Caex (k + 1)) ≤ SC)
    (hslopeW : ∀ k ≤ l, slopeSq M dx (Wex (k + 1)) ≤ SW)
    (hb0 : ∀ k ≤ l, (muC co nc k 0) ^ 2
      * (dxDiff dx (Caex (k + 1)) 0) ^ 2 ≤ SB0)
    (hbM : ∀ k ≤ l, (muC co nc k M) ^ 2
      * (dxDiff dx (Caex (k + 1)) (M - 1)) ^ 2 ≤ SBM)
    (hSa : ∀ k ≤ l, dx * (∑ j ∈ Finset.Ico 1 M,
        (muC co nc k j) ^ 2 * (DeltaX dx (Caex (k + 1)) j) ^ 2) ≤ Sa)
    (hSw : ∀ k ≤ l, dx * (∑ j ∈ Finset.Ico 1 M,
        (DeltaX dx (Wex (k + 1)) j) ^ 2) ≤ Sw)
    (hvar : ∀ j < l, |Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)
        - Hbdy p dx co nc Tex T Caex Ca Wex W (j + 1) (j + 1)|
      ≤ dt * Cvar * Hbdy p dx co nc Tex T Caex Ca Wex W j (j + 1)) :
    ∀ m ≤ l,
      dt * (∑ k ∈ Finset.range (m + 1),
          (C1expr (M := M) (N := N) (dx := dx) (dt := dt) (Rf := Rf)
              (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
              (eps := eps) (CG := CG) (cTm := cTm) (cC := cC) (Cb := Cb)
              (S := S) (D := D) (n1 := n1) (n2 := n2) etaSq k
            + C2expr (p := p) (dx := dx) (dt := dt) (co := co) (nc := nc)
                (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
                k C
            + C3expr (dx := dx) (co := co) (nc := nc) (Tex := Tex) (T := T)
                (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
                (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC) (KCa := KCa)
                (KW := KW) (cTm := cTm) (cC := cC) k
            + C4expr (dx := dx) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
                (Wex := Wex) (eps := eps) (KA := KA) (KB := KB) (KD := KD)
                (KW := KW) (cTm := cTm) (cC := cC) k
            + C5expr (M := M) (N := N) (dx := dx) (dt := dt) (co := co) (nc := nc)
                (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
                (eps := eps) (Ec := Ec) (cT := cT) (cTm := cTm) (cC := cC)
                (CD := CD) (D2 := D2) etaSq k))
        + C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
            (Tex := Tex) (Caex := Caex) (Wex := Wex)
            (eps := eps) (K1 := K1s) (K2 := K2s) (K3 := K3s) (K4 := K4s)
            (K5 := K5s) (cTm := cTm) (cC := cC) m
        + C7seq c7 Te dx dt m
      ≤ hCCE eps CG cTm cC dt Ec cT
          * (E0 M dx (sub2 Tex T (m + 1)) (sub2 Caex Ca (m + 1))
                (sub2 Wex W (m + 1)) (etaSq (m + 1))
              + E0 M dx (sub2 Tex T m) (sub2 Caex Ca m) (sub2 Wex W m) (etaSq m))
        + hCCsum eps CG cTm cC dt Ec cT
            (C3K eps cTm cC AmaxT AmaxC KCa KW) C Cvar
            * dt * (∑ k ∈ Finset.range (m + 1),
                (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                  + Hglob p dx co nc Tex T Caex Ca Wex W k
                  + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)))
        + hCM2 D2 dt Te (C1const Rf Cb S D n1 n2)
            (C4K eps cTm cC KA KB KD KW ST SC Sa Sw) (C5K CD D2)
            (C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt)
            (C7const c7 Te dx dt) * D2 := by
  have hC1nn : 0 ≤ C1coef eps CG cTm cC dt :=
    C1coef_nonneg heps hdt hCG hcTm hcC
  have hC5nn : 0 ≤ C5coef eps Ec cT cTm cC dt :=
    C5coef_nonneg heps hdt hEc hcT hcTm hcC
  have hTe0 : 0 ≤ Te := by
    have h : 0 ≤ (l : ℝ) * dt := mul_nonneg (Nat.cast_nonneg l) hdt.le
    linarith
  have hK1nn : 0 ≤ C1const Rf Cb S D n1 n2 := C1const_nonneg hRf hCb
  have hK3nn : 0 ≤ C3K eps cTm cC AmaxT AmaxC KCa KW :=
    C3K_nonneg heps hcTm hcC hAmaxT hAmaxC hKCa hKW
  have hK4nn : 0 ≤ C4K eps cTm cC KA KB KD KW ST SC Sa Sw :=
    C4K_nonneg heps hcTm hcC hKA hKB hKD hKW hST hSC hSa_nn hSw_nn
  have hK5nn : 0 ≤ C5K CD D2 := C5K_nonneg hCD hD2pos.le
  have hK6nn : 0 ≤ C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt :=
    C6K_nonneg hdx heps hK1s hK2s hK3s hK4s hK5s hST hSC hSW hSB0 hSBM hTe0 hdt.le
  have hK7nn : 0 ≤ C7const c7 Te dx dt := C7const_nonneg hc7 hdt.le hTe0
  have hC1' : ∀ k ≤ l,
      C1expr (M := M) (N := N) (dx := dx) (dt := dt) (Rf := Rf)
          (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
          (eps := eps) (CG := CG) (cTm := cTm) (cC := cC) (Cb := Cb)
          (S := S) (D := D) (n1 := n1) (n2 := n2) etaSq k
        ≤ C1coef eps CG cTm cC dt
            * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1))
              - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + (2 * C1coef eps CG cTm cC dt / dt) * dt
              * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k
                + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + C1const Rf Cb S D n1 n2 := by
    intro k hk
    simpa [C1expr] using C1_slot_bound (etaSq := etaSq)
      hdt hRf hCb hC1nn hE0 hH k hk
  have hC3' : ∀ k ≤ l,
      C3expr (dx := dx) (co := co) (nc := nc) (Tex := Tex) (T := T)
          (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
          (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC) (KCa := KCa)
          (KW := KW) (cTm := cTm) (cC := cC) k
        ≤ C3K eps cTm cC AmaxT AmaxC KCa KW
            * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
              + Hglob p dx co nc Tex T Caex Ca Wex W k
              + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k)) := by
    intro k hk
    simpa [C3expr, C3K] using C3_slot_bound (etaSq := etaSq)
      hdx heps hM hAmaxT hAmaxC hKCa hKW hcTm hcC hmuT hmu hwT hwC hwW
      hgradT hgradC hgradW hbnd hE0 hH k hk
  have hC4' : ∀ k ≤ l,
      C4expr (dx := dx) (co := co) (nc := nc) (Tex := Tex) (Caex := Caex)
          (Wex := Wex) (eps := eps) (KA := KA) (KB := KB) (KD := KD)
          (KW := KW) (cTm := cTm) (cC := cC) k
        ≤ C4K eps cTm cC KA KB KD KW ST SC Sa Sw := by
    intro k hk
    simpa [C4expr, C4K] using C4_slot_bound (p := p) (T := T) (Ca := Ca) (W := W)
      heps hKA hKB hKD hKW hcTm hcC hslopeT hslopeC hSa hSw k hk
  have hC5' : ∀ k ≤ l,
      C5expr (M := M) (N := N) (dx := dx) (dt := dt) (co := co) (nc := nc)
          (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
          (eps := eps) (Ec := Ec) (cT := cT) (cTm := cTm) (cC := cC)
          (CD := CD) (D2 := D2) etaSq k
        ≤ C5coef eps Ec cT cTm cC dt
            * (E0 M dx (sub2 Tex T (k + 1)) (sub2 Caex Ca (k + 1))
                (sub2 Wex W (k + 1)) (etaSq (k + 1))
              - E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + (2 * C5coef eps Ec cT cTm cC dt / dt) * dt
              * (Hglob p dx co nc Tex T Caex Ca Wex W (k + 1)
                + Hglob p dx co nc Tex T Caex Ca Wex W k
                + E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
          + C5K CD D2 := by
    intro k hk
    simpa [C5expr, C5K] using C5_slot_bound (Rf := Rf) (etaSq := etaSq)
      (CD := CD) (D2 := D2) hdt hC5nn hE0 hH k hk
  have hC6' : ∀ m ≤ l,
      C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
          (Tex := Tex) (Caex := Caex) (Wex := Wex)
          (eps := eps) (K1 := K1s) (K2 := K2s) (K3 := K3s) (K4 := K4s)
          (K5 := K5s) (cTm := cTm) (cC := cC) m
        ≤ C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt := by
    intro m hm
    simpa [C6seq, C6K] using C6_slot_bound_l (p := p) (Rf := Rf) (T := T)
      (Ca := Ca) (W := W) hdx hdt.le heps hTe hK1s hK2s hK3s hK4s hK5s
      hcTm hcC hST hSC hSW hSB0 hSBM hslopeT hslopeC hslopeW hb0 hbM m hm
  have hC7' : ∀ m ≤ l, C7seq c7 Te dx dt m ≤ C7const c7 Te dx dt :=
    C7_slot_bound
  have hHg1nn : ∀ k ≤ l, 0 ≤ Hgrad dx co nc Tex T Caex Ca Wex W k (k + 1) := by
    intro k _
    unfold Hgrad
    apply div_nonneg _ (by norm_num)
    linarith [hgradT k, hgradC k, hgradW k]
  have hBnd1nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc)
      (Tex := Tex) (Caex := Caex) (T := T) (Ca := Ca) k (k + 1) :=
    fun k _ => hbnd k
  have hBnd0nn : ∀ k ≤ l, 0 ≤ Bnd (p := p) (co := co) (nc := nc)
      (Tex := Tex) (Caex := Caex) (T := T) (Ca := Ca) k k :=
    fun k _ => hbnd0 k
  exact hC_of_named_component_bounds_hvar_C2expr_named
    (E := fun k => E0 M dx (sub2 Tex T k) (sub2 Caex Ca k) (sub2 Wex W k) (etaSq k))
    (C1 := fun k => C1expr (M := M) (N := N) (dx := dx) (dt := dt) (Rf := Rf)
      (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
      (eps := eps) (CG := CG) (cTm := cTm) (cC := cC) (Cb := Cb)
      (S := S) (D := D) (n1 := n1) (n2 := n2) etaSq k)
    (C3 := fun k => C3expr (dx := dx) (co := co) (nc := nc) (Tex := Tex)
      (T := T) (Caex := Caex) (Ca := Ca) (Wex := Wex) (W := W)
      (eps := eps) (AmaxT := AmaxT) (AmaxC := AmaxC) (KCa := KCa)
      (KW := KW) (cTm := cTm) (cC := cC) k)
    (C4 := fun k => C4expr (dx := dx) (co := co) (nc := nc) (Tex := Tex)
      (Caex := Caex) (Wex := Wex) (eps := eps) (KA := KA) (KB := KB)
      (KD := KD) (KW := KW) (cTm := cTm) (cC := cC) k)
    (C5 := fun k => C5expr (M := M) (N := N) (dx := dx) (dt := dt)
      (co := co) (nc := nc) (Tex := Tex) (T := T) (Caex := Caex) (Ca := Ca)
      (Wex := Wex) (W := W) (eps := eps) (Ec := Ec) (cT := cT) (cTm := cTm)
      (cC := cC) (CD := CD) (D2 := D2) etaSq k)
    (C6 := fun m => C6seq (dx := dx) (dt := dt) (co := co) (nc := nc)
      (Tex := Tex) (Caex := Caex) (Wex := Wex)
      (eps := eps) (K1 := K1s) (K2 := K2s) (K3 := K3s) (K4 := K4s)
      (K5 := K5s) (cTm := cTm) (cC := cC) m)
    (C7 := fun m => C7seq c7 Te dx dt m)
    (K1 := C1const Rf Cb S D n1 n2)
    (K3 := C3K eps cTm cC AmaxT AmaxC KCa KW)
    (K4 := C4K eps cTm cC KA KB KD KW ST SC Sa Sw)
    (K5 := C5K CD D2)
    (K6 := C6K eps dx cTm cC K1s K2s K3s K4s K5s ST SC SW SB0 SBM Te dt)
    (K7 := C7const c7 Te dx dt)
    hdt hD2pos hTe hC1nn hC5nn hC hCvar
    hK1nn hK3nn hK4nn hK5nn hK6nn hK7nn
    (hE0 0) (fun k => hE0 k) hH
    hC1' hC3' hC4' hC5' hC6' hC7' hHg1nn hBnd1nn hBnd0nn hvar
