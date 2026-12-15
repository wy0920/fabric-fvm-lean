import FVMNew.EnergyStepBdry2

/-!
# Stage D2e-6（账本）：七项 `J_i` 的 `ε`-预算合计（md 第 460–469 行）

| 项 | `T^{k+1/2}` | `T^{k−1/2}` | `H^{m+1}` |
|---|---|---|---|
| `J1` | `ε` | `ε` | 0 |
| `J2` | `ε` | `ε` | 0 |
| `J3` | `ε` | 0 | 0 |
| `J4` | `ε` | 0 | 0 |
| `J5` | `2ε` | 0 | 0 |
| `ΣJ6` | `ε` | `ε` | `ε` |
| `ΣJ7` | 0 | `ε` | `2ε` |
| **合计** | **`7ε`** | **`4ε`** | **`3ε`** |

`ledger_sum7`：若七项各满足表中预算（外加常数 `C_i`），则总和
`≤ 3εH + 7εT₁ + 4εT₂ + Σ C_i`。

再配合 `sum_half_shift_le`（`T^{k−1/2}` 的 `4εΔt` 预算并入 `T^{k+1/2}`），
即得 md 第 471 行的 `11ε` 总扣除（`eps_ledger` 的 `c_mac − 11ε` 一段）。
-/

noncomputable section

namespace FVMNew

/-- **七项 `ε`-账本合计**（md 460–469 行的行合计）。 -/
theorem ledger_sum7 {J1 J2 J3 J4 J5 J6 J7 T1 T2 H eps C1 C2 C3 C4 C5 C6 C7 : ℝ}
    (h1 : J1 ≤ eps * (T1 + T2) + C1)
    (h2 : J2 ≤ eps * (T1 + T2) + C2)
    (h3 : J3 ≤ eps * T1 + C3)
    (h4 : J4 ≤ eps * T1 + C4)
    (h5 : J5 ≤ 2 * eps * T1 + C5)
    (h6 : J6 ≤ eps * (T1 + T2) + eps * H + C6)
    (h7 : J7 ≤ 2 * eps * H + eps * T2 + C7) :
    J1 + J2 + J3 + J4 + J5 + J6 + J7
      ≤ 3 * eps * H + 7 * eps * T1 + 4 * eps * T2 + (C1 + C2 + C3 + C4 + C5 + C6 + C7) := by
  linarith

end FVMNew
