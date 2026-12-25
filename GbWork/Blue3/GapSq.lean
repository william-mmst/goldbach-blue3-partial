import Mathlib
import GbWork.Blue3.SparseCount
/-!
# 平方差距形式的区间计数

`SparseCount.card_le_of_gap` 要求「两两差距 ≥ g」。
`PellGap.pell_gap` 给的是**平方**形式：`2D·y²·y′² ≤ N′²(y′²−y²)²`。
本文件把平方形式接进去：只要 `G ≤ (y′−y)²`，就能取 `g = ⌊√G⌋`。
-/

namespace SparseCount

/-- 平方差距版本：`G ≤ (y′−y)²` ⟹ `#S ≤ X / ⌊√G⌋ + 1`。 -/
theorem card_le_of_gap_sq {X G : ℕ} (hG : 0 < G) (S : Finset ℕ)
    (hlo : ∀ y ∈ S, X ≤ y) (hhi : ∀ y ∈ S, y < 2 * X)
    (hgap : ∀ y ∈ S, ∀ y' ∈ S, y < y' → G ≤ (y' - y) ^ 2) :
    S.card ≤ X / Nat.sqrt G + 1 := by
  have hpos : 0 < Nat.sqrt G := Nat.sqrt_pos.mpr hG
  have hg : ∀ y ∈ S, ∀ y' ∈ S, y < y' → y + Nat.sqrt G ≤ y' := by
    intro y hy y' hy' hlt
    have h1 : G ≤ (y' - y) ^ 2 := hgap y hy y' hy' hlt
    have h2 : Nat.sqrt G ≤ y' - y := by
      have h3 : Nat.sqrt G < y' - y + 1 := by
        rw [Nat.sqrt_lt]
        nlinarith [h1]
      omega
    omega
  exact card_le_of_gap hpos S hlo hhi hg

end SparseCount
