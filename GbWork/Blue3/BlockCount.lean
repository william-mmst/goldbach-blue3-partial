import Mathlib
import GbWork.Blue3.SparseCount
/-!
# 成比例间隔的块计数

设 `S ⊆ [X, 2X)`，任意 `y < y' ∈ S` 有 `k·(y' − y) ≥ y`（间隔与 `y` 成比例），
则 `#S ≤ 2k + 1`。

证法：取 `g = max 1 (X/k)`。由 `k(y'−y) ≥ y ≥ X` 得 `y'−y ≥ X/k`，又 `y'>y` 得 `y'−y ≥ 1`，
故 `y'−y ≥ g`；代入 `SparseCount.card_le_of_gap` 得 `#S ≤ X/g + 1 ≤ 2k + 1`。

（常数 `2k+1` 而非 `k+1`：反例 `X=8, k=3` 时 `X/(X/k) = 4 > k = 3`。）
-/

namespace BlockCount

theorem block_card_le {k X : ℕ} (hk : 0 < k) (hX : 0 < X) (S : Finset ℕ)
    (hlo : ∀ y ∈ S, X ≤ y) (hhi : ∀ y ∈ S, y < 2 * X)
    (hgap : ∀ y ∈ S, ∀ y' ∈ S, y < y' → k * (y' - y) ≥ y) :
    S.card ≤ 2 * k + 1 := by
  classical
  set g := max 1 (X / k) with hg
  have hgpos : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hgap' : ∀ y ∈ S, ∀ y' ∈ S, y < y' → y + g ≤ y' := by
    intro y hy y' hy' hlt
    have h1 : k * (y' - y) ≥ y := hgap y hy y' hy' hlt
    have h2 : X / k ≤ y' - y := Nat.div_le_of_le_mul (le_trans (hlo y hy) h1)
    have h3 : 1 ≤ y' - y := by omega
    have h4 : g ≤ y' - y := max_le h3 h2
    omega
  have h5 : S.card ≤ X / g + 1 := SparseCount.card_le_of_gap hgpos S hlo hhi hgap'
  have hXg : X / g ≤ 2 * k := by
    rcases Nat.eq_zero_or_pos (X / k) with h0 | h0
    · have hlt : X < k := by
        rcases Nat.lt_or_ge X k with h' | h'
        · exact h'
        · exact absurd (Nat.div_pos h' hk) (by omega)
      have hg1 : g = 1 := by simp [hg, h0]
      rw [hg1, Nat.div_one]
      omega
    · have hg2 : g = X / k := by
        rw [hg]
        exact max_eq_right (by omega : 1 ≤ X / k)
      rw [hg2]
      have hq : X < k * (X / k) + k := by
        have h1 : k * (X / k) + X % k = X := Nat.div_add_mod X k
        have h2 : X % k < k := Nat.mod_lt X hk
        omega
      have hq1 : 1 ≤ X / k := h0
      have hmul : k ≤ k * (X / k) := by
        calc k = k * 1 := by ring
          _ ≤ k * (X / k) := Nat.mul_le_mul_left k hq1
      have hfin : X ≤ (X / k) * (2 * k) := by
        nlinarith [hq, hmul]
      exact Nat.div_le_of_le_mul hfin
  omega

end BlockCount