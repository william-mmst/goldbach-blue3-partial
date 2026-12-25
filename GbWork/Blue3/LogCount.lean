import Mathlib

/-!
# 几何增长集合的对数计数

若 `S ⊆ ℕ` 里任意两个元素 `a < b` 满足 `2a ≤ b`，则 `log₂` 在 `S` 上严格单调，
于是 `S.card ≤ log₂ B + 1`（`B` 是上界）。

配合 `PellGap.pell_gap`（相邻解 `y` 的比值有常数下界），即得
「`x² − Dy² = N'` 在盒子 `|y| ≤ B` 里只有 `O(log B)` 个解」。
-/

namespace LogCount

/-- **关键单调性**：`a > 0` 且 `2a ≤ b` ⟹ `log₂ a < log₂ b`。 -/
theorem log2_lt {a b : ℕ} (ha : 0 < a) (h : 2 * a ≤ b) : a.log2 < b.log2 := by
  have ha' : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  have key : a.log2 + 1 ≤ b.log2 := by
    have hpowa : 2 ^ a.log2 ≤ a := (Nat.le_log2 ha').mp le_rfl
    have hpow : 2 ^ (a.log2 + 1) ≤ b := by
      rw [pow_succ]
      nlinarith
    exact (Nat.le_log2 hb).mpr hpow
  omega

/-- **计数**：比值 ≥ 2、元素 ≤ `B` 的集合，基数 ≤ `log₂ B + 1`。 -/
theorem card_le_log {B : ℕ} (S : Finset ℕ)
    (hpos : ∀ y ∈ S, 0 < y) (hle : ∀ y ∈ S, y ≤ B)
    (hgap : ∀ y ∈ S, ∀ y' ∈ S, y < y' → 2 * y ≤ y') :
    S.card ≤ B.log2 + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hB : 0 < B := by
    obtain ⟨y, hy⟩ := hne
    have h1 := hpos y hy
    have h2 := hle y hy
    omega
  have hinj : Set.InjOn (fun y => y.log2) (S : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h' | h'
    · have h1 : x.log2 < y.log2 := log2_lt (hpos x hx) (hgap x hx y hy h')
      exact absurd hxy (ne_of_lt h1)
    · have h1 : y.log2 < x.log2 := log2_lt (hpos y hy) (hgap y hy x hx h')
      exact absurd hxy.symm (ne_of_lt h1)
  have hsub : S.image (fun y => y.log2) ⊆ Finset.range (B.log2 + 1) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_range.mpr ?_
    have hy0 : 0 < y := hpos y hy
    have hyle : y ≤ B := hle y hy
    have hpowy : 2 ^ y.log2 ≤ y := (Nat.le_log2 (by omega : y ≠ 0)).mp le_rfl
    have hb : y.log2 ≤ B.log2 := (Nat.le_log2 (by omega : B ≠ 0)).mpr (le_trans hpowy hyle)
    linarith
  calc S.card = (S.image (fun y => y.log2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (B.log2 + 1)).card := Finset.card_le_card hsub
    _ = B.log2 + 1 := Finset.card_range _

end LogCount
