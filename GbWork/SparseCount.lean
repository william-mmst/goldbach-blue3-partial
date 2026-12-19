import Mathlib

/-!
# 区间内稀疏有限集的计数

设 `S ⊆ ℕ` 全部落在 `[X, 2X)`，且两两差距至少 `g`，则 `#S ≤ X / g + 1`。

证明：映射 `y ↦ (y − X) / g` 在 `S` 上单射（因为 `y′ ≥ y + g` ⟹ 商至少加一），
而它的像落在 `range (X / g + 1)` 里（因为 `y − X < X`）。

这是 Blue3 不定型分支里 `4AC < 0` 的最后一环：
把 `x² − Dy² = N'` 的解按 `Nat.log2` 分块，块内两两差距 ≥ `X/k`，故每块 ≤ `k` 个元素。
-/

namespace SparseCount

/-- **区间内稀疏集的上界**。 -/
theorem card_le_of_gap {X g : ℕ} (hg : 0 < g) (S : Finset ℕ)
    (hlo : ∀ y ∈ S, X ≤ y) (hhi : ∀ y ∈ S, y < 2 * X)
    (hgap : ∀ y ∈ S, ∀ y' ∈ S, y < y' → y + g ≤ y') :
    S.card ≤ X / g + 1 := by
  classical
  set f : ℕ → ℕ := fun y => (y - X) / g with hf
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : a + g ≤ b := hgap a ha b hb h
      have h2 : (a - X) / g + 1 ≤ (b - X) / g := by
        have h3 : (a - X) + g ≤ b - X := by
          have := hlo a ha
          omega
        calc (a - X) / g + 1 = ((a - X) + g) / g := by
              rw [Nat.add_div_right _ hg]
          _ ≤ (b - X) / g := Nat.div_le_div_right h3
      exact absurd hab (Nat.ne_of_lt (Nat.lt_of_succ_le h2))
    · have h1 : b + g ≤ a := hgap b hb a ha h
      have h2 : (b - X) / g + 1 ≤ (a - X) / g := by
        have h3 : (b - X) + g ≤ a - X := by
          have := hlo b hb
          omega
        calc (b - X) / g + 1 = ((b - X) + g) / g := by
              rw [Nat.add_div_right _ hg]
          _ ≤ (a - X) / g := Nat.div_le_div_right h3
      exact absurd hab.symm (Nat.ne_of_lt (Nat.lt_of_succ_le h2))
  have hsub : S.image f ⊆ Finset.range (X / g + 1) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_range.mpr ?_
    have h1 : y - X < X := by
      have := hhi y hy
      have := hlo y hy
      omega
    have h2 : (y - X) / g ≤ (X - 1) / g := Nat.div_le_div_right (by omega)
    have h3 : (X - 1) / g ≤ X / g := Nat.div_le_div_right (by omega)
    exact Nat.lt_succ_of_le (le_trans h2 h3)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (X / g + 1)).card := Finset.card_le_card hsub
    _ = X / g + 1 := Finset.card_range _

end SparseCount
