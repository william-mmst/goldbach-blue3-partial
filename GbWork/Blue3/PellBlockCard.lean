import Mathlib
import GbWork.Blue3.PellGapBlock
import GbWork.Blue3.GapSq
/-!
# 同一 `log₂` 块内，`x² − Dy² = N′` 的解数上界

把 `PellGapBlock.pell_gap_block`（平方差距下界）接到 `SparseCount.card_le_of_gap_sq`：

    取 G = D·X² / (8·N′²)
    ⟹ 同一块 [X, 2X) 内的 y-解数 ≤ X / ⌊√G⌋ + 1
-/

namespace PellGap

/-- **同块解数上界**。 -/
theorem pell_block_card {D N' X : ℕ} (hD : 0 < D) (hN' : 0 < N') (hX : 0 < X)
    (S : Finset ℕ) (hlo : ∀ y ∈ S, X ≤ y) (hhi : ∀ y ∈ S, y < 2 * X)
    (hsol : ∀ y ∈ S, ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = (N' : ℤ))
    (hG : 0 < D * X ^ 2 / (8 * N' ^ 2)) :
    S.card ≤ X / Nat.sqrt (D * X ^ 2 / (8 * N' ^ 2)) + 1 := by
  classical
  have hgap : ∀ y ∈ S, ∀ y' ∈ S, y < y' →
      D * X ^ 2 / (8 * N' ^ 2) ≤ (y' - y) ^ 2 := by
    intro y hy y' hy' hlt
    obtain ⟨x, hx0, hx⟩ := hsol y hy
    obtain ⟨x', hx'0, hx'⟩ := hsol y' hy'
    have hz := pell_gap_block (D := (D : ℤ)) (N' := (N' : ℤ)) (X := (X : ℤ))
      (x := x) (y := (y : ℤ)) (x' := x') (y' := (y' : ℤ))
      (by exact_mod_cast hD) (by exact_mod_cast hN') (by exact_mod_cast hX) hx0 hx'0
      (by exact_mod_cast hlo y hy) (by exact_mod_cast hhi y' hy') (by exact_mod_cast hlt) hx hx'
    have hsub : (y' : ℤ) - (y : ℤ) = ((y' - y : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
    rw [hsub] at hz
    have hn : D * X ^ 2 ≤ 8 * N' ^ 2 * (y' - y) ^ 2 := by
      exact_mod_cast hz
    exact Nat.div_le_of_le_mul hn
  exact SparseCount.card_le_of_gap_sq hG S hlo hhi hgap

end PellGap
