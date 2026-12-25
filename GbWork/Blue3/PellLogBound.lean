import Mathlib
import GbWork.Blue3.PellBlockCard
/-!
# 同块计数中 `X / ⌊√G⌋` 的常数界

`PellBlockCard.pell_block_card` 给出：块 `[X, 2X)` 内解数 ≤ `X / Nat.sqrt (D·X²/(8N′²)) + 1`。
本文件把 `X / Nat.sqrt (D·X²/(8N′²))` 化成一个**与 X 无关**的常数界 `8·N′`：

    X / Nat.sqrt (D * X ^ 2 / (8 * N' ^ 2)) ≤ 8 * N'    (D ≥ 1, N' ≥ 1)
-/

namespace PellGap

theorem div_sqrt_bound {D N' X : ℕ} (hD : 0 < D) (hN' : 0 < N') :
    X / Nat.sqrt (D * X ^ 2 / (8 * N' ^ 2)) ≤ 8 * N' := by
  set G := D * X ^ 2 / (8 * N' ^ 2) with hGdef
  set s := Nat.sqrt G with hs
  by_cases hX : X ≤ 4 * N'
  · calc X / s ≤ X := Nat.div_le_self X s
      _ ≤ 4 * N' := hX
      _ ≤ 8 * N' := by omega
  · have hX4 : 4 * N' < X := Nat.lt_of_not_le hX
    have hGN : X ^ 2 / (8 * N' ^ 2) ≤ G := by
      rw [hGdef]
      exact Nat.div_le_div_right (by nlinarith)
    have hlt : G < (s + 1) ^ 2 := by
      rw [hs]
      simpa [pow_two] using Nat.lt_succ_sqrt G
    have hdiv : X ^ 2 / (8 * N' ^ 2) < (s + 1) ^ 2 := lt_of_le_of_lt hGN hlt
    have hpos : 0 < 8 * N' ^ 2 := by positivity
    have hX2 : X ^ 2 < (s + 1) ^ 2 * (8 * N' ^ 2) := by
      rwa [Nat.div_lt_iff_lt_mul hpos] at hdiv
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0] at hX2
        simp at hX2
        nlinarith
      · exact hpos
    have hC : 0 ≤ 4 * N' * (s + 1) := by positivity
    have hXlt : X < 4 * N' * (s + 1) := by nlinarith [hX2, hC]
    have hfin : X < s * (8 * N') := by nlinarith
    exact Nat.div_le_of_le_mul (le_of_lt (by nlinarith))

end PellGap
