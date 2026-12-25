import Mathlib
import GbWork.Blue3.PellBlockCard
import GbWork.Blue3.PellLogBound
/-!
# `4AC < 0` 分支：`x² − Dy² = N′` 的解数 ≤ `(8N′+1)·(log₂B+1)`

把 `PellBlockCard.pell_block_card`（同块上界）与 `PellLogBound.div_sqrt_bound`（常数化）
按 `y.log2` 分块求和。
-/

namespace PellGap

open Finset

/-- 单块常数界：`[X, 2X)` 内至多 `8N′+1` 个解。 -/
theorem block_le_const {D N' X : ℕ} (hD : 0 < D) (hN' : 0 < N') (hX : 0 < X)
    (S : Finset ℕ) (hlo : ∀ y ∈ S, X ≤ y) (hhi : ∀ y ∈ S, y < 2 * X)
    (hsol : ∀ y ∈ S, ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 - (D : ℤ) * (y : ℕ) ^ 2 = (N' : ℤ)) :
    S.card ≤ 8 * N' + 1 := by
  by_cases hG : 0 < D * X ^ 2 / (8 * N' ^ 2)
  · have h := pell_block_card hD hN' hX S hlo hhi hsol hG
    have h2 := div_sqrt_bound (X := X) hD hN'
    omega
  · have hG0 : D * X ^ 2 / (8 * N' ^ 2) = 0 := Nat.eq_zero_of_not_pos hG
    have hlt : D * X ^ 2 < 8 * N' ^ 2 := by
      by_contra hcon
      have hcon' : 8 * N' ^ 2 ≤ D * X ^ 2 := Nat.le_of_not_lt hcon
      have hpos : 0 < D * X ^ 2 / (8 * N' ^ 2) := Nat.div_pos hcon' (by positivity)
      rw [hG0] at hpos
      exact lt_irrefl _ hpos
    have hX2 : X ^ 2 < 8 * N' ^ 2 := by nlinarith [hlt, hD]
    have hXlt : X < 3 * N' := by nlinarith
    have hsub : S ⊆ Finset.Icc X (2 * X - 1) := by
      intro y hy
      have h1 := hlo y hy
      have h2 := hhi y hy
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : S.card ≤ X := by
      calc S.card ≤ (Finset.Icc X (2 * X - 1)).card := Finset.card_le_card hsub
        _ = 2 * X - 1 + 1 - X := by simp
        _ = X := by omega
    omega

/-- **全局解数上界**：按 `y.log2` 分块。 -/
theorem pell_card_le_log {D N' B : ℕ} (hD : 0 < D) (hN' : 0 < N')
    (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) (hB : ∀ y ∈ S, y ≤ B)
    (hsol : ∀ y ∈ S, ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 - (D : ℤ) * (y : ℕ) ^ 2 = (N' : ℤ)) :
    S.card ≤ (8 * N' + 1) * (B.log2 + 1) := by
  classical
  have hmem : ∀ y ∈ S, y.log2 ∈ Finset.range (B.log2 + 1) := by
    intro y hy
    apply Finset.mem_range.mpr
    have hy0 : 0 < y := hpos y hy
    have h1 : 2 ^ y.log2 ≤ y := (Nat.le_log2 (by omega : y ≠ 0)).mp le_rfl
    have h2 : y ≤ B := hB y hy
    have h3 : 2 ^ y.log2 ≤ B := le_trans h1 h2
    have h4 : y.log2 ≤ B.log2 := (Nat.le_log2 (by omega : B ≠ 0)).mpr h3
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  calc ∑ j ∈ Finset.range (B.log2 + 1), (S.filter (fun y => y.log2 = j)).card
      ≤ ∑ _j ∈ Finset.range (B.log2 + 1), (8 * N' + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hne : (S.filter (fun y => y.log2 = j)).Nonempty
        · -- 块内有元素
          set T := S.filter (fun y => y.log2 = j) with hT
          have hlo : ∀ y ∈ T, 2 ^ j ≤ y := by
            intro y hy
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            have hlog : y.log2 = j := (Finset.mem_filter.mp hy).2
            have hy0 : 0 < y := hpos y hyS
            have hpowa : 2 ^ y.log2 ≤ y := (Nat.le_log2 (by omega : y ≠ 0)).mp le_rfl
            rwa [hlog] at hpowa
          have hhi : ∀ y ∈ T, y < 2 * 2 ^ j := by
            intro y hy
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            have hlog : y.log2 = j := (Finset.mem_filter.mp hy).2
            have hy0 : 0 < y := hpos y hyS
            by_contra hcon
            push_neg at hcon
            have hle : (j + 1) ≤ y.log2 := (Nat.le_log2 (by omega : y ≠ 0)).mpr (by rw [pow_succ]; nlinarith)
            omega
          have hT : ∀ y ∈ T, ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 - (D : ℤ) * (y : ℕ) ^ 2 = (N' : ℤ) := by
            intro y hy
            exact hsol y (Finset.mem_filter.mp hy).1
          have := block_le_const hD hN' (by positivity : 0 < 2 ^ j) T hlo hhi hT
          exact this
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne]
          simp
    _ = (8 * N' + 1) * (B.log2 + 1) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Finset.card_range]

end PellGap
