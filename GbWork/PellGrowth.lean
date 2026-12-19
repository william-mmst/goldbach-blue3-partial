import Mathlib

/-!
# Pell 解的指数增长

`Solution₁ d`（即 `x² − dy² = 1` 的解）在 Mathlib 里有完整理论。
本文件证明 `y(g^{n+1}) ≥ 2^n` —— 盒子 `|y| ≤ B` 里的解数因此是 `O(log B)`。
`y(g^0) = 0`，所以增长从 `n = 1` 起算。
-/

namespace PellGrowth

open Pell

/-- 基本解的 `x` 至少是 2。 -/
theorem x_ge_two {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) : 2 ≤ g.x := by
  have := hg.1; omega

/-- 基本解的 `y` 为正。 -/
theorem y_pos {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) : 0 < g.y := hg.2.1

/-- 幂的 `x` 坐标至少是 1。 -/
theorem x_pow_ge_one {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) (n : ℕ) :
    1 ≤ (g ^ n).x := by
  have h : 0 < (g ^ n).x := Solution₁.x_pow_pos (a := g) (by have := hg.1; omega) n
  omega

/-- 幂的 `y` 坐标非负。 -/
theorem y_pow_nonneg {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) (n : ℕ) :
    0 ≤ (g ^ n).y := by
  induction n with
  | zero => simp [Solution₁.y_one]
  | succ k _ =>
    have hx1 : 1 ≤ (g ^ k).x := x_pow_ge_one hg k
    have hy1 : 1 ≤ g.y := y_pos hg
    have hx2 : 0 ≤ g.x := by have := x_ge_two hg; omega
    rw [pow_succ, Solution₁.y_mul]
    nlinarith [hx1, hy1, hx2]

/-- **每次乘 `g` 至少翻倍**。 -/
theorem y_pow_double {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) (n : ℕ) :
    2 * (g ^ n).y ≤ (g ^ (n + 1)).y := by
  have hx1 : 1 ≤ (g ^ n).x := x_pow_ge_one hg n
  have hy1 : 1 ≤ g.y := y_pos hg
  have hx2 : 2 ≤ g.x := x_ge_two hg
  have hky : 0 ≤ (g ^ n).y := y_pow_nonneg hg n
  rw [pow_succ, Solution₁.y_mul]
  nlinarith [hx1, hy1, hx2, hky]

/-- **指数增长**：`y(g^{n+1}) ≥ 2^n`。 -/
theorem y_pow_succ_ge_two_pow {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) (n : ℕ) :
    2 ^ n ≤ (g ^ (n + 1)).y := by
  induction n with
  | zero =>
    have h : (g ^ (0 + 1)).y = g.y := by simp
    rw [h]
    have h2 := y_pos hg
    omega
  | succ k ih =>
    have h := y_pow_double hg (k + 1)
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2, show k + 1 + 1 = (k + 1) + 1 from rfl]
    omega
/-- **单个单位轨道的计数界**：`y(g^{n+1}) ≤ B` 的 `n` 只有 `log₂ B + 1` 个。

因为 `y(g^{n+1}) ≥ 2^n`（`y_pow_succ_ge_two_pow`），所以 `2^n ≤ B`，即 `n ≤ log₂ B`。 -/
theorem card_le_log {d : ℤ} {g : Solution₁ d} (hg : IsFundamental g) (B : ℕ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, (g ^ (n + 1)).y ≤ (B : ℤ)) :
    S.card ≤ Nat.log 2 B + 1 := by
  have hle : ∀ n ∈ S, n ≤ Nat.log 2 B := by
    intro n hn
    have h1 : 2 ^ n ≤ (B : ℤ) := (y_pow_succ_ge_two_pow hg n).trans (hS n hn)
    have h2 : 2 ^ n ≤ B := by exact_mod_cast h1
    exact Nat.le_log_of_pow_le (by norm_num) h2
  have hsub : S ⊆ Finset.range (Nat.log 2 B + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle n hn))
  calc S.card ≤ (Finset.range (Nat.log 2 B + 1)).card := Finset.card_le_card hsub
    _ = Nat.log 2 B + 1 := Finset.card_range _

end PellGrowth