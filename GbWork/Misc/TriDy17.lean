import Mathlib

/-!
# Finite double-counting core for DY17

DY17 asks for cancellation of `R(m)^2` against bounded test functions `h`
whose sums and `lambda`-weighted sums vanish on multiples of every `d ≤ D`.
In the decomposition by a large prime factor, two elementary cancellation
mechanisms occur:

* `col_zero`: if every column has zero total weight, then pairing it with any
  function of the column cancels exactly;
* `row_centered_bound`: if every row has zero total weight and the test value
  varies by at most `δ` inside a row, the remaining pairing is bounded by
  `δ` times the total absolute mass.

These are the only finite linear-algebra ingredients used in the DY17 proof
outline in `notes_tri_dy_attempt.md`; the analytic prime-counting estimates
are not formalized here.
-/

open scoped BigOperators

namespace TriDy17

/-- Column cancellation: zero total weight in every column kills any pairing
with a function of the column index. -/
lemma col_zero {R P : Type*} [Fintype R] [Fintype P]
    (h : R → P → ℝ) (t : P → ℝ)
    (hcol : ∀ p, ∑ r, h r p = 0) :
    (∑ r, ∑ p, h r p * t p) = 0 := by
  calc
    (∑ r, ∑ p, h r p * t p) = ∑ p, ∑ r, h r p * t p := by
      rw [Finset.sum_comm]
    _ = ∑ p, (∑ r, h r p) * t p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      rw [hcol p, zero_mul]

/-- Row cancellation with a uniform within-row range bound. -/
lemma row_centered_bound {R P : Type*} [Fintype R] [Fintype P]
    (h : R → P → ℝ) (t : P → ℝ) (c : R → ℝ) (δ : ℝ)
    (hrow : ∀ r, ∑ p, h r p = 0)
    (hdev : ∀ r p, |t p - c r| ≤ δ) :
    |∑ r, ∑ p, h r p * t p| ≤ δ * ∑ r, ∑ p, |h r p| := by
  have hstep : ∀ r, |∑ p, h r p * t p| ≤ δ * ∑ p, |h r p| := by
    intro r
    have hzero : ∑ p, h r p * c r = 0 := by
      rw [← Finset.sum_mul, hrow r, zero_mul]
    have hrewrite :
        ∑ p, h r p * t p = ∑ p, h r p * (t p - c r) := by
      calc
        ∑ p, h r p * t p
            = ∑ p, (h r p * (t p - c r) + h r p * c r) := by
              apply Finset.sum_congr rfl
              intro p _
              ring
        _ = ∑ p, h r p * (t p - c r) + ∑ p, h r p * c r := by
              rw [Finset.sum_add_distrib]
        _ = ∑ p, h r p * (t p - c r) := by
              rw [hzero, add_zero]
    rw [hrewrite]
    calc
      |∑ p, h r p * (t p - c r)|
          ≤ ∑ p, |h r p * (t p - c r)| :=
            Finset.abs_sum_le_sum_abs (fun p => h r p * (t p - c r)) Finset.univ
      _ = ∑ p, |h r p| * |t p - c r| := by
            apply Finset.sum_congr rfl
            intro p _
            rw [abs_mul]
      _ ≤ ∑ p, |h r p| * δ := by
            apply Finset.sum_le_sum
            intro p _
            exact mul_le_mul_of_nonneg_left (hdev r p) (abs_nonneg _)
      _ = δ * ∑ p, |h r p| := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
  calc
    |∑ r, ∑ p, h r p * t p|
        ≤ ∑ r, |∑ p, h r p * t p| :=
          Finset.abs_sum_le_sum_abs (fun r => ∑ p, h r p * t p) Finset.univ
    _ ≤ ∑ r, δ * ∑ p, |h r p| := by
          apply Finset.sum_le_sum
          intro r _
          exact hstep r
    _ = δ * ∑ r, ∑ p, |h r p| := by
          rw [Finset.mul_sum]

end TriDy17
