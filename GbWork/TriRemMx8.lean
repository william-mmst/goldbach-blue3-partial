import Mathlib

/-!
# MX8: exact reduction of `Q (2*m) w` and the universal `3m` lower bound

For a table `w : ℕ → ℝ` satisfying the MX8 pair constraint
`|w (2*j)| = 1`, `w (2*j+1) = - w (2*j)` for `j < m`, put `a j = w (2*j)` and
`A s = ∑_{j < m-s} a j * a (j+s)` (with `A s = 0` for `s ≥ m`).

This file proves:

* `sum_range_even_odd`, `sum_range_two_mul_sub_one`: splitting finite sums;
* `Q25_lag_even`, `Q25_lag_odd`: even/odd lag sums of `Q (2*m) w`;
* `Q25_formula`: `Q (2*m) w = ∑_{s<m} (2*|A s| + |A s + A (s+1)|)`;
* `Q25_lower`: `3*m ≤ Q (2*m) w` for every `m > 0`.

These are unconditional statements about the quantity in MX8.  They do not
settle the existence of a fixed `C`; they isolate the exact finite-sum
optimisation problem (minimise the l1-norm of the aperiodic autocorrelations
of a binary sequence) and show the trivial baseline `3m`.
-/

open scoped BigOperators

namespace TriRemMx8

/-- The MX8 quadratic form on a table of length `2*m`. -/
def Q25 (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range m, |∑ i ∈ Finset.range (m - r), w i * w (i + r)|

lemma sum_range_even_odd (n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * n), f r =
      (∑ s ∈ Finset.range n, f (2 * s)) + ∑ s ∈ Finset.range n, f (2 * s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ (fun s => f (2 * s)) n,
        Finset.sum_range_succ (fun s => f (2 * s + 1)) n]
      ring

lemma sum_range_two_mul_sub_one (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * N - 1), f r =
      (∑ s ∈ Finset.range N, f (2 * s)) + ∑ s ∈ Finset.range (N - 1), f (2 * s + 1) := by
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [hM] at *
  have hlen : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [hlen, Finset.sum_range_succ, sum_range_even_odd M f]
  have hsub : M + 1 - 1 = M := by omega
  rw [hsub, Finset.sum_range_succ]
  ring

/-- Even lag `2*s` of the table `w` satisfying the pair constraint is twice the
aperiodic autocorrelation `A s` of the binary sequence `a j = w (2*j)`. -/
lemma Q25_lag_even (m s : ℕ) (hs : s < m) (w : ℕ → ℝ)
    (h : ∀ j < m, |w (2 * j)| = 1 ∧ w (2 * j + 1) = - w (2 * j)) :
    (∑ i ∈ Finset.range (2 * m - 2 * s), w i * w (i + 2 * s)) =
      2 * ∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s)) := by
  have hN : 2 * m - 2 * s = 2 * (m - s) := by omega
  rw [hN, sum_range_even_odd (m - s)]
  have h1 : ∀ j ∈ Finset.range (m - s),
      w (2 * j) * w (2 * j + 2 * s) = w (2 * j) * w (2 * (j + s)) := by
    intro j hj
    have hidx : 2 * j + 2 * s = 2 * (j + s) := by ring
    rw [hidx]
  have h2 : ∀ j ∈ Finset.range (m - s),
      w (2 * j + 1) * w (2 * j + 1 + 2 * s) = w (2 * j) * w (2 * (j + s)) := by
    intro j hj
    have hj' : j + s < m := by simp at hj; omega
    have hj1 : j < m := by simp at hj; omega
    have hidx : 2 * j + 1 + 2 * s = 2 * (j + s) + 1 := by ring
    rw [hidx, (h (j + s) hj').2, (h j hj1).2]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  ring

/-- Odd lag `2*s+1` of the table `w` is `-(A s + A (s+1))`. -/
lemma Q25_lag_odd (m s : ℕ) (hs : s < m) (w : ℕ → ℝ)
    (h : ∀ j < m, |w (2 * j)| = 1 ∧ w (2 * j + 1) = - w (2 * j)) :
    (∑ i ∈ Finset.range (2 * m - (2 * s + 1)), w i * w (i + (2 * s + 1))) =
      -((∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s))) +
         ∑ j ∈ Finset.range (m - (s + 1)), w (2 * j) * w (2 * (j + (s + 1)))) := by
  have hNpos : 1 ≤ m - s := by omega
  have hlen : 2 * m - (2 * s + 1) = 2 * (m - s) - 1 := by omega
  rw [hlen, sum_range_two_mul_sub_one (m - s) hNpos]
  have heven : ∀ j ∈ Finset.range (m - s),
      w (2 * j) * w (2 * j + (2 * s + 1)) = -(w (2 * j) * w (2 * (j + s))) := by
    intro j hj
    have hj' : j + s < m := by simp at hj; omega
    have hidx : 2 * j + (2 * s + 1) = 2 * (j + s) + 1 := by ring
    rw [hidx, (h (j + s) hj').2]
    ring
  have hodd : ∀ j ∈ Finset.range (m - (s + 1)),
      w (2 * j + 1) * w (2 * j + 1 + (2 * s + 1)) =
        -(w (2 * j) * w (2 * (j + (s + 1)))) := by
    intro j hj
    have hj1 : j < m := by simp at hj; omega
    have hidx : 2 * j + 1 + (2 * s + 1) = 2 * (j + (s + 1)) := by ring
    rw [hidx, (h j hj1).2]
    ring
  have hsub : m - s - 1 = m - (s + 1) := by omega
  rw [hsub]
  rw [Finset.sum_congr rfl heven, Finset.sum_congr rfl hodd]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  ring

/-- Exact formula for `Q (2*m) w` in terms of the autocorrelations `A s`. -/
theorem Q25_formula (m : ℕ) (w : ℕ → ℝ)
    (h : ∀ j < m, |w (2 * j)| = 1 ∧ w (2 * j + 1) = - w (2 * j)) :
    Q25 (2 * m) w =
      ∑ s ∈ Finset.range m,
        (2 * |∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s))| +
         |(∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s))) +
          ∑ j ∈ Finset.range (m - (s + 1)), w (2 * j) * w (2 * (j + (s + 1)))|) := by
  unfold Q25
  have hs := sum_range_even_odd m (fun r => |∑ i ∈ Finset.range (2 * m - r), w i * w (i + r)|)
  rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hsmem
  have hs' : s < m := Finset.mem_range.mp hsmem
  have h1 := Q25_lag_even m s hs' w h
  have h2 := Q25_lag_odd m s hs' w h
  have heq1 : |∑ i ∈ Finset.range (2 * m - 2 * s), w i * w (i + 2 * s)| =
      2 * |∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s))| := by
    rw [h1, abs_mul, abs_two]
  have heq2 : |∑ i ∈ Finset.range (2 * m - (2 * s + 1)), w i * w (i + (2 * s + 1))| =
      |(∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s))) +
          ∑ j ∈ Finset.range (m - (s + 1)), w (2 * j) * w (2 * (j + (s + 1)))| := by
    rw [h2, abs_neg]
  rw [show 2 * m - (2 * s) = 2 * m - 2 * s by rfl, heq1, heq2]

/-- Alternating telescoping sum. -/
lemma alt_sum_telescope (n : ℕ) (A : ℕ → ℝ) :
    ∑ s ∈ Finset.range n, (-1 : ℝ) ^ s * (A s + A (s + 1)) =
      A 0 - (-1 : ℝ) ^ n * A n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

/-- The universal lower bound `3m ≤ Q (2*m) w` for pair-constrained tables. -/
theorem Q25_lower (m : ℕ) (hm : 0 < m) (w : ℕ → ℝ)
    (h : ∀ j < m, |w (2 * j)| = 1 ∧ w (2 * j + 1) = - w (2 * j)) :
    3 * (m : ℝ) ≤ Q25 (2 * m) w := by
  rw [Q25_formula m w h]
  set A : ℕ → ℝ := fun s => ∑ j ∈ Finset.range (m - s), w (2 * j) * w (2 * (j + s)) with hA
  have hA0 : A 0 = (m : ℝ) := by
    simp only [hA, Nat.sub_zero]
    have h1 : ∀ j ∈ Finset.range m, w (2 * j) * w (2 * (j + 0)) = 1 := by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      have hw := (h j hj').1
      have hsq : w (2 * j) ^ 2 = 1 := by
        have h2 := sq_abs (w (2 * j))
        rw [hw] at h2
        norm_num at h2
        exact h2.symm
      rw [show 2 * (j + 0) = 2 * j by ring]
      nlinarith [hsq]
    rw [Finset.sum_congr rfl h1]
    simp
  have hAm : A m = 0 := by
    simp [hA]
  have htele : (m : ℝ) = ∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * (A s + A (s + 1)) := by
    have hz := alt_sum_telescope m A
    rw [hAm, mul_zero, sub_zero] at hz
    exact hA0.symm.trans hz.symm
  have htri : (m : ℝ) ≤ ∑ s ∈ Finset.range m, |A s + A (s + 1)| := by
    have habs : |∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * (A s + A (s + 1))| ≤
        ∑ s ∈ Finset.range m, |(-1 : ℝ) ^ s * (A s + A (s + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hnonneg : 0 ≤ ∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * (A s + A (s + 1)) := by
      rw [← htele]; positivity
    rw [abs_of_nonneg hnonneg] at habs
    calc
      (m : ℝ) = ∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * (A s + A (s + 1)) := htele
      _ ≤ ∑ s ∈ Finset.range m, |(-1 : ℝ) ^ s * (A s + A (s + 1))| := habs
      _ = ∑ s ∈ Finset.range m, |A s + A (s + 1)| := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [abs_mul]
            have h1 : |(-1 : ℝ) ^ s| = 1 := by
              rw [abs_pow]; norm_num
            rw [h1, one_mul]
  have hA0abs : |A 0| = (m : ℝ) := by rw [hA0, abs_of_nonneg (Nat.cast_nonneg m)]
  have hmem0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  have hsplit : ∑ s ∈ Finset.range m, (2 * |A s| + |A s + A (s + 1)|) =
      (2 * |A 0| + |A 0 + A 1|) +
        ∑ s ∈ (Finset.range m).erase 0, (2 * |A s| + |A s + A (s + 1)|) := by
    rw [← Finset.add_sum_erase (Finset.range m)
      (fun s => 2 * |A s| + |A s + A (s + 1)|) hmem0]
  have hdB : ∑ s ∈ Finset.range m, |A s + A (s + 1)| =
      |A 0 + A 1| + ∑ s ∈ (Finset.range m).erase 0, |A s + A (s + 1)| := by
    rw [← Finset.add_sum_erase (Finset.range m) (fun s => |A s + A (s + 1)|) hmem0]
  have herase : ∑ s ∈ (Finset.range m).erase 0, |A s + A (s + 1)| ≤
      ∑ s ∈ (Finset.range m).erase 0, (2 * |A s| + |A s + A (s + 1)|) := by
    apply Finset.sum_le_sum
    intro s hs
    have := abs_nonneg (A s)
    linarith
  have htri' : (m : ℝ) ≤ |A 0 + A 1| + ∑ s ∈ (Finset.range m).erase 0, |A s + A (s + 1)| := by
    rw [← hdB]; exact htri
  rw [hsplit, hA0abs]
  linarith

end TriRemMx8
