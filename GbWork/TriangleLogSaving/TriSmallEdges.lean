import Mathlib

/-!
# Edge uniqueness for the arithmetic graph in `JT06` and `JT07`

The arithmetic graph of `JT06`/`JT07` has edges `e = (a,b,p,q)` with
`a*p + b*q = n`, `p != q` prime, `n < p^2`, and `b^3 <= n`.
This file proves the elementary structural fact that the projection
`e |-> (p,q)` is injective on these constraints: a row `p` and a column `q`
determine `a` and `b` uniquely.

Consequently, for fixed row `p`, distinct incident edges carry distinct
column primes `q`.  This is the starting point for the observation (recorded
in the notes) that exact zero row balance of a rational multiple of
`log p * log q` forces all coefficients in that row to vanish.
-/

namespace TriSmallEdges

/-- If `b^3 <= n` and `n < p^2`, then `b < p`. -/
lemma lt_of_cube_le_of_lt_sq {b n p : ℕ} (hp : 2 ≤ p) (hbn : b ^ 3 ≤ n) (hnp : n < p ^ 2) :
    b < p := by
  by_contra h
  have hpb : p ≤ b := le_of_not_gt h
  have h1 : p ^ 2 ≤ p ^ 3 := by
    have hp1 : 1 ≤ p := by omega
    calc
      p ^ 2 = p ^ 2 * 1 := by ring
      _ ≤ p ^ 2 * p := Nat.mul_le_mul_left _ hp1
      _ = p ^ 3 := by ring
  have h2 : p ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hpb 3
  omega

/-- Distinct primes do not divide each other. -/
lemma prime_not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ p ∣ q := by
  intro h
  have hqp : q = p := (hq.dvd_iff_eq hp.ne_one).mp h
  exact hpq hqp.symm

/-- If `a < a'` and the two equations `a*p + b*q = n = a'*p + b'*q` hold with
`b,b' < p` and `p` not dividing `q`, we get a contradiction. -/
lemma not_lt_case {a b a' b' p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hb : b < p)
    (h1 : a * p + b * q = n) (h2 : a' * p + b' * q = n)
    (hlt : a < a') : False := by
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hbq : b' < b := by
    have hap : a * p < a' * p := Nat.mul_lt_mul_of_pos_right hlt hp_pos
    by_contra h
    have hble : b ≤ b' := le_of_not_gt h
    have hbqle : b * q ≤ b' * q := Nat.mul_le_mul_right q hble
    omega
  have h2' : a * p + ((a' - a) * p + b' * q) = a * p + ((b - b') * q + b' * q) := by
    have hL : a * p + ((a' - a) * p + b' * q) = a' * p + b' * q := by
      rw [← add_assoc, ← add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
    have hR : a * p + ((b - b') * q + b' * q) = a * p + b * q := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hbq)]
    exact hL.trans ((h2.trans h1.symm).trans hR.symm)
  have hEq0 : (a' - a) * p + b' * q = (b - b') * q + b' * q :=
    Nat.add_left_cancel h2'
  have hEq : (a' - a) * p = (b - b') * q := Nat.add_right_cancel hEq0
  have hdiv : p ∣ (b - b') * q := ⟨a' - a, by rw [← hEq, mul_comm]⟩
  have hnotdvd : ¬ p ∣ q := prime_not_dvd_prime hp hq hpq
  have hdiv' : p ∣ (b - b') := by
    rcases (hp.dvd_mul).mp hdiv with h | h
    · exact h
    · exact absurd h hnotdvd
  have hlt_diff : b - b' < p := by omega
  have hzero : b - b' = 0 := Nat.eq_zero_of_dvd_of_lt hdiv' hlt_diff
  omega

/-- **Edge uniqueness.** Under the `JT06`/`JT07` edge constraints
`p != q` prime, `n < p^2`, `b^3 <= n`, `b'^3 <= n`, the two representations
`a*p + b*q = n = a'*p + b'*q` have `a = a'` and `b = b'`. -/
theorem edge_unique {a b a' b' p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : n < p ^ 2)
    (hb : b ^ 3 ≤ n) (hb' : b' ^ 3 ≤ n)
    (h1 : a * p + b * q = n) (h2 : a' * p + b' * q = n) :
    a = a' ∧ b = b' := by
  have hb_lt : b < p := lt_of_cube_le_of_lt_sq hp.two_le hb hp2
  have hb'_lt : b' < p := lt_of_cube_le_of_lt_sq hp.two_le hb' hp2
  have hnot1 : ¬ a < a' := fun hlt =>
    not_lt_case hp hq hpq hb_lt h1 h2 hlt
  have hnot2 : ¬ a' < a := fun hlt =>
    not_lt_case hp hq hpq hb'_lt h2 h1 hlt
  have ha : a = a' := by omega
  subst ha
  have hbq : b * q = b' * q := by omega
  have hq0 : 0 < q := hq.pos
  have hb_eq : b = b' := Nat.mul_right_cancel hq0 hbq
  exact ⟨rfl, hb_eq⟩

/-- At most one edge with the given row and column primes. -/
lemma edge_at_most_one {a b a' b' p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : n < p ^ 2)
    (hb : b ^ 3 ≤ n) (hb' : b' ^ 3 ≤ n)
    (h1 : a * p + b * q = n) (h2 : a' * p + b' * q = n) :
    (a, b) = (a', b') := by
  have h := edge_unique hp hq hpq hp2 hb hb' h1 h2
  exact Prod.ext h.1 h.2

end TriSmallEdges
