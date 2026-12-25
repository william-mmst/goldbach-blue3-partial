import Mathlib

/-!
# `PaperScan`: degree-six algebra for the unfair 0-1 polynomial conjecture

This file records the first machine-checked structural layer of the degree-six
case of MathOverflow 339137.  It is standalone: the only import is `Mathlib`.

The decisive simplification of the normalized degree-six diagonal recursion is
not yet included; see `notes_paper_scan_deg6.md`.  What is proved here is:

* the coefficient formulas for a monic sextic multiplied by an arbitrary
  polynomial;
* the six-term binary addition lemma;
* `sextic_binary_cofactor`: once the five middle coefficients of the sextic
  factor are `0/1`, all coefficients of the cofactor are forced to be `0/1`;
* `sextic_low_zero_products`: in the normalized low-end diagonal at degree six,
  every cross term vanishes and the sixth low coefficient of the cofactor is
  zero;
* `binaryMonic_deg_six_of_binary`: consequently, in the normalized setting,
  every binary monic sextic factor has a binary cofactor.
-/

open Polynomial

namespace PaperScanDeg6

set_option maxHeartbeats 1000000
set_option linter.unusedTactic false

/-- A monic polynomial of degree six is determined by its five middle
coefficients and its constant term. -/
private lemma eq_sextic_of_monic_natDegree_six
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 6) :
    P = X ^ 6 + C (P.coeff 5) * X ^ 5 + C (P.coeff 4) * X ^ 4 +
      C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp
  | 6 =>
      have h6 : P.coeff 6 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h6, Polynomial.coeff_X_pow]
  | (k + 7) =>
      have hlt : P.natDegree < k + 7 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

/-- Coefficient formula for a monic sextic at the first diagonal. -/
private lemma coeff_sextic_one
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 1 =
      e * Q.coeff 0 + f * Q.coeff 1 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C c * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C d * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have hx : (X * (C e * Q)).coeff 1 = e * Q.coeff 0 := by simp
  have hf : (C f * Q).coeff 1 = f * Q.coeff 1 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the second diagonal. -/
private lemma coeff_sextic_two
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 2 =
      d * Q.coeff 0 + e * Q.coeff 1 + f * Q.coeff 2 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C c * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C d * Q)).coeff 2 = d * Q.coeff 0 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 2 = e * Q.coeff 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 2 = f * Q.coeff 2 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the third diagonal. -/
private lemma coeff_sextic_three
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 3 =
      c * Q.coeff 0 + d * Q.coeff 1 + e * Q.coeff 2 + f * Q.coeff 3 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C c * Q)).coeff 3 = c * Q.coeff 0 := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C d * Q)).coeff 3 = d * Q.coeff 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 3 = e * Q.coeff 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 3 = f * Q.coeff 3 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the fourth diagonal. -/
private lemma coeff_sextic_four
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 4 =
      b * Q.coeff 0 + c * Q.coeff 1 + d * Q.coeff 2 +
        e * Q.coeff 3 + f * Q.coeff 4 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 4 = b * Q.coeff 0 := by
    rw [show (4 : ℕ) = 0 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C c * Q)).coeff 4 = c * Q.coeff 1 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C d * Q)).coeff 4 = d * Q.coeff 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 4 = e * Q.coeff 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 4 = f * Q.coeff 4 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the fifth diagonal. -/
private lemma coeff_sextic_five
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 5 =
      a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 +
        d * Q.coeff 3 + e * Q.coeff 4 + f * Q.coeff 5 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 5 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 5 = a * Q.coeff 0 := by
    rw [show (5 : ℕ) = 0 + 5 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h4 : (X ^ 4 * (C b * Q)).coeff 5 = b * Q.coeff 1 := by
    rw [show (5 : ℕ) = 1 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C c * Q)).coeff 5 = c * Q.coeff 2 := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C d * Q)).coeff 5 = d * Q.coeff 3 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 5 = e * Q.coeff 4 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 5 = f * Q.coeff 5 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- The general coefficient formula from degree six onward. -/
private lemma coeff_sextic_shift
    (Q : Polynomial ℝ) (a b c d e f : ℝ) (k : ℕ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff (k + 6) =
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
        c * Q.coeff (k + 3) + d * Q.coeff (k + 4) +
          e * Q.coeff (k + 5) + f * Q.coeff (k + 6) := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private lemma mul_binary {x y : ℝ} (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) : x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma add_three_binary {x y z w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hw : 0 ≤ w) (h : x + y + z + w = 0 ∨ x + y + z + w = 1) :
    w = 0 ∨ w = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl
  all_goals
    rcases h with h | h
    · left; linarith
    · first | (left; linarith) | (right; linarith)

private lemma add_four_binary {x y z t w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + w = 0 ∨ x + y + z + t + w = 1) :
    w = 0 ∨ w = 1 := by
  have htnn : 0 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have htw_nn : 0 ≤ t + w := by linarith
  have h3 : x + y + z + (t + w) = 0 ∨ x + y + z + (t + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have htw : t + w = 0 ∨ t + w = 1 := add_three_binary hx hy hz htw_nn h3
  rcases ht with rfl | rfl
  · simpa using htw
  · rcases htw with h0 | h1
    · exfalso; linarith
    · left; linarith

private lemma add_five_binary {x y z t u w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + u + w = 0 ∨ x + y + z + t + u + w = 1) :
    w = 0 ∨ w = 1 := by
  have hunn : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have huw_nn : 0 ≤ u + w := by linarith
  have h4 : x + y + z + t + (u + w) = 0 ∨ x + y + z + t + (u + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have huw : u + w = 0 ∨ u + w = 1 := add_four_binary hx hy hz ht huw_nn h4
  rcases hu with rfl | rfl
  · simpa using huw
  · rcases huw with h0 | h1
    · exfalso; linarith
    · left; linarith

/-- Binary addition with six known binary summands and one unknown summand. -/
private lemma add_six_binary {x y z t u v w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : 0 ≤ w)
    (h : x + y + z + t + u + v + w = 0 ∨
      x + y + z + t + u + v + w = 1) :
    w = 0 ∨ w = 1 := by
  have hvnn : 0 ≤ v := by rcases hv with rfl | rfl <;> norm_num
  have hvw_nn : 0 ≤ v + w := by linarith
  have h5 : x + y + z + t + u + (v + w) = 0 ∨
      x + y + z + t + u + (v + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have hvw : v + w = 0 ∨ v + w = 1 :=
    add_five_binary hx hy hz ht hu hvw_nn h5
  rcases hv with rfl | rfl
  · simpa using hvw
  · rcases hvw with h0 | h1
    · exfalso; linarith
    · left; linarith

/-- If the five middle coefficients of a normalized monic sextic are `0/1`,
then every coefficient of its monic (indeed merely constant-one) cofactor is
`0/1`. -/
private lemma sextic_binary_cofactor
    (Q : Polynomial ℝ) (a b c d e : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (he : e = 0 ∨ e = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i,
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact Or.inr hq0
    | 1 =>
        have h := hR 1
        rw [coeff_sextic_one] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have h' : e + (0 : ℝ) + 0 + Q.coeff 1 = 0 ∨
            e + (0 : ℝ) + 0 + Q.coeff 1 = 1 := by
          simpa using h
        exact add_three_binary he (Or.inl rfl) (Or.inl rfl) (hQnn 1) h'
    | 2 =>
        have h := hR 2
        rw [coeff_sextic_two] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have h' : d + e * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 0 ∨
            d + e * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 1 := by
          simpa using h
        exact add_three_binary hd (mul_binary he hq1) (Or.inl rfl)
          (hQnn 2) h'
    | 3 =>
        have h := hR 3
        rw [coeff_sextic_three] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have h' : c + d * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 0 ∨
            c + d * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 1 := by
          simpa using h
        exact add_three_binary hc (mul_binary hd hq1) (mul_binary he hq2)
          (hQnn 3) h'
    | 4 =>
        have h := hR 4
        rw [coeff_sextic_four] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have h' : b + c * Q.coeff 1 + d * Q.coeff 2 + e * Q.coeff 3 +
            Q.coeff 4 = 0 ∨
            b + c * Q.coeff 1 + d * Q.coeff 2 + e * Q.coeff 3 +
              Q.coeff 4 = 1 := by
          simpa using h
        exact add_four_binary hb (mul_binary hc hq1) (mul_binary hd hq2)
          (mul_binary he hq3) (hQnn 4) h'
    | 5 =>
        have h := hR 5
        rw [coeff_sextic_five] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have hq4 : Q.coeff 4 = 0 ∨ Q.coeff 4 = 1 := ih 4 (by omega)
        have h' : a + b * Q.coeff 1 + c * Q.coeff 2 + d * Q.coeff 3 +
            e * Q.coeff 4 + Q.coeff 5 = 0 ∨
            a + b * Q.coeff 1 + c * Q.coeff 2 + d * Q.coeff 3 +
              e * Q.coeff 4 + Q.coeff 5 = 1 := by
          simpa using h
        exact add_five_binary ha (mul_binary hb hq1) (mul_binary hc hq2)
          (mul_binary hd hq3) (mul_binary he hq4) (hQnn 5) h'
    | (k + 6) =>
        have hk0 : Q.coeff k = 0 ∨ Q.coeff k = 1 := ih k (by omega)
        have hk1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 :=
          ih (k + 1) (by omega)
        have hk2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 :=
          ih (k + 2) (by omega)
        have hk3 : Q.coeff (k + 3) = 0 ∨ Q.coeff (k + 3) = 1 :=
          ih (k + 3) (by omega)
        have hk4 : Q.coeff (k + 4) = 0 ∨ Q.coeff (k + 4) = 1 :=
          ih (k + 4) (by omega)
        have hk5 : Q.coeff (k + 5) = 0 ∨ Q.coeff (k + 5) = 1 :=
          ih (k + 5) (by omega)
        have h := hR (k + 6)
        rw [coeff_sextic_shift Q a b c d e 1 k] at h
        simp only [one_mul] at h
        exact add_six_binary hk0 (mul_binary ha hk1) (mul_binary hb hk2)
          (mul_binary hc hk3) (mul_binary hd hk4) (mul_binary he hk5)
          (hQnn (k + 6)) h

/-- Low-end diagonal consequences at degree six.  In the normalized situation
the degree-six coefficient of the product is `1`, so all its positive
summands vanish. -/
private lemma sextic_low_zero_products
    (Q : Polynomial ℝ) (a b c d e : ℝ)
    (hQ1 : 0 ≤ Q.coeff 1)
    (hQ2 : 0 ≤ Q.coeff 2) (hQ3 : 0 ≤ Q.coeff 3)
    (hQ4 : 0 ≤ Q.coeff 4) (hQ5 : 0 ≤ Q.coeff 5)
    (hQ6 : 0 ≤ Q.coeff 6)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hq0 : Q.coeff 0 = 1)
    (h6 : ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C 1) * Q).coeff 6 = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff 6 = 1) :
    Q.coeff 6 = 0 ∧ a * Q.coeff 1 = 0 ∧ b * Q.coeff 2 = 0 ∧
      c * Q.coeff 3 = 0 ∧ d * Q.coeff 4 = 0 ∧ e * Q.coeff 5 = 0 := by
  have h := h6
  rw [coeff_sextic_shift Q a b c d e 1 0] at h
  rw [hq0] at h
  simp only [one_mul, zero_add] at h
  have haq1 : 0 ≤ a * Q.coeff 1 := mul_nonneg ha hQ1
  have hbq2 : 0 ≤ b * Q.coeff 2 := mul_nonneg hb hQ2
  have hcq3 : 0 ≤ c * Q.coeff 3 := mul_nonneg hc hQ3
  have hdq4 : 0 ≤ d * Q.coeff 4 := mul_nonneg hd hQ4
  have heq5 : 0 ≤ e * Q.coeff 5 := mul_nonneg he hQ5
  have hsum : (1 : ℝ) + (a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
      d * Q.coeff 4 + e * Q.coeff 5 + Q.coeff 6) = 0 ∨
      (1 : ℝ) + (a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
        d * Q.coeff 4 + e * Q.coeff 5 + Q.coeff 6) = 1 := by
    rcases h with h0 | h1
    · left; linarith
    · right; linarith
  have htot : a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
      d * Q.coeff 4 + e * Q.coeff 5 + Q.coeff 6 = 0 := by
    rcases hsum with h0 | h1 <;> linarith
  have hq6 : Q.coeff 6 = 0 := by linarith
  have h1 : a * Q.coeff 1 = 0 := by linarith
  have h2 : b * Q.coeff 2 = 0 := by linarith
  have h3 : c * Q.coeff 3 = 0 := by linarith
  have h4 : d * Q.coeff 4 = 0 := by linarith
  have h5 : e * Q.coeff 5 = 0 := by linarith
  exact ⟨hq6, h1, h2, h3, h4, h5⟩

/-- Normalized degree-six theorem in the binary-factor case: if the middle
coefficients of the sextic factor are already `0/1`, the cofactor is forced to
be `0/1` as well. -/
theorem binaryMonic_deg_six_of_binary
    (P Q : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 6)
    (hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  set a : ℝ := P.coeff 5
  set b : ℝ := P.coeff 4
  set c : ℝ := P.coeff 3
  set d : ℝ := P.coeff 2
  set e : ℝ := P.coeff 1
  have hPform : P = X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C 1 := by
    rw [eq_sextic_of_monic_natDegree_six P hP hPdeg, hP0]
  have hR' : ∀ i,
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 1 := by
    intro i
    have h := hR i
    rw [hPform] at h
    exact h
  exact sextic_binary_cofactor Q a b c d e
    (by simpa [a] using hP01 5) (by simpa [b] using hP01 4)
    (by simpa [c] using hP01 3) (by simpa [d] using hP01 2)
    (by simpa [e] using hP01 1) hQnn hQ0 hR'

/-- The low-end sextic exception `1 + s X + t X² + X⁶` with `0 < s,t < 1`
cannot occur, even before any monicity or high-end condition on the cofactor
is used.  The degree-six diagonal already kills `q₄, q₅`; the remaining two
possibilities for `q₃` contradict the fourth and third diagonals. -/
theorem no_sextic_exception_low
    (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ0 : Q.coeff 0 = 1) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i,
      ((X ^ 6 + C t * X ^ 2 + C s * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C t * X ^ 2 + C s * X + C 1) * Q).coeff i = 1) : False := by
  have hPform : (X ^ 6 + C t * X ^ 2 + C s * X + C 1 : Polynomial ℝ) =
      X ^ 6 + C (0 : ℝ) * X ^ 5 + C (0 : ℝ) * X ^ 4 +
        C (0 : ℝ) * X ^ 3 + C t * X ^ 2 + C s * X + C 1 := by
    simp
  have h1raw := hR 1
  have h2raw := hR 2
  have h3raw := hR 3
  have h4raw := hR 4
  have h5raw := hR 5
  have h6raw := hR 6
  have h1 : s + Q.coeff 1 = 0 ∨ s + Q.coeff 1 = 1 := by
    rw [hPform] at h1raw
    rw [coeff_sextic_one] at h1raw
    rw [hQ0] at h1raw
    simpa using h1raw
  have h2 : t + s * Q.coeff 1 + Q.coeff 2 = 0 ∨
      t + s * Q.coeff 1 + Q.coeff 2 = 1 := by
    rw [hPform] at h2raw
    rw [coeff_sextic_two] at h2raw
    rw [hQ0] at h2raw
    simpa using h2raw
  have h3 : s * Q.coeff 2 + t * Q.coeff 1 + Q.coeff 3 = 0 ∨
      s * Q.coeff 2 + t * Q.coeff 1 + Q.coeff 3 = 1 := by
    rw [hPform] at h3raw
    rw [coeff_sextic_three] at h3raw
    rw [hQ0] at h3raw
    simpa [add_comm, add_left_comm, add_assoc] using h3raw
  have h4 : t * Q.coeff 2 + s * Q.coeff 3 + Q.coeff 4 = 0 ∨
      t * Q.coeff 2 + s * Q.coeff 3 + Q.coeff 4 = 1 := by
    rw [hPform] at h4raw
    rw [coeff_sextic_four] at h4raw
    rw [hQ0] at h4raw
    simpa [add_comm, add_left_comm, add_assoc] using h4raw
  have h5 : t * Q.coeff 3 + s * Q.coeff 4 + Q.coeff 5 = 0 ∨
      t * Q.coeff 3 + s * Q.coeff 4 + Q.coeff 5 = 1 := by
    rw [hPform] at h5raw
    rw [coeff_sextic_five] at h5raw
    rw [hQ0] at h5raw
    simpa [add_comm, add_left_comm, add_assoc] using h5raw
  have h6 : 1 + t * Q.coeff 4 + s * Q.coeff 5 + Q.coeff 6 = 0 ∨
      1 + t * Q.coeff 4 + s * Q.coeff 5 + Q.coeff 6 = 1 := by
    rw [hPform] at h6raw
    rw [coeff_sextic_shift] at h6raw
    rw [hQ0] at h6raw
    simpa [add_comm, add_left_comm, add_assoc] using h6raw
  have hq4nn : 0 ≤ Q.coeff 4 := hQnn 4
  have hq5nn : 0 ≤ Q.coeff 5 := hQnn 5
  have hq6nn : 0 ≤ Q.coeff 6 := hQnn 6
  have htq4nn : 0 ≤ t * Q.coeff 4 := mul_nonneg ht0.le hq4nn
  have hsq5nn : 0 ≤ s * Q.coeff 5 := mul_nonneg hs0.le hq5nn
  have htot : t * Q.coeff 4 + s * Q.coeff 5 + Q.coeff 6 = 0 := by
    rcases h6 with h0 | h1 <;> linarith
  have htq4 : t * Q.coeff 4 = 0 := by linarith
  have hsq5 : s * Q.coeff 5 = 0 := by linarith
  have hq4 : Q.coeff 4 = 0 := (mul_eq_zero.mp htq4).resolve_left (ne_of_gt ht0)
  have hq5 : Q.coeff 5 = 0 := (mul_eq_zero.mp hsq5).resolve_left (ne_of_gt hs0)
  have hq1nn : 0 ≤ Q.coeff 1 := hQnn 1
  have hq1eq : Q.coeff 1 = 1 - s := by
    rcases h1 with h | h
    · exfalso; linarith
    · linarith
  have hq1pos : 0 < Q.coeff 1 := by linarith
  have hq1lt : Q.coeff 1 < 1 := by linarith
  have hq2eq : Q.coeff 2 = 1 - t - s * Q.coeff 1 := by
    rcases h2 with h | h
    · exfalso
      have hsq1nn : 0 ≤ s * Q.coeff 1 := mul_nonneg hs0.le hq1nn
      linarith [hQnn 2]
    · linarith
  have hq2nn : 0 ≤ Q.coeff 2 := hQnn 2
  have hq2lt1 : Q.coeff 2 < 1 := by
    have hsq1pos : 0 < s * Q.coeff 1 := mul_pos hs0 hq1pos
    linarith
  have h5' : t * Q.coeff 3 = 0 ∨ t * Q.coeff 3 = 1 := by
    simpa [hq4, hq5] using h5
  rcases h5' with htq3zero | htq3one
  · have hq3 : Q.coeff 3 = 0 :=
      (mul_eq_zero.mp htq3zero).resolve_left (ne_of_gt ht0)
    have h4' : t * Q.coeff 2 = 0 ∨ t * Q.coeff 2 = 1 := by
      simpa [hq4, hq3] using h4
    have hq2 : Q.coeff 2 = 0 := by
      rcases h4' with h0 | h1
      · exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt ht0)
      · have hgt : 1 < Q.coeff 2 := by nlinarith
        linarith
    have h3' : t * Q.coeff 1 = 0 ∨ t * Q.coeff 1 = 1 := by
      simpa [hq2, hq3] using h3
    have htq1pos : 0 < t * Q.coeff 1 := mul_pos ht0 hq1pos
    have htq1lt : t * Q.coeff 1 < 1 := by
      have := mul_lt_mul_of_pos_left hq1lt ht0
      linarith
    rcases h3' with h0 | h1 <;> linarith
  · have hq3gt : 1 < Q.coeff 3 := by
      have hmul : Q.coeff 3 * t = 1 := by linarith
      nlinarith [hQnn 3, ht0, ht1]
    have h3ge : 1 ≤ Q.coeff 3 := le_of_lt hq3gt
    have h3t : 0 < t * Q.coeff 1 := mul_pos ht0 hq1pos
    have hs2nn : 0 ≤ s * Q.coeff 2 := mul_nonneg hs0.le (hQnn 2)
    rcases h3 with h0 | h1 <;> linarith

/-- Reciprocal form of `no_low_sextic_exception`: the high-end sextic
exception `X⁶ + s X⁵ + t X⁴ + 1` is also impossible for a monic nonnegative
cofactor. -/
theorem no_sextic_exception_high
    (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ : Q.Monic) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i,
      ((X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1) * Q).coeff i = 1) : False := by
  let P2 : Polynomial ℝ := X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1
  let Qr : Polynomial ℝ := Q.reverse
  have hP2rev : P2.reverse = X ^ 6 + C t * X ^ 2 + C s * X + C 1 := by
    dsimp [P2]
    ext n
    rw [Polynomial.coeff_reverse]
    have hdeg : (X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1 : Polynomial ℝ).natDegree = 6 := by
      compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 6
    · rw [Polynomial.revAt_le hn]
      interval_cases n <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_one]
    · have hgt : 6 < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 6 + C t * X ^ 2 + C s * X + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : (X ^ 6 + C t * X ^ 2 + C s * X + C 1 : Polynomial ℝ).natDegree = 6 := by
          compute_degree!
        omega
      rw [h1, h2]
  have hQr0 : Qr.coeff 0 = 1 := by
    dsimp [Qr]
    rw [Polynomial.coeff_zero_reverse]
    exact hQ.leadingCoeff
  have hQrnn : ∀ i, 0 ≤ Qr.coeff i := by
    intro i
    dsimp [Qr]
    rw [Polynomial.coeff_reverse]
    by_cases h : i ≤ Q.natDegree
    · rw [Polynomial.revAt_le h]
      exact hQnn _
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      exact hQnn _
  have hrevprod : (X ^ 6 + C t * X ^ 2 + C s * X + C 1) * Qr = (P2 * Q).reverse := by
    simp [Qr, hP2rev]
  apply no_sextic_exception_low s t hs0 hs1 ht0 ht1 Qr hQr0 hQrnn
  intro i
  rw [hrevprod, Polynomial.coeff_reverse]
  exact hR (Polynomial.revAt (P2 * Q).natDegree i)

/-- All five middle coefficients of a normalized monic sextic are at most one
as soon as the first five product coefficients are binary. -/
theorem sextic_middle_coeff_bounds
    (Q : Polynomial ℝ) (a b c d e : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i,
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 1) :
    a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 := by
  have h1 := hR 1
  rw [coeff_sextic_one] at h1
  rw [hq0] at h1
  simp only [mul_one, one_mul] at h1
  have he1 : e ≤ 1 := by rcases h1 with h | h <;> linarith [hQnn 1]
  have h2 := hR 2
  rw [coeff_sextic_two] at h2
  rw [hq0] at h2
  simp only [mul_one, one_mul] at h2
  have hd1 : d ≤ 1 := by
    have heq1nn := mul_nonneg he (hQnn 1)
    rcases h2 with h | h <;> linarith [heq1nn, hQnn 2]
  have h3 := hR 3
  rw [coeff_sextic_three] at h3
  rw [hq0] at h3
  simp only [mul_one, one_mul] at h3
  have hc1 : c ≤ 1 := by
    have hdq1nn := mul_nonneg hd (hQnn 1)
    have heq2nn := mul_nonneg he (hQnn 2)
    rcases h3 with h | h <;> linarith [hdq1nn, heq2nn, hQnn 3]
  have h4 := hR 4
  rw [coeff_sextic_four] at h4
  rw [hq0] at h4
  simp only [mul_one, one_mul] at h4
  have hb1 : b ≤ 1 := by
    have hcq1nn := mul_nonneg hc (hQnn 1)
    have hdq2nn := mul_nonneg hd (hQnn 2)
    have heq3nn := mul_nonneg he (hQnn 3)
    rcases h4 with h | h <;> linarith [hcq1nn, hdq2nn, heq3nn, hQnn 4]
  have h5 := hR 5
  rw [coeff_sextic_five] at h5
  rw [hq0] at h5
  simp only [mul_one, one_mul] at h5
  have ha1 : a ≤ 1 := by
    have hbq1nn := mul_nonneg hb (hQnn 1)
    have hcq2nn := mul_nonneg hc (hQnn 2)
    have hdq3nn := mul_nonneg hd (hQnn 3)
    have heq4nn := mul_nonneg he (hQnn 4)
    rcases h5 with h | h <;> linarith [hbq1nn, hcq2nn, hdq3nn, heq4nn, hQnn 5]
  exact ⟨ha1, hb1, hc1, hd1, he1⟩

/-- Normalized degree-six theorem for the three classes that are currently
fully handled: binary sextics, the low-end shape `1 + sX + tX² + X⁶`, and its
reciprocal `X⁶ + sX⁵ + tX⁴ + 1`.  The last two classes are contradictory, so
this is a reduction theorem; arbitrary nonbinary sextics remain open here. -/
theorem binaryMonic_deg_six_handled_classes
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 6)
    (_hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hclass : (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∨
      (∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        P = X ^ 6 + C t * X ^ 2 + C s * X + C 1) ∨
      (∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        P = X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1)) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  rcases hclass with hP01 | hLow | hHigh
  · exact ⟨hP01, binaryMonic_deg_six_of_binary P Q hP hPdeg hP01 hQnn hP0 hQ0 hR⟩
  · rcases hLow with ⟨s, t, hs0, hs1, ht0, ht1, hPshape⟩
    exfalso
    apply no_sextic_exception_low s t hs0 hs1 ht0 ht1 Q hQ0 hQnn
    intro i
    have h := hR i
    rw [hPshape] at h
    exact h
  · rcases hHigh with ⟨s, t, hs0, hs1, ht0, ht1, hPshape⟩
    exfalso
    apply no_sextic_exception_high s t hs0 hs1 ht0 ht1 Q hQ hQnn
    intro i
    have h := hR i
    rw [hPshape] at h
    exact h

end PaperScanDeg6
