import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace DeltaDecomp

open Polynomial

/-- The δ-difference `P(y + d) - P(y)` as a polynomial in `y`. -/
noncomputable def Q (P : Polynomial ℤ) (d : ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C d) - P

/-- Pointwise evaluation of the δ-difference. -/
theorem Q_eval (P : Polynomial ℤ) (d y : ℤ) :
    (Q P d).eval y = P.eval (y + d) - P.eval y := by
  simp [Q]

/-- For a nonconstant `P` and nonzero shift `d`, taking the δ-difference lowers
the degree by at least one. -/
theorem Q_natDegree_le (P : Polynomial ℤ) (d : ℤ)
    (hP : 1 ≤ P.natDegree) (_hd : d ≠ 0) :
    (Q P d).natDegree ≤ P.natDegree - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  let S : Polynomial ℤ := Polynomial.X + Polynomial.C d
  have hSdeg : S.natDegree = 1 := Polynomial.natDegree_X_add_C d
  have hcomp_deg : (P.comp S).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hSdeg, mul_one]
  by_cases hmn : m = P.natDegree
  · subst m
    have hS_nonzero_deg : S.natDegree ≠ 0 := by
      rw [hSdeg]
      exact one_ne_zero
    have hlc : S.leadingCoeff = 1 := Polynomial.leadingCoeff_X_add_C d
    have hcoeff : (P.comp S).coeff P.natDegree = P.coeff P.natDegree := by
      have hc := Polynomial.coeff_comp_degree_mul_degree (p := P) (q := S)
        hS_nonzero_deg
      rw [hSdeg, mul_one, hlc, one_pow, mul_one] at hc
      rw [hc, ← Polynomial.coeff_natDegree]
    rw [Q, Polynomial.coeff_sub, hcoeff, sub_self]
  · have hgt : P.natDegree < m := by omega
    have hPcoeff : P.coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    have hcomp_coeff : (P.comp S).coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Q, Polynomial.coeff_sub, hcomp_coeff, hPcoeff, sub_zero]

/-- In particular, the δ-difference of a cubic polynomial has degree at most `2`. -/
theorem Q_natDegree_le_two (P : Polynomial ℤ) (d : ℤ)
    (hP : P.natDegree = 3) (hd : d ≠ 0) :
    (Q P d).natDegree ≤ 2 := by
  have h := Q_natDegree_le P d (by omega) hd
  omega

/-- Telescoping the δ-decomposition over three coordinates. -/
theorem sum_Q_eval (P : Polynomial ℤ) (x y : Fin 3 → ℤ) :
    (∑ i : Fin 3, (Q P (x i - y i)).eval (y i)) =
      (∑ i : Fin 3, P.eval (x i)) - (∑ i : Fin 3, P.eval (y i)) := by
  have h : ∀ i : Fin 3,
      (Q P (x i - y i)).eval (y i) = P.eval (x i) - P.eval (y i) := by
    intro i
    rw [Q_eval]
    have hxy : y i + (x i - y i) = x i := by ring
    rw [hxy]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib]

/-- Consequently, equal values of `P` on the two triples make the three
δ-differences sum to zero. -/
theorem sum_Q_eval_eq_zero (P : Polynomial ℤ) (x y : Fin 3 → ℤ)
    (h : (∑ i : Fin 3, P.eval (x i)) = ∑ i : Fin 3, P.eval (y i)) :
    ∑ i : Fin 3, (Q P (x i - y i)).eval (y i) = 0 := by
  rw [sum_Q_eval, h, sub_self]

/-- The three-term zero relation is equivalent to its two-term form. -/
theorem sum_Q_eval_three_eq_zero_iff (P : Polynomial ℤ) (y δ : Fin 3 → ℤ)
    (_hP : P.natDegree = 3) :
    (∑ i : Fin 3, (Q P (δ i)).eval (y i) = 0) ↔
      (Q P (δ 1)).eval (y 1) + (Q P (δ 2)).eval (y 2) =
        -((Q P (δ 0)).eval (y 0)) := by
  rw [Fin.sum_univ_three]
  constructor <;> intro h <;> omega

/-- The same two-term reduction written using `δᵢ = xᵢ - yᵢ`. -/
theorem sum_Q_eval_three_eq_zero_iff_sub (P : Polynomial ℤ) (x y : Fin 3 → ℤ)
    (_hP : P.natDegree = 3) :
    (∑ i : Fin 3, (Q P (x i - y i)).eval (y i) = 0) ↔
      (Q P (x 1 - y 1)).eval (y 1) + (Q P (x 2 - y 2)).eval (y 2) =
        -((Q P (x 0 - y 0)).eval (y 0)) := by
  rw [Fin.sum_univ_three]
  constructor <;> intro h <;> omega

/-- With `xᵢ = yᵢ + δᵢ`, the condition on the triple `(xᵢ)` reduces to the
two-term relation on `(δᵢ)`. -/
theorem sum_Q_eval_three_eq_zero_iff_add (P : Polynomial ℤ) (y δ : Fin 3 → ℤ)
    (_hP : P.natDegree = 3) :
    (∑ i : Fin 3, (Q P ((y i + δ i) - y i)).eval (y i) = 0) ↔
      (Q P (δ 1)).eval (y 1) + (Q P (δ 2)).eval (y 2) =
        -((Q P (δ 0)).eval (y 0)) := by
  have hsub : ∀ i : Fin 3, (y i + δ i) - y i = δ i := fun i => by ring
  simp only [hsub, Fin.sum_univ_three]
  constructor <;> intro h <;> omega

/-- Explicitly choosing the third shift to be `δ₃ = -(δ₁ + δ₂)` gives the
remaining two-variable relation for the collision counting. -/
theorem cubic_delta_relation (P : Polynomial ℤ) (_hP : P.natDegree = 3)
    (δ₁ δ₂ : ℤ) (y₁ y₂ y₃ : ℤ) :
    (Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
        (Q P (-(δ₁ + δ₂))).eval y₃ = 0 ↔
      (Q P δ₂).eval y₂ + (Q P (-(δ₁ + δ₂))).eval y₃ =
        -((Q P δ₁).eval y₁) := by
  constructor <;> intro h <;> omega

/-- The inhomogeneous version of the reduced relation, with right-hand side `c`. -/
theorem cubic_delta_relation_eq (P : Polynomial ℤ) (_hP : P.natDegree = 3)
    (δ₁ δ₂ c : ℤ) (y₁ y₂ y₃ : ℤ) :
    (Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
        (Q P (-(δ₁ + δ₂))).eval y₃ = c ↔
      (Q P δ₂).eval y₂ + (Q P (-(δ₁ + δ₂))).eval y₃ =
        c - (Q P δ₁).eval y₁ := by
  constructor <;> intro h <;> omega

/-- Version taking the three shifts as separate integers with `δ₃ = -(δ₁ + δ₂)`
expressed as `δ₁ + δ₂ + δ₃ = 0`. -/
theorem cubic_delta_relation_of_sum_eq_zero (P : Polynomial ℤ)
    (_hP : P.natDegree = 3) (δ₁ δ₂ δ₃ : ℤ) (_hδ : δ₁ + δ₂ + δ₃ = 0)
    (y₁ y₂ y₃ : ℤ) :
    (Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ + (Q P δ₃).eval y₃ = 0 ↔
      (Q P δ₂).eval y₂ + (Q P δ₃).eval y₃ = -((Q P δ₁).eval y₁) := by
  constructor <;> intro h <;> omega

end DeltaDecomp
