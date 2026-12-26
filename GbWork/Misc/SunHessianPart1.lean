import Mathlib

/-!
Scout artifact for `L-sun-twenty-four-hessian-inflection-and-common-content`.

This proves only the first (elementary, self-contained) conjunct of the frozen
target: nonvanishing of the dual Hessian quartic on nonzero integer pairs and
on its image `(12 h1 - h2, h2)`. It does not prove the analytic conjuncts 2--4.
-/

namespace SunHessianScout

/-- The dual Hessian quartic. -/
def Q (h1 h2 : ℤ) : ℤ :=
  h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4

lemma not_isSquare_1298_rat : ¬ IsSquare (1298 : ℚ) := by
  norm_num [Rat.isSquare_iff]

lemma no_int_sq (A B : ℤ) (hB : B ≠ 0) : A ^ 2 ≠ 1298 * B ^ 2 := by
  intro h
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hq : ((A : ℚ) / (B : ℚ)) ^ 2 = (1298 : ℚ) := by
    have hcast : (A : ℚ) ^ 2 = 1298 * (B : ℚ) ^ 2 := by exact_mod_cast h
    rw [div_pow, hcast]
    field_simp
  exact not_isSquare_1298_rat ⟨(A : ℚ) / (B : ℚ), by simpa [sq] using hq.symm⟩

lemma Q_ne_zero (h1 h2 : ℤ) (h : h1 ≠ 0 ∨ h2 ≠ 0) : Q h1 h2 ≠ 0 := by
  intro hQ
  have hQ' : h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 = 0 := hQ
  by_cases h2zero : h2 = 0
  · subst h2
    have hh : h1 ^ 4 = 0 := by simpa [Q] using hQ'
    have h1zero : h1 = 0 := (pow_eq_zero_iff (n := 4) (by norm_num)).1 hh
    rcases h with h1nz | h2nz
    · exact h1nz h1zero
    · exact h2nz rfl
  · have hB : (62304 * h2 ^ 2 : ℤ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h2zero)
    have hsq : (2 * h1 ^ 2 - 2244674 * h2 ^ 2) ^ 2 = 1298 * (62304 * h2 ^ 2) ^ 2 := by
      calc
        (2 * h1 ^ 2 - 2244674 * h2 ^ 2) ^ 2
            = 4 * (h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4)
                + (2244674 ^ 2 - 4 * 577) * h2 ^ 4 := by ring
        _ = 4 * 0 + (2244674 ^ 2 - 4 * 577) * h2 ^ 4 := by rw [hQ']
        _ = 1298 * (62304 * h2 ^ 2) ^ 2 := by
          rw [show (2244674 : ℤ) ^ 2 - 4 * 577 = 1298 * 62304 ^ 2 by norm_num]
          ring
    exact no_int_sq (2 * h1 ^ 2 - 2244674 * h2 ^ 2) (62304 * h2 ^ 2) hB hsq

lemma Q_image_ne_zero (h1 h2 : ℤ) (h : h1 ≠ 0 ∨ h2 ≠ 0) :
    Q (12 * h1 - h2) h2 ≠ 0 := by
  apply Q_ne_zero
  by_cases h2zero : h2 = 0
  · subst h2
    left
    intro hx
    have h12 : (12 : ℤ) * h1 = 0 := by linarith
    have h1zero : h1 = 0 := by
      rcases mul_eq_zero.mp h12 with h | h
      · norm_num at h
      · exact h
    rcases h with h1nz | h2nz
    · exact h1nz h1zero
    · exact h2nz rfl
  · right
    exact h2zero

/-- The exact first conjunct of the frozen target. -/
theorem hessian_part1 :
    ∀ h1 h2 : ℤ, (h1 ≠ 0 ∨ h2 ≠ 0) →
      h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 ≠ 0 ∧
      (12 * h1 - h2) ^ 4 - 2244674 * (12 * h1 - h2) ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 ≠ 0 := by
  intro h1 h2 h
  exact ⟨Q_ne_zero h1 h2 h, Q_image_ne_zero h1 h2 h⟩

end SunHessianScout
