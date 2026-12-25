import Mathlib

/-!
# Two-by-two determinant identities for `FB04`

`FB04` bounds the determinant `A₁ B₂ - A₂ B₁` of the hit/non-hit table in two
layers (`q` prime versus `q` rough composite).  Dividing each layer by its
size turns the determinant into the product of the two layer sizes times the
difference of the two hit rates.  We record this exact identity and its
immediate consequences.
-/

namespace Fb04

theorem det_eq_rate_diff (A1 B1 A2 B2 : ℝ)
    (h1 : A1 + B1 ≠ 0) (h2 : A2 + B2 ≠ 0) :
    A1 * B2 - A2 * B1 =
      (A1 + B1) * (A2 + B2) * (A1 / (A1 + B1) - A2 / (A2 + B2)) := by
  field_simp [h1, h2]
  ring

theorem det_eq_zero_iff_rate_eq (A1 B1 A2 B2 : ℝ)
    (h1 : A1 + B1 ≠ 0) (h2 : A2 + B2 ≠ 0) :
    A1 * B2 - A2 * B1 = 0 ↔ A1 / (A1 + B1) = A2 / (A2 + B2) := by
  rw [det_eq_rate_diff A1 B1 A2 B2 h1 h2]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · rcases mul_eq_zero.mp h0 with h00 | h00
      · exact False.elim (h1 h00)
      · exact False.elim (h2 h00)
    · exact sub_eq_zero.mp h0
  · intro h
    rw [h, sub_self, mul_zero]

theorem abs_det_eq (A1 B1 A2 B2 : ℝ)
    (h1 : A1 + B1 ≠ 0) (h2 : A2 + B2 ≠ 0) :
    |A1 * B2 - A2 * B1| =
      |(A1 + B1) * (A2 + B2)| *
        |A1 / (A1 + B1) - A2 / (A2 + B2)| := by
  rw [det_eq_rate_diff A1 B1 A2 B2 h1 h2, abs_mul]

theorem abs_det_le_of_rate_close (A1 B1 A2 B2 δ : ℝ)
    (h1 : A1 + B1 ≠ 0) (h2 : A2 + B2 ≠ 0)
    (hclose : |A1 / (A1 + B1) - A2 / (A2 + B2)| ≤ δ) :
    |A1 * B2 - A2 * B1| ≤ |(A1 + B1) * (A2 + B2)| * δ := by
  rw [abs_det_eq A1 B1 A2 B2 h1 h2]
  exact mul_le_mul_of_nonneg_left hclose (abs_nonneg _)

/-- Positive layer sizes give the rate-difference identity directly. -/
theorem abs_det_eq_of_pos (A1 B1 A2 B2 : ℝ)
    (h1 : 0 < A1 + B1) (h2 : 0 < A2 + B2) :
    |A1 * B2 - A2 * B1| =
      (A1 + B1) * (A2 + B2) *
        |A1 / (A1 + B1) - A2 / (A2 + B2)| := by
  rw [abs_det_eq A1 B1 A2 B2 (ne_of_gt h1) (ne_of_gt h2)]
  rw [abs_of_pos (mul_pos h1 h2)]

end Fb04
