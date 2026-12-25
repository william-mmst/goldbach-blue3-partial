import Mathlib

open Polynomial

/-!
# Degree-seven end-diagonal classification

For a normalized monic septic `P = X^7 + u6 X^6 + ... + u1 X + 1` with a
nonnegative cofactor `Q` whose product `P * Q` is `0/1`-valued, the low-end and
top-end diagonals force the following dichotomy: either all `u_i` are `0/1`,
or `(u1,...,u6)` has one of the eight shapes

`0*0000, 00*000, 000*00, 0000*0, 0*0*00, 00*0*0, 010*00, 00*010`.

The proof is a hand case analysis; no computation or search certificate is used.
The file is standalone (only imports Mathlib).
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace PaperScanDeg7Class

/-- The data of the low-end and top-end diagonal equations. -/
structure EndDiag where
  u1 : ℝ
  u2 : ℝ
  u3 : ℝ
  u4 : ℝ
  u5 : ℝ
  u6 : ℝ
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ
  q4 : ℝ
  q5 : ℝ
  q6 : ℝ
  w1 : ℝ
  w2 : ℝ
  w3 : ℝ
  w4 : ℝ
  w5 : ℝ
  w6 : ℝ
  hu1 : 0 ≤ u1
  hu2 : 0 ≤ u2
  hu3 : 0 ≤ u3
  hu4 : 0 ≤ u4
  hu5 : 0 ≤ u5
  hu6 : 0 ≤ u6
  hq1 : 0 ≤ q1
  hq2 : 0 ≤ q2
  hq3 : 0 ≤ q3
  hq4 : 0 ≤ q4
  hq5 : 0 ≤ q5
  hq6 : 0 ≤ q6
  hw1 : 0 ≤ w1
  hw2 : 0 ≤ w2
  hw3 : 0 ≤ w3
  hw4 : 0 ≤ w4
  hw5 : 0 ≤ w5
  hw6 : 0 ≤ w6
  hL1 : u1 + q1 = 0 ∨ u1 + q1 = 1
  hL2 : u2 + u1 * q1 + q2 = 0 ∨ u2 + u1 * q1 + q2 = 1
  hL3 : u3 + u1 * q2 + u2 * q1 + q3 = 0 ∨ u3 + u1 * q2 + u2 * q1 + q3 = 1
  hL4 : u4 + u1 * q3 + u2 * q2 + u3 * q1 + q4 = 0 ∨
    u4 + u1 * q3 + u2 * q2 + u3 * q1 + q4 = 1
  hL5 : u5 + u1 * q4 + u2 * q3 + u3 * q2 + u4 * q1 + q5 = 0 ∨
    u5 + u1 * q4 + u2 * q3 + u3 * q2 + u4 * q1 + q5 = 1
  hL6 : u6 + u1 * q5 + u2 * q4 + u3 * q3 + u4 * q2 + u5 * q1 + q6 = 0 ∨
    u6 + u1 * q5 + u2 * q4 + u3 * q3 + u4 * q2 + u5 * q1 + q6 = 1
  hT1 : u6 + w1 = 0 ∨ u6 + w1 = 1
  hT2 : u5 + u6 * w1 + w2 = 0 ∨ u5 + u6 * w1 + w2 = 1
  hT3 : u4 + u6 * w2 + u5 * w1 + w3 = 0 ∨ u4 + u6 * w2 + u5 * w1 + w3 = 1
  hT4 : u3 + u6 * w3 + u5 * w2 + u4 * w1 + w4 = 0 ∨
    u3 + u6 * w3 + u5 * w2 + u4 * w1 + w4 = 1
  hT5 : u2 + u6 * w4 + u5 * w3 + u4 * w2 + u3 * w1 + w5 = 0 ∨
    u2 + u6 * w4 + u5 * w3 + u4 * w2 + u3 * w1 + w5 = 1
  hT6 : u1 + u6 * w5 + u5 * w4 + u4 * w3 + u3 * w2 + u2 * w1 + w6 = 0 ∨
    u1 + u6 * w5 + u5 * w4 + u4 * w3 + u3 * w2 + u2 * w1 + w6 = 1
  hZL1 : u1 * q6 = 0
  hZL2 : u2 * q5 = 0
  hZL3 : u3 * q4 = 0
  hZL4 : u4 * q3 = 0
  hZL5 : u5 * q2 = 0
  hZL6 : u6 * q1 = 0
  hZT1 : u1 * w1 = 0
  hZT2 : u2 * w2 = 0
  hZT3 : u3 * w3 = 0
  hZT4 : u4 * w4 = 0
  hZT5 : u5 * w5 = 0
  hZT6 : u6 * w6 = 0

/-- Reversal symmetry of the end-diagonal data: reverse the polynomial and
exchange the low-end and top-end coefficient sequences. -/
def rev (D : EndDiag) : EndDiag where
  u1 := D.u6
  u2 := D.u5
  u3 := D.u4
  u4 := D.u3
  u5 := D.u2
  u6 := D.u1
  q1 := D.w1
  q2 := D.w2
  q3 := D.w3
  q4 := D.w4
  q5 := D.w5
  q6 := D.w6
  w1 := D.q1
  w2 := D.q2
  w3 := D.q3
  w4 := D.q4
  w5 := D.q5
  w6 := D.q6
  hu1 := D.hu6
  hu2 := D.hu5
  hu3 := D.hu4
  hu4 := D.hu3
  hu5 := D.hu2
  hu6 := D.hu1
  hq1 := D.hw1
  hq2 := D.hw2
  hq3 := D.hw3
  hq4 := D.hw4
  hq5 := D.hw5
  hq6 := D.hw6
  hw1 := D.hq1
  hw2 := D.hq2
  hw3 := D.hq3
  hw4 := D.hq4
  hw5 := D.hq5
  hw6 := D.hq6
  hL1 := D.hT1
  hL2 := D.hT2
  hL3 := D.hT3
  hL4 := D.hT4
  hL5 := D.hT5
  hL6 := D.hT6
  hT1 := D.hL1
  hT2 := D.hL2
  hT3 := D.hL3
  hT4 := D.hL4
  hT5 := D.hL5
  hT6 := D.hL6
  hZL1 := D.hZT6
  hZL2 := D.hZT5
  hZL3 := D.hZT4
  hZL4 := D.hZT3
  hZL5 := D.hZT2
  hZL6 := D.hZT1
  hZT1 := D.hZL6
  hZT2 := D.hZL5
  hZT3 := D.hZL4
  hZT4 := D.hZL3
  hZT5 := D.hZL2
  hZT6 := D.hZL1

@[simp] lemma rev_rev (D : EndDiag) : rev (rev D) = D := by
  cases D; rfl

/-- All six middle coefficients are binary. -/
def AllBin (D : EndDiag) : Prop :=
  (D.u1 = 0 ∨ D.u1 = 1) ∧ (D.u2 = 0 ∨ D.u2 = 1) ∧ (D.u3 = 0 ∨ D.u3 = 1) ∧
    (D.u4 = 0 ∨ D.u4 = 1) ∧ (D.u5 = 0 ∨ D.u5 = 1) ∧ (D.u6 = 0 ∨ D.u6 = 1)

lemma allBin_rev (D : EndDiag) : AllBin (rev D) ↔ AllBin D := by
  unfold AllBin rev
  constructor <;> intro h
  · exact ⟨h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.1, h.1⟩
  · exact ⟨h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.1, h.1⟩

/-! ### Elementary arithmetic helpers -/

private lemma eq_one_of_bin_pos {x : ℝ} (h : x = 0 ∨ x = 1) (h0 : 0 < x) : x = 1 := by
  rcases h with h | h <;> linarith

private lemma eq_zero_of_bin_lt_one {x : ℝ} (h : x = 0 ∨ x = 1) (h1 : x < 1) : x = 0 := by
  rcases h with h | h <;> linarith

private lemma not_bin_of_pos_lt_one {x : ℝ} (h : x = 0 ∨ x = 1) (h0 : 0 < x) (h1 : x < 1) :
    False := by
  rcases h with h | h <;> linarith

private lemma eq_zero_of_mul_pos_left {a b : ℝ} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact h

private lemma eq_zero_of_mul_pos_right {a b : ℝ} (hb : 0 < b) (h : a * b = 0) : a = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · linarith

private lemma false_of_bin_mul {x y : ℝ} (h : x * y = 0 ∨ x * y = 1) (hx0 : 0 < x)
    (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y ≤ 1) : False := by
  rcases h with h | h
  · have := mul_pos hx0 hy0; linarith
  · nlinarith [mul_lt_mul_of_pos_right hx1 hy0, mul_pos hx0 hy0]

private lemma bin_of_add_bin {x y : ℝ} (hx : 0 ≤ x) (hy : y = 0 ∨ y = 1)
    (h : x + y = 0 ∨ x + y = 1) : x = 0 ∨ x = 1 := by
  rcases hy with rfl | rfl
  · rwa [add_zero] at h
  · rcases h with h | h
    · exfalso; linarith
    · left; linarith

/-- Bounds `q_i ≤ 1` and `w_i ≤ 1` derived from the binary diagonal equations. -/
private lemma q_le_one (D : EndDiag) :
    D.q1 ≤ 1 ∧ D.q2 ≤ 1 ∧ D.q3 ≤ 1 ∧ D.q4 ≤ 1 ∧ D.q5 ≤ 1 ∧ D.q6 ≤ 1 := by
  have h1 : D.q1 ≤ 1 := by
    rcases D.hL1 with h | h <;> linarith [D.hu1]
  have h2 : D.q2 ≤ 1 := by
    rcases D.hL2 with h | h <;> nlinarith [D.hu2, D.hu1, D.hq1]
  have h3 : D.q3 ≤ 1 := by
    rcases D.hL3 with h | h <;> nlinarith [D.hu3, D.hu1, D.hq2, D.hu2, D.hq1]
  have h4 : D.q4 ≤ 1 := by
    rcases D.hL4 with h | h <;> nlinarith [D.hu4, D.hu1, D.hq3, D.hu2, D.hq2, D.hu3, D.hq1]
  have h5 : D.q5 ≤ 1 := by
    rcases D.hL5 with h | h <;>
      nlinarith [D.hu5, D.hu1, D.hq4, D.hu2, D.hq3, D.hu3, D.hq2, D.hu4, D.hq1]
  have h6 : D.q6 ≤ 1 := by
    rcases D.hL6 with h | h <;>
      nlinarith [D.hu6, D.hu1, D.hq5, D.hu2, D.hq4, D.hu3, D.hq3, D.hu4, D.hq2, D.hu5, D.hq1]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Bounds `w_i ≤ 1` derived from the binary top diagonal equations. -/
private lemma w_le_one (D : EndDiag) :
    D.w1 ≤ 1 ∧ D.w2 ≤ 1 ∧ D.w3 ≤ 1 ∧ D.w4 ≤ 1 ∧ D.w5 ≤ 1 ∧ D.w6 ≤ 1 := by
  have h1 : D.w1 ≤ 1 := by
    rcases D.hT1 with h | h <;> linarith [D.hu6]
  have h2 : D.w2 ≤ 1 := by
    rcases D.hT2 with h | h <;> nlinarith [D.hu5, D.hu6, D.hw1]
  have h3 : D.w3 ≤ 1 := by
    rcases D.hT3 with h | h <;> nlinarith [D.hu4, D.hu6, D.hw2, D.hu5, D.hw1]
  have h4 : D.w4 ≤ 1 := by
    rcases D.hT4 with h | h <;>
      nlinarith [D.hu3, D.hu6, D.hw3, D.hu5, D.hw2, D.hu4, D.hw1]
  have h5 : D.w5 ≤ 1 := by
    rcases D.hT5 with h | h <;>
      nlinarith [D.hu2, D.hu6, D.hw4, D.hu5, D.hw3, D.hu4, D.hw2, D.hu3, D.hw1]
  have h6 : D.w6 ≤ 1 := by
    rcases D.hT6 with h | h <;>
      nlinarith [D.hu1, D.hu6, D.hw5, D.hu5, D.hw4, D.hu4, D.hw3, D.hu3, D.hw2, D.hu2, D.hw1]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Bounds `u_i ≤ 1` derived from the binary low diagonal equations. -/
private lemma u_le_one (D : EndDiag) :
    D.u1 ≤ 1 ∧ D.u2 ≤ 1 ∧ D.u3 ≤ 1 ∧ D.u4 ≤ 1 ∧ D.u5 ≤ 1 ∧ D.u6 ≤ 1 := by
  have h1 : D.u1 ≤ 1 := by
    rcases D.hL1 with h | h <;> linarith [D.hq1]
  have h2 : D.u2 ≤ 1 := by
    rcases D.hL2 with h | h <;> nlinarith [D.hu1, D.hq1, D.hq2]
  have h3 : D.u3 ≤ 1 := by
    rcases D.hL3 with h | h <;> nlinarith [D.hu1, D.hq2, D.hu2, D.hq1, D.hq3]
  have h4 : D.u4 ≤ 1 := by
    rcases D.hL4 with h | h <;> nlinarith [D.hu1, D.hq3, D.hu2, D.hq2, D.hu3, D.hq1, D.hq4]
  have h5 : D.u5 ≤ 1 := by
    rcases D.hL5 with h | h <;>
      nlinarith [D.hu1, D.hq4, D.hu2, D.hq3, D.hu3, D.hq2, D.hu4, D.hq1, D.hq5]
  have h6 : D.u6 ≤ 1 := by
    rcases D.hL6 with h | h <;>
      nlinarith [D.hu1, D.hq5, D.hu2, D.hq4, D.hu3, D.hq3, D.hu4, D.hq2, D.hu5, D.hq1, D.hq6]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### The cross-pair `{2,5}` -/

/-- If `u1 = u6 = 0` and both `u2` and `u5` are positive, then all `u_i` are
binary. -/
lemma allBin_of_u2u5_pos (D : EndDiag) (hu1 : D.u1 = 0) (hu6 : D.u6 = 0)
    (h2 : 0 < D.u2) (h5 : 0 < D.u5) : AllBin D := by
  have hw2 : D.w2 = 0 := eq_zero_of_mul_pos_left h2 D.hZT2
  have hq2 : D.q2 = 0 := eq_zero_of_mul_pos_left h5 D.hZL5
  have hq5 : D.q5 = 0 := eq_zero_of_mul_pos_left h2 D.hZL2
  have hw5 : D.w5 = 0 := eq_zero_of_mul_pos_left h5 D.hZT5
  have hu5 : D.u5 = 1 := by
    have h := D.hT2
    simp only [hu6, hw2, zero_mul, zero_add, add_zero] at h
    exact eq_one_of_bin_pos h h5
  have hu2 : D.u2 = 1 := by
    have h := D.hL2
    simp only [hu1, hq2, zero_mul, zero_add, add_zero] at h
    exact eq_one_of_bin_pos h h2
  have hq1b : D.q1 = 0 ∨ D.q1 = 1 := by
    have h := D.hL1
    simpa [hu1] using h
  have hw1b : D.w1 = 0 ∨ D.w1 = 1 := by
    have h := D.hT1
    simpa [hu6] using h
  have hq3 : D.q3 = 0 := by
    have h := D.hL5
    simp only [hu5, hu1, hu2, hq2, hq5, zero_mul, mul_zero, zero_add, add_zero,
      one_mul] at h
    have h4 : 0 ≤ D.u4 * D.q1 := mul_nonneg D.hu4 D.hq1
    rcases h with h | h
    · exfalso; nlinarith [D.hq3]
    · have : D.q3 + D.u4 * D.q1 = 0 := by linarith
      linarith [D.hq3]
  have hr3 : D.u3 + D.q1 = 0 ∨ D.u3 + D.q1 = 1 := by
    have h := D.hL3
    simp only [hu1, hu2, hq2, hq3, zero_mul, mul_zero, zero_add, add_zero,
      one_mul] at h
    simpa [add_comm] using h
  have hu3b : D.u3 = 0 ∨ D.u3 = 1 := by
    rcases hq1b with h1 | h1
    · rw [h1, add_zero] at hr3; exact hr3
    · rw [h1] at hr3
      rcases hr3 with h | h
      · exfalso; linarith [D.hu3]
      · left; linarith
  have hw3 : D.w3 = 0 := by
    have h := D.hT5
    simp only [hu2, hu5, hu6, hw2, hw5, zero_mul, mul_zero, zero_add, add_zero,
      one_mul] at h
    have h4 : 0 ≤ D.u3 * D.w1 := mul_nonneg D.hu3 D.hw1
    rcases h with h | h
    · exfalso; nlinarith [D.hw3]
    · have : D.w3 + D.u3 * D.w1 = 0 := by linarith
      linarith [D.hw3]
  have ht3 : D.u4 + D.w1 = 0 ∨ D.u4 + D.w1 = 1 := by
    have h := D.hT3
    simp only [hu6, hu5, hw2, hw3, zero_mul, mul_zero, zero_add, add_zero,
      one_mul] at h
    simpa using h
  have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
    rcases hw1b with h1 | h1
    · rw [h1, add_zero] at ht3; exact ht3
    · rw [h1] at ht3
      rcases ht3 with h | h
      · exfalso; linarith [D.hu4]
      · left; linarith
  exact ⟨Or.inl hu1, Or.inr hu2, hu3b, hu4b, Or.inr hu5, Or.inl hu6⟩

/-! ### The cross-pair `{2,3}` -/

/-- If `u1 = u6 = 0` and both `u2` and `u3` are positive, then all `u_i` are
binary. -/
lemma allBin_of_u2u3_pos (D : EndDiag) (hu1 : D.u1 = 0) (hu6 : D.u6 = 0)
    (h2 : 0 < D.u2) (h3 : 0 < D.u3) : AllBin D := by
  have hw2 : D.w2 = 0 := eq_zero_of_mul_pos_left h2 D.hZT2
  have hu5b : D.u5 = 0 ∨ D.u5 = 1 := by
    have h := D.hT2
    simp only [hu6, hw2, zero_mul, zero_add, add_zero] at h
    exact h
  rcases hu5b with hu5 | hu5
  · have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3 D.hZL3
    have hw3 : D.w3 = 0 := eq_zero_of_mul_pos_left h3 D.hZT3
    have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
      have h := D.hT3
      simp only [hu6, hu5, hw2, hw3, zero_mul, mul_zero, zero_add, add_zero] at h
      exact h
    rcases hu4b with hu4 | hu4
    · have hq5 : D.q5 = 0 := eq_zero_of_mul_pos_left h2 D.hZL2
      have hq1b : D.q1 = 0 ∨ D.q1 = 1 := by
        have h := D.hL1
        simpa [hu1] using h
      rcases hq1b with hq1 | hq1
      · -- q1 = 0
        have hL4' : D.u2 * D.q2 = 0 ∨ D.u2 * D.q2 = 1 := by
          have h := D.hL4
          simp only [hu1, hu4, hq1, hq4, zero_mul, mul_zero, zero_add, add_zero] at h
          exact h
        have hu2b : D.u2 = 0 ∨ D.u2 = 1 := by
          by_cases hlt : D.u2 < 1
          · exfalso
            have hq2e : D.q2 = 1 - D.u2 := by
              have h := D.hL2
              simp only [hu1, zero_mul, zero_add] at h
              rcases h with h | h
              · linarith [D.hq2, h2]
              · linarith
            rw [hq2e] at hL4'
            exact false_of_bin_mul hL4' h2 hlt (by linarith) (by linarith)
          · right
            have hle : D.u2 ≤ 1 := (u_le_one D).2.1
            linarith
        rcases hu2b with hu2 | hu2
        · linarith
        · have hq2 : D.q2 = 0 := by
            have h := D.hL2
            simp only [hu1, hu2, zero_mul, zero_add] at h
            rcases h with h | h
            · exfalso; linarith [D.hq2]
            · linarith
          have hq3b : D.q3 = 0 ∨ D.q3 = 1 := by
            have h := D.hL5
            simp only [hu1, hu5, hu2, hu4, hq2, hq5, zero_mul, mul_zero,
              zero_add, add_zero, one_mul] at h
            exact h
          have hL3' : D.u3 + D.q3 = 0 ∨ D.u3 + D.q3 = 1 := by
            have h := D.hL3
            simp only [hu1, hu2, hq1, zero_mul, mul_zero, zero_add,
              add_zero, one_mul] at h
            exact h
          have hu3b : D.u3 = 0 ∨ D.u3 = 1 := bin_of_add_bin D.hu3 hq3b hL3'
          exact ⟨Or.inl hu1, Or.inr hu2, hu3b, Or.inl hu4, Or.inl hu5, Or.inl hu6⟩
      · -- q1 = 1
        have hL3' : D.u3 + D.u2 + D.q3 = 0 ∨ D.u3 + D.u2 + D.q3 = 1 := by
          have h := D.hL3
          simp only [hu1, zero_mul, zero_add, hq1, one_mul] at h
          simpa [add_assoc, add_comm, add_left_comm] using h
        have hq3e : D.q3 = 1 - D.u2 - D.u3 := by
          rcases hL3' with h | h
          · exfalso; linarith [D.hq3]
          · linarith
        have hle : D.u2 + D.u3 ≤ 1 := by linarith [hq3e, D.hq3]
        have hL4' : D.u2 * D.q2 + D.u3 = 0 ∨ D.u2 * D.q2 + D.u3 = 1 := by
          have h := D.hL4
          simp only [hu1, hu4, hq1, hq4, zero_mul, mul_zero, zero_add, add_zero,
            one_mul] at h
          simpa [add_comm, add_left_comm, add_assoc] using h
        have hu2lt : D.u2 < 1 := by linarith
        have hq2e : D.q2 = 1 - D.u2 := by
          have h := D.hL2
          simp only [hu1, zero_mul, zero_add] at h
          rcases h with h | h
          · exfalso; linarith [D.hq2, h2]
          · linarith
        rw [hq2e] at hL4'
        have hpos : 0 < D.u2 * (1 - D.u2) + D.u3 :=
          add_pos (mul_pos h2 (by linarith)) h3
        have hlt1 : D.u2 * (1 - D.u2) + D.u3 < 1 := by
          nlinarith [sq_pos_of_pos h2]
        rcases hL4' with h | h <;> nlinarith [hpos, hlt1]
    · -- u4 = 1
      have hw4 : D.w4 = 0 := by
        have h := D.hZT4
        rw [hu4, one_mul] at h
        exact h
      have hw1b : D.w1 = 0 ∨ D.w1 = 1 := by
        have h := D.hT1
        simpa [hu6] using h
      have hT4' : D.u3 + D.w1 = 0 ∨ D.u3 + D.w1 = 1 := by
        have h := D.hT4
        simp only [hu6, hu5, hu4, hw2, hw3, hw4, zero_mul, mul_zero, zero_add,
          add_zero, one_mul] at h
        simpa using h
      have hu3b : D.u3 = 0 ∨ D.u3 = 1 := bin_of_add_bin D.hu3 hw1b hT4'
      have hL4' : 1 + D.u2 * D.q2 + D.u3 * D.q1 + D.q4 = 0 ∨
          1 + D.u2 * D.q2 + D.u3 * D.q1 + D.q4 = 1 := by
        have h := D.hL4
        rw [hu1, hu4] at h
        simpa [add_assoc, add_comm, add_left_comm] using h
      have hq4 : D.q4 = 0 := by
        have h1 : 0 ≤ D.u2 * D.q2 := mul_nonneg D.hu2 D.hq2
        have h2' : 0 ≤ D.u3 * D.q1 := mul_nonneg D.hu3 D.hq1
        rcases hL4' with h | h
        · exfalso; nlinarith [D.hq4]
        · linarith
      have hq2 : D.q2 = 0 := by
        have h1 : 0 ≤ D.u2 * D.q2 := mul_nonneg D.hu2 D.hq2
        have h2' : 0 ≤ D.u3 * D.q1 := mul_nonneg D.hu3 D.hq1
        rcases hL4' with h | h
        · exfalso; nlinarith [D.hq4]
        · have hu2q2 : D.u2 * D.q2 = 0 := by linarith
          exact eq_zero_of_mul_pos_left h2 hu2q2
      have hu2 : D.u2 = 1 := by
        have h := D.hL2
        simp only [hu1, hq2, zero_mul, zero_add, add_zero] at h
        exact eq_one_of_bin_pos h h2
      exact ⟨Or.inl hu1, Or.inr hu2, hu3b, Or.inr hu4, Or.inl hu5, Or.inl hu6⟩
  · exact allBin_of_u2u5_pos D hu1 hu6 h2 (by linarith)

/-- The mirrored cross-pair `{4,5}`. -/
lemma allBin_of_u4u5_pos (D : EndDiag) (hu1 : D.u1 = 0) (hu6 : D.u6 = 0)
    (h4 : 0 < D.u4) (h5 : 0 < D.u5) : AllBin D := by
  have h := allBin_of_u2u3_pos (rev D) hu6 hu1 h5 h4
  exact (allBin_rev D).1 h

/-- The self-mirrored cross-pair `{3,4}`. -/
lemma allBin_of_u3u4_pos (D : EndDiag) (hu1 : D.u1 = 0) (hu6 : D.u6 = 0)
    (h3 : 0 < D.u3) (h4 : 0 < D.u4) : AllBin D := by
  by_cases h2 : 0 < D.u2
  · exact allBin_of_u2u3_pos D hu1 hu6 h2 h3
  · by_cases h5 : 0 < D.u5
    · exact allBin_of_u4u5_pos D hu1 hu6 h4 h5
    · have hu2 : D.u2 = 0 := le_antisymm (le_of_not_gt h2) D.hu2
      have hu5 : D.u5 = 0 := le_antisymm (le_of_not_gt h5) D.hu5
      have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h4 D.hZL4
      have hw3 : D.w3 = 0 := eq_zero_of_mul_pos_left h3 D.hZT3
      have hu3b : D.u3 = 0 ∨ D.u3 = 1 := by
        have h := D.hL3
        simp only [hu1, hu2, hq3, zero_mul, mul_zero, zero_add, add_zero] at h
        exact h
      have hu3 : D.u3 = 1 := eq_one_of_bin_pos hu3b h3
      have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
        have h := D.hT3
        simp only [hu6, hu5, hw3, zero_mul, mul_zero, zero_add, add_zero] at h
        exact h
      have hu4 : D.u4 = 1 := eq_one_of_bin_pos hu4b h4
      exact ⟨Or.inl hu1, Or.inl hu2, Or.inr hu3, Or.inr hu4, Or.inl hu5, Or.inl hu6⟩

/-- A quadratic expression in the ranges appearing in the `0 < u1 < 1`,
`u2 = 0` branch. -/
private lemma f_bounds {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu0 : 0 < u)
    (huE : u ≤ 1 - a * (1 - a + a ^ 2)) :
    0 < a * (1 - u * (1 - a + a ^ 2)) + u * (1 - a * (1 - a + a ^ 2) - u) ∧
      a * (1 - u * (1 - a + a ^ 2)) + u * (1 - a * (1 - a + a ^ 2) - u) < 1 := by
  set c : ℝ := 1 - a + a ^ 2 with hc
  set E : ℝ := 1 - a * c with hE
  have hc0 : 0 < c := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hc1 : c < 1 := by nlinarith [sq_nonneg (a - 1)]
  have hEpos : 0 < E := by nlinarith [hc0, ha0, ha1, hc1]
  have hElt : E < 1 := by nlinarith [hc0, ha0]
  have hEform : E = 1 - a * c := rfl
  have huE' : u ≤ E := by rw [hE, hc]; exact huE
  have hu1 : u < 1 := by linarith
  have huc : u * c < 1 := by nlinarith [hu0, hu1, hc0, hc1, mul_pos hu0 hc0]
  have hEu : 0 ≤ E - u := by linarith
  have hpos : 0 < a * (1 - u * c) + u * (E - u) := by
    have h1 : 0 < 1 - u * c := by linarith
    have h2 : 0 ≤ u * (E - u) := mul_nonneg (le_of_lt hu0) hEu
    have h3 : 0 < a * (1 - u * c) := mul_pos ha0 h1
    linarith
  have hlt : a * (1 - u * c) + u * (E - u) < 1 := by
    set A : ℝ := a * c with hA
    have hA0 : 0 < A := mul_pos ha0 hc0
    have hf : a * (1 - u * c) + u * (E - u) = a + u * (1 - 2 * A) - u ^ 2 := by
      rw [hEform, hA]; ring
    rw [hf]
    by_cases hcase : A < 1 / 2
    · have hca : a ≤ c := by nlinarith [sq_nonneg (1 - a)]
      have ha2 : a * a < 1 / 2 := by nlinarith
      have hlt34 : a < 3 / 4 := by nlinarith
      have hT : 0 < 1 - 2 * A := by linarith
      have hsq : (1 - 2 * A) ^ 2 < 1 := by nlinarith
      have hder : u * (1 - 2 * A) - u ^ 2 ≤ (1 - 2 * A) ^ 2 / 4 := by
        nlinarith [sq_nonneg (2 * u - (1 - 2 * A))]
      nlinarith
    · have hcase' : 1 / 2 ≤ A := le_of_not_gt hcase
      nlinarith [sq_nonneg u]
  exact ⟨by simpa [hc, hE] using hpos, by simpa [hc, hE] using hlt⟩

private lemma zero_of_sum_nonneg_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 1 + a + b + c + d = 0 ∨ 1 + a + b + c + d = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs : a + b + c + d = 0 := by
    rcases h with h | h
    · exfalso; linarith
    · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In the case `u1 = u6 = 1`, the coefficient `u3` is binary. -/
private lemma u3_bin_of_u1u6_one (D : EndDiag) (hu1 : D.u1 = 1) (hu6 : D.u6 = 1) :
    D.u3 = 0 ∨ D.u3 = 1 := by
  have hq1 : D.q1 = 0 := by
    have h := D.hZL6; rw [hu6, one_mul] at h; exact h
  have hw1 : D.w1 = 0 := by
    have h := D.hZT1; rw [hu1, one_mul] at h; exact h
  have hq6 : D.q6 = 0 := by
    have h := D.hZL1; rw [hu1, one_mul] at h; exact h
  have hw6 : D.w6 = 0 := by
    have h := D.hZT6; rw [hu6, one_mul] at h; exact h
  have hL6 : 1 + D.q5 + D.u2 * D.q4 + D.u3 * D.q3 + D.u4 * D.q2 = 0 ∨
      1 + D.q5 + D.u2 * D.q4 + D.u3 * D.q3 + D.u4 * D.q2 = 1 := by
    have h := D.hL6
    rw [hu6, hu1, hq1, hq6] at h
    simpa [one_mul, mul_zero, zero_add, add_zero] using h
  obtain ⟨hq5, hu2q4, hu3q3, hu4q2⟩ :=
    zero_of_sum_nonneg_four D.hq5 (mul_nonneg D.hu2 D.hq4)
      (mul_nonneg D.hu3 D.hq3) (mul_nonneg D.hu4 D.hq2) hL6
  by_cases h3zero : D.u3 = 0
  · exact Or.inl h3zero
  · right
    have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h3zero)
    have h3le : D.u3 ≤ 1 := (u_le_one D).2.2.1
    by_contra h3ne
    have h3lt : D.u3 < 1 := lt_of_le_of_ne h3le h3ne
    have hL3 : D.u3 + D.q2 + D.q3 = 0 ∨ D.u3 + D.q2 + D.q3 = 1 := by
      have h := D.hL3
      rw [hu1] at h
      simp only [hq1, one_mul, mul_zero, zero_add] at h
      simpa [add_assoc, add_comm, add_left_comm] using h
    have hsum : D.q2 + D.q3 = 1 - D.u3 := by
      rcases hL3 with h | h
      · exfalso; linarith [D.hq2, D.hq3]
      · linarith
    have hq2lt : D.q2 < 1 := by linarith [hsum, D.hq3, h3pos]
    by_cases hq2zero : D.q2 = 0
    · have hq3 : D.q3 = 1 - D.u3 := by linarith
      have hq3z : D.q3 = 0 := eq_zero_of_mul_pos_left h3pos hu3q3
      linarith
    · have hq2pos : 0 < D.q2 := lt_of_le_of_ne D.hq2 (Ne.symm hq2zero)
      have hu2 : D.u2 = 1 - D.q2 := by
        have h := D.hL2
        simp only [hq1, mul_zero, zero_add] at h
        rcases h with h | h
        · exfalso; linarith [D.hq2, D.hu2]
        · linarith
      have hu2pos : 0 < D.u2 := by linarith
      have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left hu2pos hu2q4
      have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h3pos hu3q3
      have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq2pos hu4q2
      have hL4' : D.u2 * D.q2 = 0 ∨ D.u2 * D.q2 = 1 := by
        have h := D.hL4
        rw [hu1, hq1] at h
        simp only [hq3, hq4, hu4, one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa using h
      have hu2q2pos : 0 < D.u2 * D.q2 := mul_pos hu2pos hq2pos
      have hu2q2lt : D.u2 * D.q2 < 1 := by nlinarith [sq_nonneg (D.q2 - 1 / 2)]
      exact false_of_bin_mul hL4' hu2pos (by linarith) hq2pos (le_of_lt hq2lt)

/-- In the case `u1 = u6 = 1`, the coefficient `u2` is binary (assuming `u3`
is binary). -/
private lemma u2_bin_of_u1u6_one (D : EndDiag) (hu1 : D.u1 = 1) (hu6 : D.u6 = 1)
    (hu3b : D.u3 = 0 ∨ D.u3 = 1) : D.u2 = 0 ∨ D.u2 = 1 := by
  have hq1 : D.q1 = 0 := by
    have h := D.hZL6; rw [hu6, one_mul] at h; exact h
  have hq6 : D.q6 = 0 := by
    have h := D.hZL1; rw [hu1, one_mul] at h; exact h
  have hL6 : 1 + D.q5 + D.u2 * D.q4 + D.u3 * D.q3 + D.u4 * D.q2 = 0 ∨
      1 + D.q5 + D.u2 * D.q4 + D.u3 * D.q3 + D.u4 * D.q2 = 1 := by
    have h := D.hL6
    rw [hu6, hu1, hq1, hq6] at h
    simpa [one_mul, mul_zero, zero_add, add_zero] using h
  obtain ⟨hq5, hu2q4, hu3q3, hu4q2⟩ :=
    zero_of_sum_nonneg_four D.hq5 (mul_nonneg D.hu2 D.hq4)
      (mul_nonneg D.hu3 D.hq3) (mul_nonneg D.hu4 D.hq2) hL6
  by_cases h2zero : D.u2 = 0
  · exact Or.inl h2zero
  · right
    have h2pos : 0 < D.u2 := lt_of_le_of_ne D.hu2 (Ne.symm h2zero)
    have h2le : D.u2 ≤ 1 := (u_le_one D).2.1
    by_contra h2ne
    have h2lt : D.u2 < 1 := lt_of_le_of_ne h2le h2ne
    have hq2 : D.q2 = 1 - D.u2 := by
      have h := D.hL2
      simp only [hq1, mul_zero, zero_add] at h
      rcases h with h | h
      · exfalso; linarith [D.hq2, D.hu2]
      · linarith
    have hq2pos : 0 < D.q2 := by linarith
    have hq2lt : D.q2 < 1 := by linarith
    have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h2pos hu2q4
    have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq2pos hu4q2
    have hu5 : D.u5 = 0 := eq_zero_of_mul_pos_right hq2pos D.hZL5
    rcases hu3b with hu3 | hu3
    · have hq3 : D.q3 = D.u2 := by
        have h := D.hL3
        rw [hu1, hu3, hq1] at h
        simp only [one_mul, mul_zero, zero_add] at h
        rcases h with h | h
        · exfalso; linarith [D.hq3, hq2pos]
        · linarith
      have hL4' : D.u2 + D.u2 * (1 - D.u2) = 0 ∨ D.u2 + D.u2 * (1 - D.u2) = 1 := by
        have h := D.hL4
        rw [hu1, hu3, hq1, hq3, hq4, hu4, hq2] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa [add_comm] using h
      have hpos : 0 < D.u2 + D.u2 * (1 - D.u2) :=
        add_pos h2pos (mul_pos h2pos (by linarith))
      have hlt1 : D.u2 + D.u2 * (1 - D.u2) < 1 := by
        nlinarith [sq_pos_of_pos (show 0 < 1 - D.u2 by linarith)]
      rcases hL4' with h | h <;> nlinarith
    · have h := D.hL3
      rw [hu1, hu3, hq1] at h
      simp only [one_mul, mul_zero, zero_add] at h
      rcases h with h | h <;> nlinarith [hq2pos, D.hq3]

/-- Case `u1 = u6 = 1`: all six middle coefficients are binary. -/
lemma allBin_of_u1u6_one (D : EndDiag) (hu1 : D.u1 = 1) (hu6 : D.u6 = 1) :
    AllBin D := by
  have hu3b : D.u3 = 0 ∨ D.u3 = 1 := u3_bin_of_u1u6_one D hu1 hu6
  have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
    have h := u3_bin_of_u1u6_one (rev D) hu6 hu1
    simpa [rev] using h
  have hu2b : D.u2 = 0 ∨ D.u2 = 1 := u2_bin_of_u1u6_one D hu1 hu6 hu3b
  have hu5b : D.u5 = 0 ∨ D.u5 = 1 := by
    have h := u2_bin_of_u1u6_one (rev D) hu6 hu1 (by simpa [rev] using hu4b)
    simpa [rev] using h
  exact ⟨Or.inr hu1, hu2b, hu3b, hu4b, hu5b, Or.inr hu6⟩

/-- In the case `u1 = 1`, `u6 = 0`, the coefficient `u2` is binary. -/
private lemma u2_bin_of_u1_one_u6_zero (D : EndDiag) (hu1 : D.u1 = 1)
    (hu6 : D.u6 = 0) : D.u2 = 0 ∨ D.u2 = 1 := by
  have hq1 : D.q1 = 0 := by
    have h := D.hL1
    rw [hu1] at h
    rcases h with h | h
    · exfalso; linarith [D.hq1]
    · linarith
  have hw1 : D.w1 = 0 := by
    have h := D.hZT1
    rw [hu1] at h
    simpa using h
  have hq6 : D.q6 = 0 := by
    have h := D.hZL1
    rw [hu1] at h
    simpa using h
  by_cases h0 : D.u2 = 0
  · exact Or.inl h0
  · right
    have h2pos : 0 < D.u2 := lt_of_le_of_ne D.hu2 (Ne.symm h0)
    have h2le : D.u2 ≤ 1 := (u_le_one D).2.1
    by_contra hne
    have h2lt : D.u2 < 1 := lt_of_le_of_ne h2le hne
    have hq2 : D.q2 = 1 - D.u2 := by
      have h := D.hL2
      rw [hu1, hq1] at h
      simp only [one_mul, mul_zero, zero_add] at h
      rcases h with h | h
      · exfalso; linarith [D.hq2, D.hu2]
      · linarith
    have hq2pos : 0 < D.q2 := by linarith
    have hw2 : D.w2 = 0 := eq_zero_of_mul_pos_left h2pos D.hZT2
    have hq5 : D.q5 = 0 := eq_zero_of_mul_pos_left h2pos D.hZL2
    have hu5 : D.u5 = 0 := eq_zero_of_mul_pos_right hq2pos D.hZL5
    have h3sum : D.u3 + D.q3 = D.u2 := by
      have h := D.hL3
      rw [hu1, hq1, hq2] at h
      simp only [one_mul, mul_zero, zero_add] at h
      rcases h with h | h
      · exfalso; linarith [D.hu3, D.hq3, h2lt]
      · linarith
    have hu3le : D.u3 ≤ D.u2 := by linarith [h3sum, D.hq3]
    by_cases h30 : D.u3 = 0
    · have hq3 : D.q3 = D.u2 := by linarith [h3sum, h30]
      have hq3pos : 0 < D.q3 := by linarith
      have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq3pos D.hZL4
      have hL4' : D.u2 + D.u2 * (1 - D.u2) + D.q4 = 0 ∨
          D.u2 + D.u2 * (1 - D.u2) + D.q4 = 1 := by
        have h := D.hL4
        rw [hu1, hq1, h30, hu4, hq3, hq2] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa [add_assoc, add_comm, add_left_comm] using h
      have hq4 : D.q4 = (1 - D.u2) ^ 2 := by
        have hbase : 0 < D.u2 + D.u2 * (1 - D.u2) :=
          add_pos h2pos (mul_pos h2pos (by linarith))
        rcases hL4' with h | h
        · exfalso; nlinarith [D.hq4, hbase]
        · nlinarith
      have hL6' : D.u2 * D.q4 = 0 ∨ D.u2 * D.q4 = 1 := by
        have h := D.hL6
        rw [hu6, hu1, hq1, hq6, h30, hu4, hq5] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa using h
      rw [hq4] at hL6'
      have hypos : 0 < (1 - D.u2) ^ 2 := sq_pos_of_pos (by linarith)
      have hyle : (1 - D.u2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - D.u2)]
      exact false_of_bin_mul hL6' h2pos h2lt hypos hyle
    · have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h30)
      have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
      have hq3eq : D.q3 = D.u2 - D.u3 := by linarith [h3sum]
      by_cases h3eq : D.u3 = D.u2
      · have hq3 : D.q3 = 0 := by linarith [hq3eq, h3eq]
        have hL5' : D.u2 * (1 - D.u2) = 0 ∨ D.u2 * (1 - D.u2) = 1 := by
          have h := D.hL5
          rw [hu1, hu5, hq1, hq4, hq5, hq3, h3eq, hq2] at h
          simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
          simpa only [add_zero] using h
        have hpos : 0 < D.u2 * (1 - D.u2) := mul_pos h2pos (by linarith)
        have hlt : D.u2 * (1 - D.u2) < 1 := by nlinarith [sq_nonneg D.u2]
        rcases hL5' with h | h <;> nlinarith
      · have h3lt : D.u3 < D.u2 := lt_of_le_of_ne hu3le h3eq
        have hq3pos : 0 < D.q3 := by linarith [hq3eq, h3lt]
        have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq3pos D.hZL4
        have hL6' : D.u3 * D.q3 = 0 ∨ D.u3 * D.q3 = 1 := by
          have h := D.hL6
          rw [hu6, hu1, hq1, hq6, hu4, hq4, hq5] at h
          simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
          simpa using h
        exact false_of_bin_mul hL6' h3pos (by linarith) hq3pos (by linarith)

/-- Case `u1 = 1`, `u6 = 0`: all six middle coefficients are binary. -/
lemma allBin_u1_one_u6_zero (D : EndDiag) (hu1 : D.u1 = 1) (hu6 : D.u6 = 0) :
    AllBin D := by
  have hq1 : D.q1 = 0 := by
    have h := D.hL1
    rw [hu1] at h
    rcases h with h | h
    · exfalso; linarith [D.hq1]
    · linarith
  have hw1 : D.w1 = 0 := by
    have h := D.hZT1; rw [hu1] at h; simpa using h
  have hq6 : D.q6 = 0 := by
    have h := D.hZL1; rw [hu1] at h; simpa using h
  have hu2b := u2_bin_of_u1_one_u6_zero D hu1 hu6
  rcases hu2b with hu2 | hu2
  · -- u2 = 0
    have hq2b : D.q2 = 0 ∨ D.q2 = 1 := by
      have h := D.hL2
      rw [hu1, hu2, hq1] at h
      simpa only [one_mul, mul_zero, zero_add, add_zero] using h
    rcases hq2b with hq2 | hq2
    · -- q2 = 0
      have hu3b : D.u3 = 0 ∨ D.u3 = 1 := by
        by_cases h30 : D.u3 = 0
        · exact Or.inl h30
        · right
          have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h30)
          have h3le : D.u3 ≤ 1 := (u_le_one D).2.2.1
          by_contra h3ne
          have h3lt : D.u3 < 1 := lt_of_le_of_ne h3le h3ne
          have hL3' : D.u3 + D.q3 = 0 ∨ D.u3 + D.q3 = 1 := by
            have h := D.hL3
            rw [hu1, hu2, hq1, hq2] at h
            simp only [one_mul, mul_zero, zero_add, add_zero] at h
            simpa only [add_zero, add_assoc] using h
          have hq3 : D.q3 = 1 - D.u3 := by
            rcases hL3' with h | h
            · exfalso; linarith [D.hq3, D.hu3]
            · linarith
          have hq3pos : 0 < D.q3 := by linarith
          have hq3lt : D.q3 < 1 := by linarith
          have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq3pos D.hZL4
          have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
          have hL4' : D.q3 = 0 ∨ D.q3 = 1 := by
            have h := D.hL4
            rw [hu1, hu2, hq1, hq2, hu4, hq4] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            simpa only [add_zero] using h
          exact not_bin_of_pos_lt_one hL4' hq3pos hq3lt
      rcases hu3b with hu3 | hu3
      · -- u3 = 0
        have hq3b : D.q3 = 0 ∨ D.q3 = 1 := by
          have h := D.hL3
          rw [hu1, hu2, hq1, hq2, hu3] at h
          simpa only [one_mul, mul_zero, zero_mul, zero_add, add_zero] using h
        by_cases hq3 : D.q3 = 0
        · -- q3 = 0
          have hL4' : D.u4 + D.q4 = 0 ∨ D.u4 + D.q4 = 1 := by
            have h := D.hL4
            rw [hu1, hu2, hq1, hq2, hu3, hq3] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          have hq5b : D.q5 = 0 ∨ D.q5 = 1 := by
            have h := D.hL6
            rw [hu6, hu1, hq1, hq6, hu2, hu3, hq2, hq3] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          rcases hq5b with hq5 | hq5
          · -- q5 = 0
            by_cases h40 : D.u4 = 0
            · have hq4b : D.q4 = 0 ∨ D.q4 = 1 := by
                have h := hL4'; rw [h40, zero_add] at h; exact h
              have hL5' : D.u5 + D.q4 = 0 ∨ D.u5 + D.q4 = 1 := by
                have h := D.hL5
                rw [hu1, hu2, hq1, hq2, hu3, hq3, hq5, h40] at h
                simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
                exact h
              have hu5b : D.u5 = 0 ∨ D.u5 = 1 := bin_of_add_bin D.hu5 hq4b hL5'
              exact ⟨Or.inr hu1, Or.inl hu2, Or.inl hu3, Or.inl h40, hu5b, Or.inl hu6⟩
            · have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h40)
              have h4le : D.u4 ≤ 1 := (u_le_one D).2.2.2.1
              have hL5' : D.u5 + D.q4 = 0 ∨ D.u5 + D.q4 = 1 := by
                have h := D.hL5
                rw [hu1, hu2, hq1, hq2, hu3, hq3, hq5] at h
                simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
                exact h
              by_cases h41 : D.u4 = 1
              · have hq4 : D.q4 = 0 := by
                  have h := hL4'; rw [h41] at h
                  rcases h with h | h
                  · exfalso; linarith [D.hq4]
                  · linarith
                have hu5b : D.u5 = 0 ∨ D.u5 = 1 := by
                  rw [hq4, add_zero] at hL5'; exact hL5'
                exact ⟨Or.inr hu1, Or.inl hu2, Or.inl hu3, Or.inr h41, hu5b, Or.inl hu6⟩
              · have h4lt : D.u4 < 1 := lt_of_le_of_ne h4le h41
                have hq4 : D.q4 = 1 - D.u4 := by
                  rcases hL4' with h | h
                  · exfalso; linarith [D.hq4, h4pos]
                  · linarith
                have hq4pos : 0 < D.q4 := by linarith
                have hq4lt : D.q4 < 1 := by linarith
                have hu5 : D.u5 = D.u4 := by
                  rcases hL5' with h | h
                  · exfalso; linarith [D.hu5, hq4pos]
                  · linarith
                have hu5pos : 0 < D.u5 := by linarith
                have hu5lt : D.u5 < 1 := by linarith
                have hT2' : D.u5 + D.w2 = 0 ∨ D.u5 + D.w2 = 1 := by
                  have h := D.hT2
                  rw [hu6] at h
                  simpa only [zero_mul, zero_add, add_zero] using h
                have hw2 : D.w2 = 1 - D.u5 := by
                  rcases hT2' with h | h
                  · exfalso; linarith [D.hw2, hu5pos]
                  · linarith
                have hw4 : D.w4 = 0 := eq_zero_of_mul_pos_left h4pos D.hZT4
                have hT4' : D.u5 * D.w2 + D.w4 = 0 ∨ D.u5 * D.w2 + D.w4 = 1 := by
                  have h := D.hT4
                  rw [hu3, hu6, hw1] at h
                  simp only [zero_mul, mul_zero, zero_add, add_zero] at h
                  exact h
                have hT4'' : D.u5 * (1 - D.u5) = 0 ∨ D.u5 * (1 - D.u5) = 1 := by
                  rw [hw4, add_zero, hw2] at hT4'; exact hT4'
                have hpos : 0 < D.u5 * (1 - D.u5) := mul_pos hu5pos (by linarith)
                have hlt : D.u5 * (1 - D.u5) < 1 := by nlinarith [sq_nonneg D.u5]
                rcases hT4'' with h | h <;> nlinarith
          · -- q5 = 1
            have hL5' : 1 + D.u5 + D.q4 = 0 ∨ 1 + D.u5 + D.q4 = 1 := by
              have h := D.hL5
              rw [hu1, hu2, hq1, hq2, hu3, hq3, hq5] at h
              simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
              simpa only [add_assoc, add_comm, add_left_comm] using h
            have hu5 : D.u5 = 0 := by
              rcases hL5' with h | h
              · exfalso; linarith [D.hu5, D.hq4]
              · linarith [D.hu5, D.hq4]
            have hq4 : D.q4 = 0 := by
              rcases hL5' with h | h
              · exfalso; linarith [D.hu5, D.hq4]
              · linarith [D.hu5, D.hq4]
            have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
              rw [hq4, add_zero] at hL4'; exact hL4'
            exact ⟨Or.inr hu1, Or.inl hu2, Or.inl hu3, hu4b, Or.inl hu5, Or.inl hu6⟩
        · -- q3 = 1
          have hq3one : D.q3 = 1 := by
            rcases hq3b with h | h
            · exact absurd h hq3
            · exact h
          have hu4 : D.u4 = 0 := by
            have h := D.hZL4; rw [hq3one, mul_one] at h; exact h
          have hq4 : D.q4 = 0 := by
            have h := D.hL4
            rw [hu1, hu2, hq1, hq2, hu3, hu4, hq3one] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            rcases h with h | h
            · exfalso; linarith [D.hq4]
            · linarith
          have hq5b : D.q5 = 0 ∨ D.q5 = 1 := by
            have h := D.hL6
            rw [hu6, hu1, hq1, hq6, hu2, hu3, hq2] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero, hu4, hq3one] at h
            exact h
          have hL5' : D.u5 + D.q5 = 0 ∨ D.u5 + D.q5 = 1 := by
            have h := D.hL5
            rw [hu1, hu2, hq1, hq2, hu3, hq4, hu4] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero, hq3one] at h
            exact h
          have hu5b : D.u5 = 0 ∨ D.u5 = 1 := bin_of_add_bin D.hu5 hq5b hL5'
          exact ⟨Or.inr hu1, Or.inl hu2, Or.inl hu3, Or.inl hu4, hu5b, Or.inl hu6⟩
      · -- u3 = 1
        have hq3 : D.q3 = 0 := by
          have h := D.hL3
          rw [hu1, hu2, hq1, hq2, hu3] at h
          simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
          rcases h with h | h
          · exfalso; linarith [D.hq3]
          · linarith
        have hq4 : D.q4 = 0 := by
          have h := D.hZL3; rw [hu3, one_mul] at h; exact h
        have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
          have h := D.hL4
          rw [hu1, hu2, hq1, hq2, hu3, hq3, hq4] at h
          simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
          exact h
        have hq5b : D.q5 = 0 ∨ D.q5 = 1 := by
          have h := D.hL6
          rw [hu6, hu1, hq1, hq6, hu2, hu3, hq2, hq4] at h
          simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero, hq3] at h
          exact h
        have hL5' : D.u5 + D.q5 = 0 ∨ D.u5 + D.q5 = 1 := by
          have h := D.hL5
          rw [hu1, hu2, hq1, hq2, hq4] at h
          simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero, hq3, hu3] at h
          exact h
        have hu5b : D.u5 = 0 ∨ D.u5 = 1 := bin_of_add_bin D.hu5 hq5b hL5'
        exact ⟨Or.inr hu1, Or.inl hu2, Or.inr hu3, hu4b, hu5b, Or.inl hu6⟩
    · -- q2 = 1
      have hu5 : D.u5 = 0 := by
        have h := D.hZL5; rw [hq2, mul_one] at h; exact h
      have hL3' : 1 + D.u3 + D.q3 = 0 ∨ 1 + D.u3 + D.q3 = 1 := by
        have h := D.hL3
        rw [hu1, hu2, hq1, hq2] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa only [add_assoc, add_comm, add_left_comm] using h
      have hu3 : D.u3 = 0 := by
        rcases hL3' with h | h
        · exfalso; linarith [D.hu3, D.hq3]
        · linarith [D.hu3, D.hq3]
      have hq3 : D.q3 = 0 := by
        rcases hL3' with h | h
        · exfalso; linarith [D.hu3, D.hq3]
        · linarith [D.hu3]
      have hT6' : 1 + D.u4 * D.w3 + D.w6 = 0 ∨ 1 + D.u4 * D.w3 + D.w6 = 1 := by
        have h := D.hT6
        rw [hu1, hu6, hu2, hu3, hu5, hw1] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa only [add_assoc, add_comm, add_left_comm] using h
      have hu4w3 : D.u4 * D.w3 = 0 := by
        have h1 : 0 ≤ D.u4 * D.w3 := mul_nonneg D.hu4 D.hw3
        rcases hT6' with h | h
        · exfalso; nlinarith [D.hw6]
        · linarith [D.hw6]
      have hu4w3' : D.u4 * D.w3 = 0 := hu4w3
      have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
        by_cases h40 : D.u4 = 0
        · exact Or.inl h40
        · right
          have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h40)
          have hw3 : D.w3 = 0 := eq_zero_of_mul_pos_left h4pos hu4w3'
          have hT3' : D.u4 + D.w3 = 0 ∨ D.u4 + D.w3 = 1 := by
            have h := D.hT3
            rw [hu6, hu5, hw1] at h
            simp only [zero_mul, mul_zero, zero_add, add_zero] at h
            exact h
          rw [hw3, add_zero] at hT3'
          exact eq_one_of_bin_pos hT3' h4pos
      exact ⟨Or.inr hu1, Or.inl hu2, Or.inl hu3, hu4b, Or.inl hu5, Or.inl hu6⟩
  · -- u2 = 1
    have hq2 : D.q2 = 0 := by
      have h := D.hL2
      rw [hu1, hu2, hq1] at h
      simp only [one_mul, mul_zero, zero_add, add_zero, hu2] at h
      rcases h with h | h
      · exfalso; linarith [D.hq2]
      · linarith
    have hq5 : D.q5 = 0 := by
      have h := D.hZL2; rw [hu2, one_mul] at h; exact h
    have hw2 : D.w2 = 0 := by
      have h := D.hZT2; rw [hu2, one_mul] at h; exact h
    have hu5b : D.u5 = 0 ∨ D.u5 = 1 := by
      have h := D.hT2
      rw [hu6, hw2] at h
      simpa only [zero_mul, zero_add, add_zero] using h
    rcases hu5b with hu5 | hu5
    · -- u5 = 0
      have hu3b : D.u3 = 0 ∨ D.u3 = 1 := by
        by_cases h30 : D.u3 = 0
        · exact Or.inl h30
        · right
          have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h30)
          have h3le : D.u3 ≤ 1 := (u_le_one D).2.2.1
          by_contra h3ne
          have h3lt : D.u3 < 1 := lt_of_le_of_ne h3le h3ne
          have hL3' : D.u3 + D.q3 = 0 ∨ D.u3 + D.q3 = 1 := by
            have h := D.hL3
            rw [hu1, hu2, hq1, hq2] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            simpa only [add_zero, add_assoc] using h
          have hq3 : D.q3 = 1 - D.u3 := by
            rcases hL3' with h | h
            · exfalso; linarith [D.hq3, D.hu3]
            · linarith
          have hq3pos : 0 < D.q3 := by linarith
          have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq3pos D.hZL4
          have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
          have hL4' : D.q3 = 0 ∨ D.q3 = 1 := by
            have h := D.hL4
            rw [hu1, hu2, hq1, hq2, hu4, hq4] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            simpa only [add_zero] using h
          exact not_bin_of_pos_lt_one hL4' hq3pos (by linarith)
      have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
        by_cases h40 : D.u4 = 0
        · exact Or.inl h40
        · right
          have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h40)
          have h4le : D.u4 ≤ 1 := (u_le_one D).2.2.2.1
          by_contra h4ne
          have h4lt : D.u4 < 1 := lt_of_le_of_ne h4le h4ne
          have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h4pos D.hZL4
          have hL4' : D.u4 + D.q4 = 0 ∨ D.u4 + D.q4 = 1 := by
            have h := D.hL4
            rw [hu1, hu2, hq1, hq2, hq3] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          have hq4 : D.q4 = 1 - D.u4 := by
            rcases hL4' with h | h
            · exfalso; linarith [D.hq4, h4pos]
            · linarith
          have hq4pos : 0 < D.q4 := by linarith
          have hu3zero : D.u3 = 0 := by
            rcases hu3b with h3 | h3
            · exact h3
            · exfalso
              have := eq_zero_of_mul_pos_right hq4pos D.hZL3
              linarith
          have hL5' : D.q4 = 0 ∨ D.q4 = 1 := by
            have h := D.hL5
            rw [hu1, hu2, hq1, hq2, hu5, hq3, hq5, hu3zero] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          exact not_bin_of_pos_lt_one hL5' hq4pos (by linarith)
      exact ⟨Or.inr hu1, Or.inr hu2, hu3b, hu4b, Or.inl hu5, Or.inl hu6⟩
    · -- u5 = 1
      have hw5 : D.w5 = 0 := by
        have h := D.hZT5; rw [hu5, one_mul] at h; exact h
      have hT5' : 1 + D.w3 = 0 ∨ 1 + D.w3 = 1 := by
        have h := D.hT5
        rw [hu2, hu5, hu6, hw1, hw2, hw5] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa only [add_assoc, add_comm, add_left_comm] using h
      have hw3 : D.w3 = 0 := by
        rcases hT5' with h | h
        · exfalso; linarith [D.hw3]
        · linarith
      have hT6' : 1 + D.w4 + D.w6 = 0 ∨ 1 + D.w4 + D.w6 = 1 := by
        have h := D.hT6
        rw [hu1, hu2, hu5, hu6, hw1, hw2, hw3] at h
        simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa only [add_assoc, add_comm, add_left_comm] using h
      have hw4 : D.w4 = 0 := by
        have h1 : 0 ≤ D.w4 := D.hw4
        rcases hT6' with h | h
        · exfalso; linarith [D.hw6]
        · linarith [D.hw6]
      have hu4b : D.u4 = 0 ∨ D.u4 = 1 := by
        have h := D.hT3
        rw [hu6, hu5, hw1, hw2, hw3] at h
        simp only [zero_mul, mul_zero, zero_add, add_zero] at h
        exact h
      have hu3b : D.u3 = 0 ∨ D.u3 = 1 := by
        have h := D.hT4
        rw [hu6, hu5, hw2, hw1, hw4] at h
        simp only [zero_mul, mul_zero, zero_add, add_zero] at h
        exact h
      exact ⟨Or.inr hu1, Or.inr hu2, hu3b, hu4b, Or.inr hu5, Or.inl hu6⟩

/-- In the range `0 < u1 < 1` with `u6 = 0`, a positive `u2` is impossible. -/
private lemma false_of_u1_lt_one_u2_pos (D : EndDiag) (h1pos : 0 < D.u1)
    (h1lt : D.u1 < 1) (hu6 : D.u6 = 0) (h2pos : 0 < D.u2) : False := by
  have hq1 : D.q1 = 1 - D.u1 := by
    have h := D.hL1
    rcases h with h | h
    · exfalso; linarith [D.hq1, h1pos]
    · linarith
  have hq6 : D.q6 = 0 := eq_zero_of_mul_pos_left h1pos D.hZL1
  have hw1 : D.w1 = 0 := eq_zero_of_mul_pos_left h1pos D.hZT1
  have hw2 : D.w2 = 0 := eq_zero_of_mul_pos_left h2pos D.hZT2
  have hu5b : D.u5 = 1 ∨ D.u5 = 0 := by
    have h := D.hT2
    rw [hu6, hw2] at h
    simp only [zero_mul, zero_add, add_zero] at h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hbpos : 0 < D.u1 * (1 - D.u1) := mul_pos h1pos (by linarith)
  have hq2le : D.q2 = 1 - D.u1 * (1 - D.u1) - D.u2 := by
    have h := D.hL2
    rw [hq1] at h
    rcases h with h | h
    · exfalso; nlinarith [h2pos, hbpos, D.hq2]
    · linarith
  have hu2lt : D.u2 < 1 := by nlinarith [hq2le, D.hq2, hbpos]
  have hq2lt : D.q2 < 1 := by nlinarith [hq2le, h2pos, hbpos]
  have hCpos : 0 < D.u2 * (1 - D.u1) := mul_pos h2pos (by linarith)
  have hClt : D.u2 * (1 - D.u1) < 1 := by
    nlinarith [hu2lt, h1lt, h2pos, mul_pos h2pos (by linarith : 0 < 1 - D.u1)]
  rcases hu5b with hu5 | hu5
  · -- u5 = 1
    have hq2 : D.q2 = 0 := by
      have h := D.hZL5; rw [hu5, one_mul] at h; exact h
    have hq5 : D.q5 = 0 := eq_zero_of_mul_pos_left h2pos D.hZL2
    have hL3' : D.u3 + D.u2 * (1 - D.u1) + D.q3 = 0 ∨
        D.u3 + D.u2 * (1 - D.u1) + D.q3 = 1 := by
      have h := D.hL3
      rw [hq1, hq2] at h
      simp only [mul_zero, zero_add] at h
      simpa [add_assoc, add_comm, add_left_comm] using h
    have hr3 : D.u3 + D.u2 * (1 - D.u1) + D.q3 = 1 := by
      rcases hL3' with h | h
      · exfalso; nlinarith [D.hu3, D.hq3, hCpos]
      · exact h
    have hq3eq : D.q3 = 1 - D.u2 * (1 - D.u1) - D.u3 := by linarith
    have hL5' : 1 + D.u1 * D.q4 + D.u2 * D.q3 + D.u4 * (1 - D.u1) = 0 ∨
        1 + D.u1 * D.q4 + D.u2 * D.q3 + D.u4 * (1 - D.u1) = 1 := by
      have h := D.hL5
      rw [hu5, hq1, hq2, hq5] at h
      simp only [mul_zero, zero_mul, zero_add, add_zero] at h
      simpa only [add_assoc, add_comm, add_left_comm] using h
    have h1 : 0 ≤ D.u1 * D.q4 := mul_nonneg D.hu1 D.hq4
    have h2 : 0 ≤ D.u2 * D.q3 := mul_nonneg D.hu2 D.hq3
    have h3 : 0 ≤ D.u4 * (1 - D.u1) := mul_nonneg D.hu4 (by linarith)
    have hsum : D.u1 * D.q4 + D.u2 * D.q3 + D.u4 * (1 - D.u1) = 0 := by
      rcases hL5' with h | h
      · exfalso; nlinarith
      · linarith
    have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h1pos (by linarith)
    have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h2pos (by linarith)
    have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right (by linarith : 0 < 1 - D.u1)
      (by linarith)
    have hEq : D.u3 = 1 - D.u2 * (1 - D.u1) := by linarith [hq3eq, hq3]
    have hEpos : 0 < 1 - D.u2 * (1 - D.u1) := by linarith [hClt]
    have hElt : 1 - D.u2 * (1 - D.u1) < 1 := by linarith [hCpos]
    have hL4' : D.u3 * (1 - D.u1) = 0 ∨ D.u3 * (1 - D.u1) = 1 := by
      have h := D.hL4
      rw [hu4, hq3, hq2, hq1, hq4] at h
      simp only [zero_mul, mul_zero, zero_add, add_zero] at h
      exact h
    have hu3pos : 0 < D.u3 := by linarith [hEq, hEpos]
    have hu3lt : D.u3 < 1 := by linarith [hEq, hElt]
    exact not_bin_of_pos_lt_one hL4' (mul_pos hu3pos (by linarith))
      (by nlinarith [hu3pos, hu3lt, h1pos, h1lt])
  · -- u5 = 0
    by_cases hq2zero : D.q2 = 0
    · -- q2 = 0, u2 = 1 - u1*(1-u1)
      have hq5 : D.q5 = 0 := eq_zero_of_mul_pos_left h2pos D.hZL2
      have hL3' : D.u3 + D.u2 * (1 - D.u1) + D.q3 = 0 ∨
          D.u3 + D.u2 * (1 - D.u1) + D.q3 = 1 := by
        have h := D.hL3
        rw [hq1, hq2zero] at h
        simp only [mul_zero, zero_add] at h
        simpa [add_assoc, add_comm, add_left_comm] using h
      have hr3 : D.u3 + D.u2 * (1 - D.u1) + D.q3 = 1 := by
        rcases hL3' with h | h
        · exfalso; nlinarith [D.hu3, D.hq3, hCpos]
        · exact h
      have hq3eq : D.q3 = 1 - D.u2 * (1 - D.u1) - D.u3 := by linarith
      have hu3leE : D.u3 ≤ 1 - D.u2 * (1 - D.u1) := by linarith [hq3eq, D.hq3]
      have hEpos : 0 < 1 - D.u2 * (1 - D.u1) := by linarith [hClt]
      have hElt : 1 - D.u2 * (1 - D.u1) < 1 := by linarith [hCpos]
      by_cases h3eq : D.u3 = 1 - D.u2 * (1 - D.u1)
      · -- u3 = E, q3 = 0
        have hq3 : D.q3 = 0 := by linarith [hq3eq, h3eq]
        have hL6' : D.u2 * D.q4 = 0 ∨ D.u2 * D.q4 = 1 := by
          have h := D.hL6
          rw [hu6, hq6, hq5, hq2zero, hq3, hu5] at h
          simp only [mul_zero, zero_mul, zero_add, add_zero] at h
          exact h
        have hq4 : D.q4 = 0 := by
          have hq4le : D.q4 ≤ 1 := (q_le_one D).2.2.2.1
          rcases hL6' with h | h
          · exact eq_zero_of_mul_pos_left h2pos h
          · exfalso; nlinarith [hu2lt, hq4le, D.hq4, h2pos]
        have hL5' : D.u1 * D.q4 + D.u4 * (1 - D.u1) = 0 ∨
            D.u1 * D.q4 + D.u4 * (1 - D.u1) = 1 := by
          have h := D.hL5
          rw [hu5, hq1, hq2zero, hq5, hq3] at h
          simp only [mul_zero, zero_mul, zero_add, add_zero] at h
          simpa [add_assoc, add_comm, add_left_comm] using h
        have hu4 : D.u4 = 0 := by
          rw [hq4, mul_zero, zero_add] at hL5'
          rcases hL5' with h | h
          · exact eq_zero_of_mul_pos_right (by linarith : 0 < 1 - D.u1) h
          · exfalso
            have hu4le : D.u4 ≤ 1 := (u_le_one D).2.2.2.1
            nlinarith [D.hu4, hu4le, h1pos, h1lt]
        have hL4' : D.u3 * (1 - D.u1) = 0 ∨ D.u3 * (1 - D.u1) = 1 := by
          have h := D.hL4
          rw [hu4, hq3, hq2zero, hq1, hq4] at h
          simp only [zero_mul, mul_zero, zero_add, add_zero] at h
          exact h
        have hu3pos : 0 < D.u3 := by linarith [h3eq, hEpos]
        have hu3lt : D.u3 < 1 := by linarith [h3eq, hElt]
        exact not_bin_of_pos_lt_one hL4' (mul_pos hu3pos (by linarith))
          (by nlinarith [hu3pos, hu3lt, h1pos, h1lt])
      · -- u3 < E, q3 > 0
        have h3ltE : D.u3 < 1 - D.u2 * (1 - D.u1) := lt_of_le_of_ne hu3leE h3eq
        have hq3pos : 0 < D.q3 := by linarith [hq3eq, h3ltE]
        have hu4 : D.u4 = 0 := eq_zero_of_mul_pos_right hq3pos D.hZL4
        have hL6' : D.u2 * D.q4 + D.u3 * D.q3 = 0 ∨ D.u2 * D.q4 + D.u3 * D.q3 = 1 := by
          have h := D.hL6
          rw [hu6, hq6, hq5, hq2zero, hu5, hu4] at h
          simp only [mul_zero, zero_mul, zero_add, add_zero] at h
          simpa [add_assoc, add_comm, add_left_comm] using h
        by_cases h3zero : D.u3 = 0
        · have hq3E : D.q3 = 1 - D.u2 * (1 - D.u1) := by linarith [hq3eq, h3zero]
          have hL6'' : D.u2 * D.q4 = 0 ∨ D.u2 * D.q4 = 1 := by
            simpa only [h3zero, zero_mul, add_zero] using hL6'
          have hq4 : D.q4 = 0 := by
            have hq4le : D.q4 ≤ 1 := (q_le_one D).2.2.2.1
            rcases hL6'' with h | h
            · exact eq_zero_of_mul_pos_left h2pos h
            · exfalso; nlinarith [hu2lt, hq4le, D.hq4, h2pos]
          have hL5' : D.u2 * D.q3 = 0 ∨ D.u2 * D.q3 = 1 := by
            have h := D.hL5
            rw [hu5, hq1, hq2zero, hq5, hu4, hq4, h3zero] at h
            simp only [mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          have hq3pos' : 0 < D.q3 := by linarith [hq3E, hEpos]
          have hq3lt' : D.q3 < 1 := by linarith [hq3E, hElt]
          exact not_bin_of_pos_lt_one hL5' (mul_pos h2pos hq3pos')
            (by nlinarith [h2pos, hu2lt, hq3pos', hq3lt'])
        · have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h3zero)
          have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
          have hL6'' : D.u3 * D.q3 = 0 ∨ D.u3 * D.q3 = 1 := by
            rw [hq4, mul_zero, zero_add] at hL6'; exact hL6'
          have h3lt1 : D.u3 < 1 := by linarith [h3ltE, hElt]
          have hq3lt1 : D.q3 < 1 := by linarith [hq3eq, h3pos, hElt, hEpos]
          exact false_of_bin_mul hL6'' h3pos h3lt1 hq3pos (le_of_lt hq3lt1)
    · -- q2 > 0, u2 < 1 - u1*(1-u1)
      have hq2pos : 0 < D.q2 := lt_of_le_of_ne D.hq2 (Ne.symm hq2zero)
      have hq5 : D.q5 = 0 := eq_zero_of_mul_pos_left h2pos D.hZL2
      have hq2lt' : D.q2 < 1 - D.u1 * (1 - D.u1) := by linarith [hq2le, h2pos]
      have h2le : D.u2 ≤ 1 := (u_le_one D).2.1
      have hq2le1 : D.q2 ≤ 1 := (q_le_one D).2.1
      by_cases h30 : D.u3 = 0
      · by_cases h40 : D.u4 = 0
        · -- u3 = u4 = 0
          have hL6' : D.u2 * D.q4 = 0 ∨ D.u2 * D.q4 = 1 := by
            have h := D.hL6
            rw [hu6, hq6, hq5, h30, h40, hu5] at h
            simp only [mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          have hq4 : D.q4 = 0 := by
            rcases hL6' with h | h
            · exact eq_zero_of_mul_pos_left h2pos h
            · exfalso; nlinarith [hu2lt, (q_le_one D).2.2.2.1, D.hq4, h2pos]
          have hL5' : D.u2 * D.q3 = 0 ∨ D.u2 * D.q3 = 1 := by
            have h := D.hL5
            rw [hu5, hq1, hq4, h30, h40, hq5] at h
            simp only [mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          have hq3 : D.q3 = 0 := by
            rcases hL5' with h | h
            · exact eq_zero_of_mul_pos_left h2pos h
            · exfalso; nlinarith [hu2lt, (q_le_one D).2.2.1, D.hq3, h2pos]
          have hL4' : D.u2 * D.q2 = 0 ∨ D.u2 * D.q2 = 1 := by
            have h := D.hL4
            rw [hq1, hq4, h30, h40, hq3] at h
            simp only [mul_zero, zero_mul, zero_add, add_zero] at h
            simpa using h
          have hpos : 0 < D.u2 * D.q2 := mul_pos h2pos hq2pos
          have hlt : D.u2 * D.q2 < 1 := by nlinarith [h2pos, hu2lt, hq2pos, hq2lt']
          rcases hL4' with h | h <;> nlinarith
        · -- u3 = 0, u4 > 0
          have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h40)
          have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h4pos D.hZL4
          have hL3' : D.u1 * D.q2 + D.u2 * (1 - D.u1) = 0 ∨
              D.u1 * D.q2 + D.u2 * (1 - D.u1) = 1 := by
            have h := D.hL3
            rw [hq1, h30, hq3] at h
            simp only [mul_zero, zero_mul, zero_add, add_zero] at h
            simpa [add_comm] using h
          have hKpos : 0 < D.u1 * D.q2 + D.u2 * (1 - D.u1) :=
            add_pos (mul_pos h1pos hq2pos) (mul_pos h2pos (by linarith))
          have hKlt : D.u1 * D.q2 + D.u2 * (1 - D.u1) < 1 := by
            by_cases ha2 : D.u1 ≤ 1 / 2
            · nlinarith [hq2le, hq2pos, h1pos, h1lt, h2pos, hu2lt, ha2]
            · have ha2' : 1 / 2 < D.u1 := lt_of_not_ge ha2
              nlinarith [hq2le, hq2pos, h1pos, h1lt, h2pos, hu2lt, ha2']
          exact not_bin_of_pos_lt_one hL3' hKpos hKlt
      · -- u3 > 0
        by_cases h40 : D.u4 = 0
        · -- u3 > 0, u4 = 0
          have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h30)
          have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
          have hL6' : D.u3 * D.q3 = 0 ∨ D.u3 * D.q3 = 1 := by
            have h := D.hL6
            rw [hu6, hq6, hq5, h40, hu5, hq4] at h
            simp only [mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          by_cases hq3zero : D.q3 = 0
          · have hL5' : D.u3 * D.q2 = 0 ∨ D.u3 * D.q2 = 1 := by
              have h := D.hL5
              rw [hu5, hq1, hq4, hq3zero, hq5, h40] at h
              simp only [mul_zero, zero_mul, zero_add, add_zero] at h
              simpa using h
            have h3le : D.u3 ≤ 1 := (u_le_one D).2.2.1
            exact not_bin_of_pos_lt_one hL5' (mul_pos h3pos hq2pos)
              (by nlinarith [h3le, hq2lt', hq2pos])
          · have hq3pos : 0 < D.q3 := lt_of_le_of_ne D.hq3 (Ne.symm hq3zero)
            have hprod : D.u3 * D.q3 = 1 := by
              rcases hL6' with h | h
              · exfalso; nlinarith [h3pos, hq3pos]
              · exact h
            have h3le : D.u3 ≤ 1 := (u_le_one D).2.2.1
            have hq3le : D.q3 ≤ 1 := (q_le_one D).2.2.1
            have hu3one : D.u3 = 1 := by nlinarith [hprod, h3pos, h3le, hq3pos, hq3le]
            have hq3one : D.q3 = 1 := by nlinarith [hprod, h3pos, h3le, hq3pos, hq3le]
            have hL5' : D.u2 + D.q2 = 0 ∨ D.u2 + D.q2 = 1 := by
              have h := D.hL5
              rw [hu5, hq1, hq4, hq5, h40, hu3one, hq3one] at h
              simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul] at h
              simpa using h
            rw [hq2le] at hL5'
            exact not_bin_of_pos_lt_one hL5' (by linarith [hbpos])
              (by linarith [hbpos])
        · -- u3 > 0, u4 > 0
          have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h30)
          have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h40)
          have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h4pos D.hZL4
          have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
          have hw3 : D.w3 = 0 := eq_zero_of_mul_pos_left h3pos D.hZT3
          have hw4 : D.w4 = 0 := eq_zero_of_mul_pos_left h4pos D.hZT4
          have hT3' : D.u4 = 0 ∨ D.u4 = 1 := by
            have h := D.hT3
            rw [hu6, hu5, hw1, hw3] at h
            simp only [zero_mul, mul_zero, zero_add, add_zero] at h
            exact h
          have hu4one : D.u4 = 1 := eq_one_of_bin_pos hT3' h4pos
          have hT4' : D.u3 = 0 ∨ D.u3 = 1 := by
            have h := D.hT4
            rw [hu6, hu5, hw1, hw4] at h
            simp only [zero_mul, mul_zero, zero_add, add_zero] at h
            exact h
          have hu3one : D.u3 = 1 := eq_one_of_bin_pos hT4' h3pos
          have hL4' : 1 + D.u2 * D.q2 + (1 - D.u1) = 0 ∨
              1 + D.u2 * D.q2 + (1 - D.u1) = 1 := by
            have h := D.hL4
            rw [hu4one, hu3one, hq3, hq4, hq1] at h
            simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero] at h
            exact h
          rcases hL4' with h | h
          · nlinarith [mul_pos h2pos hq2pos, h1lt]
          · nlinarith [mul_pos h2pos hq2pos, h1lt]

/-- In the range `0 < u1 < 1` with `u6 = 0`, `u2 = 0` is impossible. -/
private lemma false_of_u1_lt_one_u2_zero (D : EndDiag) (h1pos : 0 < D.u1)
    (h1lt : D.u1 < 1) (hu6 : D.u6 = 0) (hu2 : D.u2 = 0) : False := by
  have hq1 : D.q1 = 1 - D.u1 := by
    have h := D.hL1
    rcases h with h | h
    · exfalso; linarith [D.hq1, h1pos]
    · linarith
  have hq6 : D.q6 = 0 := eq_zero_of_mul_pos_left h1pos D.hZL1
  have hw1 : D.w1 = 0 := eq_zero_of_mul_pos_left h1pos D.hZT1
  have hbpos : 0 < D.u1 * (1 - D.u1) := mul_pos h1pos (by linarith)
  have hb_lt_one : D.u1 * (1 - D.u1) < 1 := by
    nlinarith [h1pos, h1lt, mul_pos h1pos (by linarith : 0 < 1 - D.u1)]
  have hq2eq : D.q2 = 1 - D.u1 * (1 - D.u1) := by
    have h := D.hL2
    rw [hq1, hu2] at h
    simp only [zero_mul, zero_add, add_zero] at h
    rcases h with h | h
    · exfalso; nlinarith [hbpos, D.hq2]
    · linarith
  have hq2eq' : D.q2 = 1 - D.u1 + D.u1 ^ 2 := by
    rw [hq2eq]; ring
  have hq2pos : 0 < D.q2 := by linarith [hq2eq, hb_lt_one]
  have hq2lt : D.q2 < 1 := by linarith [hq2eq, hbpos]
  have hu5 : D.u5 = 0 := eq_zero_of_mul_pos_right hq2pos D.hZL5
  have hL3' : D.u3 + D.u1 * D.q2 + D.q3 = 0 ∨ D.u3 + D.u1 * D.q2 + D.q3 = 1 := by
    have h := D.hL3
    rw [hq1, hu2] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hApos : 0 < D.u1 * D.q2 := mul_pos h1pos hq2pos
  have hAlt : D.u1 * D.q2 < 1 := by
    nlinarith [h1pos, h1lt, hq2pos, hq2lt, mul_pos h1pos hq2pos]
  have hr3 : D.u3 + D.u1 * D.q2 + D.q3 = 1 := by
    rcases hL3' with h | h
    · exfalso; nlinarith [D.hu3, D.hq3, hApos]
    · exact h
  have hq3eq : D.q3 = 1 - D.u1 * D.q2 - D.u3 := by linarith
  have hEpos : 0 < 1 - D.u1 * D.q2 := by linarith [hAlt]
  have hElt : 1 - D.u1 * D.q2 < 1 := by linarith [hApos]
  have hu3le : D.u3 ≤ 1 - D.u1 * D.q2 := by linarith [hq3eq, D.hq3]
  by_cases h4zero : D.u4 = 0
  · -- u4 = 0
    by_cases h3zero : D.u3 = 0
    · -- u3 = 0
      have hq3 : D.q3 = 1 - D.u1 * D.q2 := by linarith [hq3eq, h3zero]
      have hL4' : D.u1 * D.q3 + D.q4 = 0 ∨ D.u1 * D.q3 + D.q4 = 1 := by
        have h := D.hL4
        rw [hq1, hu2, h3zero, h4zero] at h
        simp only [mul_zero, zero_mul, zero_add, add_zero] at h
        simpa [add_comm] using h
      have hq3pos : 0 < D.q3 := by linarith [hq3, hEpos]
      have hq3lt : D.q3 < 1 := by linarith [hq3, hElt]
      have haq3pos : 0 < D.u1 * D.q3 := mul_pos h1pos hq3pos
      have haq3lt : D.u1 * D.q3 < 1 := by
        nlinarith [h1pos, h1lt, hq3pos, hq3lt, mul_pos h1pos hq3pos]
      have hq4 : D.q4 = 1 - D.u1 * D.q3 := by
        rcases hL4' with h | h
        · exfalso; nlinarith [D.hq4, haq3pos]
        · linarith
      have hq4pos : 0 < D.q4 := by linarith [hq4, haq3lt]
      have hq4lt : D.q4 < 1 := by linarith [hq4, haq3pos]
      have hq5 : D.q5 = 0 := by
        have h := D.hL6
        rw [hu6, hq6, hu2, h3zero, h4zero, hu5] at h
        simp only [mul_zero, zero_mul, zero_add, add_zero] at h
        have hq5le : D.q5 ≤ 1 := (q_le_one D).2.2.2.2.1
        rcases h with h | h
        · exact eq_zero_of_mul_pos_left h1pos h
        · exfalso; nlinarith [h1pos, h1lt, D.hq5, hq5le]
      have hL5' : D.u1 * D.q4 = 0 ∨ D.u1 * D.q4 = 1 := by
        have h := D.hL5
        rw [hu5, hq1, hu2, h3zero, h4zero, hq5] at h
        simp only [mul_zero, zero_mul, zero_add, add_zero] at h
        simpa using h
      have haq4pos : 0 < D.u1 * D.q4 := mul_pos h1pos hq4pos
      have haq4lt : D.u1 * D.q4 < 1 := by
        nlinarith [h1pos, h1lt, hq4pos, hq4lt, mul_pos h1pos hq4pos]
      rcases hL5' with h | h <;> nlinarith
    · -- u3 > 0, u4 = 0
      have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h3zero)
      have h3lt1 : D.u3 < 1 := by linarith [hu3le, hElt]
      have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left h3pos D.hZL3
      have hL5' : D.u3 * D.q2 + D.q5 = 0 ∨ D.u3 * D.q2 + D.q5 = 1 := by
        have h := D.hL5
        rw [hu5, hq1, hu2, h4zero, hq4] at h
        simp only [mul_zero, zero_mul, zero_add, add_zero] at h
        simpa [add_comm] using h
      have hL6' : D.u1 * D.q5 + D.u3 * D.q3 = 0 ∨ D.u1 * D.q5 + D.u3 * D.q3 = 1 := by
        have h := D.hL6
        rw [hu6, hq6, hu2, h4zero, hu5] at h
        simp only [mul_zero, zero_mul, zero_add, add_zero] at h
        simpa [add_comm] using h
      by_cases hq5zero : D.q5 = 0
      · have hL5'' : D.u3 * D.q2 = 0 ∨ D.u3 * D.q2 = 1 := by
          rw [hq5zero, add_zero] at hL5'; exact hL5'
        exact not_bin_of_pos_lt_one hL5'' (mul_pos h3pos hq2pos)
          (by nlinarith [h3pos, h3lt1, hq2pos, hq2lt])
      · have hq5pos : 0 < D.q5 := lt_of_le_of_ne D.hq5 (Ne.symm hq5zero)
        have hq5eq : D.q5 = 1 - D.u3 * D.q2 := by
          rcases hL5' with h | h
          · exfalso; nlinarith [mul_pos h3pos hq2pos, D.hq5]
          · linarith
        rw [hq5eq, hq3eq] at hL6'
        have hu3le' : D.u3 ≤ 1 - D.u1 * (1 - D.u1 + D.u1 ^ 2) := by
          rw [← hq2eq']; exact hu3le
        have hfb := f_bounds h1pos h1lt h3pos hu3le'
        rw [hq2eq'] at hL6'
        rcases hL6' with h | h
        · linarith [hfb.1]
        · linarith [hfb.2]
  · -- u4 > 0
    have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h4zero)
    have hq3 : D.q3 = 0 := eq_zero_of_mul_pos_left h4pos D.hZL4
    have hu3eqE : D.u3 = 1 - D.u1 * D.q2 := by linarith [hq3eq, hq3]
    have hu3pos : 0 < D.u3 := by linarith [hu3eqE, hEpos]
    have hq4 : D.q4 = 0 := eq_zero_of_mul_pos_left hu3pos D.hZL3
    have hw4 : D.w4 = 0 := eq_zero_of_mul_pos_left h4pos D.hZT4
    have hT4' : D.u3 + D.w4 = 0 ∨ D.u3 + D.w4 = 1 := by
      have h := D.hT4
      rw [hu6, hu5, hw1] at h
      simp only [zero_mul, mul_zero, zero_add, add_zero] at h
      exact h
    rw [hw4, add_zero, hu3eqE] at hT4'
    exact not_bin_of_pos_lt_one hT4' hEpos hElt

/-- If `u1 = u6 = u3 = u5 = 0` and `0 < u2 < 1`, then `u4` cannot be `1`. -/
private lemma u4_ne_one_of_u2_lt_one (D : EndDiag) (hu1 : D.u1 = 0) (hu6 : D.u6 = 0)
    (hu3 : D.u3 = 0) (hu5 : D.u5 = 0) (h2pos : 0 < D.u2) (h2lt : D.u2 < 1) :
    D.u4 ≠ 1 := by
  intro hu4
  have hq2 : D.q2 = 1 - D.u2 := by
    have h := D.hL2
    rw [hu1] at h
    simp only [zero_mul, zero_add] at h
    rcases h with h | h
    · exfalso; linarith [D.hq2, h2pos]
    · linarith
  have hq2pos : 0 < D.q2 := by linarith
  have hL4' : 1 + D.u2 * (1 - D.u2) + D.q4 = 0 ∨
      1 + D.u2 * (1 - D.u2) + D.q4 = 1 := by
    have h := D.hL4
    rw [hu1, hu3, hu4, hq2] at h
    simp only [zero_mul, mul_zero, one_mul, zero_add, add_zero] at h
    simpa only [add_assoc, add_comm, add_left_comm] using h
  have hpos : 0 < D.u2 * (1 - D.u2) := mul_pos h2pos (by linarith)
  rcases hL4' with h | h <;> nlinarith [D.hq4, hpos]

/-- Mirror form of `u4_ne_one_of_u2_lt_one`. -/
private lemma u3_ne_one_of_u5_lt_one (D : EndDiag) (hu1 : D.u1 = 0) (hu6 : D.u6 = 0)
    (hu2 : D.u2 = 0) (hu4 : D.u4 = 0) (h5pos : 0 < D.u5) (h5lt : D.u5 < 1) :
    D.u3 ≠ 1 := by
  have h := u4_ne_one_of_u2_lt_one (rev D) (by simpa [rev] using hu6)
    (by simpa [rev] using hu1) (by simpa [rev] using hu4) (by simpa [rev] using hu2)
    (by simpa [rev] using h5pos) (by simpa [rev] using h5lt)
  simpa [rev] using h

/-- If `u1 > 0`, then all six middle coefficients are binary. -/
lemma allBin_of_pos_u1 (D : EndDiag) (h1 : 0 < D.u1) : AllBin D := by
  have hw1 : D.w1 = 0 := eq_zero_of_mul_pos_left h1 D.hZT1
  have hu6b : D.u6 = 0 ∨ D.u6 = 1 := by
    have h := D.hT1
    rw [hw1, add_zero] at h
    exact h
  have hu1le : D.u1 ≤ 1 := (u_le_one D).1
  rcases hu6b with hu6 | hu6
  · by_cases h1eq : D.u1 = 1
    · exact allBin_u1_one_u6_zero D h1eq hu6
    · exfalso
      have h1lt : D.u1 < 1 := lt_of_le_of_ne hu1le h1eq
      by_cases h2pos : 0 < D.u2
      · exact false_of_u1_lt_one_u2_pos D h1 h1lt hu6 h2pos
      · have h2zero : D.u2 = 0 := le_antisymm (le_of_not_gt h2pos) D.hu2
        exact false_of_u1_lt_one_u2_zero D h1 h1lt hu6 h2zero
  · have hu1one : D.u1 = 1 := by
      have hq1zero : D.q1 = 0 := by
        have h := D.hZL6
        rw [hu6] at h
        simpa using h
      have h := D.hL1
      rw [hq1zero, add_zero] at h
      exact eq_one_of_bin_pos h h1
    exact allBin_of_u1u6_one D hu1one hu6

/-- If `u6 > 0`, then all six middle coefficients are binary. -/
lemma allBin_of_pos_u6 (D : EndDiag) (h6 : 0 < D.u6) : AllBin D := by
  have h := allBin_of_pos_u1 (rev D) (by simpa [rev] using h6)
  exact (allBin_rev D).1 h

/-- The eight nonbinary shapes, grouped into four parametric families. -/
def Shape8 (D : EndDiag) : Prop :=
  (D.u1 = 0 ∧ D.u3 = 0 ∧ D.u5 = 0 ∧ D.u6 = 0 ∧ 0 < D.u4 ∧ D.u4 < 1) ∨
  (D.u1 = 0 ∧ D.u2 = 0 ∧ D.u4 = 0 ∧ D.u6 = 0 ∧ 0 < D.u3 ∧ D.u3 < 1) ∨
  (D.u1 = 0 ∧ D.u3 = 0 ∧ D.u4 = 0 ∧ D.u5 = 0 ∧ D.u6 = 0 ∧ 0 < D.u2 ∧ D.u2 < 1) ∨
  (D.u1 = 0 ∧ D.u2 = 0 ∧ D.u3 = 0 ∧ D.u4 = 0 ∧ D.u6 = 0 ∧ 0 < D.u5 ∧ D.u5 < 1)

/-- End-diagonal classification: either all six middle coefficients are binary,
or they have one of the eight surviving shapes. -/
theorem endDiag_allBin_or_shape8 (D : EndDiag) : AllBin D ∨ Shape8 D := by
  by_cases hall : AllBin D
  · exact Or.inl hall
  · right
    have hu1z : D.u1 = 0 := by
      by_contra h
      exact hall (allBin_of_pos_u1 D (lt_of_le_of_ne D.hu1 (Ne.symm h)))
    have hu6z : D.u6 = 0 := by
      by_contra h
      exact hall (allBin_of_pos_u6 D (lt_of_le_of_ne D.hu6 (Ne.symm h)))
    have hno23 : ¬(0 < D.u2 ∧ 0 < D.u3) := by
      rintro ⟨h2, h3⟩; exact hall (allBin_of_u2u3_pos D hu1z hu6z h2 h3)
    have hno25 : ¬(0 < D.u2 ∧ 0 < D.u5) := by
      rintro ⟨h2, h5⟩; exact hall (allBin_of_u2u5_pos D hu1z hu6z h2 h5)
    have hno34 : ¬(0 < D.u3 ∧ 0 < D.u4) := by
      rintro ⟨h3, h4⟩; exact hall (allBin_of_u3u4_pos D hu1z hu6z h3 h4)
    have hno45 : ¬(0 < D.u4 ∧ 0 < D.u5) := by
      rintro ⟨h4, h5⟩; exact hall (allBin_of_u4u5_pos D hu1z hu6z h4 h5)
    have hcase : (D.u3 = 0 ∧ D.u5 = 0) ∨ (D.u2 = 0 ∧ D.u4 = 0) := by
      by_cases h2pos : 0 < D.u2
      · have h3z : D.u3 = 0 := by
          by_contra h
          exact hno23 ⟨h2pos, lt_of_le_of_ne D.hu3 (Ne.symm h)⟩
        have h5z : D.u5 = 0 := by
          by_contra h
          exact hno25 ⟨h2pos, lt_of_le_of_ne D.hu5 (Ne.symm h)⟩
        exact Or.inl ⟨h3z, h5z⟩
      · have h2z : D.u2 = 0 := le_antisymm (le_of_not_gt h2pos) D.hu2
        by_cases h3pos : 0 < D.u3
        · have h4z : D.u4 = 0 := by
            by_contra h
            exact hno34 ⟨h3pos, lt_of_le_of_ne D.hu4 (Ne.symm h)⟩
          exact Or.inr ⟨h2z, h4z⟩
        · have h3z : D.u3 = 0 := le_antisymm (le_of_not_gt h3pos) D.hu3
          by_cases h5pos : 0 < D.u5
          · have h4z : D.u4 = 0 := by
              by_contra h
              exact hno45 ⟨lt_of_le_of_ne D.hu4 (Ne.symm h), h5pos⟩
            exact Or.inr ⟨h2z, h4z⟩
          · have h5z : D.u5 = 0 := le_antisymm (le_of_not_gt h5pos) D.hu5
            exact Or.inl ⟨h3z, h5z⟩
    rcases hcase with ⟨h3z, h5z⟩ | ⟨h2z, h4z⟩
    · by_cases h2star : 0 < D.u2 ∧ D.u2 < 1
      · have hu4ne1 : D.u4 ≠ 1 :=
          u4_ne_one_of_u2_lt_one D hu1z hu6z h3z h5z h2star.1 h2star.2
        by_cases h4zero : D.u4 = 0
        · exact Or.inr (Or.inr (Or.inl ⟨hu1z, h3z, h4zero, h5z, hu6z, h2star.1, h2star.2⟩))
        · have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h4zero)
          have h4lt : D.u4 < 1 := lt_of_le_of_ne (u_le_one D).2.2.2.1 hu4ne1
          exact Or.inl ⟨hu1z, h3z, h5z, hu6z, h4pos, h4lt⟩
      · have h2bin : D.u2 = 0 ∨ D.u2 = 1 := by
          by_cases h20 : D.u2 = 0
          · exact Or.inl h20
          · right
            have h2pos : 0 < D.u2 := lt_of_le_of_ne D.hu2 (Ne.symm h20)
            have h2le : D.u2 ≤ 1 := (u_le_one D).2.1
            by_contra h21
            exact h2star ⟨h2pos, lt_of_le_of_ne h2le h21⟩
        have h4notbin : ¬(D.u4 = 0 ∨ D.u4 = 1) := by
          intro hb
          exact hall ⟨Or.inl hu1z, h2bin, Or.inl h3z, hb, Or.inl h5z, Or.inl hu6z⟩
        have h4ne0 : D.u4 ≠ 0 := fun h => h4notbin (Or.inl h)
        have h4ne1 : D.u4 ≠ 1 := fun h => h4notbin (Or.inr h)
        have h4pos : 0 < D.u4 := lt_of_le_of_ne D.hu4 (Ne.symm h4ne0)
        have h4lt : D.u4 < 1 := lt_of_le_of_ne (u_le_one D).2.2.2.1 h4ne1
        exact Or.inl ⟨hu1z, h3z, h5z, hu6z, h4pos, h4lt⟩
    · by_cases h5star : 0 < D.u5 ∧ D.u5 < 1
      · have hu3ne1 : D.u3 ≠ 1 :=
          u3_ne_one_of_u5_lt_one D hu1z hu6z h2z h4z h5star.1 h5star.2
        by_cases h3zero : D.u3 = 0
        · exact Or.inr (Or.inr (Or.inr ⟨hu1z, h2z, h3zero, h4z, hu6z, h5star.1, h5star.2⟩))
        · have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h3zero)
          have h3lt : D.u3 < 1 := lt_of_le_of_ne (u_le_one D).2.2.1 hu3ne1
          exact Or.inr (Or.inl ⟨hu1z, h2z, h4z, hu6z, h3pos, h3lt⟩)
      · have h5bin : D.u5 = 0 ∨ D.u5 = 1 := by
          by_cases h50 : D.u5 = 0
          · exact Or.inl h50
          · right
            have h5pos : 0 < D.u5 := lt_of_le_of_ne D.hu5 (Ne.symm h50)
            have h5le : D.u5 ≤ 1 := (u_le_one D).2.2.2.2.1
            by_contra h51
            exact h5star ⟨h5pos, lt_of_le_of_ne h5le h51⟩
        have h3notbin : ¬(D.u3 = 0 ∨ D.u3 = 1) := by
          intro hb
          exact hall ⟨Or.inl hu1z, Or.inl h2z, hb, Or.inl h4z, h5bin, Or.inl hu6z⟩
        have h3ne0 : D.u3 ≠ 0 := fun h => h3notbin (Or.inl h)
        have h3ne1 : D.u3 ≠ 1 := fun h => h3notbin (Or.inr h)
        have h3pos : 0 < D.u3 := lt_of_le_of_ne D.hu3 (Ne.symm h3ne0)
        have h3lt : D.u3 < 1 := lt_of_le_of_ne (u_le_one D).2.2.1 h3ne1
        exact Or.inr (Or.inl ⟨hu1z, h2z, h4z, hu6z, h3pos, h3lt⟩)

/-! ### Coefficient formulas for a normalized septic factor -/

private lemma septic_mul_coeff_one (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 1 =
      a1 * R.coeff 0 + R.coeff 1 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

private lemma septic_mul_coeff_two (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 2 =
      a2 * R.coeff 0 + a1 * R.coeff 1 + R.coeff 2 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

private lemma septic_mul_coeff_three (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 3 =
      a3 * R.coeff 0 + a1 * R.coeff 2 + a2 * R.coeff 1 + R.coeff 3 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

private lemma septic_mul_coeff_four (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 4 =
      a4 * R.coeff 0 + a1 * R.coeff 3 + a2 * R.coeff 2 + a3 * R.coeff 1 + R.coeff 4 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

private lemma septic_mul_coeff_five (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 5 =
      a5 * R.coeff 0 + a1 * R.coeff 4 + a2 * R.coeff 3 + a3 * R.coeff 2 +
        a4 * R.coeff 1 + R.coeff 5 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

private lemma septic_mul_coeff_six (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 6 =
      a6 * R.coeff 0 + a1 * R.coeff 5 + a2 * R.coeff 4 + a3 * R.coeff 3 +
        a4 * R.coeff 2 + a5 * R.coeff 1 + R.coeff 6 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

private lemma septic_mul_coeff_seven (R : Polynomial ℝ) (a1 a2 a3 a4 a5 a6 : ℝ) :
    ((X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1) * R).coeff 7 =
      R.coeff 0 + a1 * R.coeff 6 + a2 * R.coeff 5 + a3 * R.coeff 4 +
        a4 * R.coeff 3 + a5 * R.coeff 2 + a6 * R.coeff 1 + R.coeff 7 := by
  have hform : (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
      C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C 1 : Polynomial ℝ) * R =
      X ^ 7 * R + X ^ 6 * (C a6 * R) + X ^ 5 * (C a5 * R) +
        X ^ 4 * (C a4 * R) + X ^ 3 * (C a3 * R) +
        X ^ 2 * (C a2 * R) + X * (C a1 * R) + C 1 * R := by ring
  rw [hform]
  simp [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul] <;> ring

/-- A monic septic with constant term `1` is determined by its six middle
coefficients. -/
private lemma septic_form (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7)
    (hP0 : P.coeff 0 = 1) :
    P = X ^ 7 + C (P.coeff 6) * X ^ 6 + C (P.coeff 5) * X ^ 5 +
      C (P.coeff 4) * X ^ 4 + C (P.coeff 3) * X ^ 3 +
      C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C 1 := by
  ext i
  have h7 : P.coeff 7 = 1 := by
    rw [← hPdeg]; exact hP.coeff_natDegree
  match i with
  | 0 => simp [hP0]
  | 1 => simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | 2 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | 3 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | 4 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | 5 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | 6 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | 7 => simp [h7, Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  | (k + 8) =>
      have hlt : P.natDegree < k + 8 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, show k + 8 ≠ 0 by omega, show k + 8 ≠ 1 by omega,
        show k + 8 ≠ 2 by omega, show k + 8 ≠ 3 by omega, show k + 8 ≠ 4 by omega,
        show k + 8 ≠ 5 by omega, show k + 8 ≠ 6 by omega, show k + 8 ≠ 7 by omega]

/-- The reversed normalized septic has the coefficients in reverse order. -/
private lemma reverse_septic (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7)
    (hP0 : P.coeff 0 = 1) :
    P.reverse = X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
      C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
      C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 := by
  ext n
  rw [Polynomial.coeff_reverse, hPdeg]
  have h7 : P.coeff 7 = 1 := by
    rw [← hPdeg]; exact hP.coeff_natDegree
  by_cases hn : n ≤ 7
  · rw [revAt_le hn]
    interval_cases n <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_one, hP0, h7]
  · have hgt : 7 < n := by omega
    rw [revAt_eq_self_of_lt hgt]
    have h1 : P.coeff n = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    have h2 : (X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ).coeff n = 0 := by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_one, show n ≠ 0 by omega, show (0:ℕ) ≠ n by omega,
        show n ≠ 1 by omega, show (1:ℕ) ≠ n by omega, show n ≠ 2 by omega,
        show (2:ℕ) ≠ n by omega, show n ≠ 3 by omega, show (3:ℕ) ≠ n by omega,
        show n ≠ 4 by omega, show (4:ℕ) ≠ n by omega, show n ≠ 5 by omega,
        show (5:ℕ) ≠ n by omega, show n ≠ 6 by omega, show (6:ℕ) ≠ n by omega,
        show n ≠ 7 by omega, show (7:ℕ) ≠ n by omega]
    rw [h1, h2]

private lemma zero_of_one_add_six_and_one {a1 a2 a3 a4 a5 a6 b : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (h6 : 0 ≤ a6) (hb : 0 ≤ b)
    (h : 1 + a1 + a2 + a3 + a4 + a5 + a6 + b = 0 ∨
      1 + a1 + a2 + a3 + a4 + a5 + a6 + b = 1) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 := by
  have hs : a1 + a2 + a3 + a4 + a5 + a6 + b = 0 := by
    rcases h with h | h
    · exfalso; linarith
    · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The end-diagonal data attached to a normalized septic `P` and its monic
nonnegative cofactor `Q`. -/
private noncomputable def endDiagOf (P Q : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7)
    (hQ : Q.Monic) (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) : EndDiag := by
  have hrevprod : (X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
      C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
      C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) * Q.reverse =
      (P * Q).reverse := by
    rw [reverse_mul_of_domain, ← reverse_septic P hP hPdeg hP0]
  have hrev0 : Q.reverse.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_reverse]
    exact hQ
  have hL1 : P.coeff 1 + Q.coeff 1 = 0 ∨ P.coeff 1 + Q.coeff 1 = 1 := by
    have h := hR 1
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_one Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    simpa [hQ0] using h
  have hL2 : P.coeff 2 + P.coeff 1 * Q.coeff 1 + Q.coeff 2 = 0 ∨
      P.coeff 2 + P.coeff 1 * Q.coeff 1 + Q.coeff 2 = 1 := by
    have h := hR 2
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_two Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    simpa [hQ0] using h
  have hL3 : P.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + Q.coeff 3 = 0 ∨
      P.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + Q.coeff 3 = 1 := by
    have h := hR 3
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_three Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    simpa [hQ0] using h
  have hL4 : P.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 +
      P.coeff 3 * Q.coeff 1 + Q.coeff 4 = 0 ∨
      P.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 +
      P.coeff 3 * Q.coeff 1 + Q.coeff 4 = 1 := by
    have h := hR 4
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_four Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    simpa [hQ0] using h
  have hL5 : P.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 +
      P.coeff 3 * Q.coeff 2 + P.coeff 4 * Q.coeff 1 + Q.coeff 5 = 0 ∨
      P.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 +
      P.coeff 3 * Q.coeff 2 + P.coeff 4 * Q.coeff 1 + Q.coeff 5 = 1 := by
    have h := hR 5
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_five Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    simpa [hQ0] using h
  have hL6 : P.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 +
      P.coeff 3 * Q.coeff 3 + P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + Q.coeff 6 = 0 ∨
      P.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 +
      P.coeff 3 * Q.coeff 3 + P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + Q.coeff 6 = 1 := by
    have h := hR 6
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_six Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    simpa [hQ0] using h
  have hT1 : P.coeff 6 + Q.reverse.coeff 1 = 0 ∨ P.coeff 6 + Q.reverse.coeff 1 = 1 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 1; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_one Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    simpa [hrev0] using h
  have hT2 : P.coeff 5 + P.coeff 6 * Q.reverse.coeff 1 + Q.reverse.coeff 2 = 0 ∨
      P.coeff 5 + P.coeff 6 * Q.reverse.coeff 1 + Q.reverse.coeff 2 = 1 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 2; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_two Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    simpa [hrev0] using h
  have hT3 : P.coeff 4 + P.coeff 6 * Q.reverse.coeff 2 + P.coeff 5 * Q.reverse.coeff 1 +
      Q.reverse.coeff 3 = 0 ∨ P.coeff 4 + P.coeff 6 * Q.reverse.coeff 2 +
      P.coeff 5 * Q.reverse.coeff 1 + Q.reverse.coeff 3 = 1 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 3; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_three Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    simpa [hrev0] using h
  have hT4 : P.coeff 3 + P.coeff 6 * Q.reverse.coeff 3 + P.coeff 5 * Q.reverse.coeff 2 +
      P.coeff 4 * Q.reverse.coeff 1 + Q.reverse.coeff 4 = 0 ∨
      P.coeff 3 + P.coeff 6 * Q.reverse.coeff 3 + P.coeff 5 * Q.reverse.coeff 2 +
      P.coeff 4 * Q.reverse.coeff 1 + Q.reverse.coeff 4 = 1 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 4; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_four Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    simpa [hrev0] using h
  have hT5 : P.coeff 2 + P.coeff 6 * Q.reverse.coeff 4 + P.coeff 5 * Q.reverse.coeff 3 +
      P.coeff 4 * Q.reverse.coeff 2 + P.coeff 3 * Q.reverse.coeff 1 +
      Q.reverse.coeff 5 = 0 ∨ P.coeff 2 + P.coeff 6 * Q.reverse.coeff 4 +
      P.coeff 5 * Q.reverse.coeff 3 + P.coeff 4 * Q.reverse.coeff 2 +
      P.coeff 3 * Q.reverse.coeff 1 + Q.reverse.coeff 5 = 1 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 5; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_five Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    simpa [hrev0] using h
  have hT6 : P.coeff 1 + P.coeff 6 * Q.reverse.coeff 5 + P.coeff 5 * Q.reverse.coeff 4 +
      P.coeff 4 * Q.reverse.coeff 3 + P.coeff 3 * Q.reverse.coeff 2 +
      P.coeff 2 * Q.reverse.coeff 1 + Q.reverse.coeff 6 = 0 ∨
      P.coeff 1 + P.coeff 6 * Q.reverse.coeff 5 + P.coeff 5 * Q.reverse.coeff 4 +
      P.coeff 4 * Q.reverse.coeff 3 + P.coeff 3 * Q.reverse.coeff 2 +
      P.coeff 2 * Q.reverse.coeff 1 + Q.reverse.coeff 6 = 1 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 6; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_six Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    simpa [hrev0] using h
  have hZLall : P.coeff 1 * Q.coeff 6 = 0 ∧ P.coeff 2 * Q.coeff 5 = 0 ∧
      P.coeff 3 * Q.coeff 4 = 0 ∧ P.coeff 4 * Q.coeff 3 = 0 ∧
      P.coeff 5 * Q.coeff 2 = 0 ∧ P.coeff 6 * Q.coeff 1 = 0 := by
    have h := hR 7
    rw [septic_form P hP hPdeg hP0,
      septic_mul_coeff_seven Q (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)
        (P.coeff 5) (P.coeff 6)] at h
    have h0 : 1 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 +
        P.coeff 3 * Q.coeff 4 + P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 +
        P.coeff 6 * Q.coeff 1 + Q.coeff 7 = 0 ∨
        1 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 +
        P.coeff 3 * Q.coeff 4 + P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 +
        P.coeff 6 * Q.coeff 1 + Q.coeff 7 = 1 := by
      simpa [hQ0] using h
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ :=
      zero_of_one_add_six_and_one (mul_nonneg (hPnn 1) (hQnn 6))
        (mul_nonneg (hPnn 2) (hQnn 5)) (mul_nonneg (hPnn 3) (hQnn 4))
        (mul_nonneg (hPnn 4) (hQnn 3)) (mul_nonneg (hPnn 5) (hQnn 2))
        (mul_nonneg (hPnn 6) (hQnn 1)) (hQnn 7) h0
    exact ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
  have hZTall : P.coeff 1 * Q.reverse.coeff 1 = 0 ∧
      P.coeff 2 * Q.reverse.coeff 2 = 0 ∧ P.coeff 3 * Q.reverse.coeff 3 = 0 ∧
      P.coeff 4 * Q.reverse.coeff 4 = 0 ∧ P.coeff 5 * Q.reverse.coeff 5 = 0 ∧
      P.coeff 6 * Q.reverse.coeff 6 = 0 := by
    have h : let E : ℝ := ((X ^ 7 + C (P.coeff 1) * X ^ 6 + C (P.coeff 2) * X ^ 5 +
        C (P.coeff 3) * X ^ 4 + C (P.coeff 4) * X ^ 3 +
        C (P.coeff 5) * X ^ 2 + C (P.coeff 6) * X + C 1 : Polynomial ℝ) *
        Q.reverse).coeff 7; E = 0 ∨ E = 1 := by
      dsimp only
      rw [hrevprod, Polynomial.coeff_reverse]; exact hR _
    dsimp only at h
    rw [septic_mul_coeff_seven Q.reverse (P.coeff 6) (P.coeff 5) (P.coeff 4)
      (P.coeff 3) (P.coeff 2) (P.coeff 1)] at h
    have h0 : 1 + P.coeff 6 * Q.reverse.coeff 6 + P.coeff 5 * Q.reverse.coeff 5 +
        P.coeff 4 * Q.reverse.coeff 4 + P.coeff 3 * Q.reverse.coeff 3 +
        P.coeff 2 * Q.reverse.coeff 2 + P.coeff 1 * Q.reverse.coeff 1 +
        Q.reverse.coeff 7 = 0 ∨
        1 + P.coeff 6 * Q.reverse.coeff 6 + P.coeff 5 * Q.reverse.coeff 5 +
        P.coeff 4 * Q.reverse.coeff 4 + P.coeff 3 * Q.reverse.coeff 3 +
        P.coeff 2 * Q.reverse.coeff 2 + P.coeff 1 * Q.reverse.coeff 1 +
        Q.reverse.coeff 7 = 1 := by
      simpa [hrev0] using h
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ :=
      zero_of_one_add_six_and_one (mul_nonneg (hPnn 6) (by rw [Polynomial.coeff_reverse]; exact hQnn _))
        (mul_nonneg (hPnn 5) (by rw [Polynomial.coeff_reverse]; exact hQnn _))
        (mul_nonneg (hPnn 4) (by rw [Polynomial.coeff_reverse]; exact hQnn _))
        (mul_nonneg (hPnn 3) (by rw [Polynomial.coeff_reverse]; exact hQnn _))
        (mul_nonneg (hPnn 2) (by rw [Polynomial.coeff_reverse]; exact hQnn _))
        (mul_nonneg (hPnn 1) (by rw [Polynomial.coeff_reverse]; exact hQnn _))
        (by rw [Polynomial.coeff_reverse]; exact hQnn _) h0
    exact ⟨ha6, ha5, ha4, ha3, ha2, ha1⟩
  refine
    { u1 := P.coeff 1, u2 := P.coeff 2, u3 := P.coeff 3, u4 := P.coeff 4,
      u5 := P.coeff 5, u6 := P.coeff 6,
      q1 := Q.coeff 1, q2 := Q.coeff 2, q3 := Q.coeff 3, q4 := Q.coeff 4,
      q5 := Q.coeff 5, q6 := Q.coeff 6,
      w1 := Q.reverse.coeff 1, w2 := Q.reverse.coeff 2, w3 := Q.reverse.coeff 3,
      w4 := Q.reverse.coeff 4, w5 := Q.reverse.coeff 5, w6 := Q.reverse.coeff 6,
      hu1 := hPnn 1, hu2 := hPnn 2, hu3 := hPnn 3, hu4 := hPnn 4, hu5 := hPnn 5,
      hu6 := hPnn 6, hq1 := hQnn 1, hq2 := hQnn 2, hq3 := hQnn 3, hq4 := hQnn 4,
      hq5 := hQnn 5, hq6 := hQnn 6,
      hw1 := by rw [Polynomial.coeff_reverse]; exact hQnn _,
      hw2 := by rw [Polynomial.coeff_reverse]; exact hQnn _,
      hw3 := by rw [Polynomial.coeff_reverse]; exact hQnn _,
      hw4 := by rw [Polynomial.coeff_reverse]; exact hQnn _,
      hw5 := by rw [Polynomial.coeff_reverse]; exact hQnn _,
      hw6 := by rw [Polynomial.coeff_reverse]; exact hQnn _,
      hL1 := hL1, hL2 := hL2, hL3 := hL3, hL4 := hL4, hL5 := hL5, hL6 := hL6,
      hT1 := hT1, hT2 := hT2, hT3 := hT3, hT4 := hT4, hT5 := hT5, hT6 := hT6,
      hZL1 := hZLall.1, hZL2 := hZLall.2.1, hZL3 := hZLall.2.2.1,
      hZL4 := hZLall.2.2.2.1, hZL5 := hZLall.2.2.2.2.1, hZL6 := hZLall.2.2.2.2.2,
      hZT1 := hZTall.1, hZT2 := hZTall.2.1, hZT3 := hZTall.2.2.1,
      hZT4 := hZTall.2.2.2.1, hZT5 := hZTall.2.2.2.2.1,
      hZT6 := hZTall.2.2.2.2.2 }

/-- **End-diagonal classification for normalized septic polynomials.**

Let `P` be a monic septic with constant term `1` and nonnegative coefficients,
and let `Q` be a monic polynomial with nonnegative coefficients and constant
term `1` such that `P * Q` has only `0/1` coefficients.  Then either all six
middle coefficients of `P` are `0/1`, or `(u1,...,u6) = (P.coeff 1,...,P.coeff 6)`
belongs to one of the four families

* `(0, u2, 0, u4, 0, 0)` with `u4 ∈ (0,1)` and `u2 ∈ [0,1]`,
* `(0, 0, u3, 0, u5, 0)` with `u3 ∈ (0,1)` and `u5 ∈ [0,1]`,
* `(0, u2, 0, 0, 0, 0)` with `u2 ∈ (0,1)`,
* `(0, 0, 0, 0, u5, 0)` with `u5 ∈ (0,1)`,

which are exactly the eight `0/1/*` patterns
`0*0000, 00*000, 000*00, 0000*0, 0*0*00, 00*0*0, 010*00, 00*010`. -/
theorem end_diagonal_classification_poly
    (P Q : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7)
    (hQ : Q.Monic) (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∨
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0 ∧
      0 < P.coeff 4 ∧ P.coeff 4 < 1) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 4 = 0 ∧ P.coeff 6 = 0 ∧
      0 < P.coeff 3 ∧ P.coeff 3 < 1) ∨
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 4 = 0 ∧ P.coeff 5 = 0 ∧
      P.coeff 6 = 0 ∧ 0 < P.coeff 2 ∧ P.coeff 2 < 1) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 4 = 0 ∧
      P.coeff 6 = 0 ∧ 0 < P.coeff 5 ∧ P.coeff 5 < 1) := by
  let D : EndDiag := endDiagOf P Q hP hPdeg hQ hPnn hQnn hP0 hQ0 hR
  have hmain := endDiag_allBin_or_shape8 D
  have h7 : P.coeff 7 = 1 := by
    rw [← hPdeg]; exact hP.coeff_natDegree
  rcases hmain with hb | hs
  · left
    have hb1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1 := hb.1
    have hb2 : P.coeff 2 = 0 ∨ P.coeff 2 = 1 := hb.2.1
    have hb3 : P.coeff 3 = 0 ∨ P.coeff 3 = 1 := hb.2.2.1
    have hb4 : P.coeff 4 = 0 ∨ P.coeff 4 = 1 := hb.2.2.2.1
    have hb5 : P.coeff 5 = 0 ∨ P.coeff 5 = 1 := hb.2.2.2.2.1
    have hb6 : P.coeff 6 = 0 ∨ P.coeff 6 = 1 := hb.2.2.2.2.2
    intro i
    by_cases hi : i ≤ 7
    · rw [septic_form P hP hPdeg hP0]
      interval_cases i <;>
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_one, hP0, h7, hb1, hb2, hb3, hb4, hb5, hb6]
    · left
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
  · rcases hs with hA | hA' | hB | hB'
    · exact Or.inr (Or.inl ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1,
        hA.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2.1,
        hA'.2.2.2.2.1, hA'.2.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hB.1, hB.2.1, hB.2.2.1,
        hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hB'.1, hB'.2.1, hB'.2.2.1,
        hB'.2.2.2.1, hB'.2.2.2.2.1, hB'.2.2.2.2.2.1, hB'.2.2.2.2.2.2⟩)))

/-- Explicit eight-pattern form of the end-diagonal classification. -/
theorem end_diagonal_classification_poly_eight
    (P Q : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7)
    (hQ : Q.Monic) (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∨
    (P.coeff 1 = 0 ∧ 0 < P.coeff 2 ∧ P.coeff 2 < 1 ∧ P.coeff 3 = 0 ∧
      P.coeff 4 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ 0 < P.coeff 3 ∧ P.coeff 3 < 1 ∧
      P.coeff 4 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 3 = 0 ∧ 0 < P.coeff 4 ∧
      P.coeff 4 < 1 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 4 = 0 ∧
      0 < P.coeff 5 ∧ P.coeff 5 < 1 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ 0 < P.coeff 2 ∧ P.coeff 2 < 1 ∧ P.coeff 3 = 0 ∧
      0 < P.coeff 4 ∧ P.coeff 4 < 1 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ 0 < P.coeff 3 ∧ P.coeff 3 < 1 ∧
      P.coeff 4 = 0 ∧ 0 < P.coeff 5 ∧ P.coeff 5 < 1 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 1 ∧ P.coeff 3 = 0 ∧ 0 < P.coeff 4 ∧
      P.coeff 4 < 1 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
    (P.coeff 1 = 0 ∧ P.coeff 2 = 0 ∧ 0 < P.coeff 3 ∧ P.coeff 3 < 1 ∧
      P.coeff 4 = 0 ∧ P.coeff 5 = 1 ∧ P.coeff 6 = 0) := by
  have h2le : P.coeff 2 ≤ 1 := by
    have h := hR 2
    rw [septic_form P hP hPdeg hP0, septic_mul_coeff_two Q (P.coeff 1) (P.coeff 2)
      (P.coeff 3) (P.coeff 4) (P.coeff 5) (P.coeff 6), hQ0] at h
    simp only [mul_one] at h
    have h1 : 0 ≤ P.coeff 1 * Q.coeff 1 := mul_nonneg (hPnn 1) (hQnn 1)
    have hq2 : 0 ≤ Q.coeff 2 := hQnn 2
    rcases h with h | h <;> nlinarith [hPnn 2]
  have h5le : P.coeff 5 ≤ 1 := by
    have h := hR 5
    rw [septic_form P hP hPdeg hP0, septic_mul_coeff_five Q (P.coeff 1) (P.coeff 2)
      (P.coeff 3) (P.coeff 4) (P.coeff 5) (P.coeff 6), hQ0] at h
    simp only [mul_one] at h
    have h1 : 0 ≤ P.coeff 1 * Q.coeff 4 := mul_nonneg (hPnn 1) (hQnn 4)
    have h2 : 0 ≤ P.coeff 2 * Q.coeff 3 := mul_nonneg (hPnn 2) (hQnn 3)
    have h3 : 0 ≤ P.coeff 3 * Q.coeff 2 := mul_nonneg (hPnn 3) (hQnn 2)
    have h4 : 0 ≤ P.coeff 4 * Q.coeff 1 := mul_nonneg (hPnn 4) (hQnn 1)
    have hq5 : 0 ≤ Q.coeff 5 := hQnn 5
    rcases h with h | h <;> nlinarith [hPnn 5]
  rcases end_diagonal_classification_poly P Q hP hPdeg hQ hPnn hQnn hP0 hQ0 hR with
    hb | hA | hA' | hB | hB'
  · exact Or.inl hb
  · rcases hA with ⟨h1, h3, h5, h6, h4p, h4l⟩
    by_cases h20 : P.coeff 2 = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h20, h3, h4p, h4l, h5, h6⟩)))
    · by_cases h21 : P.coeff 2 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h1, h21, h3, h4p, h4l, h5, h6⟩)))))))
      · have h2p : 0 < P.coeff 2 := lt_of_le_of_ne (hPnn 2) (Ne.symm h20)
        have h2l : P.coeff 2 < 1 := lt_of_le_of_ne h2le h21
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h1, h2p, h2l, h3, h4p, h4l, h5, h6⟩)))))
  · rcases hA' with ⟨h1, h2, h4, h6, h3p, h3l⟩
    by_cases h50 : P.coeff 5 = 0
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3p, h3l, h4, h50, h6⟩))
    · by_cases h51 : P.coeff 5 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h1, h2, h3p, h3l, h4, h51, h6⟩)))))))
      · have h5p : 0 < P.coeff 5 := lt_of_le_of_ne (hPnn 5) (Ne.symm h50)
        have h5l : P.coeff 5 < 1 := lt_of_le_of_ne h5le h51
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h1, h2, h3p, h3l, h4, h5p, h5l, h6⟩))))))
  · rcases hB with ⟨h1, h3, h4, h5, h6, h2p, h2l⟩
    exact Or.inr (Or.inl ⟨h1, h2p, h2l, h3, h4, h5, h6⟩)
  · rcases hB' with ⟨h1, h2, h3, h4, h6, h5p, h5l⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5p, h5l, h6⟩))))

end PaperScanDeg7Class
