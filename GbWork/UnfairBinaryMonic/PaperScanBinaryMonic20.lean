import Mathlib

open Polynomial
open Finset

/-!
# Degree-seven weld: assembling the unconditional degree-seven theorem

There are no oleans for the large component files, so this file isolates the
*assembly* step.  The record `Deg7Inputs` bundles the exact statements of the
already verified component theorems:

* `cls`      : `PaperScanDeg7Class.end_diagonal_classification_poly_eight` (19)
* `bin_norm` : `PaperScanDeg7.binaryMonic_deg_seven_of_binary_normalized` (9)
* `no_k3`, `no_k4` : `PaperScanDeg7C.no_binary_shape_k3/k4` (11)
* `no_24`, `no_35` : `PaperScanDeg7G.no_binary_shape_24/35` (13)
* `no_k5_high`, `no_k5_mid` : `PaperScanDeg7H.no_binary_shape_k5_high/mid` (14)
* `no_k5_lower` : `PaperScanDeg7I.no_k5_lower` (16)
* `no_k5_upper` : `PaperScanDeg7I.no_k5_upper` (17)
* `no_k5_half`  : `PaperScanDeg7K.no_k5_at_half` (18)
* `no_c2`, `no_c3` : `PaperScanDeg7D.no_binary_shape_c2/c3` (12)
* `k2_dual`     : `PaperScanDeg7K.k2_dual` (18)
* `deg6`        : `PaperScanDeg6.binaryMonic_deg_six` (9)

Given only these inputs, `binaryMonic_deg_seven` below proves the full
unconditional degree-seven theorem:

monic `P Q : ℝ[X]`, `P.natDegree = 7`, nonnegative coefficients, and `P * Q`
with coefficients in `{0, 1}` imply that both `P` and `Q` have coefficients in
`{0, 1}`.

The only new ingredient not present in the component files is the elementary
positive-constant-term normalization `pos_normalize` (if both constant terms
are nonzero, then both equal `1`); it is proved here from scratch.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace PaperScanDeg7Weld

/-- A monic degree-seven polynomial is determined by its coefficients. -/
private lemma eq_septic_of_monic_natDegree_seven
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7) :
    P = X ^ 7 + C (P.coeff 6) * X ^ 6 + C (P.coeff 5) * X ^ 5 +
      C (P.coeff 4) * X ^ 4 + C (P.coeff 3) * X ^ 3 +
      C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp
  | 6 => simp
  | 7 =>
      have h7 : P.coeff 7 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h7, Polynomial.coeff_X_pow]
  | (k + 8) =>
      have hlt : P.natDegree < k + 8 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

/-- **Positive-constant-term normalization for degree seven.**
If monic `P` of degree seven and monic `Q` have nonnegative coefficients,
both constant terms are positive, and `P * Q` is binary, then both constant
terms equal `1`. -/
theorem pos_normalize
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 7)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0pos : 0 < P.coeff 0) (hQ0pos : 0 < Q.coeff 0)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    P.coeff 0 = 1 ∧ Q.coeff 0 = 1 := by
  have hP7 : P.coeff 7 = 1 := by
    rw [← hPdeg]
    exact hP.coeff_natDegree
  have hQm : Q.coeff Q.natDegree = 1 := hQ.coeff_natDegree
  -- constant term equation: `P.coeff 0 * Q.coeff 0 = 1`
  have hde : P.coeff 0 * Q.coeff 0 = 1 := by
    have h := hR 0
    simp only [Polynomial.mul_coeff_zero] at h
    rcases h with h0 | h1
    · exfalso
      have hpos : 0 < P.coeff 0 * Q.coeff 0 := mul_pos hP0pos hQ0pos
      linarith
    · exact h1
  -- `Q.coeff 0 ≤ 1` from the degree-seven coefficient
  have hQ_le : Q.coeff 0 ≤ 1 := by
    have h := hR 7
    have hmem : (7, 0) ∈ antidiagonal 7 := by simp
    have hbound : P.coeff 7 * Q.coeff 0 ≤ (P * Q).coeff 7 := by
      rw [Polynomial.coeff_mul]
      exact Finset.single_le_sum (fun x _ => mul_nonneg (hPnn x.1) (hQnn x.2)) hmem
    rw [hP7, one_mul] at hbound
    rcases h with h0 | h1 <;> linarith [hQ0pos]
  -- `P.coeff 0 ≤ 1` from the top coefficient of `Q`
  have hP_le : P.coeff 0 ≤ 1 := by
    have h := hR Q.natDegree
    have hmem : (0, Q.natDegree) ∈ antidiagonal Q.natDegree := by simp
    have hbound : P.coeff 0 * Q.coeff Q.natDegree ≤ (P * Q).coeff Q.natDegree := by
      rw [Polynomial.coeff_mul]
      exact Finset.single_le_sum (fun x _ => mul_nonneg (hPnn x.1) (hQnn x.2)) hmem
    rw [hQm, mul_one] at hbound
    rcases h with h0 | h1 <;> linarith [hP0pos]
  have hP_one : P.coeff 0 = 1 := by
    have hlt : ¬ P.coeff 0 < 1 := by
      intro hlt
      have hlt' : P.coeff 0 * Q.coeff 0 < 1 * Q.coeff 0 :=
        mul_lt_mul_of_pos_right hlt hQ0pos
      rw [one_mul] at hlt'
      linarith
    exact le_antisymm hP_le (le_of_not_gt hlt)
  have hQ_one : Q.coeff 0 = 1 := by
    have := hde
    rw [hP_one, one_mul] at this
    exact this
  exact ⟨hP_one, hQ_one⟩

/-- Exact statements of the component theorems as a hypothesis record. -/
structure Deg7Inputs where
  /-- `PaperScanDeg7Class.end_diagonal_classification_poly_eight`. -/
  cls :
    ∀ (P Q : Polynomial ℝ), P.Monic → P.natDegree = 7 → Q.Monic →
      (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
      P.coeff 0 = 1 → Q.coeff 0 = 1 →
      (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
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
        P.coeff 4 = 0 ∧ P.coeff 5 = 1 ∧ P.coeff 6 = 0)
  /-- `PaperScanDeg7.binaryMonic_deg_seven_of_binary_normalized`. -/
  bin_norm :
    ∀ (P Q : Polynomial ℝ), P.Monic → Q.Monic → P.natDegree = 7 →
      (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
      P.coeff 0 = 1 → Q.coeff 0 = 1 →
      (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) →
      (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
      (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
        (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1)
  /-- `PaperScanDeg7C.no_binary_shape_k3`. -/
  no_k3 :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), 0 < t → t < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7C.no_binary_shape_k4`. -/
  no_k4 :
    ∀ (Q : Polynomial ℝ), Q.Monic → (∀ i, 0 ≤ Q.coeff i) →
      ∀ (t : ℝ), 0 < t → t < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 4 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 4 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7G.no_binary_shape_24`. -/
  no_24 :
    ∀ (Q : Polynomial ℝ), Q.Monic → (∀ i, 0 ≤ Q.coeff i) →
      ∀ (t s : ℝ), 0 < t → t < 1 → 0 < s → s < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 2 + C s * X ^ 4 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 2 + C s * X ^ 4 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7G.no_binary_shape_35`. -/
  no_35 :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t s : ℝ), 0 < t → t < 1 → 0 < s → s < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 3 + C s * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 3 + C s * X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7H.no_binary_shape_k5_high`. -/
  no_k5_high :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), (1 / 2 : ℝ) < t → t < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7H.no_binary_shape_k5_mid`. -/
  no_k5_mid :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), (1 / 5 : ℝ) < t → t < (1 / 4 : ℝ) →
      (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7I.no_k5_lower`. -/
  no_k5_lower :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), 0 < t → t ≤ (1 / 5 : ℝ) →
      (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7I.no_k5_upper`. -/
  no_k5_upper :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), (1 / 4 : ℝ) ≤ t → t < (1 / 2 : ℝ) →
      (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7K.no_k5_at_half`. -/
  no_k5_half :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      (∀ i, ((X ^ 7 + C (1 / 2 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C (1 / 2 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7D.no_binary_shape_c2`. -/
  no_c2 :
    ∀ (Q : Polynomial ℝ), Q.Monic → (∀ i, 0 ≤ Q.coeff i) →
      ∀ (t : ℝ), 0 < t → t < 1 →
      (∀ i, ((X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7D.no_binary_shape_c3`. -/
  no_c3 :
    ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), 0 < t → t < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 1) → False
  /-- `PaperScanDeg7K.k2_dual`. -/
  k2_dual :
    ∀ (Q : Polynomial ℝ) (t : ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 1) →
      ∃ Q' : Polynomial ℝ, (∀ i, 0 ≤ Q'.coeff i) ∧ Q'.coeff 0 = 1 ∧
        (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q').coeff i = 0 ∨
          ((X ^ 7 + C t * X ^ 5 + C 1) * Q').coeff i = 1)
  /-- `PaperScanDeg6.binaryMonic_deg_six`. -/
  deg6 :
    ∀ (P Q : Polynomial ℝ), P.Monic → Q.Monic → P.natDegree = 6 →
      (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
      (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
      (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
        (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1)

/-- The normalized degree-seven theorem assembled from the classification and
the eight shape eliminations. -/
theorem normalized_weld (h : Deg7Inputs)
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 7)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  -- k = 5 eliminated on all of (0, 1)
  have hk5_all : ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), 0 < t → t < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) → False := by
    intro Q hQnn hQ0 t ht0 ht1 hR
    by_cases hle : t ≤ (1 / 5 : ℝ)
    · exact h.no_k5_lower Q hQnn hQ0 t ht0 hle hR
    · have hgt : (1 / 5 : ℝ) < t := lt_of_not_ge hle
      by_cases hlt : t < (1 / 4 : ℝ)
      · exact h.no_k5_mid Q hQnn hQ0 t hgt hlt hR
      · have hge : (1 / 4 : ℝ) ≤ t := le_of_not_gt hlt
        by_cases hlt2 : t < (1 / 2 : ℝ)
        · exact h.no_k5_upper Q hQnn hQ0 t hge hlt2 hR
        · have hge2 : (1 / 2 : ℝ) ≤ t := le_of_not_gt hlt2
          rcases eq_or_lt_of_le hge2 with heq | hgt2
          · subst heq
            exact h.no_k5_half Q hQnn hQ0 hR
          · exact h.no_k5_high Q hQnn hQ0 t hgt2 ht1 hR
  -- k = 2 eliminated on all of (0, 1) by reversal duality
  have hk2_all : ∀ (Q : Polynomial ℝ), (∀ i, 0 ≤ Q.coeff i) → Q.coeff 0 = 1 →
      ∀ (t : ℝ), 0 < t → t < 1 →
      (∀ i, ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 1) → False := by
    intro Q hQnn hQ0 t ht0 ht1 hR
    obtain ⟨Q', h1, h2, h3⟩ := h.k2_dual Q t hQnn hQ0 hR
    exact hk5_all Q' h1 h2 t ht0 ht1 h3
  have hPform := eq_septic_of_monic_natDegree_seven P hP hPdeg
  rcases h.cls P Q hP hPdeg hQ hPnn hQnn hP0 hQ0 hR with
    hb | hs1 | hs2 | hs3 | hs4 | hs5 | hs6 | hs7 | hs8
  · exact h.bin_norm P Q hP hQ hPdeg hPnn hQnn hP0 hQ0 hb hR
  · -- `0*0000`: `P = X^7 + C t X^2 + C 1`
    rcases hs1 with ⟨h1, h2p, h2l, h3, h4, h5, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 2) * X ^ 2 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h3, h4, h5, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact hk2_all Q hQnn hQ0 (P.coeff 2) h2p h2l hR
  · -- `00*000`: `P = X^7 + C t X^3 + C 1`
    rcases hs2 with ⟨h1, h2, h3p, h3l, h4, h5, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 3) * X ^ 3 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h2, h4, h5, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact h.no_k3 Q hQnn hQ0 (P.coeff 3) h3p h3l hR
  · -- `000*00`: `P = X^7 + C t X^4 + C 1`
    rcases hs3 with ⟨h1, h2, h3, h4p, h4l, h5, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 4) * X ^ 4 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h2, h3, h5, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact h.no_k4 Q hQ hQnn (P.coeff 4) h4p h4l hR
  · -- `0000*0`: `P = X^7 + C t X^5 + C 1`
    rcases hs4 with ⟨h1, h2, h3, h4, h5p, h5l, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 5) * X ^ 5 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h2, h3, h4, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact hk5_all Q hQnn hQ0 (P.coeff 5) h5p h5l hR
  · -- `0*0*00`: `P = X^7 + C t X^2 + C s X^4 + C 1`
    rcases hs5 with ⟨h1, h2p, h2l, h3, h4p, h4l, h5, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 2) * X ^ 2 + C (P.coeff 4) * X ^ 4 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h3, h5, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact h.no_24 Q hQ hQnn (P.coeff 2) (P.coeff 4) h2p h2l h4p h4l hR
  · -- `00*0*0`: `P = X^7 + C t X^3 + C s X^5 + C 1`
    rcases hs6 with ⟨h1, h2, h3p, h3l, h4, h5p, h5l, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 3) * X ^ 3 + C (P.coeff 5) * X ^ 5 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h2, h4, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact h.no_35 Q hQnn hQ0 (P.coeff 3) (P.coeff 5) h3p h3l h5p h5l hR
  · -- `010*00`: `P = X^7 + X^2 + C t X^4 + C 1`
    rcases hs7 with ⟨h1, h2one, h3, h4p, h4l, h5, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + X ^ 2 + C (P.coeff 4) * X ^ 4 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h2one, h3, h5, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact h.no_c2 Q hQ hQnn (P.coeff 4) h4p h4l hR
  · -- `00*010`: `P = X^7 + C t X^3 + X^5 + C 1`
    rcases hs8 with ⟨h1, h2, h3p, h3l, h4, h5one, h6⟩
    exfalso
    have hPeq : P = X ^ 7 + C (P.coeff 3) * X ^ 3 + X ^ 5 + C 1 := by
      conv_lhs => rw [hPform]
      rw [h1, h2, h4, h5one, h6, hP0]
      simp
      try ring
    rw [hPeq] at hR
    exact h.no_c3 Q hQnn hQ0 (P.coeff 3) h3p h3l hR

/-- **Unconditional degree-seven theorem.** Assuming the verified component
theorems bundled in `Deg7Inputs`, if monic real `P Q` have nonnegative
coefficients, `P.natDegree = 7`, and `P * Q` has only coefficients in `{0, 1}`,
then both `P` and `Q` have only coefficients in `{0, 1}`. -/
theorem binaryMonic_deg_seven (h : Deg7Inputs)
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 7)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  by_cases hP0zero : P.coeff 0 = 0
  · -- `P` has zero constant term: `P = X * S`, `S` monic of degree six.
    have hPform := eq_septic_of_monic_natDegree_seven P hP hPdeg
    let S : Polynomial ℝ := X ^ 6 + C (P.coeff 6) * X ^ 5 + C (P.coeff 5) * X ^ 4 +
      C (P.coeff 4) * X ^ 3 + C (P.coeff 3) * X ^ 2 + C (P.coeff 2) * X +
      C (P.coeff 1)
    have hPfac : P = X * S := by
      rw [hPform, hP0zero]
      simp [S]
      ring
    have hSX : (S * X).Monic := by
      rw [mul_comm, ← hPfac]
      exact hP
    have hSmonic : S.Monic := monic_X.of_mul_monic_right hSX
    have hSdeg : S.natDegree = 6 := by
      have hcomm : P = S * X := by rw [hPfac, mul_comm]
      have hSne : S ≠ 0 := hSmonic.ne_zero
      have hn := congrArg Polynomial.natDegree hcomm
      simp only [Polynomial.natDegree_mul_X hSne, hPdeg] at hn
      omega
    have hR' : ∀ i, (S * Q).coeff i = 0 ∨ (S * Q).coeff i = 1 := by
      intro i
      have hc := hR (i + 1)
      have hprod : P * Q = X * (S * Q) := by rw [hPfac]; ring
      have hcoeff : (P * Q).coeff (i + 1) = (S * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at hc
      exact hc
    have hSnn : ∀ i, 0 ≤ S.coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := h.deg6 S Q hSmonic hQ hSdeg hSnn hQnn hR'
    refine ⟨?_, hres.2⟩
    intro i
    rcases i with _ | i
    · left
      rw [hPfac]
      simp
    · have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [hcoef]
      exact hres.1 i
  · -- `P.coeff 0 > 0`.
    have hP0pos : 0 < P.coeff 0 := lt_of_le_of_ne (hPnn 0) (Ne.symm hP0zero)
    -- strip the initial power of `X` from `Q` so its constant term is positive
    have hex : ∃ j, Q.coeff j ≠ 0 :=
      ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
    let t := Nat.find hex
    have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
    have hq_below : ∀ i < t, Q.coeff i = 0 := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi hne
    let Q1 : Polynomial ℝ := divX^[t] Q
    have iterate_coeff : ∀ (r k : ℕ), (divX^[r] Q).coeff k = Q.coeff (k + r) := by
      intro r
      induction r with
      | zero =>
          intro k
          simp
      | succ r ih =>
          intro k
          rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
          congr 1
          omega
    have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := fun k => iterate_coeff t k
    have hQ1q0 : Q1.coeff 0 ≠ 0 := by
      rw [hQ1coeff 0]
      simpa using hqt_ne
    have hQfactor : Q = X ^ t * Q1 := by
      ext i
      by_cases hi : i < t
      · rw [Polynomial.coeff_X_pow_mul']
        rw [if_neg (by omega : ¬ t ≤ i)]
        exact hq_below i hi
      · have hge : t ≤ i := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
        rw [hk, Nat.add_comm t k, Polynomial.coeff_X_pow_mul, hQ1coeff k]
    have hQ1monic : Q1.Monic := by
      have hmul : (X ^ t * Q1).Monic := by
        rw [← hQfactor]
        exact hQ
      exact (monic_X_pow t).of_mul_monic_left hmul
    have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
      intro i
      have hc := hR (i + t)
      have hprod : P * Q = X ^ t * (P * Q1) := by rw [hQfactor]; ring
      have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
        rw [hprod, Polynomial.coeff_X_pow_mul]
      rw [hcoeff] at hc
      exact hc
    have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
      intro i
      rw [hQ1coeff i]
      exact hQnn (i + t)
    have hQ1q0pos : 0 < Q1.coeff 0 := lt_of_le_of_ne (hQ1nn 0) (Ne.symm hQ1q0)
    obtain ⟨hP0_one, hQ1q0_one⟩ :=
      pos_normalize P Q1 hP hQ1monic hPdeg hPnn hQ1nn hP0pos hQ1q0pos hR1
    have hres := normalized_weld h P Q1 hP hQ1monic hPdeg hPnn hQ1nn
      hP0_one hQ1q0_one hR1
    refine ⟨hres.1, ?_⟩
    intro i
    by_cases hi : i < t
    · left
      exact hq_below i hi
    · have hge : t ≤ i := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
      rw [hk]
      have htemp : Q.coeff (t + k) = Q1.coeff k := by
        rw [hQfactor, Nat.add_comm t k, Polynomial.coeff_X_pow_mul]
      rw [htemp]
      exact hres.2 k

end PaperScanDeg7Weld
