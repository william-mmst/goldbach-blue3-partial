import Mathlib

open Polynomial

set_option linter.unusedTactic false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

noncomputable section

namespace PaperScanDeg7H

private lemma pos_of_mul_pos {P c : ℝ} (hc : 0 < c) (h : 0 < c * P) : 0 < P := by nlinarith

private def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then q (n - d) else 0

private lemma coeff_5 (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 5 n + prev Q.coeff 7 n := by
  simp only [prev, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', one_mul]
  split_ifs <;> ring

private lemma forced_val {q S : ℝ} (hq : 0 ≤ q) (hS : 0 < S)
    (h : q + S = 0 ∨ q + S = 1) : q = 1 - S := by
  rcases h with h | h <;> linarith

private lemma forced_neg {q S : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hS : S < 0)
    (h : q + S = 0 ∨ q + S = 1) : q = -S := by
  rcases h with h | h <;> linarith

private lemma kill_gt {q S : ℝ} (hq : 0 ≤ q) (hS : 1 < S)
    (h : q + S = 0 ∨ q + S = 1) : False := by
  rcases h with h | h <;> linarith

private lemma kill_lt {q S : ℝ} (hq1 : q ≤ 1) (hS : S < -1)
    (h : q + S = 0 ∨ q + S = 1) : False := by
  rcases h with h | h <;> linarith

private def HS0 (x : ℝ) : ℝ := x
private lemma HS0_pos {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    0 < HS0 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  rw [show HS0 x = (1 - x) + (2 : ℝ) * (x - 1/2) by unfold HS0; ring]
  positivity
private def HS1 (x : ℝ) : ℝ := 1
private lemma HS1_pos {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    0 < HS1 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  rw [show HS1 x = (1 : ℝ) by unfold HS1; ring]
  positivity
private def HS2 (x : ℝ) : ℝ := -x ^ 2 + x
private lemma HS2_pos {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    0 < HS2 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  rw [show HS2 x = (1 - x) ^ 2 + (2 : ℝ) * (x - 1/2) * (1 - x) by unfold HS2; ring]
  positivity
private def HS3 (x : ℝ) : ℝ := -x + 1
private lemma HS3_pos {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    0 < HS3 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  rw [show HS3 x = (1 - x) by unfold HS3; ring]
  positivity
private def HS4 (x : ℝ) : ℝ := 2 * x ^ 2 - x + 1
private lemma HS4_gt {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    1 < HS4 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  have hP : 0 < HS4 x - 1 := by
    apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
    rw [show ((1 : ℝ)/(2 : ℝ)) * (HS4 x - 1) = (x - 1/2) * (1 - x) + (2 : ℝ) * (x - 1/2) ^ 2 by unfold HS4; ring]
    positivity
  linarith
private def HS5 (x : ℝ) : ℝ := x + 1
private lemma HS5_gt {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    1 < HS5 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  have hP : 0 < HS5 x - 1 := by
    rw [show (HS5 x - 1) = (1 - x) + (2 : ℝ) * (x - 1/2) by unfold HS5; ring]
    positivity
  linarith
private def HS6 (x : ℝ) : ℝ := x ^ 3 - x ^ 2 + x + 1
private lemma HS6_gt {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    1 < HS6 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  have hP : 0 < HS6 x - 1 := by
    rw [show (HS6 x - 1) = (3 : ℝ) * (1 - x) ^ 3 + (2^2*3 : ℝ) * (x - 1/2) * (1 - x) ^ 2 + (2^4 : ℝ) * (x - 1/2) ^ 2 * (1 - x) + (2^3 : ℝ) * (x - 1/2) ^ 3 by unfold HS6; ring]
    positivity
  linarith
private def HS7 (x : ℝ) : ℝ := -x ^ 2 + x + 1
private lemma HS7_gt {x : ℝ} (h0 : 1/2 < x) (h1 : x < 1) :
    1 < HS7 x := by
  have hx : 0 < x - 1/2 := by linarith
  have hy : 0 < 1 - x := by linarith
  have hP : 0 < HS7 x - 1 := by
    rw [show (HS7 x - 1) = (1 - x) ^ 2 + (2 : ℝ) * (x - 1/2) * (1 - x) by unfold HS7; ring]
    positivity
  linarith

theorem no_binary_shape_k5_high (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (hth : (1 / 2 : ℝ) < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  have h0 : 1/2 < t := hth
  have h1 : t < 1 := ht1
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + (t * prev q 5 n + prev q 7 n) = 0 ∨
      q n + (t * prev q 5 n + prev q 7 n) = 1 := by
    intro n
    have h := hR n
    rw [coeff_5 Q t n] at h
    simpa [q, add_assoc, add_left_comm, add_comm] using h
  have hprevnn : ∀ d n : ℕ, 0 ≤ prev q d n := by
    intro d n; unfold prev; split_ifs
    · exact hqnn _
    · norm_num
  have hqle : ∀ n, q n ≤ 1 := by
    intro n
    have h := hrec n
    have hp5 : 0 ≤ t * prev q 5 n := mul_nonneg (le_of_lt ht0) (hprevnn 5 n)
    have hp7 : 0 ≤ prev q 7 n := hprevnn 7 n
    rcases h with h | h <;> linarith
  have hqbin : q 1 = 0 ∨ q 1 = 1 := by simpa [prev] using hrec 1
  rcases hqbin with hq_1_0 | hq_1_1
  ·
    have hqbin : q 2 = 0 ∨ q 2 = 1 := by simpa [prev] using hrec 2
    rcases hqbin with hq_2_0 | hq_2_1
    ·
      have hqbin : q 3 = 0 ∨ q 3 = 1 := by simpa [prev] using hrec 3
      rcases hqbin with hq_3_0 | hq_3_1
      ·
        have hqbin : q 4 = 0 ∨ q 4 = 1 := by simpa [prev] using hrec 4
        rcases hqbin with hq_4_0 | hq_4_1
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = HS0 t := by simp [prev, hq0, HS0] <;> ring
          have hq_5_p : q 5 = 1 - HS0 t := forced_val (hqnn 5) (HS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hqbin : q 6 = 0 ∨ q 6 = 1 := by simpa [prev, hq_1_0] using hrec 6
          rcases hqbin with hq_6_0 | hq_6_1
          ·
            have hS : t * prev q 5 7 + prev q 7 7 = HS1 t := by simp [prev, hq_2_0, hq0, HS1] <;> ring
            have hq_7_p : q 7 = 1 - HS1 t := forced_val (hqnn 7) (HS1_pos h0 h1) (by simpa [hS] using hrec 7)
            have hqbin : q 8 = 0 ∨ q 8 = 1 := by simpa [prev, hq_3_0, hq_1_0] using hrec 8
            rcases hqbin with hq_8_0 | hq_8_1
            ·
              have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
              rcases hqbin with hq_9_0 | hq_9_1
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
                have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hqbin : q 11 = 0 ∨ q 11 = 1 := by simpa [prev, hq_6_0, hq_4_0] using hrec 11
                rcases hqbin with hq_11_0 | hq_11_1
                ·
                  have hS : t * prev q 5 12 + prev q 7 12 = HS3 t := by simp [prev, hq_7_p, hq_5_p, HS3, HS1, HS0] <;> ring
                  have hq_12_p : q 12 = 1 - HS3 t := forced_val (hqnn 12) (HS3_pos h0 h1) (by simpa [hS] using hrec 12)
                  have hS : t * prev q 5 17 + prev q 7 17 = HS4 t := by simp [prev, hq_12_p, hq_10_p, HS4, HS3, HS2] <;> ring
                  exact kill_gt (hqnn 17) (HS4_gt h0 h1) (by simpa [hS] using hrec 17)
                ·
                  have hS : t * prev q 5 12 + prev q 7 12 = HS3 t := by simp [prev, hq_7_p, hq_5_p, HS3, HS1, HS0] <;> ring
                  have hq_12_p : q 12 = 1 - HS3 t := forced_val (hqnn 12) (HS3_pos h0 h1) (by simpa [hS] using hrec 12)
                  have hS : t * prev q 5 17 + prev q 7 17 = HS4 t := by simp [prev, hq_12_p, hq_10_p, HS4, HS3, HS2] <;> ring
                  exact kill_gt (hqnn 17) (HS4_gt h0 h1) (by simpa [hS] using hrec 17)
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
                have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hqbin : q 11 = 0 ∨ q 11 = 1 := by simpa [prev, hq_6_0, hq_4_0] using hrec 11
                rcases hqbin with hq_11_0 | hq_11_1
                ·
                  have hS : t * prev q 5 12 + prev q 7 12 = HS3 t := by simp [prev, hq_7_p, hq_5_p, HS3, HS1, HS0] <;> ring
                  have hq_12_p : q 12 = 1 - HS3 t := forced_val (hqnn 12) (HS3_pos h0 h1) (by simpa [hS] using hrec 12)
                  have hS : t * prev q 5 17 + prev q 7 17 = HS4 t := by simp [prev, hq_12_p, hq_10_p, HS4, HS3, HS2] <;> ring
                  exact kill_gt (hqnn 17) (HS4_gt h0 h1) (by simpa [hS] using hrec 17)
                ·
                  have hS : t * prev q 5 16 + prev q 7 16 = HS5 t := by simp [prev, hq_11_1, hq_9_1, HS5] <;> ring
                  exact kill_gt (hqnn 16) (HS5_gt h0 h1) (by simpa [hS] using hrec 16)
            ·
              have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
              rcases hqbin with hq_9_0 | hq_9_1
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
                have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 15 + prev q 7 15 = HS6 t := by simp [prev, hq_10_p, hq_8_1, HS6, HS2] <;> ring
                exact kill_gt (hqnn 15) (HS6_gt h0 h1) (by simpa [hS] using hrec 15)
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
                have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 15 + prev q 7 15 = HS6 t := by simp [prev, hq_10_p, hq_8_1, HS6, HS2] <;> ring
                exact kill_gt (hqnn 15) (HS6_gt h0 h1) (by simpa [hS] using hrec 15)
          ·
            have hS : t * prev q 5 7 + prev q 7 7 = HS1 t := by simp [prev, hq_2_0, hq0, HS1] <;> ring
            have hq_7_p : q 7 = 1 - HS1 t := forced_val (hqnn 7) (HS1_pos h0 h1) (by simpa [hS] using hrec 7)
            have hqbin : q 8 = 0 ∨ q 8 = 1 := by simpa [prev, hq_3_0, hq_1_0] using hrec 8
            rcases hqbin with hq_8_0 | hq_8_1
            ·
              have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
              rcases hqbin with hq_9_0 | hq_9_1
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
                have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 11 + prev q 7 11 = HS0 t := by simp [prev, hq_6_1, hq_4_0, HS0] <;> ring
                have hq_11_p : q 11 = 1 - HS0 t := forced_val (hqnn 11) (HS0_pos h0 h1) (by simpa [hS] using hrec 11)
                have hS : t * prev q 5 12 + prev q 7 12 = HS3 t := by simp [prev, hq_7_p, hq_5_p, HS3, HS1, HS0] <;> ring
                have hq_12_p : q 12 = 1 - HS3 t := forced_val (hqnn 12) (HS3_pos h0 h1) (by simpa [hS] using hrec 12)
                have hS : t * prev q 5 17 + prev q 7 17 = HS4 t := by simp [prev, hq_12_p, hq_10_p, HS4, HS3, HS2] <;> ring
                exact kill_gt (hqnn 17) (HS4_gt h0 h1) (by simpa [hS] using hrec 17)
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
                have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 11 + prev q 7 11 = HS0 t := by simp [prev, hq_6_1, hq_4_0, HS0] <;> ring
                have hq_11_p : q 11 = 1 - HS0 t := forced_val (hqnn 11) (HS0_pos h0 h1) (by simpa [hS] using hrec 11)
                have hS : t * prev q 5 16 + prev q 7 16 = HS7 t := by simp [prev, hq_11_p, hq_9_1, HS7, HS0] <;> ring
                exact kill_gt (hqnn 16) (HS7_gt h0 h1) (by simpa [hS] using hrec 16)
            ·
              have hS : t * prev q 5 13 + prev q 7 13 = HS5 t := by simp [prev, hq_8_1, hq_6_1, HS5] <;> ring
              exact kill_gt (hqnn 13) (HS5_gt h0 h1) (by simpa [hS] using hrec 13)
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = HS0 t := by simp [prev, hq0, HS0] <;> ring
          have hq_5_p : q 5 = 1 - HS0 t := forced_val (hqnn 5) (HS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hqbin : q 6 = 0 ∨ q 6 = 1 := by simpa [prev, hq_1_0] using hrec 6
          rcases hqbin with hq_6_0 | hq_6_1
          ·
            have hS : t * prev q 5 7 + prev q 7 7 = HS1 t := by simp [prev, hq_2_0, hq0, HS1] <;> ring
            have hq_7_p : q 7 = 1 - HS1 t := forced_val (hqnn 7) (HS1_pos h0 h1) (by simpa [hS] using hrec 7)
            have hqbin : q 8 = 0 ∨ q 8 = 1 := by simpa [prev, hq_3_0, hq_1_0] using hrec 8
            rcases hqbin with hq_8_0 | hq_8_1
            ·
              have hS : t * prev q 5 9 + prev q 7 9 = HS0 t := by simp [prev, hq_4_1, hq_2_0, HS0] <;> ring
              have hq_9_p : q 9 = 1 - HS0 t := forced_val (hqnn 9) (HS0_pos h0 h1) (by simpa [hS] using hrec 9)
              have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
              have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
              have hS : t * prev q 5 11 + prev q 7 11 = HS1 t := by simp [prev, hq_6_0, hq_4_1, HS1] <;> ring
              have hq_11_p : q 11 = 1 - HS1 t := forced_val (hqnn 11) (HS1_pos h0 h1) (by simpa [hS] using hrec 11)
              have hS : t * prev q 5 12 + prev q 7 12 = HS3 t := by simp [prev, hq_7_p, hq_5_p, HS3, HS1, HS0] <;> ring
              have hq_12_p : q 12 = 1 - HS3 t := forced_val (hqnn 12) (HS3_pos h0 h1) (by simpa [hS] using hrec 12)
              have hS : t * prev q 5 17 + prev q 7 17 = HS4 t := by simp [prev, hq_12_p, hq_10_p, HS4, HS3, HS2] <;> ring
              exact kill_gt (hqnn 17) (HS4_gt h0 h1) (by simpa [hS] using hrec 17)
            ·
              have hS : t * prev q 5 9 + prev q 7 9 = HS0 t := by simp [prev, hq_4_1, hq_2_0, HS0] <;> ring
              have hq_9_p : q 9 = 1 - HS0 t := forced_val (hqnn 9) (HS0_pos h0 h1) (by simpa [hS] using hrec 9)
              have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
              have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
              have hS : t * prev q 5 15 + prev q 7 15 = HS6 t := by simp [prev, hq_10_p, hq_8_1, HS6, HS2] <;> ring
              exact kill_gt (hqnn 15) (HS6_gt h0 h1) (by simpa [hS] using hrec 15)
          ·
            have hS : t * prev q 5 11 + prev q 7 11 = HS5 t := by simp [prev, hq_6_1, hq_4_1, HS5] <;> ring
            exact kill_gt (hqnn 11) (HS5_gt h0 h1) (by simpa [hS] using hrec 11)
      ·
        have hqbin : q 4 = 0 ∨ q 4 = 1 := by simpa [prev] using hrec 4
        rcases hqbin with hq_4_0 | hq_4_1
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = HS0 t := by simp [prev, hq0, HS0] <;> ring
          have hq_5_p : q 5 = 1 - HS0 t := forced_val (hqnn 5) (HS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 10 + prev q 7 10 = HS7 t := by simp [prev, hq_5_p, hq_3_1, HS7, HS0] <;> ring
          exact kill_gt (hqnn 10) (HS7_gt h0 h1) (by simpa [hS] using hrec 10)
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = HS0 t := by simp [prev, hq0, HS0] <;> ring
          have hq_5_p : q 5 = 1 - HS0 t := forced_val (hqnn 5) (HS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 10 + prev q 7 10 = HS7 t := by simp [prev, hq_5_p, hq_3_1, HS7, HS0] <;> ring
          exact kill_gt (hqnn 10) (HS7_gt h0 h1) (by simpa [hS] using hrec 10)
    ·
      have hS : t * prev q 5 7 + prev q 7 7 = HS5 t := by simp [prev, hq_2_1, hq0, HS5] <;> ring
      exact kill_gt (hqnn 7) (HS5_gt h0 h1) (by simpa [hS] using hrec 7)
  ·
    have hqbin : q 2 = 0 ∨ q 2 = 1 := by simpa [prev] using hrec 2
    rcases hqbin with hq_2_0 | hq_2_1
    ·
      have hqbin : q 3 = 0 ∨ q 3 = 1 := by simpa [prev] using hrec 3
      rcases hqbin with hq_3_0 | hq_3_1
      ·
        have hqbin : q 4 = 0 ∨ q 4 = 1 := by simpa [prev] using hrec 4
        rcases hqbin with hq_4_0 | hq_4_1
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = HS0 t := by simp [prev, hq0, HS0] <;> ring
          have hq_5_p : q 5 = 1 - HS0 t := forced_val (hqnn 5) (HS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 6 + prev q 7 6 = HS0 t := by simp [prev, hq_1_1, HS0] <;> ring
          have hq_6_p : q 6 = 1 - HS0 t := forced_val (hqnn 6) (HS0_pos h0 h1) (by simpa [hS] using hrec 6)
          have hS : t * prev q 5 7 + prev q 7 7 = HS1 t := by simp [prev, hq_2_0, hq0, HS1] <;> ring
          have hq_7_p : q 7 = 1 - HS1 t := forced_val (hqnn 7) (HS1_pos h0 h1) (by simpa [hS] using hrec 7)
          have hS : t * prev q 5 8 + prev q 7 8 = HS1 t := by simp [prev, hq_3_0, hq_1_1, HS1] <;> ring
          have hq_8_p : q 8 = 1 - HS1 t := forced_val (hqnn 8) (HS1_pos h0 h1) (by simpa [hS] using hrec 8)
          have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
          rcases hqbin with hq_9_0 | hq_9_1
          ·
            have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
            have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
            have hS : t * prev q 5 11 + prev q 7 11 = HS2 t := by simp [prev, hq_6_p, hq_4_0, HS2, HS0] <;> ring
            have hq_11_p : q 11 = 1 - HS2 t := forced_val (hqnn 11) (HS2_pos h0 h1) (by simpa [hS] using hrec 11)
            have hS : t * prev q 5 12 + prev q 7 12 = HS3 t := by simp [prev, hq_7_p, hq_5_p, HS3, HS1, HS0] <;> ring
            have hq_12_p : q 12 = 1 - HS3 t := forced_val (hqnn 12) (HS3_pos h0 h1) (by simpa [hS] using hrec 12)
            have hS : t * prev q 5 17 + prev q 7 17 = HS4 t := by simp [prev, hq_12_p, hq_10_p, HS4, HS3, HS2] <;> ring
            exact kill_gt (hqnn 17) (HS4_gt h0 h1) (by simpa [hS] using hrec 17)
          ·
            have hS : t * prev q 5 10 + prev q 7 10 = HS2 t := by simp [prev, hq_5_p, hq_3_0, HS2, HS0] <;> ring
            have hq_10_p : q 10 = 1 - HS2 t := forced_val (hqnn 10) (HS2_pos h0 h1) (by simpa [hS] using hrec 10)
            have hS : t * prev q 5 11 + prev q 7 11 = HS2 t := by simp [prev, hq_6_p, hq_4_0, HS2, HS0] <;> ring
            have hq_11_p : q 11 = 1 - HS2 t := forced_val (hqnn 11) (HS2_pos h0 h1) (by simpa [hS] using hrec 11)
            have hS : t * prev q 5 16 + prev q 7 16 = HS6 t := by simp [prev, hq_11_p, hq_9_1, HS6, HS2] <;> ring
            exact kill_gt (hqnn 16) (HS6_gt h0 h1) (by simpa [hS] using hrec 16)
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = HS0 t := by simp [prev, hq0, HS0] <;> ring
          have hq_5_p : q 5 = 1 - HS0 t := forced_val (hqnn 5) (HS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 6 + prev q 7 6 = HS0 t := by simp [prev, hq_1_1, HS0] <;> ring
          have hq_6_p : q 6 = 1 - HS0 t := forced_val (hqnn 6) (HS0_pos h0 h1) (by simpa [hS] using hrec 6)
          have hS : t * prev q 5 11 + prev q 7 11 = HS7 t := by simp [prev, hq_6_p, hq_4_1, HS7, HS0] <;> ring
          exact kill_gt (hqnn 11) (HS7_gt h0 h1) (by simpa [hS] using hrec 11)
      ·
        have hS : t * prev q 5 8 + prev q 7 8 = HS5 t := by simp [prev, hq_3_1, hq_1_1, HS5] <;> ring
        exact kill_gt (hqnn 8) (HS5_gt h0 h1) (by simpa [hS] using hrec 8)
    ·
      have hS : t * prev q 5 7 + prev q 7 7 = HS5 t := by simp [prev, hq_2_1, hq0, HS5] <;> ring
      exact kill_gt (hqnn 7) (HS5_gt h0 h1) (by simpa [hS] using hrec 7)

private def MS0 (x : ℝ) : ℝ := x
private lemma MS0_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS0 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS0 x = (2^2 : ℝ) * (1/4 - x) + (5 : ℝ) * (x - 1/5) by unfold MS0; ring]
  positivity
private def MS1 (x : ℝ) : ℝ := 1
private lemma MS1_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS1 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS1 x = (1 : ℝ) by unfold MS1; ring]
  positivity
private def MS2 (x : ℝ) : ℝ := -x ^ 2 + x
private lemma MS2_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS2 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS2 x = (2^6 : ℝ) * (1/4 - x) ^ 2 + (2^2*5*7 : ℝ) * (x - 1/5) * (1/4 - x) + (3*5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS2; ring]
  positivity
private def MS3 (x : ℝ) : ℝ := -x + 1
private lemma MS3_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS3 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS3 x = (2^4 : ℝ) * (1/4 - x) + (3*5 : ℝ) * (x - 1/5) by unfold MS3; ring]
  positivity
private def MS4 (x : ℝ) : ℝ := x ^ 3 - x ^ 2 + x
private lemma MS4_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS4 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS4 x = (2^6*3*7 : ℝ) * (1/4 - x) ^ 3 + (2^5*3^3*5 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^3*5^2*23 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*13 : ℝ) * (x - 1/5) ^ 3 by unfold MS4; ring]
  positivity
private def MS5 (x : ℝ) : ℝ := 2 * x ^ 2 - x + 1
private lemma MS5_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS5 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS5 x = (2^4*11 : ℝ) * (1/4 - x) ^ 2 + (2*5^2*7 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2*7 : ℝ) * (x - 1/5) ^ 2 by unfold MS5; ring]
  positivity
private def MS6 (x : ℝ) : ℝ := -x ^ 4 + x ^ 3 - x ^ 2 + x
private lemma MS6_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS6 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS6 x = (2^11*13 : ℝ) * (1/4 - x) ^ 4 + (2^7*5^3*7 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^7*5^3*11 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^4*7^2 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (3*5^4*17 : ℝ) * (x - 1/5) ^ 4 by unfold MS6; ring]
  positivity
private def MS7 (x : ℝ) : ℝ := -3 * x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS7_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS7 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS7 x = (2^6*107 : ℝ) * (1/4 - x) ^ 3 + (2^5*5*127 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*3*5^2*67 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*53 : ℝ) * (x - 1/5) ^ 3 by unfold MS7; ring]
  positivity
private def MS8 (x : ℝ) : ℝ := -3 * x ^ 2 + 2 * x
private lemma MS8_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS8 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS8 x = (2^4*7 : ℝ) * (1/4 - x) ^ 2 + (2^4*3*5 : ℝ) * (x - 1/5) * (1/4 - x) + (5^3 : ℝ) * (x - 1/5) ^ 2 by unfold MS8; ring]
  positivity
private def MS9 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x
private lemma MS9_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS9 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS9 x = (2^10*521 : ℝ) * (1/4 - x) ^ 5 + (2^8*5*13*167 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^7*5^3*19^2 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^4*599 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^5*31 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^6*41 : ℝ) * (x - 1/5) ^ 5 by unfold MS9; ring]
  positivity
private def MS10 (x : ℝ) : ℝ := 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS10_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS10 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS10 x = (2^6*7^2*11 : ℝ) * (1/4 - x) ^ 4 + (2^5*5*857 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*5^3*409 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (5^4*7*31 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (2*3^3*5^4 : ℝ) * (x - 1/5) ^ 4 by unfold MS10; ring]
  positivity
private def MS11 (x : ℝ) : ℝ := 6 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS11_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS11 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS11 x = (2^7*3^2 : ℝ) * (1/4 - x) ^ 3 + (2^5*5*23 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*3*5^2*13 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*11 : ℝ) * (x - 1/5) ^ 3 by unfold MS11; ring]
  positivity
private def MS12 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x
private lemma MS12_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS12 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS12 x = (2^14*3*7*31 : ℝ) * (1/4 - x) ^ 6 + (2^10*3^3*5*479 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^8*5^2*7*11*347 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^4*5879 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*3*5^5*7*173 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*3*5^5*1993 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (3^2*5^6*7*13 : ℝ) * (x - 1/5) ^ 6 by unfold MS12; ring]
  positivity
private def MS13 (x : ℝ) : ℝ := 4 * x ^ 2 - 2 * x + 1
private lemma MS13_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS13 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS13 x = (2^2*19 : ℝ) * (1/4 - x) ^ 2 + (2*3*5^2 : ℝ) * (x - 1/5) * (1/4 - x) + (3*5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS13; ring]
  positivity
private def MS14 (x : ℝ) : ℝ := -5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS14_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS14 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS14 x = (2^11*269 : ℝ) * (1/4 - x) ^ 5 + (2^8*3^2*29*41 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*3*5*7*811 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^3*2711 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^4*13*83 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^4*859 : ℝ) * (x - 1/5) ^ 5 by unfold MS14; ring]
  positivity
private def MS15 (x : ℝ) : ℝ := -10 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS15_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS15 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS15 x = (2^7*5*7 : ℝ) * (1/4 - x) ^ 4 + (2^5*11*53 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^3*5^3*29 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2*3*5^2*7*19 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^3*41 : ℝ) * (x - 1/5) ^ 4 by unfold MS15; ring]
  positivity
private def MS16 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x
private lemma MS16_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS16 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS16 x = (2^14*29*449 : ℝ) * (1/4 - x) ^ 7 + (2^16*5*13*19^2 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^12*5^2*46337 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*126943 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*3^3*5^5*193 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*3*5^5*2137 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*14009 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*29*113 : ℝ) * (x - 1/5) ^ 7 by unfold MS16; ring]
  positivity
private def MS17 (x : ℝ) : ℝ := -10 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS17_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS17 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS17 x = (2^5*19 : ℝ) * (1/4 - x) ^ 3 + (2^8*7 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^5*5*11 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^2*23 : ℝ) * (x - 1/5) ^ 3 by unfold MS17; ring]
  positivity
private def MS18 (x : ℝ) : ℝ := 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS18_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS18 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS18 x = (2^15*29^2 : ℝ) * (1/4 - x) ^ 6 + (2^9*5*64301 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^7*3*5^2*42683 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^5*5^3*13*10463 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^3*3*5^5*5419 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2*3^2*5^5*2879 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*1721 : ℝ) * (x - 1/5) ^ 6 by unfold MS18; ring]
  positivity
private def MS19 (x : ℝ) : ℝ := -5 * x ^ 2 + 3 * x
private lemma MS19_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS19 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS19 x = (2^5 : ℝ) * (1/4 - x) ^ 2 + (2^2*17 : ℝ) * (x - 1/5) * (1/4 - x) + (5*7 : ℝ) * (x - 1/5) ^ 2 by unfold MS19; ring]
  positivity
private def MS20 (x : ℝ) : ℝ := 15 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS20_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS20 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS20 x = (2^10*3*59 : ℝ) * (1/4 - x) ^ 5 + (2^9*3*13*47 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5*11*19*29 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^2*1667 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^4*5^4*103 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3*5^4*113 : ℝ) * (x - 1/5) ^ 5 by unfold MS20; ring]
  positivity
private def MS21 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 1
private lemma MS21_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS21 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS21 x = (2^18*3^2*17*617 : ℝ) * (1/4 - x) ^ 8 + (2^14*5*1499*1609 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^14*5^2*13*129607 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*3*5^3*61*29401 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*599*8963 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*17*127*397 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*3*5^6*43*10607 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^8*13*9601 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3*5^8*20753 : ℝ) * (x - 1/5) ^ 8 by unfold MS21; ring]
  positivity
private def MS22 (x : ℝ) : ℝ := 20 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS22_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS22 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2*5 : ℝ)) * MS22 x = (2^11*3 : ℝ) * (1/4 - x) ^ 4 + (2^4*1523 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*3*5^2*11^2 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (3^2*5^2*107 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (2^4*3*5^3 : ℝ) * (x - 1/5) ^ 4 by unfold MS22; ring]
  positivity
private def MS23 (x : ℝ) : ℝ := -7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS23_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS23 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS23 x = (2^14*67273 : ℝ) * (1/4 - x) ^ 7 + (2^16*5^2*4691 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^11*5^2*7*107*599 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*43*83*167 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^10*3^2*5^4*6599 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^6*3*5^5*37879 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^2*5^7*37*653 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (3^2*5^7*11*139 : ℝ) * (x - 1/5) ^ 7 by unfold MS23; ring]
  positivity
private def MS24 (x : ℝ) : ℝ := 15 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS24_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS24 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS24 x = (2^6*3^2 : ℝ) * (1/4 - x) ^ 3 + (2^5*3*19 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^7*3*5 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (3^3*5^2 : ℝ) * (x - 1/5) ^ 3 by unfold MS24; ring]
  positivity
private def MS25 (x : ℝ) : ℝ := -21 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS25_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS25 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS25 x = (2^12*4409 : ℝ) * (1/4 - x) ^ 6 + (2^10*5*21773 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^10*3*5^2*3727 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^3*13*53*71 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^5*3*5^4*5009 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^3*3*5^5*11*149 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*13*103 : ℝ) * (x - 1/5) ^ 6 by unfold MS25; ring]
  positivity
private def MS26 (x : ℝ) : ℝ := x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 + 5 * x ^ 2 - 3 * x + 1
private lemma MS26_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS26 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS26 x = (2^25*9257 : ℝ) * (1/4 - x) ^ 9 + (2^16*5^2*79*21419 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^15*5^3*131*20507 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^13*5^4*137*36341 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^13*5^5*163*9103 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^9*5^5*23598671 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^7*5^7*73*34297 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^4*5^7*8543329 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^4*5^8*7*60773 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (5^9*11*71*193 : ℝ) * (x - 1/5) ^ 9 by unfold MS26; ring]
  positivity
private def MS27 (x : ℝ) : ℝ := -35 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS27_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS27 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS27 x = (2^10*3^2*53 : ℝ) * (1/4 - x) ^ 5 + (2^12*3*197 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5*7*2143 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^2*3967 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^3*4721 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^4*7*107 : ℝ) * (x - 1/5) ^ 5 by unfold MS27; ring]
  positivity
private def MS28 (x : ℝ) : ℝ := 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2
private lemma MS28_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS28 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS28 x = (2^14*23873 : ℝ) * (1/4 - x) ^ 8 + (2^12*3^2*5*17909 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^11*5^2*11*17*31*41 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*5^3*43*71*131 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*3^3*5^4*3889 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*5^5*47*2999 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^2*5^6*7*41*823 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (5^7*56473 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^10*59 : ℝ) * (x - 1/5) ^ 8 by unfold MS28; ring]
  positivity
private def MS29 (x : ℝ) : ℝ := -35 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS29_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS29 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS29 x = (2^8*3^2*5 : ℝ) * (1/4 - x) ^ 4 + (2^6*743 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^4*3*5^2*61 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^3*3*5^2*83 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^3*101 : ℝ) * (x - 1/5) ^ 4 by unfold MS29; ring]
  positivity
private def MS30 (x : ℝ) : ℝ := 28 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS30_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS30 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS30 x = (2^14*3^2*613 : ℝ) * (1/4 - x) ^ 7 + (2^10*3*5*42221 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^8*5^2*11*19*1489 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^6*3*5^3*67*2111 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^4*5^4*23*15077 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^4*3^3*5^5*11^2*13 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2*5^6*23099 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^8*269 : ℝ) * (x - 1/5) ^ 7 by unfold MS30; ring]
  positivity
private def MS31 (x : ℝ) : ℝ := -36 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS31_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS31 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS31 x - 1 := by
    apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
    rw [show ((1 : ℝ)/(2^2 : ℝ)) * (MS31 x - 1) = (2^17*3^3*149 : ℝ) * (1/4 - x) ^ 8 + (2^12*3^3*5*19*401 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^11*5^2*287141 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*5^3*13*29*1213 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^7*5^4*7*64921 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^4*5^5*17^2*1997 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^2*5^6*228677 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (3*5^7*17231 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (2^2*5^8*11*29 : ℝ) * (x - 1/5) ^ 8 by unfold MS31; ring]
    positivity
  linarith
private def MS32 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x + 1
private lemma MS32_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS32 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS32 x - 1 := by
    rw [show (MS32 x - 1) = (2^14*29*449 : ℝ) * (1/4 - x) ^ 7 + (2^16*5*13*19^2 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^12*5^2*46337 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*126943 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*3^3*5^5*193 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*3*5^5*2137 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*14009 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*29*113 : ℝ) * (x - 1/5) ^ 7 by unfold MS32; ring]
    positivity
  linarith
private def MS33 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x + 1
private lemma MS33_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS33 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS33 x - 1 := by
    rw [show (MS33 x - 1) = (2^14*3*7*31 : ℝ) * (1/4 - x) ^ 6 + (2^10*3^3*5*479 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^8*5^2*7*11*347 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^4*5879 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*3*5^5*7*173 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*3*5^5*1993 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (3^2*5^6*7*13 : ℝ) * (x - 1/5) ^ 6 by unfold MS33; ring]
    positivity
  linarith
private def MS34 (x : ℝ) : ℝ := 3 * x ^ 2 - 2 * x + 1
private lemma MS34_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS34 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS34 x = (2^5*3^2 : ℝ) * (1/4 - x) ^ 2 + (2^4*5*7 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2*11 : ℝ) * (x - 1/5) ^ 2 by unfold MS34; ring]
  positivity
private def MS35 (x : ℝ) : ℝ := -9 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS35_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS35 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS35 x = (2^11*3 : ℝ) * (1/4 - x) ^ 3 + (2^4*5*227 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^2*179 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*47 : ℝ) * (x - 1/5) ^ 3 by unfold MS35; ring]
  positivity
private def MS36 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x
private lemma MS36_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS36 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS36 x = (2^20*13*313 : ℝ) * (1/4 - x) ^ 8 + (2^16*5*17*6287 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^15*5^2*163*941 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*43*103*227 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*1028837 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*168323 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^6*275183 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*128449 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3*5^8*17*257 : ℝ) * (x - 1/5) ^ 8 by unfold MS36; ring]
  positivity
private def MS37 (x : ℝ) : ℝ := 19 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS37_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS37 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS37 x = (2^8*479 : ℝ) * (1/4 - x) ^ 4 + (2^6*5*7^2*31 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^4*3^3*5^2*67 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^3*7*137 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^4*191 : ℝ) * (x - 1/5) ^ 4 by unfold MS37; ring]
  positivity
private def MS38 (x : ℝ) : ℝ := 12 * x ^ 3 - 8 * x ^ 2 + 3 * x
private lemma MS38_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS38 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS38 x = (2^4*47 : ℝ) * (1/4 - x) ^ 3 + (2^2*5*7*17 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^4 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*7 : ℝ) * (x - 1/5) ^ 3 by unfold MS38; ring]
  positivity
private def MS39 (x : ℝ) : ℝ := x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS39_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS39 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS39 x = (2^18*3^2*317*607 : ℝ) * (1/4 - x) ^ 9 + (2^16*5^2*59*42239 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^14*5^3*59*135101 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^13*5^4*919*8093 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^13*5^5*31*79*911 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^9*5^5*1459*24469 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^7*5^7*3809153 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^4*5^7*13066337 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^4*3*5^8*11^2*1801 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (3*5^9*77551 : ℝ) * (x - 1/5) ^ 9 by unfold MS39; ring]
  positivity
private def MS40 (x : ℝ) : ℝ := -34 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS40_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS40 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS40 x = (2^10*1193 : ℝ) * (1/4 - x) ^ 5 + (2^7*5*9461 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^5*5^2*17*883 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^3*5^3*43*277 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^4*17*139 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3*5^8 : ℝ) * (x - 1/5) ^ 5 by unfold MS40; ring]
  positivity
private def MS41 (x : ℝ) : ℝ := 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - x + 1
private lemma MS41_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS41 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS41 x = (2^14*336373 : ℝ) * (1/4 - x) ^ 8 + (2^14*5*7*19*37*109 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^11*5^2*2993927 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*5^3*17*280879 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*113*10531 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*5^5*1518553 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^2*5^6*7*401*863 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (5^7*552089 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*13763 : ℝ) * (x - 1/5) ^ 8 by unfold MS41; ring]
  positivity
private def MS42 (x : ℝ) : ℝ := -31 * x ^ 4 + 21 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS42_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS42 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS42 x = (2^13*7 : ℝ) * (1/4 - x) ^ 4 + (2^8*5^2*37 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^8*3*5^2*19 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^3*7*71 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^4*101 : ℝ) * (x - 1/5) ^ 4 by unfold MS42; ring]
  positivity
private def MS43 (x : ℝ) : ℝ := -x ^ 10 + x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 - 14 * x ^ 3 + 9 * x ^ 2 - 3 * x + 1
private lemma MS43_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS43 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS43 x = (2^25*197347 : ℝ) * (1/4 - x) ^ 10 + (2^19*5*13*29*66431 : ℝ) * (x - 1/5) * (1/4 - x) ^ 9 + (2^19*5^4*281*3181 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 8 + (2^14*5^4*11*1289*5333 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 7 + (2^13*5^5*257*204161 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 6 + (2^11*5^5*191*733*1783 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 5 + (2^11*5^6*41230451 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 4 + (2^6*5^8*41*728809 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 3 + (2^4*3*5^9*2960189 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 2 + (2^2*3*5^9*7*372299 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) + (5^11*123863 : ℝ) * (x - 1/5) ^ 10 by unfold MS43; ring]
  positivity
private def MS44 (x : ℝ) : ℝ := 55 * x ^ 6 - 40 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS44_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS44 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS44 x = (2^12*3*797 : ℝ) * (1/4 - x) ^ 6 + (2^10*5*13*877 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^11*3*5*4721 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*3^2*5^2*13^2*79 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*3*5^3*11*41*53 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^3*5^4*7^2*233 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^5*7*433 : ℝ) * (x - 1/5) ^ 6 by unfold MS44; ring]
  positivity
private def MS45 (x : ℝ) : ℝ := -9 * x ^ 9 + 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 - x ^ 2 + x
private lemma MS45_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS45 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS45 x = (2^19*137803 : ℝ) * (1/4 - x) ^ 9 + (2^16*5*31*37*1753 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^14*5^3*829*1571 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^13*5^4*7*29*6053 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^11*5^5*97*15349 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^9*5^5*13*23*20089 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^6*5^6*6455017 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^4*3^2*5^7*61*4057 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^2*5^8*447823 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (3*5^11*13*41 : ℝ) * (x - 1/5) ^ 9 by unfold MS45; ring]
  positivity
private def MS46 (x : ℝ) : ℝ := 65 * x ^ 5 - 45 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS46_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS46 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS46 x = (2^12*3*19 : ℝ) * (1/4 - x) ^ 5 + (2^10*5^2*47 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*3*5*2579 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^7*3*5^3*53 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^4*5^3*653 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3*5^4*11*13 : ℝ) * (x - 1/5) ^ 5 by unfold MS46; ring]
  positivity
private def MS47 (x : ℝ) : ℝ := -36 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS47_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS47 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS47 x = (2^14*47*2347 : ℝ) * (1/4 - x) ^ 8 + (2^13*3*5*120223 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^11*5^2*167*6173 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*3*5^3*560767 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^7*5^4*7*257*953 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^4*3*5^5*744911 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^2*5^6*909637 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (3^3*5^7*41*191 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (2^2*5^8*17*79 : ℝ) * (x - 1/5) ^ 8 by unfold MS47; ring]
  positivity
private def MS48 (x : ℝ) : ℝ := 45 * x ^ 9 - 37 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - x ^ 2 + 1
private lemma MS48_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS48 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS48 x - 1 := by
    apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
    rw [show ((1 : ℝ)/(5 : ℝ)) * (MS48 x - 1) = (2^19*3*157 : ℝ) * (1/4 - x) ^ 9 + (2^16*109*443 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^14*5^2*41017 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^13*5^2*487*499 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^11*5^3*358987 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^8*5^4*691151 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^6*3*5^5*7*20753 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^4*5^6*43*4051 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^4*5^7*10037 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (5^8*4073 : ℝ) * (x - 1/5) ^ 9 by unfold MS48; ring]
    positivity
  linarith
private def MS49 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x + 1
private lemma MS49_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS49 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS49 x - 1 := by
    rw [show (MS49 x - 1) = (2^20*13*313 : ℝ) * (1/4 - x) ^ 8 + (2^16*5*17*6287 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^15*5^2*163*941 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*43*103*227 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*1028837 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*168323 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^6*275183 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*128449 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3*5^8*17*257 : ℝ) * (x - 1/5) ^ 8 by unfold MS49; ring]
    positivity
  linarith
private def MS50 (x : ℝ) : ℝ := x + 1
private lemma MS50_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS50 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS50 x - 1 := by
    rw [show (MS50 x - 1) = (2^2 : ℝ) * (1/4 - x) + (5 : ℝ) * (x - 1/5) by unfold MS50; ring]
    positivity
  linarith
private def MS51 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + x + 1
private lemma MS51_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS51 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS51 x - 1 := by
    rw [show (MS51 x - 1) = (2^10*521 : ℝ) * (1/4 - x) ^ 5 + (2^8*5*13*167 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^7*5^3*19^2 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^4*599 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^5*31 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^6*41 : ℝ) * (x - 1/5) ^ 5 by unfold MS51; ring]
    positivity
  linarith
private def MS52 (x : ℝ) : ℝ := -x ^ 2 + 1
private lemma MS52_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS52 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS52 x = (2^7*3 : ℝ) * (1/4 - x) ^ 2 + (2^3*5*19 : ℝ) * (x - 1/5) * (1/4 - x) + (3*5^3 : ℝ) * (x - 1/5) ^ 2 by unfold MS52; ring]
  positivity
private def MS53 (x : ℝ) : ℝ := x ^ 3 + 3 * x ^ 2 - 2 * x + 1
private lemma MS53_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS53 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS53 x = (2^6*7*13 : ℝ) * (1/4 - x) ^ 3 + (2^4*5^2*43 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^3*5^3*17 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (3^2*5^4 : ℝ) * (x - 1/5) ^ 3 by unfold MS53; ring]
  positivity
private def MS54 (x : ℝ) : ℝ := 2 * x ^ 2
private lemma MS54_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS54 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS54 x = (2^4 : ℝ) * (1/4 - x) ^ 2 + (2^3*5 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS54; ring]
  positivity
private def MS55 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 2 * x
private lemma MS55_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS55 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS55 x = (2^15*14323 : ℝ) * (1/4 - x) ^ 7 + (2^12*5*165713 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^12*5^2*102587 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*3^2*5^3*31327 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*5^5*17*683 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*3*5^5*17*281 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*89*353 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*73*101 : ℝ) * (x - 1/5) ^ 7 by unfold MS55; ring]
  positivity
private def MS56 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS56_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS56 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS56 x - 1 := by
    rw [show (MS56 x - 1) = (2^16*18229 : ℝ) * (1/4 - x) ^ 8 + (2^15*5*7*17*457 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^12*5^2*7*13*3079 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*23*8821 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*7*23*1117 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*17*1459 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^6*7^2*11*61 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*13*17*53 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3^2*5^8*7*13 : ℝ) * (x - 1/5) ^ 8 by unfold MS56; ring]
    positivity
  linarith
private def MS57 (x : ℝ) : ℝ := 2 * x
private lemma MS57_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS57 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS57 x = (2^2 : ℝ) * (1/4 - x) + (5 : ℝ) * (x - 1/5) by unfold MS57; ring]
  positivity
private def MS58 (x : ℝ) : ℝ := -4 * x ^ 2 + 2 * x
private lemma MS58_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS58 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS58 x = (2^3*3 : ℝ) * (1/4 - x) ^ 2 + (2*5^2 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS58; ring]
  positivity
private def MS59 (x : ℝ) : ℝ := -2 * x + 1
private lemma MS59_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS59 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS59 x = (2*3 : ℝ) * (1/4 - x) + (5 : ℝ) * (x - 1/5) by unfold MS59; ring]
  positivity
private def MS60 (x : ℝ) : ℝ := 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS60_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS60 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS60 x = (2^6*37 : ℝ) * (1/4 - x) ^ 3 + (2^4*5^2*19 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*3^4*5^2 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*23 : ℝ) * (x - 1/5) ^ 3 by unfold MS60; ring]
  positivity
private def MS61 (x : ℝ) : ℝ := 6 * x ^ 2 - 2 * x + 1
private lemma MS61_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS61 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS61 x = (2^3*3*7 : ℝ) * (1/4 - x) ^ 2 + (2^2*5*17 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2*7 : ℝ) * (x - 1/5) ^ 2 by unfold MS61; ring]
  positivity
private def MS62 (x : ℝ) : ℝ := -11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS62_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS62 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS62 x = (2^9*3*29 : ℝ) * (1/4 - x) ^ 4 + (2^6*3*5*193 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^4*5^2*719 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^4*79 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (3^4*5^4 : ℝ) * (x - 1/5) ^ 4 by unfold MS62; ring]
  positivity
private def MS63 (x : ℝ) : ℝ := -13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS63_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS63 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS63 x = (2^8*23 : ℝ) * (1/4 - x) ^ 3 + (2^4*5^2*43 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^2*167 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*43 : ℝ) * (x - 1/5) ^ 3 by unfold MS63; ring]
  positivity
private def MS64 (x : ℝ) : ℝ := -8 * x ^ 2 + 3 * x
private lemma MS64_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS64 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS64 x = (2^2*7 : ℝ) * (1/4 - x) ^ 2 + (5*11 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS64; ring]
  positivity
private def MS65 (x : ℝ) : ℝ := 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS65_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS65 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS65 x = (2^9*443 : ℝ) * (1/4 - x) ^ 5 + (2^6*5*3671 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^4*5^2*13*467 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^2*5^3*5011 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (5^5*7*59 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^6*17 : ℝ) * (x - 1/5) ^ 5 by unfold MS65; ring]
  positivity
private def MS66 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 - x + 1
private lemma MS66_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS66 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS66 x = (2^16*299479 : ℝ) * (1/4 - x) ^ 8 + (2^15*5*948133 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^17*3*5^2*54709 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*97*42839 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*4108837 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*3*5^5*216641 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^6*37*27779 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*11*13*17*191 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^11*367 : ℝ) * (x - 1/5) ^ 8 by unfold MS66; ring]
  positivity
private def MS67 (x : ℝ) : ℝ := 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS67_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS67 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS67 x = (2^8*11^2 : ℝ) * (1/4 - x) ^ 4 + (2^4*3^4*5*19 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*3*5^2*613 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (5^3*11*89 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^4*7^2 : ℝ) * (x - 1/5) ^ 4 by unfold MS67; ring]
  positivity
private def MS68 (x : ℝ) : ℝ := 21 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS68_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS68 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS68 x = (2^6*3*17 : ℝ) * (1/4 - x) ^ 3 + (2^6*3*5*11 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^3*3*5^2*19 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (3*5^3*11 : ℝ) * (x - 1/5) ^ 3 by unfold MS68; ring]
  positivity
private def MS69 (x : ℝ) : ℝ := -22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS69_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS69 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS69 x = (2^14*19*29 : ℝ) * (1/4 - x) ^ 6 + (2^9*5*21767 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^7*3*5^2*7*2129 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^5*5^3*107*457 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^3*3*5^4*17*19*31 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^3*3^3*5^5*7*13 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (3*5^6*223 : ℝ) * (x - 1/5) ^ 6 by unfold MS69; ring]
  positivity
private def MS70 (x : ℝ) : ℝ := x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 + 9 * x ^ 2 - 3 * x + 1
private lemma MS70_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS70 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS70 x = (2^20*3*124783 : ℝ) * (1/4 - x) ^ 9 + (2^16*3^3*5^2*80263 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^15*5^3*59*59113 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^13*5^4*227*28871 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^13*3*5^5*17*38839 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^9*5^5*31953871 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^7*5^8*83*8287 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^4*3^2*5^8*264581 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^4*3*5^8*200513 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (5^9*23*9403 : ℝ) * (x - 1/5) ^ 9 by unfold MS70; ring]
  positivity
private def MS71 (x : ℝ) : ℝ := -40 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS71_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS71 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^3*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^3*5 : ℝ)) * MS71 x = (2^9*7*17 : ℝ) * (1/4 - x) ^ 5 + (2^5*9431 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^3*5*14951 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2*5^2*7*1693 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^3*587 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3*5^4*31 : ℝ) * (x - 1/5) ^ 5 by unfold MS71; ring]
  positivity
private def MS72 (x : ℝ) : ℝ := 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 + x
private lemma MS72_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS72 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS72 x = (2^15*13*3923 : ℝ) * (1/4 - x) ^ 8 + (2^13*3*5*13*8677 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^11*5^2*17*57731 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*5^3*1624943 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*3^2*5^4*23*2029 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*5^5*83*6691 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^2*5^6*7*131023 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (5^7*216217 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3^2*5^8*619 : ℝ) * (x - 1/5) ^ 8 by unfold MS72; ring]
  positivity
private def MS73 (x : ℝ) : ℝ := -45 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS73_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS73 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS73 x = (2^8*43 : ℝ) * (1/4 - x) ^ 4 + (2^6*19*37 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^4*3^2*5^2*19 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^3*5^2*229 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^3*7*13 : ℝ) * (x - 1/5) ^ 4 by unfold MS73; ring]
  positivity
private def MS74 (x : ℝ) : ℝ := 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS74_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS74 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS74 x = (2^14*29*761 : ℝ) * (1/4 - x) ^ 7 + (2^13*5^2*53*239 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^11*5^2*61*2551 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*13*19*859 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^7*3^2*5^4*19267 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^4*3*5^6*47*241 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^2*5^7*9241 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*5381 : ℝ) * (x - 1/5) ^ 7 by unfold MS74; ring]
  positivity
private def MS75 (x : ℝ) : ℝ := -x ^ 10 + x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 - 30 * x ^ 3 + 12 * x ^ 2 - 3 * x + 1
private lemma MS75_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS75 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS75 x = (2^20*3*7*23*37*349 : ℝ) * (1/4 - x) ^ 10 + (2^20*5*29*423989 : ℝ) * (x - 1/5) * (1/4 - x) ^ 9 + (2^16*5^4*17*410339 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 8 + (2^14*3*5^4*2039*11971 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 7 + (2^13*5^5*50397377 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 6 + (2^11*5^5*2017*117797 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 5 + (2^11*3*5^6*3469*3733 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 4 + (2^6*5^7*181*593*1297 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 3 + (2^4*3*5^8*769*17713 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 2 + (2^2*5^9*7097383 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) + (3^2*5^10*37*1663 : ℝ) * (x - 1/5) ^ 10 by unfold MS75; ring]
  positivity
private def MS76 (x : ℝ) : ℝ := 62 * x ^ 6 - 40 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS76_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS76 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS76 x = (2^12*5981 : ℝ) * (1/4 - x) ^ 6 + (2^9*5*57047 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^7*3^2*5^2*12601 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^5*5^3*120299 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*3*5^4*11969 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^3*5^5*7*19*43 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*7^2*31 : ℝ) * (x - 1/5) ^ 6 by unfold MS76; ring]
  positivity
private def MS77 (x : ℝ) : ℝ := -9 * x ^ 9 + 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 - 10 * x ^ 2 + 4 * x
private lemma MS77_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS77 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS77 x = (2^20*379*491 : ℝ) * (1/4 - x) ^ 9 + (2^22*5*7*17*701 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^15*5^3*11*103*1499 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^13*5^4*7*449287 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^11*5^5*11*37*67*137 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^9*5^5*37*398903 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^6*5^6*53*292709 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^4*3*5^7*641*2719 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^2*5^8*227*4517 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (3^3*5^9*3301 : ℝ) * (x - 1/5) ^ 9 by unfold MS77; ring]
  positivity
private def MS78 (x : ℝ) : ℝ := 85 * x ^ 5 - 46 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS78_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS78 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS78 x = (2^10*3*7*11 : ℝ) * (1/4 - x) ^ 5 + (2^11*3*199 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5*13*607 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^6*3^2*5^2*181 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*3^2*5^3*13*23 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^5*89 : ℝ) * (x - 1/5) ^ 5 by unfold MS78; ring]
  positivity
private def MS79 (x : ℝ) : ℝ := -37 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 1
private lemma MS79_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS79 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS79 x = (2^16*344683 : ℝ) * (1/4 - x) ^ 8 + (2^22*5^2*29*59 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^13*3^2*5^2*338153 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*4832273 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^11*5^4*7*83*2063 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*3*5^5*11*29*6361 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^4*3^2*5^6*179*1499 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*547301 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3*5^9*3617 : ℝ) * (x - 1/5) ^ 8 by unfold MS79; ring]
  positivity
private def MS80 (x : ℝ) : ℝ := x ^ 11 - x ^ 10 + x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 + 75 * x ^ 4 - 34 * x ^ 3 + 12 * x ^ 2 - 3 * x + 1
private lemma MS80_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS80 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS80 x = (2^25*151*29437 : ℝ) * (1/4 - x) ^ 11 + (2^20*3*5*3529*29581 : ℝ) * (x - 1/5) * (1/4 - x) ^ 10 + (2^19*5^2*627219413 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 9 + (2^18*3*5^4*37*1358887 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 8 + (2^16*5^5*4253*56897 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 7 + (2^15*5^5*12101*56179 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 6 + (2^11*3*5^6*15583*46723 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 5 + (2^8*5^7*97^2*269*991 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 4 + (2^9*5^8*11*11464337 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 3 + (2^5*5^9*17*101*78839 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 2 + (2^3*5^10*21813331 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) + (5^11*79*40483 : ℝ) * (x - 1/5) ^ 11 by unfold MS80; ring]
  positivity
private def MS81 (x : ℝ) : ℝ := -91 * x ^ 7 + 62 * x ^ 6 - 40 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS81_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS81 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS81 x = (2^14*11*61*89 : ℝ) * (1/4 - x) ^ 7 + (2^13*5*113*1471 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^11*5^2*17*23333 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*7*29*2591 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^6*3^3*5^4*7*43*103 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^4*5^7*59*271 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^2*5^6*7*109*139 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*7*1723 : ℝ) * (x - 1/5) ^ 7 by unfold MS81; ring]
  positivity
private def MS82 (x : ℝ) : ℝ := 10 * x ^ 10 - 9 * x ^ 9 + 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 + 40 * x ^ 3 - 16 * x ^ 2 + 4 * x
private lemma MS82_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS82 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS82 x = (2^19*947483 : ℝ) * (1/4 - x) ^ 10 + (2^17*3*12958243 : ℝ) * (x - 1/5) * (1/4 - x) ^ 9 + (2^15*3*5*19*1447*1741 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 8 + (2^13*5^3*62886641 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 7 + (2^12*5^4*11*4109251 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 6 + (2^10*3^2*5^6*990599 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 5 + (2^7*5^5*19*29*554303 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 4 + (2^5*3^3*5^7*19*97*577 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 3 + (2^3*5^7*6553*6761 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 2 + (2*5^9*7*61*3797 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) + (5^9*7*47701 : ℝ) * (x - 1/5) ^ 10 by unfold MS82; ring]
  positivity
private def MS83 (x : ℝ) : ℝ := -147 * x ^ 6 + 86 * x ^ 5 - 46 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS83_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS83 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS83 x = (2^12*43*131 : ℝ) * (1/4 - x) ^ 6 + (2^10*5*27647 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^11*3*5^2*2351 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^7*5^3*19*1613 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*5^4*37379 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^4*3^2*5^5*337 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*1637 : ℝ) * (x - 1/5) ^ 6 by unfold MS83; ring]
  positivity
private def MS84 (x : ℝ) : ℝ := 46 * x ^ 9 - 37 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 + 10 * x ^ 2 - 4 * x + 1
private lemma MS84_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS84 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS84 x = (2^17*3*83*5039 : ℝ) * (1/4 - x) ^ 9 + (2^16*5*7*227*2857 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^16*5^2*11*13*61*419 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^12*3*5^4*241*7607 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^11*5^6*41*109*149 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^7*5^5*139*467*829 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^5*5^6*7^2*592393 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^3*3*5^7*7*311*1543 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2*5^8*2043101 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (5^9*43*2143 : ℝ) * (x - 1/5) ^ 9 by unfold MS84; ring]
  positivity
private def MS85 (x : ℝ) : ℝ := -x ^ 12 + x ^ 11 - x ^ 10 + x ^ 9 - x ^ 8 + x ^ 7 - x ^ 6 - 160 * x ^ 5 + 80 * x ^ 4 - 34 * x ^ 3 + 12 * x ^ 2 - 3 * x + 1
private lemma MS85_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS85 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS85 x = (2^24*929*179951 : ℝ) * (1/4 - x) ^ 12 + (2^23*5*11*1237*58613 : ℝ) * (x - 1/5) * (1/4 - x) ^ 11 + (2^22*5^2*7*359*693851 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 10 + (2^19*5^3*11*127*149*44389 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 9 + (2^16*5^5*281*23517493 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 8 + (2^14*5^5*11*761*5017613 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 7 + (2^13*3*5^6*29*4007*55823 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 6 + (2^10*5^8*41*139*257*3617 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 5 + (2^8*5^8*13139551189 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 4 + (2^7*5^9*13*53*3362113 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 3 + (2^6*5^10*13*29*37*19753 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 2 + (2^2*3*5^11*52938287 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) + (3*5^12*11*317651 : ℝ) * (x - 1/5) ^ 12 by unfold MS85; ring]
  positivity
private def MS86 (x : ℝ) : ℝ := 128 * x ^ 8 - 91 * x ^ 7 + 62 * x ^ 6 - 40 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2
private lemma MS86_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS86 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS86 x = (2^16*16087 : ℝ) * (1/4 - x) ^ 8 + (2^14*3*5^2*31*233 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^11*5^2*637489 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*5^3*1070093 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^6*3*5^4*7*13*43*191 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^4*3^2*5^5*107*1559 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^2*3^2*5^6*113*617 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (3*5^8*17*587 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*47*83 : ℝ) * (x - 1/5) ^ 8 by unfold MS86; ring]
  positivity
private def MS87 (x : ℝ) : ℝ := -11 * x ^ 11 + 10 * x ^ 10 - 9 * x ^ 9 + 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 - 115 * x ^ 4 + 50 * x ^ 3 - 16 * x ^ 2 + 4 * x
private lemma MS87_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS87 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS87 x = (2^22*3*7*871259 : ℝ) * (1/4 - x) ^ 11 + (2^21*5*80395967 : ℝ) * (x - 1/5) * (1/4 - x) ^ 10 + (2^19*3*5^2*106869251 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 9 + (2^18*5^3*17*37*608701 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 8 + (2^14*5^5*486778073 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 7 + (2^16*3*5^5*19*71*41729 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 6 + (2^10*5^6*20021*106783 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 5 + (2^8*3*5^7*491*818287 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 4 + (2^7*5^8*237220513 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 3 + (2^5*5^9*5821*10663 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 2 + (2^2*5^11*11*107*3301 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) + (5^11*149*9241 : ℝ) * (x - 1/5) ^ 11 by unfold MS87; ring]
  positivity
private def MS88 (x : ℝ) : ℝ := 238 * x ^ 7 - 148 * x ^ 6 + 86 * x ^ 5 - 46 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS88_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS88 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS88 x = (2^14*3*4733 : ℝ) * (1/4 - x) ^ 7 + (2^11*3*5*54133 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^9*5^2*7*79*719 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^11*3*5^3*11257 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^6*5^4*220123 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^5*5^5*17*3163 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^2*3*5^8*389 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*3391 : ℝ) * (x - 1/5) ^ 7 by unfold MS88; ring]
  positivity
private def MS89 (x : ℝ) : ℝ := -56 * x ^ 10 + 46 * x ^ 9 - 37 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 - 50 * x ^ 3 + 20 * x ^ 2 - 4 * x + 1
private lemma MS89_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS89 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^3 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^3 : ℝ)) * MS89 x = (2^22*67*2671 : ℝ) * (1/4 - x) ^ 10 + (2^15*3*5*14977213 : ℝ) * (x - 1/5) * (1/4 - x) ^ 9 + (2^13*3*5^2*7*347*21737 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 8 + (2^11*3*5^3*6073*18131 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 7 + (2^14*3*5^5*13*72307 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 6 + (2^7*3*5^5*3011*46681 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 5 + (2^5*5^6*272986913 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 4 + (2^3*5^9*7*41*16843 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 3 + (2*5^8*107*327079 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 2 + (5^10*598447 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) + (2*5^10*28663 : ℝ) * (x - 1/5) ^ 10 by unfold MS89; ring]
  positivity
private def MS90 (x : ℝ) : ℝ := x ^ 13 - x ^ 12 + x ^ 11 - x ^ 10 + x ^ 9 - x ^ 8 + x ^ 7 + 307 * x ^ 6 - 166 * x ^ 5 + 80 * x ^ 4 - 34 * x ^ 3 + 12 * x ^ 2 - 3 * x + 1
private lemma MS90_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS90 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS90 x = (2^27*17*191*132059 : ℝ) * (1/4 - x) ^ 13 + (2^24*5*113*7529*10457 : ℝ) * (x - 1/5) * (1/4 - x) ^ 12 + (2^23*5^2*11*17*233*347*1409 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 11 + (2^22*3^2*5^3*7^2*37*1910873 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 10 + (2^19*5^4*41*67*45318929 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 9 + (2^21*5^5*53*211066697 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 8 + (2^15*3^2*5^6*89*4451*53479 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 7 + (2^12*5^7*304749556039 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 6 + (2^12*3*5^8*15226156889 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 5 + (2^8*5^9*7^2*101*1217*13477 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 4 + (2^7*3*5^10*4328679127 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 3 + (2^4*5^12*23*29*659*2579 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 2 + (2^8*5^12*23*513727 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) + (3*5^13*97*160079 : ℝ) * (x - 1/5) ^ 13 by unfold MS90; ring]
  positivity
private def MS91 (x : ℝ) : ℝ := -174 * x ^ 9 + 128 * x ^ 8 - 91 * x ^ 7 + 62 * x ^ 6 - 40 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 - 10 * x ^ 2 + 5 * x
private lemma MS91_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS91 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS91 x = (2^17*347*2953 : ℝ) * (1/4 - x) ^ 9 + (2^15*3^2*5*7*47^2*53 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^14*5^2*2887*4079 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^12*5^3*11*131*15193 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^9*3^2*5^5*173*6709 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^7*3*5^5*13*127*8369 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^5*5^6*3167*6911 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^3*5^7*13*37*15413 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (2^2*5^8*17*42989 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (5^9*7*9127 : ℝ) * (x - 1/5) ^ 9 by unfold MS91; ring]
  positivity
private def MS92 (x : ℝ) : ℝ := 12 * x ^ 12 - 11 * x ^ 11 + 10 * x ^ 10 - 9 * x ^ 9 + 8 * x ^ 8 - 7 * x ^ 7 + 6 * x ^ 6 + 275 * x ^ 5 - 130 * x ^ 4 + 50 * x ^ 3 - 16 * x ^ 2 + 4 * x
private lemma MS92_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS92 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS92 x = (2^25*13*31*33343 : ℝ) * (1/4 - x) ^ 12 + (2^21*5^2*104808307 : ℝ) * (x - 1/5) * (1/4 - x) ^ 11 + (2^23*5^2*146385619 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 10 + (2^21*3*5^3*6203*21313 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 9 + (2^15*5^4*17*61*113*157*631 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 8 + (2^14*3^2*5^5*7^2*19*79*11411 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 7 + (2^10*5^7*227*2467*10243 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 6 + (2^8*3*5^7*6670630717 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 5 + (2^7*3^2*5^8*881*642373 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 4 + (2^5*5^9*7*263536901 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 3 + (2^2*5^10*41*281*78341 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 2 + (5^11*11*23*529273 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) + (2^4*3*5^12*47459 : ℝ) * (x - 1/5) ^ 12 by unfold MS92; ring]
  positivity
private def MS93 (x : ℝ) : ℝ := -366 * x ^ 8 + 239 * x ^ 7 - 148 * x ^ 6 + 86 * x ^ 5 - 46 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + x + 1
private lemma MS93_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS93 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS93 x = (2^17*23*61*67 : ℝ) * (1/4 - x) ^ 8 + (2^16*5*23*41*317 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^13*5^2*13^3*757 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^9*3*5^3*3523957 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^7*5^4*23*456403 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^5*5^5*6668953 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^3*5^6*67*39511 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2*5^7*17*35311 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*17^2*103 : ℝ) * (x - 1/5) ^ 8 by unfold MS93; ring]
  positivity
private def MS94 (x : ℝ) : ℝ := 67 * x ^ 11 - 56 * x ^ 10 + 46 * x ^ 9 - 37 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 + 165 * x ^ 4 - 70 * x ^ 3 + 20 * x ^ 2 - 4 * x + 1
private lemma MS94_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS94 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS94 x = (2^22*503*68729 : ℝ) * (1/4 - x) ^ 11 + (2^23*5*38265991 : ℝ) * (x - 1/5) * (1/4 - x) ^ 10 + (2^22*5^2*239*322589 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 9 + (2^18*5^3*746508019 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 8 + (2^15*5^4*241*2803*3571 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 7 + (2^12*3*5^5*35381*51473 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 6 + (2^10*5^6*4425041171 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 5 + (2^8*5^7*61*5471*7681 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 4 + (2^8*3^3*5^8*367*26261 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 3 + (2^4*5^9*127*2221753 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 2 + (2^2*3*5^10*15319331 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) + (5^11*43*79241 : ℝ) * (x - 1/5) ^ 11 by unfold MS94; ring]
  positivity
private def MS95 (x : ℝ) : ℝ := -x ^ 14 + x ^ 13 - x ^ 12 + x ^ 11 - x ^ 10 + x ^ 9 - x ^ 8 - 545 * x ^ 7 + 314 * x ^ 6 - 166 * x ^ 5 + 80 * x ^ 4 - 34 * x ^ 3 + 12 * x ^ 2 - 3 * x + 1
private lemma MS95_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS95 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS95 x = (2^29*29*73241963 : ℝ) * (1/4 - x) ^ 14 + (2^26*5^2*19*541*922457 : ℝ) * (x - 1/5) * (1/4 - x) ^ 13 + (2^25*5^3*7*3509553571 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 12 + (2^23*3*5^4*41*1013*628753 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 11 + (2^23*5^5*13*3303088493 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 10 + (2^19*5^5*7*127*997*1545007 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 9 + (2^20*3*5^9*43*83*152953 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 8 + (2^14*3^4*5^7*23*22961*69767 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 7 + (2^12*5^8*71*8089*3625003 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 6 + (2^10*5^9*1106518257643 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 5 + (2^8*5^10*29*3677*4136261 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 4 + (2^6*3*5^11*1753*2309*10529 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 3 + (2^4*3^2*5^13*109*5194361 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 2 + (2^2*5^13*1117*2796943 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) + (3*5^14*137*432713 : ℝ) * (x - 1/5) ^ 14 by unfold MS95; ring]
  positivity
private def MS96 (x : ℝ) : ℝ := 230 * x ^ 10 - 174 * x ^ 9 + 128 * x ^ 8 - 91 * x ^ 7 + 62 * x ^ 6 - 40 * x ^ 5 + 24 * x ^ 4 + 60 * x ^ 3 - 25 * x ^ 2 + 5 * x
private lemma MS96_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS96 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS96 x = (2^19*11*37*2441 : ℝ) * (1/4 - x) ^ 10 + (2^19*83*101*1217 : ℝ) * (x - 1/5) * (1/4 - x) ^ 9 + (2^18*5*113*167021 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 8 + (2^13*3^2*5^2*7*47*149*751 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 7 + (2^11*5^3*11*67*71*9127 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 6 + (2^9*3*5^5*563*55949 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 5 + (2^7*3^3*5^5*29*414971 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 4 + (2^5*5^7*31*727*1361 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 3 + (2^5*3^2*5^7*59*61*367 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 2 + (2^2*5^9*874459 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) + (5^9*13^2*2143 : ℝ) * (x - 1/5) ^ 10 by unfold MS96; ring]
  positivity
private def MS97 (x : ℝ) : ℝ := -13 * x ^ 13 + 12 * x ^ 12 - 11 * x ^ 11 + 10 * x ^ 10 - 9 * x ^ 9 + 8 * x ^ 8 - 7 * x ^ 7 - 582 * x ^ 6 + 296 * x ^ 5 - 130 * x ^ 4 + 50 * x ^ 3 - 16 * x ^ 2 + 4 * x
private lemma MS97_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS97 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS97 x = (2^28*3^5*11*43*1087 : ℝ) * (1/4 - x) ^ 13 + (2^25*3*5*871841189 : ℝ) * (x - 1/5) * (1/4 - x) ^ 12 + (2^26*5^2*14321*110221 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 11 + (2^22*5^3*41*454071131 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 10 + (2^20*3*5^4*131*8887*10709 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 9 + (2^17*5^6*11*1965997333 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 8 + (2^14*5^6*11*173*229*530969 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 7 + (2^12*5^10*181*8200667 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 6 + (2^10*3^2*5^8*1373*9022471 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 5 + (2^8*5^9*7*28837*245629 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 4 + (2^6*5^10*7^2*1021*317047 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 3 + (2^4*5^13*7*19749673 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 2 + (2^2*3*5^13*31*773*1279 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) + (5^13*2797*10079 : ℝ) * (x - 1/5) ^ 13 by unfold MS97; ring]
  positivity
private def MS98 (x : ℝ) : ℝ := 540 * x ^ 9 - 367 * x ^ 8 + 239 * x ^ 7 - 148 * x ^ 6 + 86 * x ^ 5 - 46 * x ^ 4 + 22 * x ^ 3 + 9 * x ^ 2 - 5 * x + 1
private lemma MS98_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS98 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2*5 : ℝ)) * MS98 x = (2^16*47*4013 : ℝ) * (1/4 - x) ^ 9 + (2^15*3404911 : ℝ) * (x - 1/5) * (1/4 - x) ^ 8 + (2^13*5^2*2190389 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 7 + (2^10*5^2*41189387 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 6 + (2^8*3*5^4*3326753 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 5 + (2^6*5^4*97*416393 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 4 + (2^4*5^5*11*19*83*1259 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 3 + (2^2*3*5^6*173*14657 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 2 + (5^7*11*140779 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) + (2^2*5^8*31*283 : ℝ) * (x - 1/5) ^ 9 by unfold MS98; ring]
  positivity
private def MS99 (x : ℝ) : ℝ := -79 * x ^ 12 + 67 * x ^ 11 - 56 * x ^ 10 + 46 * x ^ 9 - 37 * x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 - 440 * x ^ 5 + 200 * x ^ 4 - 70 * x ^ 3 + 20 * x ^ 2 - 4 * x + 1
private lemma MS99_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS99 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS99 x = (2^24*3*4801*10477 : ℝ) * (1/4 - x) ^ 12 + (2^24*3*5^2*7*163*20939 : ℝ) * (x - 1/5) * (1/4 - x) ^ 11 + (2^22*5^2*7*11*20249641 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 10 + (2^20*5^3*11*809*461639 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 9 + (2^18*5^4*19*384168979 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 8 + (2^14*5^5*13*37*76611811 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 7 + (2^12*3^2*5^7*61*983*12553 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 6 + (2^10*5^7*41*557143387 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 5 + (2^8*5^8*11215060159 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 4 + (2^6*5^9*433*9026623 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 3 + (2^4*5^11*31*37*193*829 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 2 + (2^2*5^11*3583*36353 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) + (3*5^12*593*4751 : ℝ) * (x - 1/5) ^ 12 by unfold MS99; ring]
  positivity
private def MS100 (x : ℝ) : ℝ := x ^ 15 - x ^ 14 + x ^ 13 - x ^ 12 + x ^ 11 - x ^ 10 + x ^ 9 + 911 * x ^ 8 - 553 * x ^ 7 + 314 * x ^ 6 - 166 * x ^ 5 + 80 * x ^ 4 - 34 * x ^ 3 + 12 * x ^ 2 - x
private lemma MS100_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS100 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS100 x = (2^32*3^2*7*11895823 : ℝ) * (1/4 - x) ^ 15 + (2^30*5*7^3*13^2*162517 : ℝ) * (x - 1/5) * (1/4 - x) ^ 14 + (2^26*3*5^3*241*1249*48889 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 13 + (2^24*5^4*89273*1790969 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 12 + (2^22*3*5^5*67*21017*94777 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 11 + (2^20*5^5*37*751*2239*59021 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 10 + (2^18*3*5^6*11*2683*57568807 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 9 + (2^25*5^7*10649452969 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 8 + (2^18*3*5^9*19*993919247 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 7 + (2^15*3*5^9*121981139429 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 6 + (2^13*5^11*47*107*7245769 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 5 + (2^10*5^11*7*89*1193*184777 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 4 + (2^9*5^12*47*1013*398323 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 3 + (2^6*5^13*181*389*102931 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 2 + (2^3*5^14*38783*44179 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) + (3^3*5^15*6997303 : ℝ) * (x - 1/5) ^ 15 by unfold MS100; ring]
  positivity
private def MS101 (x : ℝ) : ℝ := -297 * x ^ 11 + 230 * x ^ 10 - 174 * x ^ 9 + 128 * x ^ 8 - 91 * x ^ 7 + 62 * x ^ 6 - 40 * x ^ 5 - 225 * x ^ 4 + 95 * x ^ 3 - 25 * x ^ 2 + 5 * x
private lemma MS101_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS101 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS101 x = (2^24*3^3*73*2417 : ℝ) * (1/4 - x) ^ 11 + (2^21*5*82837159 : ℝ) * (x - 1/5) * (1/4 - x) ^ 10 + (2^20*5^2*163187309 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 9 + (2^16*3*5^3*512632667 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 8 + (2^15*3*5^4*23*101*172657 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 7 + (2^12*5^5*107*24531061 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 6 + (2^10*5^6*13*17*9208811 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 5 + (2^8*3*5^7*23*691*23509 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 4 + (2^6*5^8*97*683*6481 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 3 + (2^4*5^9*37*43*73*937 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 2 + (2^2*5^10*16400539 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) + (5^11*1111183 : ℝ) * (x - 1/5) ^ 11 by unfold MS101; ring]
  positivity
private def MS102 (x : ℝ) : ℝ := 14 * x ^ 14 - 13 * x ^ 13 + 12 * x ^ 12 - 11 * x ^ 11 + 10 * x ^ 10 - 9 * x ^ 9 + 8 * x ^ 8 + 1127 * x ^ 7 - 610 * x ^ 6 + 296 * x ^ 5 - 130 * x ^ 4 + 50 * x ^ 3 - 16 * x ^ 2 + 4 * x
private lemma MS102_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS102 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS102 x = (2^29*644107531 : ℝ) * (1/4 - x) ^ 14 + (2^27*3^2*5*7*115614727 : ℝ) * (x - 1/5) * (1/4 - x) ^ 13 + (2^25*5^3*11*317*607*3613 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 12 + (2^22*3*5^4*16468142833 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 11 + (2^24*5^5*709*9670907 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 10 + (2^20*3^2*5^5*19*1295065999 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 9 + (2^15*5^6*487*5209*845849 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 8 + (2^13*3^3*5^7*7*10476557669 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 7 + (2^11*3*5^8*466335579007 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 6 + (2^9*5^9*367*2052234997 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 5 + (2^7*5^10*7^4*31*107*38189 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 4 + (2^5*5^11*7*17*750710977 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 3 + (2^3*5^13*599*6024479 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 2 + (2*5^14*448628387 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) + (3*5^14*13*191*8693 : ℝ) * (x - 1/5) ^ 14 by unfold MS102; ring]
  positivity
private def MS103 (x : ℝ) : ℝ := -770 * x ^ 10 + 541 * x ^ 9 - 367 * x ^ 8 + 239 * x ^ 7 - 148 * x ^ 6 + 86 * x ^ 5 - 46 * x ^ 4 - 69 * x ^ 3 + 30 * x ^ 2 - 5 * x + 1
private lemma MS103_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS103 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS103 x = (2^21*37*47*167 : ℝ) * (1/4 - x) ^ 10 + (2^20*487*11699 : ℝ) * (x - 1/5) * (1/4 - x) ^ 9 + (2^17*3^2*5*4461439 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 8 + (2^16*5^2*89*469907 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 7 + (2^11*3*5^3*152040263 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 6 + (2^9*5^4*17*19*641*2053 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 5 + (2^7*5^5*71*97*39799 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 4 + (2^5*3*5^6*19*23^2*4003 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 3 + (2^5*5^8*19*103*887 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 2 + (2*5^8*43*136859 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) + (5^9*223009 : ℝ) * (x - 1/5) ^ 10 by unfold MS103; ring]
  positivity
private def MS104 (x : ℝ) : ℝ := 92 * x ^ 13 - 79 * x ^ 12 + 67 * x ^ 11 - 56 * x ^ 10 + 46 * x ^ 9 - 37 * x ^ 8 + 29 * x ^ 7 + 1022 * x ^ 6 - 496 * x ^ 5 + 200 * x ^ 4 - 70 * x ^ 3 + 20 * x ^ 2 - 4 * x + 1
private lemma MS104_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS104 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS104 x = (2^24*3*139*769*2539 : ℝ) * (1/4 - x) ^ 13 + (2^24*5^2*41*109*211*449 : ℝ) * (x - 1/5) * (1/4 - x) ^ 12 + (2^23*5^2*103*557*88607 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 11 + (2^20*5^3*29856360811 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 10 + (2^18*5^4*7^3*174389233 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 9 + (2^14*5^8*7^2*19*61*48649 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 8 + (2^12*3*5^6*263*2039*229681 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 7 + (2^10*3*5^7*7*197*71725219 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 6 + (2^8*3*5^8*7*47*61*2970661 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 5 + (2^6*3^2*5^9*7*229*5539873 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 4 + (2^4*3*5^10*3167*2708983 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 3 + (2^2*5^11*7*808096153 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 2 + (5^12*13*61*107*8963 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) + (2^2*3^5*5^13*29*419 : ℝ) * (x - 1/5) ^ 13 by unfold MS104; ring]
  positivity
private def MS105 (x : ℝ) : ℝ := -x ^ 16 + x ^ 15 - x ^ 14 + x ^ 13 - x ^ 12 + x ^ 11 - x ^ 10 - 1451 * x ^ 9 + 920 * x ^ 8 - 553 * x ^ 7 + 314 * x ^ 6 - 166 * x ^ 5 + 80 * x ^ 4 - 34 * x ^ 3 - 8 * x ^ 2 + 6 * x
private lemma MS105_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS105 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS105 x = (2^32*23*53*907*96263 : ℝ) * (1/4 - x) ^ 16 + (2^30*3*5*53*8582197297 : ℝ) * (x - 1/5) * (1/4 - x) ^ 15 + (2^28*5^2*8196572979479 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 14 + (2^26*3*5^5*31*433*4951*6143 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 13 + (2^24*3*5^5*5307507259193 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 12 + (2^22*3*5^5*7^2*1483*700836377 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 11 + (2^20*3*5^6*17*632299*6941801 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 10 + (2^20*5^7*988061*64630211 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 9 + (2^16*5^8*491*467223536869 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 8 + (2^16*5^9*40674946445951 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 7 + (2^16*5^10*11*47*46103*238141 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 6 + (2^12*5^11*17*281*2066130551 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 5 + (2^10*5^13*655118007091 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 4 + (2^8*5^13*79*9883*1027591 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 3 + (2^5*5^14*131*547*3817397 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 2 + (2^2*5^15*541*107199853 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) + (5^16*17*751*225581 : ℝ) * (x - 1/5) ^ 16 by unfold MS105; ring]
  positivity
private def MS106 (x : ℝ) : ℝ := 376 * x ^ 12 - 297 * x ^ 11 + 230 * x ^ 10 - 174 * x ^ 9 + 128 * x ^ 8 - 91 * x ^ 7 + 62 * x ^ 6 + 665 * x ^ 5 - 295 * x ^ 4 + 95 * x ^ 3 - 25 * x ^ 2 + 5 * x
private lemma MS106_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS106 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS106 x = (2^22*3^3*4556033 : ℝ) * (1/4 - x) ^ 12 + (2^20*5*11*311*351959 : ℝ) * (x - 1/5) * (1/4 - x) ^ 11 + (2^19*5^2*7*3109*124193 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 10 + (2^16*3*5^3*191*25690403 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 9 + (2^14*5^4*3163*8562683 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 8 + (2^14*3*5^5*89*1697*19571 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 7 + (2^10*3^2*5^6*3767714443 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 6 + (2^8*3*5^7*7948096097 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 5 + (2^6*3^3*5^8*113*293*13693 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 4 + (2^4*5^9*257*17409967 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 3 + (2^2*5^11*7*19*1662347 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 2 + (5^11*487*340369 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) + (5^12*2852077 : ℝ) * (x - 1/5) ^ 12 by unfold MS106; ring]
  positivity
private def MS107 (x : ℝ) : ℝ := -15 * x ^ 15 + 14 * x ^ 14 - 13 * x ^ 13 + 12 * x ^ 12 - 11 * x ^ 11 + 10 * x ^ 10 - 9 * x ^ 9 - 2038 * x ^ 8 + 1163 * x ^ 7 - 610 * x ^ 6 + 296 * x ^ 5 - 130 * x ^ 4 + 50 * x ^ 3 - 16 * x ^ 2 + 2 * x + 1
private lemma MS107_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS107 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS107 x = (2^31*11*17*331*50159 : ℝ) * (1/4 - x) ^ 15 + (2^28*3*409*8863*34141 : ℝ) * (x - 1/5) * (1/4 - x) ^ 14 + (2^26*3*5*11*193*631*515519 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 13 + (2^24*5^3*7*29*31963*220573 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 12 + (2^22*5^4*409*8366503753 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 11 + (2^20*3*5^5*5807*344363527 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 10 + (2^20*5^5*3119*3192876703 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 9 + (2^19*5^6*108127*47170729 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 8 + (2^15*3*5^7*69143*78349421 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 7 + (2^16*5^8*7*11^2*31*71*675067 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 6 + (2^12*5^9*13*61*3033232459 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 5 + (2^10*3*5^10*7*17*31*5843*13463 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 4 + (2^8*5^11*13*2459*7227131 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 3 + (2^7*3*5^12*269*3889*6761 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 2 + (2^2*3*5^13*6433092191 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) + (5^15*11*17*1094911 : ℝ) * (x - 1/5) ^ 15 by unfold MS107; ring]
  positivity
private def MS108 (x : ℝ) : ℝ := 1067 * x ^ 11 - 771 * x ^ 10 + 541 * x ^ 9 - 367 * x ^ 8 + 239 * x ^ 7 - 148 * x ^ 6 + 86 * x ^ 5 + 294 * x ^ 4 - 125 * x ^ 3 + 30 * x ^ 2 - 5 * x + 1
private lemma MS108_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS108 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS108 x = (2^23*1153*14627 : ℝ) * (1/4 - x) ^ 11 + (2^20*3*5*89*1125529 : ℝ) * (x - 1/5) * (1/4 - x) ^ 10 + (2^22*5^2*89*856169 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 9 + (2^16*5^3*73*40728307 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 8 + (2^14*5^4*11^2*4649*8609 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 7 + (2^12*3*5^6*368826427 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 6 + (2^10*5^6*107*42273811 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 5 + (2^8*5^7*17*461*337741 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 4 + (2^7*3*5^9*157*230653 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 3 + (2^6*5^9*269*276817 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 2 + (2^3*5^10*19*1291999 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) + (5^11*199*18521 : ℝ) * (x - 1/5) ^ 11 by unfold MS108; ring]
  positivity
private def MS109 (x : ℝ) : ℝ := -106 * x ^ 14 + 92 * x ^ 13 - 79 * x ^ 12 + 67 * x ^ 11 - 56 * x ^ 10 + 46 * x ^ 9 - 37 * x ^ 8 - 2149 * x ^ 7 + 1106 * x ^ 6 - 496 * x ^ 5 + 200 * x ^ 4 - 70 * x ^ 3 + 20 * x ^ 2 - 4 * x + 1
private lemma MS109_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS109 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS109 x = (2^27*11*883*404983 : ℝ) * (1/4 - x) ^ 14 + (2^26*5*21929259427 : ℝ) * (x - 1/5) * (1/4 - x) ^ 13 + (2^25*5^2*56754961691 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 12 + (2^22*3*5^4*24101666473 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 11 + (2^22*5^7*59*1087*24683 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 10 + (2^17*5^5*7^2*13*23*449*383083 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 9 + (2^15*5^6*2089*1439984363 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 8 + (2^13*3*5^8*13^2*37*29160139 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 7 + (2^11*3*5^8*7*278581*325349 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 6 + (2^9*5^9*7^2*20588020847 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 5 + (2^7*5^10*19*21097057507 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 4 + (2^5*5^11*151*766735033 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 3 + (2^3*5^12*11*19*751*146389 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 2 + (2^4*5^13*29*12087689 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) + (5^14*19*41*101921 : ℝ) * (x - 1/5) ^ 14 by unfold MS109; ring]
  positivity
private def MS110 (x : ℝ) : ℝ := x ^ 17 - x ^ 16 + x ^ 15 - x ^ 14 + x ^ 13 - x ^ 12 + x ^ 11 + 2221 * x ^ 10 - 1461 * x ^ 9 + 920 * x ^ 8 - 553 * x ^ 7 + 314 * x ^ 6 - 166 * x ^ 5 + 80 * x ^ 4 + 77 * x ^ 3 - 36 * x ^ 2 + 6 * x
private lemma MS110_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS110 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS110 x = (2^34*3*13*43*829*255587 : ℝ) * (1/4 - x) ^ 17 + (2^32*5*7*5387*130172947 : ℝ) * (x - 1/5) * (1/4 - x) ^ 16 + (2^31*5^2*31*433*26729*44497 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 15 + (2^30*5^3*144271*225067019 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 14 + (2^26*5^5*163*188957*2402921 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 13 + (2^24*5^5*4127*189886944239 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 12 + (2^22*5^6*37*2423*14248077199 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 11 + (2^25*5^7*11*349*479*599*46439 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 10 + (2^18*5^8*11*17*103*86677408001 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 9 + (2^19*3^2*5^9*11*31^2*59^2*514453 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 8 + (2^15*5^10*661*289181*2329967 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 7 + (2^14*5^12*7*13*37*6880045553 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 6 + (2^13*5^12*137*172851384661 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 5 + (2^11*5^15*22147*13460149 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 4 + (2^7*5^14*11*633896927479 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 3 + (2^4*5^15*7*71*4596773117 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 2 + (2^4*5^16*61*959145377 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) + (5^17*11287284941 : ℝ) * (x - 1/5) ^ 17 by unfold MS110; ring]
  positivity
private def MS111 (x : ℝ) : ℝ := -468 * x ^ 13 + 376 * x ^ 12 - 297 * x ^ 11 + 230 * x ^ 10 - 174 * x ^ 9 + 128 * x ^ 8 - 91 * x ^ 7 - 1687 * x ^ 6 + 791 * x ^ 5 - 295 * x ^ 4 + 95 * x ^ 3 - 25 * x ^ 2 + 5 * x
private lemma MS111_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS111 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS111 x = (2^33*3*343517 : ℝ) * (1/4 - x) ^ 13 + (2^22*5^3*11*1193*16729 : ℝ) * (x - 1/5) * (1/4 - x) ^ 12 + (2^20*5^2*7*79*131*363269 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 11 + (2^18*5^3*41*1878312959 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 10 + (2^18*5^4*38358401269 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 9 + (2^18*5^6*2746908271 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 8 + (2^13*3^2*5^6*541*1049*22783 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 7 + (2^10*3^2*5^7*20500161191 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 6 + (2^8*3*5^8*229*827*192667 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 5 + (2^6*5^9*17*7649*369067 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 4 + (2^4*5^10*41*199*1851677 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 3 + (2^2*3^2*5^11*61*5888539 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 2 + (2^2*3*5^12*7*5015083 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) + (5^13*6308671 : ℝ) * (x - 1/5) ^ 13 by unfold MS111; ring]
  positivity
private def MS112 (x : ℝ) : ℝ := 16 * x ^ 16 - 15 * x ^ 15 + 14 * x ^ 14 - 13 * x ^ 13 + 12 * x ^ 12 - 11 * x ^ 11 + 10 * x ^ 10 + 3489 * x ^ 9 - 2083 * x ^ 8 + 1163 * x ^ 7 - 610 * x ^ 6 + 296 * x ^ 5 - 130 * x ^ 4 + 50 * x ^ 3 + 6 * x ^ 2 - 6 * x + 1
private lemma MS112_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS112 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS112 x = (2^30*45627003041 : ℝ) * (1/4 - x) ^ 16 + (2^28*5*582957234131 : ℝ) * (x - 1/5) * (1/4 - x) ^ 15 + (2^26*5^2*7*131*3812542367 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 14 + (2^24*5^3*11*1187628533059 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 13 + (2^22*5^5*107*7057*9017053 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 12 + (2^20*5^5*31*107*19778168159 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 11 + (2^20*5^6*7*11*13*3449*7002703 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 10 + (2^19*5^7*11*29741*42500203 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 9 + (2^14*5^8*11*17*539514031997 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 8 + (2^13*5^9*11*10223*321909349 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 7 + (2^12*3*5^10*2063*7001*236377 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 6 + (2^10*3*5^11*1507283170061 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 5 + (2^8*3^2*5^13*359*2087*45289 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 4 + (2^7*3^2*5^14*173*229*106921 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 3 + (2^2*5^15*7^2*173*6263137 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 2 + (3*5^15*11*14947*58363 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) + (5^16*19*19275983 : ℝ) * (x - 1/5) ^ 16 by unfold MS112; ring]
  positivity
private def MS113 (x : ℝ) : ℝ := -1443 * x ^ 12 + 1068 * x ^ 11 - 771 * x ^ 10 + 541 * x ^ 9 - 367 * x ^ 8 + 239 * x ^ 7 - 148 * x ^ 6 - 959 * x ^ 5 + 420 * x ^ 4 - 125 * x ^ 3 + 30 * x ^ 2 - 5 * x + 1
private lemma MS113_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS113 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS113 x = (2^24*31*569*7723 : ℝ) * (1/4 - x) ^ 12 + (2^22*5*1283967781 : ℝ) * (x - 1/5) * (1/4 - x) ^ 11 + (2^20*5^2*53*1637*63803 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 10 + (2^19*5^3*3347*2155781 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 9 + (2^16*5^4*2633*9618403 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 8 + (2^15*5^5*15753194659 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 7 + (2^12*5^6*41*24847*27953 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 6 + (2^10*3*5^8*311*4036171 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 5 + (2^9*5^8*13*457*760147 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 4 + (2^6*5^9*6469*473411 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 3 + (2^4*3*5^10*31*7482347 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 2 + (2^7*3*5^12*433*457 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) + (5^12*61*96353 : ℝ) * (x - 1/5) ^ 12 by unfold MS113; ring]
  positivity
private def MS114 (x : ℝ) : ℝ := 121 * x ^ 15 - 106 * x ^ 14 + 92 * x ^ 13 - 79 * x ^ 12 + 67 * x ^ 11 - 56 * x ^ 10 + 46 * x ^ 9 + 4187 * x ^ 8 - 2269 * x ^ 7 + 1106 * x ^ 6 - 496 * x ^ 5 + 200 * x ^ 4 - 70 * x ^ 3 + 20 * x ^ 2 - 2 * x
private lemma MS114_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS114 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS114 x = (2^30*1321*1241921 : ℝ) * (1/4 - x) ^ 15 + (2^28*5*7*8419*366547 : ℝ) * (x - 1/5) * (1/4 - x) ^ 14 + (2^26*5^2*89*7829*189361 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 13 + (2^24*5^3*113*11059*397183 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 12 + (2^22*5^6*149*345491273 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 11 + (2^23*5^5*11*337*82198733 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 10 + (2^22*5^6*11*19808570473 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 9 + (2^18*5^7*11*1973*44177327 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 8 + (2^19*3*5^8*7*11*23*19250633 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 7 + (2^14*5^9*7^2*11*97*10364527 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 6 + (2^12*3*5^10*19^2*631*404323 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 5 + (2^10*5^11*2719*6143*6379 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 4 + (2^7*3*5^12*61*89*157*23531 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 3 + (2^4*5^13*79*9091*32713 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 2 + (2^2*5^14*7*405185971 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) + (5^15*71*271*8297 : ℝ) * (x - 1/5) ^ 15 by unfold MS114; ring]
  positivity
private def MS115 (x : ℝ) : ℝ := -x ^ 18 + x ^ 17 - x ^ 16 + x ^ 15 - x ^ 14 + x ^ 13 - x ^ 12 - 3288 * x ^ 11 + 2232 * x ^ 10 - 1461 * x ^ 9 + 920 * x ^ 8 - 553 * x ^ 7 + 314 * x ^ 6 - 166 * x ^ 5 - 371 * x ^ 4 + 161 * x ^ 3 - 36 * x ^ 2 + 6 * x
private lemma MS115_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS115 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS115 x = (2^36*43291*36662719 : ℝ) * (1/4 - x) ^ 18 + (2^38*5*17*82984902173 : ℝ) * (x - 1/5) * (1/4 - x) ^ 17 + (2^32*5^2*7*607*659*54047569 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 16 + (2^30*5^3*635533332635231 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 15 + (2^33*5^4*17*203141*16948381 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 14 + (2^26*5^5*7*9811*59884582171 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 13 + (2^24*5^6*37*137*4793*286968709 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 12 + (2^23*5^7*4664080557255113 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 11 + (2^20*5^9*11*97*269*6955812547 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 10 + (2^18*3*5^9*11*61*101*52709*803027 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 9 + (2^19*5^10*748537147603657 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 8 + (2^14*3*5^11*1118054436847529 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 7 + (2^15*5^12*53*79*44788401479 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 6 + (2^14*5^13*17*31*149*15907*26431 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 5 + (2^9*5^14*7^2*11*132722250853 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 4 + (2^6*3*5^15*7^2*11*13*1367082413 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 3 + (2^4*5^18*23*29*1811*133303 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) ^ 2 + (2^2*5^17*7*43*1163968027 : ℝ) * (x - 1/5) ^ 17 * (1/4 - x) + (5^18*13*73*14990407 : ℝ) * (x - 1/5) ^ 18 by unfold MS115; ring]
  positivity
private def MS116 (x : ℝ) : ℝ := 574 * x ^ 14 - 468 * x ^ 13 + 376 * x ^ 12 - 297 * x ^ 11 + 230 * x ^ 10 - 174 * x ^ 9 + 128 * x ^ 8 + 3836 * x ^ 7 - 1897 * x ^ 6 + 791 * x ^ 5 - 295 * x ^ 4 + 95 * x ^ 3 - 25 * x ^ 2 + 5 * x
private lemma MS116_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS116 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS116 x = (2^27*31*92354089 : ℝ) * (1/4 - x) ^ 14 + (2^28*5*7*578586839 : ℝ) * (x - 1/5) * (1/4 - x) ^ 13 + (2^24*5^2*13^2*2179*231197 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 12 + (2^23*5^3*733*187861657 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 11 + (2^19*5^5*11*2677*8322143 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 10 + (2^17*3*5^5*7*11*3209*2675213 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 9 + (2^15*5^6*11*41*277*19276121 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 8 + (2^14*3^2*5^8*11*967*2328421 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 7 + (2^11*3^2*5^8*11^2*19*293*260723 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 6 + (2^9*3^3*5^9*11*277*10386587 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 5 + (2^7*5^10*53*6541598821 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 4 + (2^5*5^11*2269*45125027 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 3 + (2^4*5^12*11^2*85976993 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 2 + (2^7*5^14*137*59407 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) + (5^14*53*1429403 : ℝ) * (x - 1/5) ^ 14 by unfold MS116; ring]
  positivity
private def MS117 (x : ℝ) : ℝ := -17 * x ^ 17 + 16 * x ^ 16 - 15 * x ^ 15 + 14 * x ^ 14 - 13 * x ^ 13 + 12 * x ^ 12 - 11 * x ^ 11 - 5710 * x ^ 10 + 3544 * x ^ 9 - 2083 * x ^ 8 + 1163 * x ^ 7 - 610 * x ^ 6 + 296 * x ^ 5 - 130 * x ^ 4 - 83 * x ^ 3 + 42 * x ^ 2 - 6 * x + 1
private lemma MS117_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS117 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS117 x = (2^35*7*31*47*1913*13187 : ℝ) * (1/4 - x) ^ 17 + (2^33*5^2*43*56747*284593 : ℝ) * (x - 1/5) * (1/4 - x) ^ 16 + (2^32*3*5^2*784799*4679489 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 15 + (2^35*5^3*593*16519*139291 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 14 + (2^26*3*5^4*3512479*45940253 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 13 + (2^24*5^5*4903*203108007103 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 12 + (2^24*5^7*17*937*1193*4142059 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 11 + (2^22*3*5^7*11*23*643371421241 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 10 + (2^20*5^8*7^2*11*31*16447*1751753 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 9 + (2^16*5^9*11*31*89*49978947299 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 8 + (2^16*3*5^12*607*937*5594443 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 7 + (2^14*5^11*4139*28821641531 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 6 + (2^13*5^12*59*71*5583834721 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 5 + (2^10*5^14*7*23*1213*14427827 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 4 + (2^6*3*5^14*13^3*17*112308451 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 3 + (2^4*5^15*11*421*15877*26699 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 2 + (2^2*3*5^16*63660826189 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) + (5^17*8722576831 : ℝ) * (x - 1/5) ^ 17 by unfold MS117; ring]
  positivity
private def MS118 (x : ℝ) : ℝ := 1911 * x ^ 13 - 1444 * x ^ 12 + 1068 * x ^ 11 - 771 * x ^ 10 + 541 * x ^ 9 - 367 * x ^ 8 + 239 * x ^ 7 + 2646 * x ^ 6 - 1211 * x ^ 5 + 420 * x ^ 4 - 125 * x ^ 3 + 30 * x ^ 2 - 5 * x + 1
private lemma MS118_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS118 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS118 x = (2^26*173*4629917 : ℝ) * (1/4 - x) ^ 13 + (2^28*5*11*47583197 : ℝ) * (x - 1/5) * (1/4 - x) ^ 12 + (2^22*5^2*1453*3967*7019 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 11 + (2^23*5^3*11*41*83*103*3877 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 10 + (2^18*5^4*7*11*2237*1400939 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 9 + (2^16*3*5^5*11*43*349*708913 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 8 + (2^14*3*5^7*11*13*509*347041 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 7 + (2^12*5^8*11*137*40766521 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 6 + (2^13*5^8*7^4*11*885421 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 5 + (2^11*5^9*11*97*9904441 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 4 + (2^6*5^10*27559515727 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 3 + (2^5*3*5^11*10321*99103 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 2 + (2^2*5^12*836827111 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) + (5^13*149*337*1051 : ℝ) * (x - 1/5) ^ 13 by unfold MS118; ring]
  positivity
private def MS119 (x : ℝ) : ℝ := -137 * x ^ 16 + 121 * x ^ 15 - 106 * x ^ 14 + 92 * x ^ 13 - 79 * x ^ 12 + 67 * x ^ 11 - 56 * x ^ 10 - 7676 * x ^ 9 + 4352 * x ^ 8 - 2269 * x ^ 7 + 1106 * x ^ 6 - 496 * x ^ 5 + 200 * x ^ 4 - 70 * x ^ 3 - 4 * x ^ 2 + 7 * x
private lemma MS119_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS119 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS119 x = (2^34*17*1997616001 : ℝ) * (1/4 - x) ^ 16 + (2^31*5*29*30062999819 : ℝ) * (x - 1/5) * (1/4 - x) ^ 15 + (2^28*3*5^2*523*6683298901 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 14 + (2^26*5^3*113*158351*2191723 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 13 + (2^24*3*5^4*7*31*166297*943057 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 12 + (2^25*5^5*92503*265077451 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 11 + (2^22*5^6*11*13*109*15077*306121 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 10 + (2^20*5^7*11*7471606777091 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 9 + (2^16*5^8*11*19*102199*13839499 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 8 + (2^15*5^9*11*19*107*401*1361*8599 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 7 + (2^14*3^2*5^10*1997*1631654699 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 6 + (2^12*5^12*2552597239739 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 5 + (2^9*5^13*17*29*457*1097*6863 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 4 + (2^6*5^14*831846169613 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 3 + (2^4*3*5^14*67*9787*360823 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 2 + (2^2*5^15*17*4430717321 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) + (5^17*11*19*29*123547 : ℝ) * (x - 1/5) ^ 16 by unfold MS119; ring]
  positivity
private def MS120 (x : ℝ) : ℝ := x ^ 19 - x ^ 18 + x ^ 17 - x ^ 16 + x ^ 15 - x ^ 14 + x ^ 13 + 4731 * x ^ 12 - 3300 * x ^ 11 + 2232 * x ^ 10 - 1461 * x ^ 9 + 920 * x ^ 8 - 553 * x ^ 7 + 314 * x ^ 6 + 1330 * x ^ 5 - 581 * x ^ 4 + 161 * x ^ 3 - 36 * x ^ 2 + 6 * x
private lemma MS120_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS120 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS120 x = (2^41*271*4916218547 : ℝ) * (1/4 - x) ^ 19 + (2^36*5^2*43*765560066701 : ℝ) * (x - 1/5) * (1/4 - x) ^ 18 + (2^35*5^3*23*31*47*6427*559357 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 17 + (2^34*5^4*277759269503987 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 16 + (2^31*5^5*257*575669*12229549 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 15 + (2^28*5^5*19*29*557*219361*656917 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 14 + (2^26*5^7*23*2968243*246481973 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 13 + (2^25*5^7*63741834365951869 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 12 + (2^22*3*5^9*19*21573863*25392457 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 11 + (2^20*3^2*5^9*11*173*4937*1843851851 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 10 + (2^19*3*5^10*12919*1644558736021 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 9 + (2^16*3*5^11*127*223992799042781 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 8 + (2^16*5^12*43*9602317*28207643 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 7 + (2^14*5^13*17^2*79283*224293997 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 6 + (2^11*3*5^15*9679*24881920153 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 5 + (2^8*5^15*41*48207523612337 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 4 + (2^9*3*5^16*19*23*211*183389477 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) ^ 3 + (2^5*3*5^17*13*19*163*2591*94049 : ℝ) * (x - 1/5) ^ 17 * (1/4 - x) ^ 2 + (2^3*3*5^18*17*349*3041*49697 : ℝ) * (x - 1/5) ^ 18 * (1/4 - x) + (5^20*19*47^2*1110643 : ℝ) * (x - 1/5) ^ 19 by unfold MS120; ring]
  positivity
private def MS121 (x : ℝ) : ℝ := -695 * x ^ 15 + 574 * x ^ 14 - 468 * x ^ 13 + 376 * x ^ 12 - 297 * x ^ 11 + 230 * x ^ 10 - 174 * x ^ 9 - 8023 * x ^ 8 + 4166 * x ^ 7 - 1897 * x ^ 6 + 791 * x ^ 5 - 295 * x ^ 4 + 95 * x ^ 3 - 25 * x ^ 2 + 3 * x + 1
private lemma MS121_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS121 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS121 x = (2^31*3*5*13*16470533 : ℝ) * (1/4 - x) ^ 15 + (2^28*7^2*13*883*682361 : ℝ) * (x - 1/5) * (1/4 - x) ^ 14 + (2^26*5*19*112630963799 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 13 + (2^24*5^2*7384909830721 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 12 + (2^23*3*5^3*63421*46355371 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 11 + (2^23*3*5^5*11*23401836691 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 10 + (2^19*3*5^5*11*39883*15564961 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 9 + (2^16*5^6*11*3809951149489 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 8 + (2^14*3^2*5^7*11*81013*4156039 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 7 + (2^16*5^8*11*19*6164150261 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 6 + (2^12*5^9*17*10427*13863713 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 5 + (2^10*5^10*104789*8469017 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 4 + (2^6*5^11*11113*84556621 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 3 + (2^4*5^12*1153*4567*32687 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 2 + (2^2*5^13*7^2*13099*30391 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) + (5^15*2311*89227 : ℝ) * (x - 1/5) ^ 15 by unfold MS121; ring]
  positivity
private def MS122 (x : ℝ) : ℝ := 18 * x ^ 18 - 17 * x ^ 17 + 16 * x ^ 16 - 15 * x ^ 15 + 14 * x ^ 14 - 13 * x ^ 13 + 12 * x ^ 12 + 8998 * x ^ 11 - 5776 * x ^ 10 + 3544 * x ^ 9 - 2083 * x ^ 8 + 1163 * x ^ 7 - 610 * x ^ 6 + 296 * x ^ 5 + 454 * x ^ 4 - 203 * x ^ 3 + 42 * x ^ 2 - 6 * x + 1
private lemma MS122_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS122 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS122 x = (2^35*1123*2204716021 : ℝ) * (1/4 - x) ^ 18 + (2^33*3^2*5*4004408314789 : ℝ) * (x - 1/5) * (1/4 - x) ^ 17 + (2^31*3^2*5^2*13*2119362036527 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 16 + (2^29*5^3*13*920609*89533313 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 15 + (2^27*5^4*382171*8527433269 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 14 + (2^25*5^5*47*157619690843929 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 13 + (2^24*3^2*5^6*37*257*76208477069 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 12 + (2^22*5^7*61*619*240874860341 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 11 + (2^19*5^8*11^2*23*193*397*1409*67789 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 10 + (2^18*5^9*11*1753*479839*996811 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 9 + (2^15*5^10*17*283*419*17539*383143 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 8 + (2^13*5^11*8046440666399077 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 7 + (2^13*3*5^12*11*383*75904250813 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 6 + (2^11*3*5^13*11*2441*2593*1734767 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 5 + (2^7*5^14*23*61*641*1933*243911 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 4 + (2^5*5^15*92705056590217 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 3 + (2^3*5^17*11^2*89*12647*20947 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) ^ 2 + (2*3*5^17*73*6293976641 : ℝ) * (x - 1/5) ^ 17 * (1/4 - x) + (3*5^18*19*853*647363 : ℝ) * (x - 1/5) ^ 18 by unfold MS122; ring]
  positivity
private def MS123 (x : ℝ) : ℝ := -2485 * x ^ 14 + 1912 * x ^ 13 - 1444 * x ^ 12 + 1068 * x ^ 11 - 771 * x ^ 10 + 541 * x ^ 9 - 367 * x ^ 8 - 6482 * x ^ 7 + 3108 * x ^ 6 - 1211 * x ^ 5 + 420 * x ^ 4 - 125 * x ^ 3 + 30 * x ^ 2 - 5 * x + 1
private lemma MS123_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS123 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS123 x = (2^29*5*13*5631179 : ℝ) * (1/4 - x) ^ 14 + (2^30*7*11*33034829 : ℝ) * (x - 1/5) * (1/4 - x) ^ 13 + (2^24*5^2*41998398593 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 12 + (2^22*5^2*11*3929*15417617 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 11 + (2^23*3*5^8*11*1760659 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 10 + (2^18*5^4*11*209166795169 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 9 + (2^16*5^7*11*29*342399403 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 8 + (2^15*5^7*11^2*2038208173 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 7 + (2^14*3^2*5^7*11*13*330821191 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 6 + (2^10*5^8*11*19*4280594897 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 5 + (2^12*5^9*7*23*103*1326053 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 4 + (2^11*5^10*3138158201 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 3 + (2^4*5^12*3931453289 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 2 + (2^3*3*5^13*41*1919711 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) + (5^13*29*4525991 : ℝ) * (x - 1/5) ^ 14 by unfold MS123; ring]
  positivity
private def MS124 (x : ℝ) : ℝ := 154 * x ^ 17 - 137 * x ^ 16 + 121 * x ^ 15 - 106 * x ^ 14 + 92 * x ^ 13 - 79 * x ^ 12 + 67 * x ^ 11 + 13386 * x ^ 10 - 7896 * x ^ 9 + 4352 * x ^ 8 - 2269 * x ^ 7 + 1106 * x ^ 6 - 496 * x ^ 5 + 200 * x ^ 4 + 87 * x ^ 3 - 49 * x ^ 2 + 7 * x
private lemma MS124_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS124 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS124 x = (2^36*3^2*83*44363219 : ℝ) * (1/4 - x) ^ 17 + (2^31*5^3*2963*49379467 : ℝ) * (x - 1/5) * (1/4 - x) ^ 16 + (2^29*5^2*11*2161715962027 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 15 + (2^28*5^3*29*73*199*2381*48221 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 14 + (2^25*5^4*13*19*269*4151600477 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 13 + (2^25*5^5*59*947*977*2679407 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 12 + (2^26*5^8*71*16826420263 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 11 + (2^21*3*5^7*11^2*47*2551*7055491 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 10 + (2^17*3^3*5^8*11*4423*957085981 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 9 + (2^16*3*5^9*11*29*109*1873*2637937 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 8 + (2^14*5^10*17*2285623*8710529 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 7 + (2^13*3*5^11*11*19609*136765777 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 6 + (2^10*5^12*19*64747*59188303 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 5 + (2^7*3*5^14*103*113*1201*220013 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 4 + (2^5*5^14*13*19*41*61*1453*12107 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 3 + (2^3*5^15*11*151*11069*97561 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 2 + (2*5^16*1471*125912827 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) + (5^17*2459*1831673 : ℝ) * (x - 1/5) ^ 17 by unfold MS124; ring]
  positivity
private def MS125 (x : ℝ) : ℝ := -x ^ 20 + x ^ 19 - x ^ 18 + x ^ 17 - x ^ 16 + x ^ 15 - x ^ 14 - 6642 * x ^ 13 + 4744 * x ^ 12 - 3300 * x ^ 11 + 2232 * x ^ 10 - 1461 * x ^ 9 + 920 * x ^ 8 - 553 * x ^ 7 - 3976 * x ^ 6 + 1792 * x ^ 5 - 581 * x ^ 4 + 161 * x ^ 3 - 36 * x ^ 2 + 6 * x
private lemma MS125_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS125 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS125 x = (2^40*3*7*11*103*523*3311411 : ℝ) * (1/4 - x) ^ 20 + (2^39*5*327459903463757 : ℝ) * (x - 1/5) * (1/4 - x) ^ 19 + (2^37*3^2*5^3*13*17*919*270201307 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 18 + (2^35*5^4*17*138216440862791 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 17 + (2^32*5^5*17*29*503*63779790917 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 16 + (2^33*3*5^5*7*43*66977*413606827 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 15 + (2^28*3^2*5^6*11*3079*1296008614051 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 14 + (2^27*5^7*311430784692145969 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 13 + (2^24*5^8*1193*2659*251080091797 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 12 + (2^27*5^10*5212591457861003 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 11 + (2^21*5^10*7*257*199809093243517 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 10 + (2^18*5^11*19*6949*3869529892561 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 9 + (2^21*5^13*1866993925225313 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 8 + (2^14*3*5^13*47624260206866939 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 7 + (2^13*5^14*27664999090834607 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 6 + (2^10*3*5^15*7*29*67*418471588727 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 5 + (2^8*3^2*5^16*1373*71347*4648417 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) ^ 4 + (2^7*3^2*5^17*67*610924725137 : ℝ) * (x - 1/5) ^ 17 * (1/4 - x) ^ 3 + (2^8*5^18*61*139*687409087 : ℝ) * (x - 1/5) ^ 18 * (1/4 - x) ^ 2 + (2^2*3*5^19*7*11*23*33587*41479 : ℝ) * (x - 1/5) ^ 19 * (1/4 - x) + (5^20*1753*157825771 : ℝ) * (x - 1/5) ^ 20 by unfold MS125; ring]
  positivity
private def MS126 (x : ℝ) : ℝ := 832 * x ^ 16 - 695 * x ^ 15 + 574 * x ^ 14 - 468 * x ^ 13 + 376 * x ^ 12 - 297 * x ^ 11 + 230 * x ^ 10 + 15699 * x ^ 9 - 8518 * x ^ 8 + 4166 * x ^ 7 - 1897 * x ^ 6 + 791 * x ^ 5 - 295 * x ^ 4 + 95 * x ^ 3 + x ^ 2 - 7 * x + 1
private lemma MS126_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS126 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS126 x = (2^32*3787510333 : ℝ) * (1/4 - x) ^ 16 + (2^29*3^5*5*41*181*52757 : ℝ) * (x - 1/5) * (1/4 - x) ^ 15 + (2^26*5^2*43*229*114334277 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 14 + (2^24*5^3*29*223*644395447 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 13 + (2^23*3^2*5^4*600155903353 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 12 + (2^21*5^6*11*17*8731*1273903 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 11 + (2^19*5^6*7*11*3089*64678951 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 10 + (2^16*5^7*11*1229*2638696261 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 9 + (2^14*5^8*11^2*270703086839 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 8 + (2^12*3*5^9*11*1607*450571739 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 7 + (2^13*5^11*41*293*641*44797 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 6 + (2^10*5^13*397*1229*127873 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 5 + (2^6*3*5^13*37*3900495083 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 4 + (2^4*5^15*17*79*16588391 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 3 + (2^2*3^3*5^14*71*52251113 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 2 + (5^15*29*47*83*99409 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) + (5^18*7*103*8233 : ℝ) * (x - 1/5) ^ 16 by unfold MS126; ring]
  positivity
private def MS127 (x : ℝ) : ℝ := -19 * x ^ 19 + 18 * x ^ 18 - 17 * x ^ 17 + 16 * x ^ 16 - 15 * x ^ 15 + 14 * x ^ 14 - 13 * x ^ 13 - 13729 * x ^ 12 + 9076 * x ^ 11 - 5776 * x ^ 10 + 3544 * x ^ 9 - 2083 * x ^ 8 + 1163 * x ^ 7 - 610 * x ^ 6 - 1784 * x ^ 5 + 784 * x ^ 4 - 203 * x ^ 3 + 42 * x ^ 2 - 6 * x + 1
private lemma MS127_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS127 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS127 x = (2^38*6203*12071*130267 : ℝ) * (1/4 - x) ^ 19 + (2^37*5*72776172406363 : ℝ) * (x - 1/5) * (1/4 - x) ^ 18 + (2^35*5^4*7*2934708190957 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 17 + (2^34*5^4*9719*23436041641 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 16 + (2^31*3*5^5*8580697*55288991 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 15 + (2^28*5^5*19*89*2862859*6873091 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 14 + (2^27*5^6*19^2*53*2213*14327*49739 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 13 + (2^25*3^2*5^7*19*29*283*30945323459 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 12 + (2^26*5^8*7*130699*6875279443 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 11 + (2^21*5^9*11*958423*4489564999 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 10 + (2^18*3*5^10*23*1051274670187871 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 9 + (2^16*5^11*7*3092399*2090429333 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 8 + (2^14*3^3*5^12*523*1619398865603 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 7 + (2^14*5^13*37*71*11527*76529059 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 6 + (2^10*5^14*919*3227562240751 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 5 + (2^8*5^15*11*229*290122169443 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) ^ 4 + (2^7*3*5^16*22228881459857 : ℝ) * (x - 1/5) ^ 16 * (1/4 - x) ^ 3 + (2^5*5^17*83*211*547*882631 : ℝ) * (x - 1/5) ^ 17 * (1/4 - x) ^ 2 + (2^2*3*5^19*71837*1226899 : ℝ) * (x - 1/5) ^ 18 * (1/4 - x) + (3*5^19*7*3221*703309 : ℝ) * (x - 1/5) ^ 19 by unfold MS127; ring]
  positivity
private def MS128 (x : ℝ) : ℝ := 3180 * x ^ 15 - 2486 * x ^ 14 + 1912 * x ^ 13 - 1444 * x ^ 12 + 1068 * x ^ 11 - 771 * x ^ 10 + 541 * x ^ 9 + 14505 * x ^ 8 - 7274 * x ^ 7 + 3108 * x ^ 6 - 1211 * x ^ 5 + 420 * x ^ 4 - 125 * x ^ 3 + 30 * x ^ 2 - 3 * x
private lemma MS128_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS128 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2*5 : ℝ)) * MS128 x = (2^29*5*11*43*181*197 : ℝ) * (1/4 - x) ^ 15 + (2^30*7*111664093 : ℝ) * (x - 1/5) * (1/4 - x) ^ 14 + (2^25*5*41*1023538543 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 13 + (2^22*5^2*7*48729705313 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 12 + (2^20*5^3*19*49694654249 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 11 + (2^18*5^4*11*47*3660922913 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 10 + (2^17*5^5*11*31*229*18222961 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 9 + (2^15*5^6*11*19421*7666093 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 8 + (2^12*5^7*11*23*61*1223*154351 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 7 + (2^10*5^10*11*11801*617809 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 6 + (2^8*3*5^11*137*103156129 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 5 + (2^8*5^10*179*643*918839 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 4 + (2^5*5^13*1733*1424779 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 3 + (2^5*5^12*47*66187343 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 2 + (2*3*5^13*53*307*31751 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) + (5^14*2749*16361 : ℝ) * (x - 1/5) ^ 15 by unfold MS128; ring]
  positivity
private def MS129 (x : ℝ) : ℝ := -4012 * x ^ 16 + 3181 * x ^ 15 - 2486 * x ^ 14 + 1912 * x ^ 13 - 1444 * x ^ 12 + 1068 * x ^ 11 - 771 * x ^ 10 - 30204 * x ^ 9 + 15792 * x ^ 8 - 7274 * x ^ 7 + 3108 * x ^ 6 - 1211 * x ^ 5 + 420 * x ^ 4 - 125 * x ^ 3 + 2 * x ^ 2 + 8 * x
private lemma MS129_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS129 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS129 x - 1 := by
    apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
    rw [show ((1 : ℝ)/(2^2 : ℝ)) * (MS129 x - 1) = (2^30*31*47*101*229*431 : ℝ) * (1/4 - x) ^ 16 + (2^28*5*37*5219057741 : ℝ) * (x - 1/5) * (1/4 - x) ^ 15 + (2^26*5^2*11*13*2393*3491261 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 14 + (2^25*5^3*13^2*79*2239*76403 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 13 + (2^24*5^4*179*16876763089 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 12 + (2^21*5^5*1439*8150322571 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 11 + (2^18*3*5^7*11*4877*42951283 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 10 + (2^16*5^7*11*3584546310647 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) ^ 9 + (2^15*3*5^8*11*717653*742897 : ℝ) * (x - 1/5) ^ 8 * (1/4 - x) ^ 8 + (2^12*5^9*11*199*11254062563 : ℝ) * (x - 1/5) ^ 9 * (1/4 - x) ^ 7 + (2^11*5^11*53*181*1291*108827 : ℝ) * (x - 1/5) ^ 10 * (1/4 - x) ^ 6 + (2^8*3*5^11*1997*16453*57791 : ℝ) * (x - 1/5) ^ 11 * (1/4 - x) ^ 5 + (2^6*5^12*234259*7774367 : ℝ) * (x - 1/5) ^ 12 * (1/4 - x) ^ 4 + (2^4*3*5^13*141688719619 : ℝ) * (x - 1/5) ^ 13 * (1/4 - x) ^ 3 + (2^2*5^15*32321*421657 : ℝ) * (x - 1/5) ^ 14 * (1/4 - x) ^ 2 + (3^3*5^15*37*71*131*719 : ℝ) * (x - 1/5) ^ 15 * (1/4 - x) + (2*5^16*1997*18793 : ℝ) * (x - 1/5) ^ 16 by unfold MS129; ring]
    positivity
  linarith
private def MS130 (x : ℝ) : ℝ := -x ^ 4 + x ^ 3 - x ^ 2 + x + 1
private lemma MS130_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS130 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS130 x - 1 := by
    rw [show (MS130 x - 1) = (2^11*13 : ℝ) * (1/4 - x) ^ 4 + (2^7*5^3*7 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^7*5^3*11 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^4*7^2 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (3*5^4*17 : ℝ) * (x - 1/5) ^ 4 by unfold MS130; ring]
    positivity
  linarith
private def MS131 (x : ℝ) : ℝ := x ^ 3 - x ^ 2 + 1
private lemma MS131_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS131 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS131 x = (2^6*11^2 : ℝ) * (1/4 - x) ^ 3 + (2^4*5*17^2 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^3*5^3*23 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*61 : ℝ) * (x - 1/5) ^ 3 by unfold MS131; ring]
  positivity
private def MS132 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 2 * x
private lemma MS132_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS132 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS132 x = (2^12*17*337 : ℝ) * (1/4 - x) ^ 6 + (2^11*5*109*131 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^8*5^2*59219 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^4*11*29*41 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*5^5*7*19*61 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*5^5*13*1031 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*19*97 : ℝ) * (x - 1/5) ^ 6 by unfold MS132; ring]
  positivity
private def MS133 (x : ℝ) : ℝ := -x ^ 4 + x ^ 3 + 3 * x ^ 2 - 2 * x + 1
private lemma MS133_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS133 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS133 x = (2^9*227 : ℝ) * (1/4 - x) ^ 4 + (2^6*5^2*7*41 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^7*3*5^2*71 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^3*17*53 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^4*179 : ℝ) * (x - 1/5) ^ 4 by unfold MS133; ring]
  positivity
private def MS134 (x : ℝ) : ℝ := -3 * x ^ 3 + 2 * x ^ 2
private lemma MS134_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS134 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS134 x = (2^6*7 : ℝ) * (1/4 - x) ^ 3 + (2^4*5*19 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^2*17 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^4 : ℝ) * (x - 1/5) ^ 3 by unfold MS134; ring]
  positivity
private def MS135 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS135_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS135 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS135 x = (2^14*7*2753 : ℝ) * (1/4 - x) ^ 7 + (2^12*5*17*47*137 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^10*5^2*47*5659 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*3*5^3*7^2*23*53 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*5^5*7*1033 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*3^2*5^5*971 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^7*23*163 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*11*17*23 : ℝ) * (x - 1/5) ^ 7 by unfold MS135; ring]
  positivity
private def MS136 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS136_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS136 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS136 x - 1 := by
    rw [show (MS136 x - 1) = (2^16*36979 : ℝ) * (1/4 - x) ^ 8 + (2^18*5*7*2143 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^12*5^2*11*61949 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^12*5^3*313*883 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*487*1151 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*90971 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^7*109*271 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^8*13709 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3*5^8*11*211 : ℝ) * (x - 1/5) ^ 8 by unfold MS136; ring]
    positivity
  linarith
private def MS137 (x : ℝ) : ℝ := -x ^ 2 + x + 1
private lemma MS137_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS137 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS137 x - 1 := by
    rw [show (MS137 x - 1) = (2^6 : ℝ) * (1/4 - x) ^ 2 + (2^2*5*7 : ℝ) * (x - 1/5) * (1/4 - x) + (3*5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS137; ring]
    positivity
  linarith
private def MS138 (x : ℝ) : ℝ := -x ^ 2 + 2 * x
private lemma MS138_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS138 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS138 x = (2^4*3^2 : ℝ) * (1/4 - x) ^ 2 + (2^6*5 : ℝ) * (x - 1/5) * (1/4 - x) + (5^2*7 : ℝ) * (x - 1/5) ^ 2 by unfold MS138; ring]
  positivity
private def MS139 (x : ℝ) : ℝ := x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS139_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS139 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS139 x = (2^6*31 : ℝ) * (1/4 - x) ^ 3 + (2^4*5*7*11 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*3^2*5^2*7 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*17 : ℝ) * (x - 1/5) ^ 3 by unfold MS139; ring]
  positivity
private def MS140 (x : ℝ) : ℝ := 2 * x ^ 2 - 2 * x + 1
private lemma MS140_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS140 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS140 x = (2^3*17 : ℝ) * (1/4 - x) ^ 2 + (2^2*5*13 : ℝ) * (x - 1/5) * (1/4 - x) + (5^3 : ℝ) * (x - 1/5) ^ 2 by unfold MS140; ring]
  positivity
private def MS141 (x : ℝ) : ℝ := -x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS141_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS141 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS141 x = (2^11*23 : ℝ) * (1/4 - x) ^ 4 + (2^6*5*619 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^4*5^2*19*41 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*3*5^4*29 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^4*7*13 : ℝ) * (x - 1/5) ^ 4 by unfold MS141; ring]
  positivity
private def MS142 (x : ℝ) : ℝ := -3 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS142_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS142 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS142 x = (2^7*3*17 : ℝ) * (1/4 - x) ^ 3 + (2^4*5^2*7^2 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^2*197 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*53 : ℝ) * (x - 1/5) ^ 3 by unfold MS142; ring]
  positivity
private def MS143 (x : ℝ) : ℝ := -3 * x ^ 2 + 3 * x
private lemma MS143_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS143 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS143 x = (2^6*3 : ℝ) * (1/4 - x) ^ 2 + (2^2*3*5*7 : ℝ) * (x - 1/5) * (1/4 - x) + (3^2*5^2 : ℝ) * (x - 1/5) ^ 2 by unfold MS143; ring]
  positivity
private def MS144 (x : ℝ) : ℝ := x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS144_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS144 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS144 x = (2^10*13*67 : ℝ) * (1/4 - x) ^ 5 + (2^10*5*29*31 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5^2*31*191 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^3*4861 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^3*5^5*199 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^7*13 : ℝ) * (x - 1/5) ^ 5 by unfold MS144; ring]
  positivity
private def MS145 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 1
private lemma MS145_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS145 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS145 x = (2^14*75521 : ℝ) * (1/4 - x) ^ 7 + (2^12*5*233*1811 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^12*5^2*229*1103 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*3*5^3*67*3343 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*3^4*5^5*331 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*3*5^5*19*563 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*68281 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^8*11*283 : ℝ) * (x - 1/5) ^ 7 by unfold MS145; ring]
  positivity
private def MS146 (x : ℝ) : ℝ := 4 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS146_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS146 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS146 x = (2^10*29 : ℝ) * (1/4 - x) ^ 4 + (2^4*5*1459 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*3^2*5^2*191 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (5^3*29*31 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (2^2*5^4*11 : ℝ) * (x - 1/5) ^ 4 by unfold MS146; ring]
  positivity
private def MS147 (x : ℝ) : ℝ := 6 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS147_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS147 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS147 x = (2^7*3^2 : ℝ) * (1/4 - x) ^ 3 + (2^3*3*5*29 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2*3*5^2*23 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (3^2*5^3 : ℝ) * (x - 1/5) ^ 3 by unfold MS147; ring]
  positivity
private def MS148 (x : ℝ) : ℝ := -x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS148_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS148 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS148 x = (2^12*43*103 : ℝ) * (1/4 - x) ^ 6 + (2^10*5*21893 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^13*3*5^2*7*67 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^3*149*331 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^5*3*5^4*5059 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^3*3^2*5^5*7*79 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (3^2*5^6*151 : ℝ) * (x - 1/5) ^ 6 by unfold MS148; ring]
  positivity
private def MS149 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 + 3 * x ^ 2 - 3 * x + 1
private lemma MS149_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS149 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS149 x = (2^16*419*491 : ℝ) * (1/4 - x) ^ 8 + (2^19*5*7*13*443 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^14*5^2*7^2*18059 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*13*213491 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^9*5^4*7*388691 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*157*2719 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^7*7*19141 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*300481 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*7*11*383 : ℝ) * (x - 1/5) ^ 8 by unfold MS149; ring]
  positivity
private def MS150 (x : ℝ) : ℝ := -5 * x ^ 5 + 24 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS150_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS150 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS150 x = (2^10*3*7*23 : ℝ) * (1/4 - x) ^ 5 + (2^9*3*1601 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5*11*13*107 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^2*7^2*83 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^3*4871 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^4*19*41 : ℝ) * (x - 1/5) ^ 5 by unfold MS150; ring]
  positivity
private def MS151 (x : ℝ) : ℝ := -7 * x ^ 7 + 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2
private lemma MS151_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS151 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS151 x = (2^14*3*37*43 : ℝ) * (1/4 - x) ^ 7 + (2^12*5^2*13*19*23 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^11*5^2*36151 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*7*37*197 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^10*3^2*5^4*599 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^6*3^2*5^5*1213 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^2*3*5^6*61*67 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (3*5^7*491 : ℝ) * (x - 1/5) ^ 7 by unfold MS151; ring]
  positivity
private def MS152 (x : ℝ) : ℝ := -10 * x ^ 4 + 22 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS152_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS152 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS152 x = (2^8*5^2 : ℝ) * (1/4 - x) ^ 4 + (2^5*3*281 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^3*3*5^2*71 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*5^2*13*23 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (3^2*5^3*7 : ℝ) * (x - 1/5) ^ 4 by unfold MS152; ring]
  positivity
private def MS153 (x : ℝ) : ℝ := x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS153_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS153 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS153 x = (2^14*3^2*31*79 : ℝ) * (1/4 - x) ^ 7 + (2^13*3*5*107*197 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^11*5^2*155317 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*3*5^3*41*1721 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^7*5^4*13*47*283 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^4*3^3*5^5*6271 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^2*5^6*139*331 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*53*101 : ℝ) * (x - 1/5) ^ 7 by unfold MS153; ring]
  positivity
private def MS154 (x : ℝ) : ℝ := -x ^ 8 + 29 * x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS154_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS154 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS154 x - 1 := by
    rw [show (MS154 x - 1) = (2^16*11*29*101 : ℝ) * (1/4 - x) ^ 8 + (2^14*5*205993 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^13*3^4*5^2*53*67 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*107*4283 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^12*5^4*7*79*103 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*3*5^5*193031 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^4*5^6*179*1283 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*51973 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (3^2*5^8*571 : ℝ) * (x - 1/5) ^ 8 by unfold MS154; ring]
    positivity
  linarith
private def MS155 (x : ℝ) : ℝ := x ^ 3 - x ^ 2 + x + 1
private lemma MS155_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS155 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS155 x - 1 := by
    rw [show (MS155 x - 1) = (2^6*3*7 : ℝ) * (1/4 - x) ^ 3 + (2^5*3^3*5 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^3*5^2*23 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*13 : ℝ) * (x - 1/5) ^ 3 by unfold MS155; ring]
    positivity
  linarith
private def MS156 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 2 * x
private lemma MS156_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS156 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS156 x = (2^11*3*191 : ℝ) * (1/4 - x) ^ 5 + (2^10*5*11*109 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^7*3^2*5^3*89 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^5*89 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^4*347 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^5*461 : ℝ) * (x - 1/5) ^ 5 by unfold MS156; ring]
  positivity
private def MS157 (x : ℝ) : ℝ := -x ^ 4 + x ^ 3 - x ^ 2 + 1
private lemma MS157_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS157 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS157 x = (2^10*151 : ℝ) * (1/4 - x) ^ 4 + (2^6*5^3*7*11 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^6*5^4*23 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*3*5^3*11*37 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (3^5*5^4 : ℝ) * (x - 1/5) ^ 4 by unfold MS157; ring]
  positivity
private def MS158 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS158_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS158 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS158 x = (2^13*41*47 : ℝ) * (1/4 - x) ^ 6 + (2^13*5*2351 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^16*5^2*149 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^4*8231 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*5^4*24917 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*5^5*23*349 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^8*43 : ℝ) * (x - 1/5) ^ 6 by unfold MS158; ring]
  positivity
private def MS159 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + x ^ 3 + 3 * x ^ 2 - 2 * x + 1
private lemma MS159_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS159 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS159 x = (2^10*3*757 : ℝ) * (1/4 - x) ^ 5 + (2^10*5*13*173 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^7*5^3*1427 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3^2*5^3*1259 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^4*563 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3*5^5*239 : ℝ) * (x - 1/5) ^ 5 by unfold MS159; ring]
  positivity
private def MS160 (x : ℝ) : ℝ := -5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - 2 * x + 1
private lemma MS160_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS160 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS160 x = (2^10*7*59 : ℝ) * (1/4 - x) ^ 5 + (2^10*3*673 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5*17*743 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^5*79 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^3*17*227 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3^2*5^4*67 : ℝ) * (x - 1/5) ^ 5 by unfold MS160; ring]
  positivity
private def MS161 (x : ℝ) : ℝ := 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2
private lemma MS161_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS161 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS161 x = (2^6*3*13 : ℝ) * (1/4 - x) ^ 4 + (2^4*5*139 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*5^3*37 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (5^3*109 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (2*3*5^4 : ℝ) * (x - 1/5) ^ 4 by unfold MS161; ring]
  positivity
private def MS162 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS162_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS162 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS162 x = (2^14*23021 : ℝ) * (1/4 - x) ^ 7 + (2^12*5*7*18959 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^10*5^2*139*2357 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^11*3*5^3*53*353 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*5^4*193*239 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*3^3*5^5*421 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*24889 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*13*449 : ℝ) * (x - 1/5) ^ 7 by unfold MS162; ring]
  positivity
private def MS163 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS163_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS163 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS163 x - 1 := by
    rw [show (MS163 x - 1) = (2^16*3*10243 : ℝ) * (1/4 - x) ^ 8 + (2^17*5*19*1283 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^12*5^2*263*2053 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^12*5^3*71*2999 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^11*5^4*19*5507 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^9*5^5*107*613 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^7*20483 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^8*19*479 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*7*17*37 : ℝ) * (x - 1/5) ^ 8 by unfold MS163; ring]
    positivity
  linarith
private def MS164 (x : ℝ) : ℝ := x ^ 3 - x ^ 2 + 2 * x
private lemma MS164_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS164 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS164 x = (2^7*23 : ℝ) * (1/4 - x) ^ 3 + (2^4*5*7*17 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^3*3*5^2*17 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*29 : ℝ) * (x - 1/5) ^ 3 by unfold MS164; ring]
  positivity
private def MS165 (x : ℝ) : ℝ := -x ^ 4 + x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS165_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS165 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS165 x = (2^9*7*11 : ℝ) * (1/4 - x) ^ 4 + (2^6*5^2*101 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^4*5^2*617 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*3^2*5^3*37 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^4*67 : ℝ) * (x - 1/5) ^ 4 by unfold MS165; ring]
  positivity
private def MS166 (x : ℝ) : ℝ := -3 * x ^ 3 + 2 * x ^ 2 - 2 * x + 1
private lemma MS166_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS166 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS166 x = (2^7*41 : ℝ) * (1/4 - x) ^ 3 + (2^4*3^3*5*7 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^3*29 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*37 : ℝ) * (x - 1/5) ^ 3 by unfold MS166; ring]
  positivity
private def MS167 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS167_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS167 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS167 x = (2^10*3*307 : ℝ) * (1/4 - x) ^ 5 + (2^10*5*7*137 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*3^2*5^2*709 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3^2*5^3*19*31 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^6*11 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^6*73 : ℝ) * (x - 1/5) ^ 5 by unfold MS167; ring]
  positivity
private def MS168 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 1
private lemma MS168_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS168 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS168 x = (2^20*59 : ℝ) * (1/4 - x) ^ 6 + (2^12*5*18077 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^8*3*5^2*48073 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^4*11*2789 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*5^5*18353 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*5^7*1171 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (3*5^6*1297 : ℝ) * (x - 1/5) ^ 6 by unfold MS168; ring]
  positivity
private def MS169 (x : ℝ) : ℝ := 4 * x ^ 4 - 3 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS169_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS169 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS169 x = (2^7*257 : ℝ) * (1/4 - x) ^ 4 + (2^4*5*17*97 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*3^2*5^2*13*17 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (5^3*1069 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (2*3^3*5^4 : ℝ) * (x - 1/5) ^ 4 by unfold MS169; ring]
  positivity
private def MS170 (x : ℝ) : ℝ := 6 * x ^ 3 - 4 * x ^ 2 + 3 * x
private lemma MS170_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS170 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS170 x = (2^5*61 : ℝ) * (1/4 - x) ^ 3 + (2^3*5*157 : ℝ) * (x - 1/5) * (1/4 - x) ^ 2 + (2^2*5^2*67 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) + (5^3*19 : ℝ) * (x - 1/5) ^ 3 by unfold MS170; ring]
  positivity
private def MS171 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS171_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS171 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS171 x = (2^13*7*311 : ℝ) * (1/4 - x) ^ 6 + (2^11*5*10729 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^9*3^2*5^2*7*349 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^3*47969 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*3*5^4*7*1399 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*3*5^5*31*103 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (3*5^6*433 : ℝ) * (x - 1/5) ^ 6 by unfold MS171; ring]
  positivity
private def MS172 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 + 3 * x ^ 2 - 2 * x + 1
private lemma MS172_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS172 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS172 x = (2^14*11*13*397 : ℝ) * (1/4 - x) ^ 7 + (2^12*5*491*643 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^14*5^2*211*223 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*5^3*163*3061 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^9*3*5^5*13*509 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^8*5^5*151*157 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*3*5^6*16787 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (3*5^7*3823 : ℝ) * (x - 1/5) ^ 7 by unfold MS172; ring]
  positivity
private def MS173 (x : ℝ) : ℝ := -5 * x ^ 5 + 4 * x ^ 4 - 13 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS173_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS173 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS173 x = (2^10*463 : ℝ) * (1/4 - x) ^ 5 + (2^9*3^3*13^2 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*5*73*197 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^2*11321 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*5^3*4451 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (3*5^4*233 : ℝ) * (x - 1/5) ^ 5 by unfold MS173; ring]
  positivity
private def MS174 (x : ℝ) : ℝ := 6 * x ^ 6 - 5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2
private lemma MS174_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS174 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2 : ℝ)) * MS174 x = (2^13*239 : ℝ) * (1/4 - x) ^ 6 + (2^10*3*5*821 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^7*5^2*7*11*137 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^5*5^3*7*17*101 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^3*5^5*29*53 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2*5^6*523 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^7*37 : ℝ) * (x - 1/5) ^ 6 by unfold MS174; ring]
  positivity
private def MS175 (x : ℝ) : ℝ := -10 * x ^ 4 + 7 * x ^ 3 - 9 * x ^ 2 + 3 * x
private lemma MS175_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS175 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS175 x = (2^7*5*7 : ℝ) * (1/4 - x) ^ 4 + (2^6*3^2*31 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^5*3*5^2*11 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2*5^2*7^3 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (3*5^3*11 : ℝ) * (x - 1/5) ^ 4 by unfold MS175; ring]
  positivity
private def MS176 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS176_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS176 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS176 x = (2^15*3*3691 : ℝ) * (1/4 - x) ^ 7 + (2^14*3^2*5*3533 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^10*5^2*179*1747 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^9*3^2*5^3*151*157 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^6*5^4*349081 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^4*3^3*5^5*17*373 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*11*13*163 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*5437 : ℝ) * (x - 1/5) ^ 7 by unfold MS176; ring]
  positivity
private def MS177 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - 22 * x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS177_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS177 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS177 x - 1 := by
    rw [show (MS177 x - 1) = (2^16*3*17^2*37 : ℝ) * (1/4 - x) ^ 8 + (2^14*5*17^2*709 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^13*5^2*11*83*313 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^4*90931 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^10*5^4*7*32233 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*5^5*572233 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^4*5^8*11*823 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^7*71*719 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*11*457 : ℝ) * (x - 1/5) ^ 8 by unfold MS177; ring]
    positivity
  linarith
private def MS178 (x : ℝ) : ℝ := -x ^ 4 + x ^ 3 - x ^ 2 + 2 * x
private lemma MS178_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS178 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS178 x = (2^8*229 : ℝ) * (1/4 - x) ^ 4 + (2^6*5^3*31 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^6*5^3*7^2 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2^2*3^2*5^3*61 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^5*23 : ℝ) * (x - 1/5) ^ 4 by unfold MS178; ring]
  positivity
private def MS179 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS179_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS179 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS179 x = (2^10*3*257 : ℝ) * (1/4 - x) ^ 5 + (2^9*5*11^2*13 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*3*5^3*11*31 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^3*1381 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^4*11*19 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^5*269 : ℝ) * (x - 1/5) ^ 5 by unfold MS179; ring]
  positivity
private def MS180 (x : ℝ) : ℝ := x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 + 1
private lemma MS180_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS180 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS180 x = (2^10*3*19*53 : ℝ) * (1/4 - x) ^ 5 + (2^9*5*19*317 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^7*5^3*17*113 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^4*1021 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^5*5^4*7*109 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^5*7*139 : ℝ) * (x - 1/5) ^ 5 by unfold MS180; ring]
  positivity
private def MS181 (x : ℝ) : ℝ := 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - 2 * x + 1
private lemma MS181_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS181 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2^2 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2^2 : ℝ)) * MS181 x = (2^7*3^2*23 : ℝ) * (1/4 - x) ^ 4 + (2^4*5*1289 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^2*5^3*7*43 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (5^3*11*71 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (2*5^4*19 : ℝ) * (x - 1/5) ^ 4 by unfold MS181; ring]
  positivity
private def MS182 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS182_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS182 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS182 x = (2^14*1151 : ℝ) * (1/4 - x) ^ 6 + (2^11*5*11*1039 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^9*5^2*11*19*113 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*5^3*52009 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*5^4*32189 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*5^5*7*37*41 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*1459 : ℝ) * (x - 1/5) ^ 6 by unfold MS182; ring]
  positivity
private def MS183 (x : ℝ) : ℝ := -x ^ 6 + x ^ 5 - x ^ 4 + x ^ 3 + 3 * x ^ 2 - 2 * x + 1
private lemma MS183_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS183 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS183 x = (2^13*7*811 : ℝ) * (1/4 - x) ^ 6 + (2^11*5*151*179 : ℝ) * (x - 1/5) * (1/4 - x) ^ 5 + (2^8*3*5^2*83*431 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 4 + (2^6*3^2*5^4*7*19^2 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 3 + (2^4*5^4*67829 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 2 + (2^2*5^6*7*617 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) + (5^6*47*61 : ℝ) * (x - 1/5) ^ 6 by unfold MS183; ring]
  positivity
private def MS184 (x : ℝ) : ℝ := -5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 6 * x ^ 2 - 2 * x + 1
private lemma MS184_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS184 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS184 x = (2^10*3^3*19 : ℝ) * (1/4 - x) ^ 5 + (2^10*7*367 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*3*5*23*239 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*3*5^2*7*631 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*3*5^3*1777 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^4*859 : ℝ) * (x - 1/5) ^ 5 by unfold MS184; ring]
  positivity
private def MS185 (x : ℝ) : ℝ := -5 * x ^ 5 + 4 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2
private lemma MS185_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS185 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(5 : ℝ)) * MS185 x = (2^11*19 : ℝ) * (1/4 - x) ^ 5 + (2^9*7*59 : ℝ) * (x - 1/5) * (1/4 - x) ^ 4 + (2^6*3^3*5*53 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 3 + (2^4*5^3*13*19 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 2 + (2^2*3^2*5^3*59 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) + (5^4*7*13 : ℝ) * (x - 1/5) ^ 5 by unfold MS185; ring]
  positivity
private def MS186 (x : ℝ) : ℝ := -10 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 3 * x
private lemma MS186_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS186 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  apply pos_of_mul_pos (c := ((1 : ℝ)/(2*5 : ℝ))) (by norm_num)
  rw [show ((1 : ℝ)/(2*5 : ℝ)) * MS186 x = (2^9*3*5 : ℝ) * (1/4 - x) ^ 4 + (2^9*3^2*7 : ℝ) * (x - 1/5) * (1/4 - x) ^ 3 + (2^3*5^2*11*23 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 2 + (2*5^2*19*37 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) + (5^3*73 : ℝ) * (x - 1/5) ^ 4 by unfold MS186; ring]
  positivity
private def MS187 (x : ℝ) : ℝ := x ^ 7 - x ^ 6 + x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + 2 * x
private lemma MS187_pos {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    0 < MS187 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  rw [show MS187 x = (2^14*3^2*41*59 : ℝ) * (1/4 - x) ^ 7 + (2^12*3^3*5*31*149 : ℝ) * (x - 1/5) * (1/4 - x) ^ 6 + (2^10*5^2*11*27793 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 5 + (2^13*3*5^3*61*71 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 4 + (2^7*5^4*13*83*157 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 3 + (2^7*3*5^5*61*113 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 2 + (2^3*5^6*22409 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) + (5^7*5197 : ℝ) * (x - 1/5) ^ 7 by unfold MS187; ring]
  positivity
private def MS188 (x : ℝ) : ℝ := -x ^ 8 + x ^ 7 - x ^ 6 + 16 * x ^ 5 - 11 * x ^ 4 + 7 * x ^ 3 - 4 * x ^ 2 + x + 1
private lemma MS188_gt {x : ℝ} (h0 : 1/5 < x) (h1 : x < 1/4) :
    1 < MS188 x := by
  have hx : 0 < x - 1/5 := by linarith
  have hy : 0 < 1/4 - x := by linarith
  have hP : 0 < MS188 x - 1 := by
    rw [show (MS188 x - 1) = (2^18*3*11*13*19 : ℝ) * (1/4 - x) ^ 8 + (2^14*5*208891 : ℝ) * (x - 1/5) * (1/4 - x) ^ 7 + (2^12*5^2*584789 : ℝ) * (x - 1/5) ^ 2 * (1/4 - x) ^ 6 + (2^11*5^3*467213 : ℝ) * (x - 1/5) ^ 3 * (1/4 - x) ^ 5 + (2^8*5^4*7*11*12107 : ℝ) * (x - 1/5) ^ 4 * (1/4 - x) ^ 4 + (2^6*5^5*29*20507 : ℝ) * (x - 1/5) ^ 5 * (1/4 - x) ^ 3 + (2^5*5^7*19*29*43 : ℝ) * (x - 1/5) ^ 6 * (1/4 - x) ^ 2 + (2^2*5^8*10781 : ℝ) * (x - 1/5) ^ 7 * (1/4 - x) + (5^8*31*173 : ℝ) * (x - 1/5) ^ 8 by unfold MS188; ring]
    positivity
  linarith

theorem no_binary_shape_k5_mid (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (hth0 : (1 / 5 : ℝ) < t) (hth1 : t < (1 / 4 : ℝ))
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  have h0 : 1/5 < t := hth0
  have h1 : t < 1/4 := hth1
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + (t * prev q 5 n + prev q 7 n) = 0 ∨
      q n + (t * prev q 5 n + prev q 7 n) = 1 := by
    intro n
    have h := hR n
    rw [coeff_5 Q t n] at h
    simpa [q, add_assoc, add_left_comm, add_comm] using h
  have hprevnn : ∀ d n : ℕ, 0 ≤ prev q d n := by
    intro d n; unfold prev; split_ifs
    · exact hqnn _
    · norm_num
  have hqle : ∀ n, q n ≤ 1 := by
    intro n
    have h := hrec n
    have hp5 : 0 ≤ t * prev q 5 n := mul_nonneg (le_of_lt ht0) (hprevnn 5 n)
    have hp7 : 0 ≤ prev q 7 n := hprevnn 7 n
    rcases h with h | h <;> linarith
  have hqbin : q 1 = 0 ∨ q 1 = 1 := by simpa [prev] using hrec 1
  rcases hqbin with hq_1_0 | hq_1_1
  ·
    have hqbin : q 2 = 0 ∨ q 2 = 1 := by simpa [prev] using hrec 2
    rcases hqbin with hq_2_0 | hq_2_1
    ·
      have hqbin : q 3 = 0 ∨ q 3 = 1 := by simpa [prev] using hrec 3
      rcases hqbin with hq_3_0 | hq_3_1
      ·
        have hqbin : q 4 = 0 ∨ q 4 = 1 := by simpa [prev] using hrec 4
        rcases hqbin with hq_4_0 | hq_4_1
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = MS0 t := by simp [prev, hq0, MS0] <;> ring
          have hq_5_p : q 5 = 1 - MS0 t := forced_val (hqnn 5) (MS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hqbin : q 6 = 0 ∨ q 6 = 1 := by simpa [prev, hq_1_0] using hrec 6
          rcases hqbin with hq_6_0 | hq_6_1
          ·
            have hS : t * prev q 5 7 + prev q 7 7 = MS1 t := by simp [prev, hq_2_0, hq0, MS1] <;> ring
            have hq_7_p : q 7 = 1 - MS1 t := forced_val (hqnn 7) (MS1_pos h0 h1) (by simpa [hS] using hrec 7)
            have hqbin : q 8 = 0 ∨ q 8 = 1 := by simpa [prev, hq_3_0, hq_1_0] using hrec 8
            rcases hqbin with hq_8_0 | hq_8_1
            ·
              have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
              rcases hqbin with hq_9_0 | hq_9_1
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
                have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hqbin : q 11 = 0 ∨ q 11 = 1 := by simpa [prev, hq_6_0, hq_4_0] using hrec 11
                rcases hqbin with hq_11_0 | hq_11_1
                ·
                  have hS : t * prev q 5 12 + prev q 7 12 = MS3 t := by simp [prev, hq_7_p, hq_5_p, MS3, MS1, MS0] <;> ring
                  have hq_12_p : q 12 = 1 - MS3 t := forced_val (hqnn 12) (MS3_pos h0 h1) (by simpa [hS] using hrec 12)
                  have hqbin : q 13 = 0 ∨ q 13 = 1 := by simpa [prev, hq_8_0, hq_6_0] using hrec 13
                  rcases hqbin with hq_13_0 | hq_13_1
                  ·
                    have hqbin : q 14 = 0 ∨ q 14 = 1 := by simpa [prev, hq_9_0, hq_7_p, MS1] using hrec 14
                    rcases hqbin with hq_14_0 | hq_14_1
                    ·
                      have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                      have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                      have hqbin : q 16 = 0 ∨ q 16 = 1 := by simpa [prev, hq_11_0, hq_9_0] using hrec 16
                      rcases hqbin with hq_16_0 | hq_16_1
                      ·
                        have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                        have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                        have hqbin : q 18 = 0 ∨ q 18 = 1 := by simpa [prev, hq_13_0, hq_11_0] using hrec 18
                        rcases hqbin with hq_18_0 | hq_18_1
                        ·
                          have hS : t * prev q 5 19 + prev q 7 19 = MS0 t := by simp [prev, hq_14_0, hq_12_p, MS0, MS3] <;> ring
                          have hq_19_p : q 19 = 1 - MS0 t := forced_val (hqnn 19) (MS0_pos h0 h1) (by simpa [hS] using hrec 19)
                          have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                          have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                          have hqbin : q 21 = 0 ∨ q 21 = 1 := by simpa [prev, hq_16_0, hq_14_0] using hrec 21
                          rcases hqbin with hq_21_0 | hq_21_1
                          ·
                            have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                            have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                            have hqbin : q 23 = 0 ∨ q 23 = 1 := by simpa [prev, hq_18_0, hq_16_0] using hrec 23
                            rcases hqbin with hq_23_0 | hq_23_1
                            ·
                              have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
                              have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
                              have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                              have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                              have hS : t * prev q 5 26 + prev q 7 26 = MS3 t := by simp [prev, hq_21_0, hq_19_p, MS3, MS0] <;> ring
                              have hq_26_p : q 26 = 1 - MS3 t := forced_val (hqnn 26) (MS3_pos h0 h1) (by simpa [hS] using hrec 26)
                              have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                              have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                              have hqbin : q 28 = 0 ∨ q 28 = 1 := by simpa [prev, hq_23_0, hq_21_0] using hrec 28
                              rcases hqbin with hq_28_0 | hq_28_1
                              ·
                                have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
                                have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
                                have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_0, MS12, MS9] <;> ring
                                have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                                have hS : t * prev q 5 31 + prev q 7 31 = MS13 t := by simp [prev, hq_26_p, hq_24_p, MS13, MS3, MS8] <;> ring
                                have hq_31_p : q 31 = 1 - MS13 t := forced_val (hqnn 31) (MS13_pos h0 h1) (by simpa [hS] using hrec 31)
                                have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                                have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                                have hS : t * prev q 5 33 + prev q 7 33 = MS0 t := by simp [prev, hq_28_0, hq_26_p, MS0, MS3] <;> ring
                                have hq_33_p : q 33 = 1 - MS0 t := forced_val (hqnn 33) (MS0_pos h0 h1) (by simpa [hS] using hrec 33)
                                have hS : t * prev q 5 34 + prev q 7 34 = MS15 t := by simp [prev, hq_29_p, hq_27_p, MS15, MS11, MS10] <;> ring
                                have hq_34_p : q 34 = 1 - MS15 t := forced_val (hqnn 34) (MS15_pos h0 h1) (by simpa [hS] using hrec 34)
                                have hS : t * prev q 5 35 + prev q 7 35 = MS16 t := by simp [prev, hq_30_p, hq_28_0, MS16, MS12] <;> ring
                                have hq_35_p : q 35 = 1 - MS16 t := forced_val (hqnn 35) (MS16_pos h0 h1) (by simpa [hS] using hrec 35)
                                have hS : t * prev q 5 36 + prev q 7 36 = MS17 t := by simp [prev, hq_31_p, hq_29_p, MS17, MS13, MS11] <;> ring
                                have hq_36_p : q 36 = 1 - MS17 t := forced_val (hqnn 36) (MS17_pos h0 h1) (by simpa [hS] using hrec 36)
                                have hS : t * prev q 5 37 + prev q 7 37 = MS18 t := by simp [prev, hq_32_p, hq_30_p, MS18, MS14, MS12] <;> ring
                                have hq_37_p : q 37 = 1 - MS18 t := forced_val (hqnn 37) (MS18_pos h0 h1) (by simpa [hS] using hrec 37)
                                have hS : t * prev q 5 38 + prev q 7 38 = MS19 t := by simp [prev, hq_33_p, hq_31_p, MS19, MS0, MS13] <;> ring
                                have hq_38_p : q 38 = 1 - MS19 t := forced_val (hqnn 38) (MS19_pos h0 h1) (by simpa [hS] using hrec 38)
                                have hS : t * prev q 5 39 + prev q 7 39 = MS20 t := by simp [prev, hq_34_p, hq_32_p, MS20, MS15, MS14] <;> ring
                                have hq_39_p : q 39 = 1 - MS20 t := forced_val (hqnn 39) (MS20_pos h0 h1) (by simpa [hS] using hrec 39)
                                have hS : t * prev q 5 40 + prev q 7 40 = MS21 t := by simp [prev, hq_35_p, hq_33_p, MS21, MS16, MS0] <;> ring
                                have hq_40_p : q 40 = 1 - MS21 t := forced_val (hqnn 40) (MS21_pos h0 h1) (by simpa [hS] using hrec 40)
                                have hS : t * prev q 5 41 + prev q 7 41 = MS22 t := by simp [prev, hq_36_p, hq_34_p, MS22, MS17, MS15] <;> ring
                                have hq_41_p : q 41 = 1 - MS22 t := forced_val (hqnn 41) (MS22_pos h0 h1) (by simpa [hS] using hrec 41)
                                have hS : t * prev q 5 42 + prev q 7 42 = MS23 t := by simp [prev, hq_37_p, hq_35_p, MS23, MS18, MS16] <;> ring
                                have hq_42_p : q 42 = 1 - MS23 t := forced_val (hqnn 42) (MS23_pos h0 h1) (by simpa [hS] using hrec 42)
                                have hS : t * prev q 5 43 + prev q 7 43 = MS24 t := by simp [prev, hq_38_p, hq_36_p, MS24, MS19, MS17] <;> ring
                                have hq_43_p : q 43 = 1 - MS24 t := forced_val (hqnn 43) (MS24_pos h0 h1) (by simpa [hS] using hrec 43)
                                have hS : t * prev q 5 44 + prev q 7 44 = MS25 t := by simp [prev, hq_39_p, hq_37_p, MS25, MS20, MS18] <;> ring
                                have hq_44_p : q 44 = 1 - MS25 t := forced_val (hqnn 44) (MS25_pos h0 h1) (by simpa [hS] using hrec 44)
                                have hS : t * prev q 5 45 + prev q 7 45 = MS26 t := by simp [prev, hq_40_p, hq_38_p, MS26, MS21, MS19] <;> ring
                                have hq_45_p : q 45 = 1 - MS26 t := forced_val (hqnn 45) (MS26_pos h0 h1) (by simpa [hS] using hrec 45)
                                have hS : t * prev q 5 46 + prev q 7 46 = MS27 t := by simp [prev, hq_41_p, hq_39_p, MS27, MS22, MS20] <;> ring
                                have hq_46_p : q 46 = 1 - MS27 t := forced_val (hqnn 46) (MS27_pos h0 h1) (by simpa [hS] using hrec 46)
                                have hS : t * prev q 5 47 + prev q 7 47 = MS28 t := by simp [prev, hq_42_p, hq_40_p, MS28, MS23, MS21] <;> ring
                                have hq_47_p : q 47 = 1 - MS28 t := forced_val (hqnn 47) (MS28_pos h0 h1) (by simpa [hS] using hrec 47)
                                have hS : t * prev q 5 48 + prev q 7 48 = MS29 t := by simp [prev, hq_43_p, hq_41_p, MS29, MS24, MS22] <;> ring
                                have hq_48_p : q 48 = 1 - MS29 t := forced_val (hqnn 48) (MS29_pos h0 h1) (by simpa [hS] using hrec 48)
                                have hS : t * prev q 5 49 + prev q 7 49 = MS30 t := by simp [prev, hq_44_p, hq_42_p, MS30, MS25, MS23] <;> ring
                                have hq_49_p : q 49 = 1 - MS30 t := forced_val (hqnn 49) (MS30_pos h0 h1) (by simpa [hS] using hrec 49)
                                have hS : t * prev q 5 54 + prev q 7 54 = MS31 t := by simp [prev, hq_49_p, hq_47_p, MS31, MS30, MS28] <;> ring
                                exact kill_gt (hqnn 54) (MS31_gt h0 h1) (by simpa [hS] using hrec 54)
                              ·
                                have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
                                have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
                                have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_0, MS12, MS9] <;> ring
                                have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                                have hS : t * prev q 5 35 + prev q 7 35 = MS32 t := by simp [prev, hq_30_p, hq_28_1, MS32, MS12] <;> ring
                                exact kill_gt (hqnn 35) (MS32_gt h0 h1) (by simpa [hS] using hrec 35)
                            ·
                              have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
                              have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
                              have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                              have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                              have hS : t * prev q 5 30 + prev q 7 30 = MS33 t := by simp [prev, hq_25_p, hq_23_1, MS33, MS9] <;> ring
                              exact kill_gt (hqnn 30) (MS33_gt h0 h1) (by simpa [hS] using hrec 30)
                          ·
                            have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                            have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                            have hqbin : q 23 = 0 ∨ q 23 = 1 := by simpa [prev, hq_18_0, hq_16_0] using hrec 23
                            rcases hqbin with hq_23_0 | hq_23_1
                            ·
                              have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
                              have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
                              have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                              have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                              have hS : t * prev q 5 26 + prev q 7 26 = MS1 t := by simp [prev, hq_21_1, hq_19_p, MS1, MS0] <;> ring
                              have hq_26_p : q 26 = 1 - MS1 t := forced_val (hqnn 26) (MS1_pos h0 h1) (by simpa [hS] using hrec 26)
                              have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                              have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                              have hS : t * prev q 5 28 + prev q 7 28 = MS1 t := by simp [prev, hq_23_0, hq_21_1, MS1] <;> ring
                              have hq_28_p : q 28 = 1 - MS1 t := forced_val (hqnn 28) (MS1_pos h0 h1) (by simpa [hS] using hrec 28)
                              have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
                              have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
                              have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_0, MS12, MS9] <;> ring
                              have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                              have hS : t * prev q 5 31 + prev q 7 31 = MS34 t := by simp [prev, hq_26_p, hq_24_p, MS34, MS1, MS8] <;> ring
                              have hq_31_p : q 31 = 1 - MS34 t := forced_val (hqnn 31) (MS34_pos h0 h1) (by simpa [hS] using hrec 31)
                              have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                              have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                              have hqbin : q 33 = 0 ∨ q 33 = 1 := by simpa [prev, hq_28_p, hq_26_p, MS1] using hrec 33
                              rcases hqbin with hq_33_0 | hq_33_1
                              ·
                                have hS : t * prev q 5 34 + prev q 7 34 = MS15 t := by simp [prev, hq_29_p, hq_27_p, MS15, MS11, MS10] <;> ring
                                have hq_34_p : q 34 = 1 - MS15 t := forced_val (hqnn 34) (MS15_pos h0 h1) (by simpa [hS] using hrec 34)
                                have hS : t * prev q 5 35 + prev q 7 35 = MS16 t := by simp [prev, hq_30_p, hq_28_p, MS16, MS12, MS1] <;> ring
                                have hq_35_p : q 35 = 1 - MS16 t := forced_val (hqnn 35) (MS16_pos h0 h1) (by simpa [hS] using hrec 35)
                                have hS : t * prev q 5 36 + prev q 7 36 = MS35 t := by simp [prev, hq_31_p, hq_29_p, MS35, MS34, MS11] <;> ring
                                have hq_36_p : q 36 = 1 - MS35 t := forced_val (hqnn 36) (MS35_pos h0 h1) (by simpa [hS] using hrec 36)
                                have hS : t * prev q 5 37 + prev q 7 37 = MS18 t := by simp [prev, hq_32_p, hq_30_p, MS18, MS14, MS12] <;> ring
                                have hq_37_p : q 37 = 1 - MS18 t := forced_val (hqnn 37) (MS18_pos h0 h1) (by simpa [hS] using hrec 37)
                                have hS : t * prev q 5 38 + prev q 7 38 = MS8 t := by simp [prev, hq_33_0, hq_31_p, MS8, MS34] <;> ring
                                have hq_38_p : q 38 = 1 - MS8 t := forced_val (hqnn 38) (MS8_pos h0 h1) (by simpa [hS] using hrec 38)
                                have hS : t * prev q 5 39 + prev q 7 39 = MS20 t := by simp [prev, hq_34_p, hq_32_p, MS20, MS15, MS14] <;> ring
                                have hq_39_p : q 39 = 1 - MS20 t := forced_val (hqnn 39) (MS20_pos h0 h1) (by simpa [hS] using hrec 39)
                                have hS : t * prev q 5 40 + prev q 7 40 = MS36 t := by simp [prev, hq_35_p, hq_33_0, MS36, MS16] <;> ring
                                have hq_40_p : q 40 = 1 - MS36 t := forced_val (hqnn 40) (MS36_pos h0 h1) (by simpa [hS] using hrec 40)
                                have hS : t * prev q 5 41 + prev q 7 41 = MS37 t := by simp [prev, hq_36_p, hq_34_p, MS37, MS35, MS15] <;> ring
                                have hq_41_p : q 41 = 1 - MS37 t := forced_val (hqnn 41) (MS37_pos h0 h1) (by simpa [hS] using hrec 41)
                                have hS : t * prev q 5 42 + prev q 7 42 = MS23 t := by simp [prev, hq_37_p, hq_35_p, MS23, MS18, MS16] <;> ring
                                have hq_42_p : q 42 = 1 - MS23 t := forced_val (hqnn 42) (MS23_pos h0 h1) (by simpa [hS] using hrec 42)
                                have hS : t * prev q 5 43 + prev q 7 43 = MS38 t := by simp [prev, hq_38_p, hq_36_p, MS38, MS8, MS35] <;> ring
                                have hq_43_p : q 43 = 1 - MS38 t := forced_val (hqnn 43) (MS38_pos h0 h1) (by simpa [hS] using hrec 43)
                                have hS : t * prev q 5 44 + prev q 7 44 = MS25 t := by simp [prev, hq_39_p, hq_37_p, MS25, MS20, MS18] <;> ring
                                have hq_44_p : q 44 = 1 - MS25 t := forced_val (hqnn 44) (MS25_pos h0 h1) (by simpa [hS] using hrec 44)
                                have hS : t * prev q 5 45 + prev q 7 45 = MS39 t := by simp [prev, hq_40_p, hq_38_p, MS39, MS36, MS8] <;> ring
                                have hq_45_p : q 45 = 1 - MS39 t := forced_val (hqnn 45) (MS39_pos h0 h1) (by simpa [hS] using hrec 45)
                                have hS : t * prev q 5 46 + prev q 7 46 = MS40 t := by simp [prev, hq_41_p, hq_39_p, MS40, MS37, MS20] <;> ring
                                have hq_46_p : q 46 = 1 - MS40 t := forced_val (hqnn 46) (MS40_pos h0 h1) (by simpa [hS] using hrec 46)
                                have hS : t * prev q 5 47 + prev q 7 47 = MS41 t := by simp [prev, hq_42_p, hq_40_p, MS41, MS23, MS36] <;> ring
                                have hq_47_p : q 47 = 1 - MS41 t := forced_val (hqnn 47) (MS41_pos h0 h1) (by simpa [hS] using hrec 47)
                                have hS : t * prev q 5 48 + prev q 7 48 = MS42 t := by simp [prev, hq_43_p, hq_41_p, MS42, MS38, MS37] <;> ring
                                have hq_48_p : q 48 = 1 - MS42 t := forced_val (hqnn 48) (MS42_pos h0 h1) (by simpa [hS] using hrec 48)
                                have hS : t * prev q 5 49 + prev q 7 49 = MS30 t := by simp [prev, hq_44_p, hq_42_p, MS30, MS25, MS23] <;> ring
                                have hq_49_p : q 49 = 1 - MS30 t := forced_val (hqnn 49) (MS30_pos h0 h1) (by simpa [hS] using hrec 49)
                                have hS : t * prev q 5 50 + prev q 7 50 = MS43 t := by simp [prev, hq_45_p, hq_43_p, MS43, MS39, MS38] <;> ring
                                have hq_50_p : q 50 = 1 - MS43 t := forced_val (hqnn 50) (MS43_pos h0 h1) (by simpa [hS] using hrec 50)
                                have hS : t * prev q 5 51 + prev q 7 51 = MS44 t := by simp [prev, hq_46_p, hq_44_p, MS44, MS40, MS25] <;> ring
                                have hq_51_p : q 51 = 1 - MS44 t := forced_val (hqnn 51) (MS44_pos h0 h1) (by simpa [hS] using hrec 51)
                                have hS : t * prev q 5 52 + prev q 7 52 = MS45 t := by simp [prev, hq_47_p, hq_45_p, MS45, MS41, MS39] <;> ring
                                have hq_52_p : q 52 = 1 - MS45 t := forced_val (hqnn 52) (MS45_pos h0 h1) (by simpa [hS] using hrec 52)
                                have hS : t * prev q 5 53 + prev q 7 53 = MS46 t := by simp [prev, hq_48_p, hq_46_p, MS46, MS42, MS40] <;> ring
                                have hq_53_p : q 53 = 1 - MS46 t := forced_val (hqnn 53) (MS46_pos h0 h1) (by simpa [hS] using hrec 53)
                                have hS : t * prev q 5 54 + prev q 7 54 = MS47 t := by simp [prev, hq_49_p, hq_47_p, MS47, MS30, MS41] <;> ring
                                have hq_54_p : q 54 = 1 - MS47 t := forced_val (hqnn 54) (MS47_pos h0 h1) (by simpa [hS] using hrec 54)
                                have hS : t * prev q 5 59 + prev q 7 59 = MS48 t := by simp [prev, hq_54_p, hq_52_p, MS48, MS47, MS45] <;> ring
                                exact kill_gt (hqnn 59) (MS48_gt h0 h1) (by simpa [hS] using hrec 59)
                              ·
                                have hS : t * prev q 5 34 + prev q 7 34 = MS15 t := by simp [prev, hq_29_p, hq_27_p, MS15, MS11, MS10] <;> ring
                                have hq_34_p : q 34 = 1 - MS15 t := forced_val (hqnn 34) (MS15_pos h0 h1) (by simpa [hS] using hrec 34)
                                have hS : t * prev q 5 35 + prev q 7 35 = MS16 t := by simp [prev, hq_30_p, hq_28_p, MS16, MS12, MS1] <;> ring
                                have hq_35_p : q 35 = 1 - MS16 t := forced_val (hqnn 35) (MS16_pos h0 h1) (by simpa [hS] using hrec 35)
                                have hS : t * prev q 5 40 + prev q 7 40 = MS49 t := by simp [prev, hq_35_p, hq_33_1, MS49, MS16] <;> ring
                                exact kill_gt (hqnn 40) (MS49_gt h0 h1) (by simpa [hS] using hrec 40)
                            ·
                              have hS : t * prev q 5 28 + prev q 7 28 = MS50 t := by simp [prev, hq_23_1, hq_21_1, MS50] <;> ring
                              exact kill_gt (hqnn 28) (MS50_gt h0 h1) (by simpa [hS] using hrec 28)
                        ·
                          have hS : t * prev q 5 19 + prev q 7 19 = MS0 t := by simp [prev, hq_14_0, hq_12_p, MS0, MS3] <;> ring
                          have hq_19_p : q 19 = 1 - MS0 t := forced_val (hqnn 19) (MS0_pos h0 h1) (by simpa [hS] using hrec 19)
                          have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                          have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                          have hS : t * prev q 5 25 + prev q 7 25 = MS51 t := by simp [prev, hq_20_p, hq_18_1, MS51, MS6] <;> ring
                          exact kill_gt (hqnn 25) (MS51_gt h0 h1) (by simpa [hS] using hrec 25)
                      ·
                        have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                        have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                        have hqbin : q 18 = 0 ∨ q 18 = 1 := by simpa [prev, hq_13_0, hq_11_0] using hrec 18
                        rcases hqbin with hq_18_0 | hq_18_1
                        ·
                          have hS : t * prev q 5 19 + prev q 7 19 = MS0 t := by simp [prev, hq_14_0, hq_12_p, MS0, MS3] <;> ring
                          have hq_19_p : q 19 = 1 - MS0 t := forced_val (hqnn 19) (MS0_pos h0 h1) (by simpa [hS] using hrec 19)
                          have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                          have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                          have hS : t * prev q 5 21 + prev q 7 21 = MS0 t := by simp [prev, hq_16_1, hq_14_0, MS0] <;> ring
                          have hq_21_p : q 21 = 1 - MS0 t := forced_val (hqnn 21) (MS0_pos h0 h1) (by simpa [hS] using hrec 21)
                          have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                          have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                          have hS : t * prev q 5 23 + prev q 7 23 = MS1 t := by simp [prev, hq_18_0, hq_16_1, MS1] <;> ring
                          have hq_23_p : q 23 = 1 - MS1 t := forced_val (hqnn 23) (MS1_pos h0 h1) (by simpa [hS] using hrec 23)
                          have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
                          have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
                          have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                          have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                          have hS : t * prev q 5 26 + prev q 7 26 = MS52 t := by simp [prev, hq_21_p, hq_19_p, MS52, MS0] <;> ring
                          have hq_26_p : q 26 = 1 - MS52 t := forced_val (hqnn 26) (MS52_pos h0 h1) (by simpa [hS] using hrec 26)
                          have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                          have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                          have hS : t * prev q 5 28 + prev q 7 28 = MS3 t := by simp [prev, hq_23_p, hq_21_p, MS3, MS1, MS0] <;> ring
                          have hq_28_p : q 28 = 1 - MS3 t := forced_val (hqnn 28) (MS3_pos h0 h1) (by simpa [hS] using hrec 28)
                          have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
                          have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
                          have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_p, MS12, MS9, MS1] <;> ring
                          have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                          have hS : t * prev q 5 31 + prev q 7 31 = MS53 t := by simp [prev, hq_26_p, hq_24_p, MS53, MS52, MS8] <;> ring
                          have hq_31_p : q 31 = 1 - MS53 t := forced_val (hqnn 31) (MS53_pos h0 h1) (by simpa [hS] using hrec 31)
                          have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                          have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                          have hS : t * prev q 5 33 + prev q 7 33 = MS54 t := by simp [prev, hq_28_p, hq_26_p, MS54, MS3, MS52] <;> ring
                          have hq_33_p : q 33 = 1 - MS54 t := forced_val (hqnn 33) (MS54_pos h0 h1) (by simpa [hS] using hrec 33)
                          have hS : t * prev q 5 34 + prev q 7 34 = MS15 t := by simp [prev, hq_29_p, hq_27_p, MS15, MS11, MS10] <;> ring
                          have hq_34_p : q 34 = 1 - MS15 t := forced_val (hqnn 34) (MS15_pos h0 h1) (by simpa [hS] using hrec 34)
                          have hS : t * prev q 5 35 + prev q 7 35 = MS55 t := by simp [prev, hq_30_p, hq_28_p, MS55, MS12, MS3] <;> ring
                          have hq_35_p : q 35 = 1 - MS55 t := forced_val (hqnn 35) (MS55_pos h0 h1) (by simpa [hS] using hrec 35)
                          have hS : t * prev q 5 40 + prev q 7 40 = MS56 t := by simp [prev, hq_35_p, hq_33_p, MS56, MS55, MS54] <;> ring
                          exact kill_gt (hqnn 40) (MS56_gt h0 h1) (by simpa [hS] using hrec 40)
                        ·
                          have hS : t * prev q 5 23 + prev q 7 23 = MS50 t := by simp [prev, hq_18_1, hq_16_1, MS50] <;> ring
                          exact kill_gt (hqnn 23) (MS50_gt h0 h1) (by simpa [hS] using hrec 23)
                    ·
                      have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                      have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                      have hqbin : q 16 = 0 ∨ q 16 = 1 := by simpa [prev, hq_11_0, hq_9_0] using hrec 16
                      rcases hqbin with hq_16_0 | hq_16_1
                      ·
                        have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                        have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                        have hqbin : q 18 = 0 ∨ q 18 = 1 := by simpa [prev, hq_13_0, hq_11_0] using hrec 18
                        rcases hqbin with hq_18_0 | hq_18_1
                        ·
                          have hS : t * prev q 5 19 + prev q 7 19 = MS57 t := by simp [prev, hq_14_1, hq_12_p, MS57, MS3] <;> ring
                          have hq_19_p : q 19 = 1 - MS57 t := forced_val (hqnn 19) (MS57_pos h0 h1) (by simpa [hS] using hrec 19)
                          have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                          have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                          have hS : t * prev q 5 21 + prev q 7 21 = MS1 t := by simp [prev, hq_16_0, hq_14_1, MS1] <;> ring
                          have hq_21_p : q 21 = 1 - MS1 t := forced_val (hqnn 21) (MS1_pos h0 h1) (by simpa [hS] using hrec 21)
                          have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                          have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                          have hqbin : q 23 = 0 ∨ q 23 = 1 := by simpa [prev, hq_18_0, hq_16_0] using hrec 23
                          rcases hqbin with hq_23_0 | hq_23_1
                          ·
                            have hS : t * prev q 5 24 + prev q 7 24 = MS58 t := by simp [prev, hq_19_p, hq_17_p, MS58, MS57, MS5] <;> ring
                            have hq_24_p : q 24 = 1 - MS58 t := forced_val (hqnn 24) (MS58_pos h0 h1) (by simpa [hS] using hrec 24)
                            have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                            have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                            have hS : t * prev q 5 26 + prev q 7 26 = MS59 t := by simp [prev, hq_21_p, hq_19_p, MS59, MS1, MS57] <;> ring
                            have hq_26_p : q 26 = 1 - MS59 t := forced_val (hqnn 26) (MS59_pos h0 h1) (by simpa [hS] using hrec 26)
                            have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                            have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                            have hqbin : q 28 = 0 ∨ q 28 = 1 := by simpa [prev, hq_23_0, hq_21_p, MS1] using hrec 28
                            rcases hqbin with hq_28_0 | hq_28_1
                            ·
                              have hS : t * prev q 5 29 + prev q 7 29 = MS60 t := by simp [prev, hq_24_p, hq_22_p, MS60, MS58, MS7] <;> ring
                              have hq_29_p : q 29 = 1 - MS60 t := forced_val (hqnn 29) (MS60_pos h0 h1) (by simpa [hS] using hrec 29)
                              have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_0, MS12, MS9] <;> ring
                              have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                              have hS : t * prev q 5 31 + prev q 7 31 = MS61 t := by simp [prev, hq_26_p, hq_24_p, MS61, MS59, MS58] <;> ring
                              have hq_31_p : q 31 = 1 - MS61 t := forced_val (hqnn 31) (MS61_pos h0 h1) (by simpa [hS] using hrec 31)
                              have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                              have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                              have hS : t * prev q 5 33 + prev q 7 33 = MS57 t := by simp [prev, hq_28_0, hq_26_p, MS57, MS59] <;> ring
                              have hq_33_p : q 33 = 1 - MS57 t := forced_val (hqnn 33) (MS57_pos h0 h1) (by simpa [hS] using hrec 33)
                              have hS : t * prev q 5 34 + prev q 7 34 = MS62 t := by simp [prev, hq_29_p, hq_27_p, MS62, MS60, MS10] <;> ring
                              have hq_34_p : q 34 = 1 - MS62 t := forced_val (hqnn 34) (MS62_pos h0 h1) (by simpa [hS] using hrec 34)
                              have hS : t * prev q 5 35 + prev q 7 35 = MS16 t := by simp [prev, hq_30_p, hq_28_0, MS16, MS12] <;> ring
                              have hq_35_p : q 35 = 1 - MS16 t := forced_val (hqnn 35) (MS16_pos h0 h1) (by simpa [hS] using hrec 35)
                              have hS : t * prev q 5 36 + prev q 7 36 = MS63 t := by simp [prev, hq_31_p, hq_29_p, MS63, MS61, MS60] <;> ring
                              have hq_36_p : q 36 = 1 - MS63 t := forced_val (hqnn 36) (MS63_pos h0 h1) (by simpa [hS] using hrec 36)
                              have hS : t * prev q 5 37 + prev q 7 37 = MS18 t := by simp [prev, hq_32_p, hq_30_p, MS18, MS14, MS12] <;> ring
                              have hq_37_p : q 37 = 1 - MS18 t := forced_val (hqnn 37) (MS18_pos h0 h1) (by simpa [hS] using hrec 37)
                              have hS : t * prev q 5 38 + prev q 7 38 = MS64 t := by simp [prev, hq_33_p, hq_31_p, MS64, MS57, MS61] <;> ring
                              have hq_38_p : q 38 = 1 - MS64 t := forced_val (hqnn 38) (MS64_pos h0 h1) (by simpa [hS] using hrec 38)
                              have hS : t * prev q 5 39 + prev q 7 39 = MS65 t := by simp [prev, hq_34_p, hq_32_p, MS65, MS62, MS14] <;> ring
                              have hq_39_p : q 39 = 1 - MS65 t := forced_val (hqnn 39) (MS65_pos h0 h1) (by simpa [hS] using hrec 39)
                              have hS : t * prev q 5 40 + prev q 7 40 = MS66 t := by simp [prev, hq_35_p, hq_33_p, MS66, MS16, MS57] <;> ring
                              have hq_40_p : q 40 = 1 - MS66 t := forced_val (hqnn 40) (MS66_pos h0 h1) (by simpa [hS] using hrec 40)
                              have hS : t * prev q 5 41 + prev q 7 41 = MS67 t := by simp [prev, hq_36_p, hq_34_p, MS67, MS63, MS62] <;> ring
                              have hq_41_p : q 41 = 1 - MS67 t := forced_val (hqnn 41) (MS67_pos h0 h1) (by simpa [hS] using hrec 41)
                              have hS : t * prev q 5 42 + prev q 7 42 = MS23 t := by simp [prev, hq_37_p, hq_35_p, MS23, MS18, MS16] <;> ring
                              have hq_42_p : q 42 = 1 - MS23 t := forced_val (hqnn 42) (MS23_pos h0 h1) (by simpa [hS] using hrec 42)
                              have hS : t * prev q 5 43 + prev q 7 43 = MS68 t := by simp [prev, hq_38_p, hq_36_p, MS68, MS64, MS63] <;> ring
                              have hq_43_p : q 43 = 1 - MS68 t := forced_val (hqnn 43) (MS68_pos h0 h1) (by simpa [hS] using hrec 43)
                              have hS : t * prev q 5 44 + prev q 7 44 = MS69 t := by simp [prev, hq_39_p, hq_37_p, MS69, MS65, MS18] <;> ring
                              have hq_44_p : q 44 = 1 - MS69 t := forced_val (hqnn 44) (MS69_pos h0 h1) (by simpa [hS] using hrec 44)
                              have hS : t * prev q 5 45 + prev q 7 45 = MS70 t := by simp [prev, hq_40_p, hq_38_p, MS70, MS66, MS64] <;> ring
                              have hq_45_p : q 45 = 1 - MS70 t := forced_val (hqnn 45) (MS70_pos h0 h1) (by simpa [hS] using hrec 45)
                              have hS : t * prev q 5 46 + prev q 7 46 = MS71 t := by simp [prev, hq_41_p, hq_39_p, MS71, MS67, MS65] <;> ring
                              have hq_46_p : q 46 = 1 - MS71 t := forced_val (hqnn 46) (MS71_pos h0 h1) (by simpa [hS] using hrec 46)
                              have hS : t * prev q 5 47 + prev q 7 47 = MS72 t := by simp [prev, hq_42_p, hq_40_p, MS72, MS23, MS66] <;> ring
                              have hq_47_p : q 47 = 1 - MS72 t := forced_val (hqnn 47) (MS72_pos h0 h1) (by simpa [hS] using hrec 47)
                              have hS : t * prev q 5 48 + prev q 7 48 = MS73 t := by simp [prev, hq_43_p, hq_41_p, MS73, MS68, MS67] <;> ring
                              have hq_48_p : q 48 = 1 - MS73 t := forced_val (hqnn 48) (MS73_pos h0 h1) (by simpa [hS] using hrec 48)
                              have hS : t * prev q 5 49 + prev q 7 49 = MS74 t := by simp [prev, hq_44_p, hq_42_p, MS74, MS69, MS23] <;> ring
                              have hq_49_p : q 49 = 1 - MS74 t := forced_val (hqnn 49) (MS74_pos h0 h1) (by simpa [hS] using hrec 49)
                              have hS : t * prev q 5 50 + prev q 7 50 = MS75 t := by simp [prev, hq_45_p, hq_43_p, MS75, MS70, MS68] <;> ring
                              have hq_50_p : q 50 = 1 - MS75 t := forced_val (hqnn 50) (MS75_pos h0 h1) (by simpa [hS] using hrec 50)
                              have hS : t * prev q 5 51 + prev q 7 51 = MS76 t := by simp [prev, hq_46_p, hq_44_p, MS76, MS71, MS69] <;> ring
                              have hq_51_p : q 51 = 1 - MS76 t := forced_val (hqnn 51) (MS76_pos h0 h1) (by simpa [hS] using hrec 51)
                              have hS : t * prev q 5 52 + prev q 7 52 = MS77 t := by simp [prev, hq_47_p, hq_45_p, MS77, MS72, MS70] <;> ring
                              have hq_52_p : q 52 = 1 - MS77 t := forced_val (hqnn 52) (MS77_pos h0 h1) (by simpa [hS] using hrec 52)
                              have hS : t * prev q 5 53 + prev q 7 53 = MS78 t := by simp [prev, hq_48_p, hq_46_p, MS78, MS73, MS71] <;> ring
                              have hq_53_p : q 53 = 1 - MS78 t := forced_val (hqnn 53) (MS78_pos h0 h1) (by simpa [hS] using hrec 53)
                              have hS : t * prev q 5 54 + prev q 7 54 = MS79 t := by simp [prev, hq_49_p, hq_47_p, MS79, MS74, MS72] <;> ring
                              have hq_54_p : q 54 = 1 - MS79 t := forced_val (hqnn 54) (MS79_pos h0 h1) (by simpa [hS] using hrec 54)
                              have hS : t * prev q 5 55 + prev q 7 55 = MS80 t := by simp [prev, hq_50_p, hq_48_p, MS80, MS75, MS73] <;> ring
                              have hq_55_p : q 55 = 1 - MS80 t := forced_val (hqnn 55) (MS80_pos h0 h1) (by simpa [hS] using hrec 55)
                              have hS : t * prev q 5 56 + prev q 7 56 = MS81 t := by simp [prev, hq_51_p, hq_49_p, MS81, MS76, MS74] <;> ring
                              have hq_56_p : q 56 = 1 - MS81 t := forced_val (hqnn 56) (MS81_pos h0 h1) (by simpa [hS] using hrec 56)
                              have hS : t * prev q 5 57 + prev q 7 57 = MS82 t := by simp [prev, hq_52_p, hq_50_p, MS82, MS77, MS75] <;> ring
                              have hq_57_p : q 57 = 1 - MS82 t := forced_val (hqnn 57) (MS82_pos h0 h1) (by simpa [hS] using hrec 57)
                              have hS : t * prev q 5 58 + prev q 7 58 = MS83 t := by simp [prev, hq_53_p, hq_51_p, MS83, MS78, MS76] <;> ring
                              have hq_58_p : q 58 = 1 - MS83 t := forced_val (hqnn 58) (MS83_pos h0 h1) (by simpa [hS] using hrec 58)
                              have hS : t * prev q 5 59 + prev q 7 59 = MS84 t := by simp [prev, hq_54_p, hq_52_p, MS84, MS79, MS77] <;> ring
                              have hq_59_p : q 59 = 1 - MS84 t := forced_val (hqnn 59) (MS84_pos h0 h1) (by simpa [hS] using hrec 59)
                              have hS : t * prev q 5 60 + prev q 7 60 = MS85 t := by simp [prev, hq_55_p, hq_53_p, MS85, MS80, MS78] <;> ring
                              have hq_60_p : q 60 = 1 - MS85 t := forced_val (hqnn 60) (MS85_pos h0 h1) (by simpa [hS] using hrec 60)
                              have hS : t * prev q 5 61 + prev q 7 61 = MS86 t := by simp [prev, hq_56_p, hq_54_p, MS86, MS81, MS79] <;> ring
                              have hq_61_p : q 61 = 1 - MS86 t := forced_val (hqnn 61) (MS86_pos h0 h1) (by simpa [hS] using hrec 61)
                              have hS : t * prev q 5 62 + prev q 7 62 = MS87 t := by simp [prev, hq_57_p, hq_55_p, MS87, MS82, MS80] <;> ring
                              have hq_62_p : q 62 = 1 - MS87 t := forced_val (hqnn 62) (MS87_pos h0 h1) (by simpa [hS] using hrec 62)
                              have hS : t * prev q 5 63 + prev q 7 63 = MS88 t := by simp [prev, hq_58_p, hq_56_p, MS88, MS83, MS81] <;> ring
                              have hq_63_p : q 63 = 1 - MS88 t := forced_val (hqnn 63) (MS88_pos h0 h1) (by simpa [hS] using hrec 63)
                              have hS : t * prev q 5 64 + prev q 7 64 = MS89 t := by simp [prev, hq_59_p, hq_57_p, MS89, MS84, MS82] <;> ring
                              have hq_64_p : q 64 = 1 - MS89 t := forced_val (hqnn 64) (MS89_pos h0 h1) (by simpa [hS] using hrec 64)
                              have hS : t * prev q 5 65 + prev q 7 65 = MS90 t := by simp [prev, hq_60_p, hq_58_p, MS90, MS85, MS83] <;> ring
                              have hq_65_p : q 65 = 1 - MS90 t := forced_val (hqnn 65) (MS90_pos h0 h1) (by simpa [hS] using hrec 65)
                              have hS : t * prev q 5 66 + prev q 7 66 = MS91 t := by simp [prev, hq_61_p, hq_59_p, MS91, MS86, MS84] <;> ring
                              have hq_66_p : q 66 = 1 - MS91 t := forced_val (hqnn 66) (MS91_pos h0 h1) (by simpa [hS] using hrec 66)
                              have hS : t * prev q 5 67 + prev q 7 67 = MS92 t := by simp [prev, hq_62_p, hq_60_p, MS92, MS87, MS85] <;> ring
                              have hq_67_p : q 67 = 1 - MS92 t := forced_val (hqnn 67) (MS92_pos h0 h1) (by simpa [hS] using hrec 67)
                              have hS : t * prev q 5 68 + prev q 7 68 = MS93 t := by simp [prev, hq_63_p, hq_61_p, MS93, MS88, MS86] <;> ring
                              have hq_68_p : q 68 = 1 - MS93 t := forced_val (hqnn 68) (MS93_pos h0 h1) (by simpa [hS] using hrec 68)
                              have hS : t * prev q 5 69 + prev q 7 69 = MS94 t := by simp [prev, hq_64_p, hq_62_p, MS94, MS89, MS87] <;> ring
                              have hq_69_p : q 69 = 1 - MS94 t := forced_val (hqnn 69) (MS94_pos h0 h1) (by simpa [hS] using hrec 69)
                              have hS : t * prev q 5 70 + prev q 7 70 = MS95 t := by simp [prev, hq_65_p, hq_63_p, MS95, MS90, MS88] <;> ring
                              have hq_70_p : q 70 = 1 - MS95 t := forced_val (hqnn 70) (MS95_pos h0 h1) (by simpa [hS] using hrec 70)
                              have hS : t * prev q 5 71 + prev q 7 71 = MS96 t := by simp [prev, hq_66_p, hq_64_p, MS96, MS91, MS89] <;> ring
                              have hq_71_p : q 71 = 1 - MS96 t := forced_val (hqnn 71) (MS96_pos h0 h1) (by simpa [hS] using hrec 71)
                              have hS : t * prev q 5 72 + prev q 7 72 = MS97 t := by simp [prev, hq_67_p, hq_65_p, MS97, MS92, MS90] <;> ring
                              have hq_72_p : q 72 = 1 - MS97 t := forced_val (hqnn 72) (MS97_pos h0 h1) (by simpa [hS] using hrec 72)
                              have hS : t * prev q 5 73 + prev q 7 73 = MS98 t := by simp [prev, hq_68_p, hq_66_p, MS98, MS93, MS91] <;> ring
                              have hq_73_p : q 73 = 1 - MS98 t := forced_val (hqnn 73) (MS98_pos h0 h1) (by simpa [hS] using hrec 73)
                              have hS : t * prev q 5 74 + prev q 7 74 = MS99 t := by simp [prev, hq_69_p, hq_67_p, MS99, MS94, MS92] <;> ring
                              have hq_74_p : q 74 = 1 - MS99 t := forced_val (hqnn 74) (MS99_pos h0 h1) (by simpa [hS] using hrec 74)
                              have hS : t * prev q 5 75 + prev q 7 75 = MS100 t := by simp [prev, hq_70_p, hq_68_p, MS100, MS95, MS93] <;> ring
                              have hq_75_p : q 75 = 1 - MS100 t := forced_val (hqnn 75) (MS100_pos h0 h1) (by simpa [hS] using hrec 75)
                              have hS : t * prev q 5 76 + prev q 7 76 = MS101 t := by simp [prev, hq_71_p, hq_69_p, MS101, MS96, MS94] <;> ring
                              have hq_76_p : q 76 = 1 - MS101 t := forced_val (hqnn 76) (MS101_pos h0 h1) (by simpa [hS] using hrec 76)
                              have hS : t * prev q 5 77 + prev q 7 77 = MS102 t := by simp [prev, hq_72_p, hq_70_p, MS102, MS97, MS95] <;> ring
                              have hq_77_p : q 77 = 1 - MS102 t := forced_val (hqnn 77) (MS102_pos h0 h1) (by simpa [hS] using hrec 77)
                              have hS : t * prev q 5 78 + prev q 7 78 = MS103 t := by simp [prev, hq_73_p, hq_71_p, MS103, MS98, MS96] <;> ring
                              have hq_78_p : q 78 = 1 - MS103 t := forced_val (hqnn 78) (MS103_pos h0 h1) (by simpa [hS] using hrec 78)
                              have hS : t * prev q 5 79 + prev q 7 79 = MS104 t := by simp [prev, hq_74_p, hq_72_p, MS104, MS99, MS97] <;> ring
                              have hq_79_p : q 79 = 1 - MS104 t := forced_val (hqnn 79) (MS104_pos h0 h1) (by simpa [hS] using hrec 79)
                              have hS : t * prev q 5 80 + prev q 7 80 = MS105 t := by simp [prev, hq_75_p, hq_73_p, MS105, MS100, MS98] <;> ring
                              have hq_80_p : q 80 = 1 - MS105 t := forced_val (hqnn 80) (MS105_pos h0 h1) (by simpa [hS] using hrec 80)
                              have hS : t * prev q 5 81 + prev q 7 81 = MS106 t := by simp [prev, hq_76_p, hq_74_p, MS106, MS101, MS99] <;> ring
                              have hq_81_p : q 81 = 1 - MS106 t := forced_val (hqnn 81) (MS106_pos h0 h1) (by simpa [hS] using hrec 81)
                              have hS : t * prev q 5 82 + prev q 7 82 = MS107 t := by simp [prev, hq_77_p, hq_75_p, MS107, MS102, MS100] <;> ring
                              have hq_82_p : q 82 = 1 - MS107 t := forced_val (hqnn 82) (MS107_pos h0 h1) (by simpa [hS] using hrec 82)
                              have hS : t * prev q 5 83 + prev q 7 83 = MS108 t := by simp [prev, hq_78_p, hq_76_p, MS108, MS103, MS101] <;> ring
                              have hq_83_p : q 83 = 1 - MS108 t := forced_val (hqnn 83) (MS108_pos h0 h1) (by simpa [hS] using hrec 83)
                              have hS : t * prev q 5 84 + prev q 7 84 = MS109 t := by simp [prev, hq_79_p, hq_77_p, MS109, MS104, MS102] <;> ring
                              have hq_84_p : q 84 = 1 - MS109 t := forced_val (hqnn 84) (MS109_pos h0 h1) (by simpa [hS] using hrec 84)
                              have hS : t * prev q 5 85 + prev q 7 85 = MS110 t := by simp [prev, hq_80_p, hq_78_p, MS110, MS105, MS103] <;> ring
                              have hq_85_p : q 85 = 1 - MS110 t := forced_val (hqnn 85) (MS110_pos h0 h1) (by simpa [hS] using hrec 85)
                              have hS : t * prev q 5 86 + prev q 7 86 = MS111 t := by simp [prev, hq_81_p, hq_79_p, MS111, MS106, MS104] <;> ring
                              have hq_86_p : q 86 = 1 - MS111 t := forced_val (hqnn 86) (MS111_pos h0 h1) (by simpa [hS] using hrec 86)
                              have hS : t * prev q 5 87 + prev q 7 87 = MS112 t := by simp [prev, hq_82_p, hq_80_p, MS112, MS107, MS105] <;> ring
                              have hq_87_p : q 87 = 1 - MS112 t := forced_val (hqnn 87) (MS112_pos h0 h1) (by simpa [hS] using hrec 87)
                              have hS : t * prev q 5 88 + prev q 7 88 = MS113 t := by simp [prev, hq_83_p, hq_81_p, MS113, MS108, MS106] <;> ring
                              have hq_88_p : q 88 = 1 - MS113 t := forced_val (hqnn 88) (MS113_pos h0 h1) (by simpa [hS] using hrec 88)
                              have hS : t * prev q 5 89 + prev q 7 89 = MS114 t := by simp [prev, hq_84_p, hq_82_p, MS114, MS109, MS107] <;> ring
                              have hq_89_p : q 89 = 1 - MS114 t := forced_val (hqnn 89) (MS114_pos h0 h1) (by simpa [hS] using hrec 89)
                              have hS : t * prev q 5 90 + prev q 7 90 = MS115 t := by simp [prev, hq_85_p, hq_83_p, MS115, MS110, MS108] <;> ring
                              have hq_90_p : q 90 = 1 - MS115 t := forced_val (hqnn 90) (MS115_pos h0 h1) (by simpa [hS] using hrec 90)
                              have hS : t * prev q 5 91 + prev q 7 91 = MS116 t := by simp [prev, hq_86_p, hq_84_p, MS116, MS111, MS109] <;> ring
                              have hq_91_p : q 91 = 1 - MS116 t := forced_val (hqnn 91) (MS116_pos h0 h1) (by simpa [hS] using hrec 91)
                              have hS : t * prev q 5 92 + prev q 7 92 = MS117 t := by simp [prev, hq_87_p, hq_85_p, MS117, MS112, MS110] <;> ring
                              have hq_92_p : q 92 = 1 - MS117 t := forced_val (hqnn 92) (MS117_pos h0 h1) (by simpa [hS] using hrec 92)
                              have hS : t * prev q 5 93 + prev q 7 93 = MS118 t := by simp [prev, hq_88_p, hq_86_p, MS118, MS113, MS111] <;> ring
                              have hq_93_p : q 93 = 1 - MS118 t := forced_val (hqnn 93) (MS118_pos h0 h1) (by simpa [hS] using hrec 93)
                              have hS : t * prev q 5 94 + prev q 7 94 = MS119 t := by simp [prev, hq_89_p, hq_87_p, MS119, MS114, MS112] <;> ring
                              have hq_94_p : q 94 = 1 - MS119 t := forced_val (hqnn 94) (MS119_pos h0 h1) (by simpa [hS] using hrec 94)
                              have hS : t * prev q 5 95 + prev q 7 95 = MS120 t := by simp [prev, hq_90_p, hq_88_p, MS120, MS115, MS113] <;> ring
                              have hq_95_p : q 95 = 1 - MS120 t := forced_val (hqnn 95) (MS120_pos h0 h1) (by simpa [hS] using hrec 95)
                              have hS : t * prev q 5 96 + prev q 7 96 = MS121 t := by simp [prev, hq_91_p, hq_89_p, MS121, MS116, MS114] <;> ring
                              have hq_96_p : q 96 = 1 - MS121 t := forced_val (hqnn 96) (MS121_pos h0 h1) (by simpa [hS] using hrec 96)
                              have hS : t * prev q 5 97 + prev q 7 97 = MS122 t := by simp [prev, hq_92_p, hq_90_p, MS122, MS117, MS115] <;> ring
                              have hq_97_p : q 97 = 1 - MS122 t := forced_val (hqnn 97) (MS122_pos h0 h1) (by simpa [hS] using hrec 97)
                              have hS : t * prev q 5 98 + prev q 7 98 = MS123 t := by simp [prev, hq_93_p, hq_91_p, MS123, MS118, MS116] <;> ring
                              have hq_98_p : q 98 = 1 - MS123 t := forced_val (hqnn 98) (MS123_pos h0 h1) (by simpa [hS] using hrec 98)
                              have hS : t * prev q 5 99 + prev q 7 99 = MS124 t := by simp [prev, hq_94_p, hq_92_p, MS124, MS119, MS117] <;> ring
                              have hq_99_p : q 99 = 1 - MS124 t := forced_val (hqnn 99) (MS124_pos h0 h1) (by simpa [hS] using hrec 99)
                              have hS : t * prev q 5 100 + prev q 7 100 = MS125 t := by simp [prev, hq_95_p, hq_93_p, MS125, MS120, MS118] <;> ring
                              have hq_100_p : q 100 = 1 - MS125 t := forced_val (hqnn 100) (MS125_pos h0 h1) (by simpa [hS] using hrec 100)
                              have hS : t * prev q 5 101 + prev q 7 101 = MS126 t := by simp [prev, hq_96_p, hq_94_p, MS126, MS121, MS119] <;> ring
                              have hq_101_p : q 101 = 1 - MS126 t := forced_val (hqnn 101) (MS126_pos h0 h1) (by simpa [hS] using hrec 101)
                              have hS : t * prev q 5 102 + prev q 7 102 = MS127 t := by simp [prev, hq_97_p, hq_95_p, MS127, MS122, MS120] <;> ring
                              have hq_102_p : q 102 = 1 - MS127 t := forced_val (hqnn 102) (MS127_pos h0 h1) (by simpa [hS] using hrec 102)
                              have hS : t * prev q 5 103 + prev q 7 103 = MS128 t := by simp [prev, hq_98_p, hq_96_p, MS128, MS123, MS121] <;> ring
                              have hq_103_p : q 103 = 1 - MS128 t := forced_val (hqnn 103) (MS128_pos h0 h1) (by simpa [hS] using hrec 103)
                              have hS : t * prev q 5 108 + prev q 7 108 = MS129 t := by simp [prev, hq_103_p, hq_101_p, MS129, MS128, MS126] <;> ring
                              exact kill_gt (hqnn 108) (MS129_gt h0 h1) (by simpa [hS] using hrec 108)
                            ·
                              have hS : t * prev q 5 29 + prev q 7 29 = MS60 t := by simp [prev, hq_24_p, hq_22_p, MS60, MS58, MS7] <;> ring
                              have hq_29_p : q 29 = 1 - MS60 t := forced_val (hqnn 29) (MS60_pos h0 h1) (by simpa [hS] using hrec 29)
                              have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_0, MS12, MS9] <;> ring
                              have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                              have hS : t * prev q 5 35 + prev q 7 35 = MS32 t := by simp [prev, hq_30_p, hq_28_1, MS32, MS12] <;> ring
                              exact kill_gt (hqnn 35) (MS32_gt h0 h1) (by simpa [hS] using hrec 35)
                          ·
                            have hS : t * prev q 5 24 + prev q 7 24 = MS58 t := by simp [prev, hq_19_p, hq_17_p, MS58, MS57, MS5] <;> ring
                            have hq_24_p : q 24 = 1 - MS58 t := forced_val (hqnn 24) (MS58_pos h0 h1) (by simpa [hS] using hrec 24)
                            have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                            have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                            have hS : t * prev q 5 30 + prev q 7 30 = MS33 t := by simp [prev, hq_25_p, hq_23_1, MS33, MS9] <;> ring
                            exact kill_gt (hqnn 30) (MS33_gt h0 h1) (by simpa [hS] using hrec 30)
                        ·
                          have hS : t * prev q 5 19 + prev q 7 19 = MS57 t := by simp [prev, hq_14_1, hq_12_p, MS57, MS3] <;> ring
                          have hq_19_p : q 19 = 1 - MS57 t := forced_val (hqnn 19) (MS57_pos h0 h1) (by simpa [hS] using hrec 19)
                          have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                          have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                          have hS : t * prev q 5 25 + prev q 7 25 = MS51 t := by simp [prev, hq_20_p, hq_18_1, MS51, MS6] <;> ring
                          exact kill_gt (hqnn 25) (MS51_gt h0 h1) (by simpa [hS] using hrec 25)
                      ·
                        have hS : t * prev q 5 21 + prev q 7 21 = MS50 t := by simp [prev, hq_16_1, hq_14_1, MS50] <;> ring
                        exact kill_gt (hqnn 21) (MS50_gt h0 h1) (by simpa [hS] using hrec 21)
                  ·
                    have hqbin : q 14 = 0 ∨ q 14 = 1 := by simpa [prev, hq_9_0, hq_7_p, MS1] using hrec 14
                    rcases hqbin with hq_14_0 | hq_14_1
                    ·
                      have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                      have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                      have hS : t * prev q 5 20 + prev q 7 20 = MS130 t := by simp [prev, hq_15_p, hq_13_1, MS130, MS4] <;> ring
                      exact kill_gt (hqnn 20) (MS130_gt h0 h1) (by simpa [hS] using hrec 20)
                    ·
                      have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                      have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                      have hS : t * prev q 5 20 + prev q 7 20 = MS130 t := by simp [prev, hq_15_p, hq_13_1, MS130, MS4] <;> ring
                      exact kill_gt (hqnn 20) (MS130_gt h0 h1) (by simpa [hS] using hrec 20)
                ·
                  have hS : t * prev q 5 12 + prev q 7 12 = MS3 t := by simp [prev, hq_7_p, hq_5_p, MS3, MS1, MS0] <;> ring
                  have hq_12_p : q 12 = 1 - MS3 t := forced_val (hqnn 12) (MS3_pos h0 h1) (by simpa [hS] using hrec 12)
                  have hqbin : q 13 = 0 ∨ q 13 = 1 := by simpa [prev, hq_8_0, hq_6_0] using hrec 13
                  rcases hqbin with hq_13_0 | hq_13_1
                  ·
                    have hqbin : q 14 = 0 ∨ q 14 = 1 := by simpa [prev, hq_9_0, hq_7_p, MS1] using hrec 14
                    rcases hqbin with hq_14_0 | hq_14_1
                    ·
                      have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                      have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                      have hS : t * prev q 5 16 + prev q 7 16 = MS0 t := by simp [prev, hq_11_1, hq_9_0, MS0] <;> ring
                      have hq_16_p : q 16 = 1 - MS0 t := forced_val (hqnn 16) (MS0_pos h0 h1) (by simpa [hS] using hrec 16)
                      have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                      have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                      have hS : t * prev q 5 18 + prev q 7 18 = MS1 t := by simp [prev, hq_13_0, hq_11_1, MS1] <;> ring
                      have hq_18_p : q 18 = 1 - MS1 t := forced_val (hqnn 18) (MS1_pos h0 h1) (by simpa [hS] using hrec 18)
                      have hS : t * prev q 5 19 + prev q 7 19 = MS0 t := by simp [prev, hq_14_0, hq_12_p, MS0, MS3] <;> ring
                      have hq_19_p : q 19 = 1 - MS0 t := forced_val (hqnn 19) (MS0_pos h0 h1) (by simpa [hS] using hrec 19)
                      have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                      have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                      have hS : t * prev q 5 21 + prev q 7 21 = MS2 t := by simp [prev, hq_16_p, hq_14_0, MS2, MS0] <;> ring
                      have hq_21_p : q 21 = 1 - MS2 t := forced_val (hqnn 21) (MS2_pos h0 h1) (by simpa [hS] using hrec 21)
                      have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                      have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                      have hS : t * prev q 5 23 + prev q 7 23 = MS3 t := by simp [prev, hq_18_p, hq_16_p, MS3, MS1, MS0] <;> ring
                      have hq_23_p : q 23 = 1 - MS3 t := forced_val (hqnn 23) (MS3_pos h0 h1) (by simpa [hS] using hrec 23)
                      have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
                      have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
                      have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_p, MS9, MS6, MS1] <;> ring
                      have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                      have hS : t * prev q 5 26 + prev q 7 26 = MS131 t := by simp [prev, hq_21_p, hq_19_p, MS131, MS2, MS0] <;> ring
                      have hq_26_p : q 26 = 1 - MS131 t := forced_val (hqnn 26) (MS131_pos h0 h1) (by simpa [hS] using hrec 26)
                      have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                      have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                      have hS : t * prev q 5 28 + prev q 7 28 = MS5 t := by simp [prev, hq_23_p, hq_21_p, MS5, MS3, MS2] <;> ring
                      have hq_28_p : q 28 = 1 - MS5 t := forced_val (hqnn 28) (MS5_pos h0 h1) (by simpa [hS] using hrec 28)
                      have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
                      have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
                      have hS : t * prev q 5 30 + prev q 7 30 = MS132 t := by simp [prev, hq_25_p, hq_23_p, MS132, MS9, MS3] <;> ring
                      have hq_30_p : q 30 = 1 - MS132 t := forced_val (hqnn 30) (MS132_pos h0 h1) (by simpa [hS] using hrec 30)
                      have hS : t * prev q 5 31 + prev q 7 31 = MS133 t := by simp [prev, hq_26_p, hq_24_p, MS133, MS131, MS8] <;> ring
                      have hq_31_p : q 31 = 1 - MS133 t := forced_val (hqnn 31) (MS133_pos h0 h1) (by simpa [hS] using hrec 31)
                      have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                      have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                      have hS : t * prev q 5 33 + prev q 7 33 = MS134 t := by simp [prev, hq_28_p, hq_26_p, MS134, MS5, MS131] <;> ring
                      have hq_33_p : q 33 = 1 - MS134 t := forced_val (hqnn 33) (MS134_pos h0 h1) (by simpa [hS] using hrec 33)
                      have hS : t * prev q 5 34 + prev q 7 34 = MS15 t := by simp [prev, hq_29_p, hq_27_p, MS15, MS11, MS10] <;> ring
                      have hq_34_p : q 34 = 1 - MS15 t := forced_val (hqnn 34) (MS15_pos h0 h1) (by simpa [hS] using hrec 34)
                      have hS : t * prev q 5 35 + prev q 7 35 = MS135 t := by simp [prev, hq_30_p, hq_28_p, MS135, MS132, MS5] <;> ring
                      have hq_35_p : q 35 = 1 - MS135 t := forced_val (hqnn 35) (MS135_pos h0 h1) (by simpa [hS] using hrec 35)
                      have hS : t * prev q 5 40 + prev q 7 40 = MS136 t := by simp [prev, hq_35_p, hq_33_p, MS136, MS135, MS134] <;> ring
                      exact kill_gt (hqnn 40) (MS136_gt h0 h1) (by simpa [hS] using hrec 40)
                    ·
                      have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                      have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                      have hS : t * prev q 5 16 + prev q 7 16 = MS0 t := by simp [prev, hq_11_1, hq_9_0, MS0] <;> ring
                      have hq_16_p : q 16 = 1 - MS0 t := forced_val (hqnn 16) (MS0_pos h0 h1) (by simpa [hS] using hrec 16)
                      have hS : t * prev q 5 21 + prev q 7 21 = MS137 t := by simp [prev, hq_16_p, hq_14_1, MS137, MS0] <;> ring
                      exact kill_gt (hqnn 21) (MS137_gt h0 h1) (by simpa [hS] using hrec 21)
                  ·
                    have hS : t * prev q 5 18 + prev q 7 18 = MS50 t := by simp [prev, hq_13_1, hq_11_1, MS50] <;> ring
                    exact kill_gt (hqnn 18) (MS50_gt h0 h1) (by simpa [hS] using hrec 18)
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
                have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hqbin : q 11 = 0 ∨ q 11 = 1 := by simpa [prev, hq_6_0, hq_4_0] using hrec 11
                rcases hqbin with hq_11_0 | hq_11_1
                ·
                  have hS : t * prev q 5 12 + prev q 7 12 = MS3 t := by simp [prev, hq_7_p, hq_5_p, MS3, MS1, MS0] <;> ring
                  have hq_12_p : q 12 = 1 - MS3 t := forced_val (hqnn 12) (MS3_pos h0 h1) (by simpa [hS] using hrec 12)
                  have hqbin : q 13 = 0 ∨ q 13 = 1 := by simpa [prev, hq_8_0, hq_6_0] using hrec 13
                  rcases hqbin with hq_13_0 | hq_13_1
                  ·
                    have hS : t * prev q 5 14 + prev q 7 14 = MS0 t := by simp [prev, hq_9_1, hq_7_p, MS0, MS1] <;> ring
                    have hq_14_p : q 14 = 1 - MS0 t := forced_val (hqnn 14) (MS0_pos h0 h1) (by simpa [hS] using hrec 14)
                    have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                    have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                    have hS : t * prev q 5 16 + prev q 7 16 = MS1 t := by simp [prev, hq_11_0, hq_9_1, MS1] <;> ring
                    have hq_16_p : q 16 = 1 - MS1 t := forced_val (hqnn 16) (MS1_pos h0 h1) (by simpa [hS] using hrec 16)
                    have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                    have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                    have hqbin : q 18 = 0 ∨ q 18 = 1 := by simpa [prev, hq_13_0, hq_11_0] using hrec 18
                    rcases hqbin with hq_18_0 | hq_18_1
                    ·
                      have hS : t * prev q 5 19 + prev q 7 19 = MS138 t := by simp [prev, hq_14_p, hq_12_p, MS138, MS0, MS3] <;> ring
                      have hq_19_p : q 19 = 1 - MS138 t := forced_val (hqnn 19) (MS138_pos h0 h1) (by simpa [hS] using hrec 19)
                      have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                      have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                      have hS : t * prev q 5 21 + prev q 7 21 = MS3 t := by simp [prev, hq_16_p, hq_14_p, MS3, MS1, MS0] <;> ring
                      have hq_21_p : q 21 = 1 - MS3 t := forced_val (hqnn 21) (MS3_pos h0 h1) (by simpa [hS] using hrec 21)
                      have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                      have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                      have hqbin : q 23 = 0 ∨ q 23 = 1 := by simpa [prev, hq_18_0, hq_16_p, MS1] using hrec 23
                      rcases hqbin with hq_23_0 | hq_23_1
                      ·
                        have hS : t * prev q 5 24 + prev q 7 24 = MS139 t := by simp [prev, hq_19_p, hq_17_p, MS139, MS138, MS5] <;> ring
                        have hq_24_p : q 24 = 1 - MS139 t := forced_val (hqnn 24) (MS139_pos h0 h1) (by simpa [hS] using hrec 24)
                        have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                        have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                        have hS : t * prev q 5 26 + prev q 7 26 = MS140 t := by simp [prev, hq_21_p, hq_19_p, MS140, MS3, MS138] <;> ring
                        have hq_26_p : q 26 = 1 - MS140 t := forced_val (hqnn 26) (MS140_pos h0 h1) (by simpa [hS] using hrec 26)
                        have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                        have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                        have hS : t * prev q 5 28 + prev q 7 28 = MS0 t := by simp [prev, hq_23_0, hq_21_p, MS0, MS3] <;> ring
                        have hq_28_p : q 28 = 1 - MS0 t := forced_val (hqnn 28) (MS0_pos h0 h1) (by simpa [hS] using hrec 28)
                        have hS : t * prev q 5 29 + prev q 7 29 = MS141 t := by simp [prev, hq_24_p, hq_22_p, MS141, MS139, MS7] <;> ring
                        have hq_29_p : q 29 = 1 - MS141 t := forced_val (hqnn 29) (MS141_pos h0 h1) (by simpa [hS] using hrec 29)
                        have hS : t * prev q 5 30 + prev q 7 30 = MS12 t := by simp [prev, hq_25_p, hq_23_0, MS12, MS9] <;> ring
                        have hq_30_p : q 30 = 1 - MS12 t := forced_val (hqnn 30) (MS12_pos h0 h1) (by simpa [hS] using hrec 30)
                        have hS : t * prev q 5 31 + prev q 7 31 = MS142 t := by simp [prev, hq_26_p, hq_24_p, MS142, MS140, MS139] <;> ring
                        have hq_31_p : q 31 = 1 - MS142 t := forced_val (hqnn 31) (MS142_pos h0 h1) (by simpa [hS] using hrec 31)
                        have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                        have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                        have hS : t * prev q 5 33 + prev q 7 33 = MS143 t := by simp [prev, hq_28_p, hq_26_p, MS143, MS0, MS140] <;> ring
                        have hq_33_p : q 33 = 1 - MS143 t := forced_val (hqnn 33) (MS143_pos h0 h1) (by simpa [hS] using hrec 33)
                        have hS : t * prev q 5 34 + prev q 7 34 = MS144 t := by simp [prev, hq_29_p, hq_27_p, MS144, MS141, MS10] <;> ring
                        have hq_34_p : q 34 = 1 - MS144 t := forced_val (hqnn 34) (MS144_pos h0 h1) (by simpa [hS] using hrec 34)
                        have hS : t * prev q 5 35 + prev q 7 35 = MS145 t := by simp [prev, hq_30_p, hq_28_p, MS145, MS12, MS0] <;> ring
                        have hq_35_p : q 35 = 1 - MS145 t := forced_val (hqnn 35) (MS145_pos h0 h1) (by simpa [hS] using hrec 35)
                        have hS : t * prev q 5 36 + prev q 7 36 = MS146 t := by simp [prev, hq_31_p, hq_29_p, MS146, MS142, MS141] <;> ring
                        have hq_36_p : q 36 = 1 - MS146 t := forced_val (hqnn 36) (MS146_pos h0 h1) (by simpa [hS] using hrec 36)
                        have hS : t * prev q 5 37 + prev q 7 37 = MS18 t := by simp [prev, hq_32_p, hq_30_p, MS18, MS14, MS12] <;> ring
                        have hq_37_p : q 37 = 1 - MS18 t := forced_val (hqnn 37) (MS18_pos h0 h1) (by simpa [hS] using hrec 37)
                        have hS : t * prev q 5 38 + prev q 7 38 = MS147 t := by simp [prev, hq_33_p, hq_31_p, MS147, MS143, MS142] <;> ring
                        have hq_38_p : q 38 = 1 - MS147 t := forced_val (hqnn 38) (MS147_pos h0 h1) (by simpa [hS] using hrec 38)
                        have hS : t * prev q 5 39 + prev q 7 39 = MS148 t := by simp [prev, hq_34_p, hq_32_p, MS148, MS144, MS14] <;> ring
                        have hq_39_p : q 39 = 1 - MS148 t := forced_val (hqnn 39) (MS148_pos h0 h1) (by simpa [hS] using hrec 39)
                        have hS : t * prev q 5 40 + prev q 7 40 = MS149 t := by simp [prev, hq_35_p, hq_33_p, MS149, MS145, MS143] <;> ring
                        have hq_40_p : q 40 = 1 - MS149 t := forced_val (hqnn 40) (MS149_pos h0 h1) (by simpa [hS] using hrec 40)
                        have hS : t * prev q 5 41 + prev q 7 41 = MS150 t := by simp [prev, hq_36_p, hq_34_p, MS150, MS146, MS144] <;> ring
                        have hq_41_p : q 41 = 1 - MS150 t := forced_val (hqnn 41) (MS150_pos h0 h1) (by simpa [hS] using hrec 41)
                        have hS : t * prev q 5 42 + prev q 7 42 = MS151 t := by simp [prev, hq_37_p, hq_35_p, MS151, MS18, MS145] <;> ring
                        have hq_42_p : q 42 = 1 - MS151 t := forced_val (hqnn 42) (MS151_pos h0 h1) (by simpa [hS] using hrec 42)
                        have hS : t * prev q 5 43 + prev q 7 43 = MS152 t := by simp [prev, hq_38_p, hq_36_p, MS152, MS147, MS146] <;> ring
                        have hq_43_p : q 43 = 1 - MS152 t := forced_val (hqnn 43) (MS152_pos h0 h1) (by simpa [hS] using hrec 43)
                        have hS : t * prev q 5 44 + prev q 7 44 = MS153 t := by simp [prev, hq_39_p, hq_37_p, MS153, MS148, MS18] <;> ring
                        have hq_44_p : q 44 = 1 - MS153 t := forced_val (hqnn 44) (MS153_pos h0 h1) (by simpa [hS] using hrec 44)
                        have hS : t * prev q 5 49 + prev q 7 49 = MS154 t := by simp [prev, hq_44_p, hq_42_p, MS154, MS153, MS151] <;> ring
                        exact kill_gt (hqnn 49) (MS154_gt h0 h1) (by simpa [hS] using hrec 49)
                      ·
                        have hS : t * prev q 5 24 + prev q 7 24 = MS139 t := by simp [prev, hq_19_p, hq_17_p, MS139, MS138, MS5] <;> ring
                        have hq_24_p : q 24 = 1 - MS139 t := forced_val (hqnn 24) (MS139_pos h0 h1) (by simpa [hS] using hrec 24)
                        have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                        have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                        have hS : t * prev q 5 30 + prev q 7 30 = MS33 t := by simp [prev, hq_25_p, hq_23_1, MS33, MS9] <;> ring
                        exact kill_gt (hqnn 30) (MS33_gt h0 h1) (by simpa [hS] using hrec 30)
                    ·
                      have hS : t * prev q 5 19 + prev q 7 19 = MS138 t := by simp [prev, hq_14_p, hq_12_p, MS138, MS0, MS3] <;> ring
                      have hq_19_p : q 19 = 1 - MS138 t := forced_val (hqnn 19) (MS138_pos h0 h1) (by simpa [hS] using hrec 19)
                      have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                      have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                      have hS : t * prev q 5 25 + prev q 7 25 = MS51 t := by simp [prev, hq_20_p, hq_18_1, MS51, MS6] <;> ring
                      exact kill_gt (hqnn 25) (MS51_gt h0 h1) (by simpa [hS] using hrec 25)
                  ·
                    have hS : t * prev q 5 14 + prev q 7 14 = MS0 t := by simp [prev, hq_9_1, hq_7_p, MS0, MS1] <;> ring
                    have hq_14_p : q 14 = 1 - MS0 t := forced_val (hqnn 14) (MS0_pos h0 h1) (by simpa [hS] using hrec 14)
                    have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                    have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                    have hS : t * prev q 5 20 + prev q 7 20 = MS130 t := by simp [prev, hq_15_p, hq_13_1, MS130, MS4] <;> ring
                    exact kill_gt (hqnn 20) (MS130_gt h0 h1) (by simpa [hS] using hrec 20)
                ·
                  have hS : t * prev q 5 16 + prev q 7 16 = MS50 t := by simp [prev, hq_11_1, hq_9_1, MS50] <;> ring
                  exact kill_gt (hqnn 16) (MS50_gt h0 h1) (by simpa [hS] using hrec 16)
            ·
              have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
              rcases hqbin with hq_9_0 | hq_9_1
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
                have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 15 + prev q 7 15 = MS155 t := by simp [prev, hq_10_p, hq_8_1, MS155, MS2] <;> ring
                exact kill_gt (hqnn 15) (MS155_gt h0 h1) (by simpa [hS] using hrec 15)
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
                have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 15 + prev q 7 15 = MS155 t := by simp [prev, hq_10_p, hq_8_1, MS155, MS2] <;> ring
                exact kill_gt (hqnn 15) (MS155_gt h0 h1) (by simpa [hS] using hrec 15)
          ·
            have hS : t * prev q 5 7 + prev q 7 7 = MS1 t := by simp [prev, hq_2_0, hq0, MS1] <;> ring
            have hq_7_p : q 7 = 1 - MS1 t := forced_val (hqnn 7) (MS1_pos h0 h1) (by simpa [hS] using hrec 7)
            have hqbin : q 8 = 0 ∨ q 8 = 1 := by simpa [prev, hq_3_0, hq_1_0] using hrec 8
            rcases hqbin with hq_8_0 | hq_8_1
            ·
              have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
              rcases hqbin with hq_9_0 | hq_9_1
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
                have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 11 + prev q 7 11 = MS0 t := by simp [prev, hq_6_1, hq_4_0, MS0] <;> ring
                have hq_11_p : q 11 = 1 - MS0 t := forced_val (hqnn 11) (MS0_pos h0 h1) (by simpa [hS] using hrec 11)
                have hS : t * prev q 5 12 + prev q 7 12 = MS3 t := by simp [prev, hq_7_p, hq_5_p, MS3, MS1, MS0] <;> ring
                have hq_12_p : q 12 = 1 - MS3 t := forced_val (hqnn 12) (MS3_pos h0 h1) (by simpa [hS] using hrec 12)
                have hS : t * prev q 5 13 + prev q 7 13 = MS1 t := by simp [prev, hq_8_0, hq_6_1, MS1] <;> ring
                have hq_13_p : q 13 = 1 - MS1 t := forced_val (hqnn 13) (MS1_pos h0 h1) (by simpa [hS] using hrec 13)
                have hqbin : q 14 = 0 ∨ q 14 = 1 := by simpa [prev, hq_9_0, hq_7_p, MS1] using hrec 14
                rcases hqbin with hq_14_0 | hq_14_1
                ·
                  have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                  have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                  have hS : t * prev q 5 16 + prev q 7 16 = MS2 t := by simp [prev, hq_11_p, hq_9_0, MS2, MS0] <;> ring
                  have hq_16_p : q 16 = 1 - MS2 t := forced_val (hqnn 16) (MS2_pos h0 h1) (by simpa [hS] using hrec 16)
                  have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                  have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                  have hS : t * prev q 5 18 + prev q 7 18 = MS3 t := by simp [prev, hq_13_p, hq_11_p, MS3, MS1, MS0] <;> ring
                  have hq_18_p : q 18 = 1 - MS3 t := forced_val (hqnn 18) (MS3_pos h0 h1) (by simpa [hS] using hrec 18)
                  have hS : t * prev q 5 19 + prev q 7 19 = MS0 t := by simp [prev, hq_14_0, hq_12_p, MS0, MS3] <;> ring
                  have hq_19_p : q 19 = 1 - MS0 t := forced_val (hqnn 19) (MS0_pos h0 h1) (by simpa [hS] using hrec 19)
                  have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_p, MS6, MS4, MS1] <;> ring
                  have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                  have hS : t * prev q 5 21 + prev q 7 21 = MS4 t := by simp [prev, hq_16_p, hq_14_0, MS4, MS2] <;> ring
                  have hq_21_p : q 21 = 1 - MS4 t := forced_val (hqnn 21) (MS4_pos h0 h1) (by simpa [hS] using hrec 21)
                  have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                  have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                  have hS : t * prev q 5 23 + prev q 7 23 = MS5 t := by simp [prev, hq_18_p, hq_16_p, MS5, MS3, MS2] <;> ring
                  have hq_23_p : q 23 = 1 - MS5 t := forced_val (hqnn 23) (MS5_pos h0 h1) (by simpa [hS] using hrec 23)
                  have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
                  have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
                  have hS : t * prev q 5 25 + prev q 7 25 = MS156 t := by simp [prev, hq_20_p, hq_18_p, MS156, MS6, MS3] <;> ring
                  have hq_25_p : q 25 = 1 - MS156 t := forced_val (hqnn 25) (MS156_pos h0 h1) (by simpa [hS] using hrec 25)
                  have hS : t * prev q 5 26 + prev q 7 26 = MS157 t := by simp [prev, hq_21_p, hq_19_p, MS157, MS4, MS0] <;> ring
                  have hq_26_p : q 26 = 1 - MS157 t := forced_val (hqnn 26) (MS157_pos h0 h1) (by simpa [hS] using hrec 26)
                  have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                  have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                  have hS : t * prev q 5 28 + prev q 7 28 = MS7 t := by simp [prev, hq_23_p, hq_21_p, MS7, MS5, MS4] <;> ring
                  have hq_28_p : q 28 = 1 - MS7 t := forced_val (hqnn 28) (MS7_pos h0 h1) (by simpa [hS] using hrec 28)
                  have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
                  have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
                  have hS : t * prev q 5 30 + prev q 7 30 = MS158 t := by simp [prev, hq_25_p, hq_23_p, MS158, MS156, MS5] <;> ring
                  have hq_30_p : q 30 = 1 - MS158 t := forced_val (hqnn 30) (MS158_pos h0 h1) (by simpa [hS] using hrec 30)
                  have hS : t * prev q 5 31 + prev q 7 31 = MS159 t := by simp [prev, hq_26_p, hq_24_p, MS159, MS157, MS8] <;> ring
                  have hq_31_p : q 31 = 1 - MS159 t := forced_val (hqnn 31) (MS159_pos h0 h1) (by simpa [hS] using hrec 31)
                  have hS : t * prev q 5 32 + prev q 7 32 = MS160 t := by simp [prev, hq_27_p, hq_25_p, MS160, MS10, MS156] <;> ring
                  have hq_32_p : q 32 = 1 - MS160 t := forced_val (hqnn 32) (MS160_pos h0 h1) (by simpa [hS] using hrec 32)
                  have hS : t * prev q 5 33 + prev q 7 33 = MS161 t := by simp [prev, hq_28_p, hq_26_p, MS161, MS7, MS157] <;> ring
                  have hq_33_p : q 33 = 1 - MS161 t := forced_val (hqnn 33) (MS161_pos h0 h1) (by simpa [hS] using hrec 33)
                  have hS : t * prev q 5 34 + prev q 7 34 = MS15 t := by simp [prev, hq_29_p, hq_27_p, MS15, MS11, MS10] <;> ring
                  have hq_34_p : q 34 = 1 - MS15 t := forced_val (hqnn 34) (MS15_pos h0 h1) (by simpa [hS] using hrec 34)
                  have hS : t * prev q 5 35 + prev q 7 35 = MS162 t := by simp [prev, hq_30_p, hq_28_p, MS162, MS158, MS7] <;> ring
                  have hq_35_p : q 35 = 1 - MS162 t := forced_val (hqnn 35) (MS162_pos h0 h1) (by simpa [hS] using hrec 35)
                  have hS : t * prev q 5 40 + prev q 7 40 = MS163 t := by simp [prev, hq_35_p, hq_33_p, MS163, MS162, MS161] <;> ring
                  exact kill_gt (hqnn 40) (MS163_gt h0 h1) (by simpa [hS] using hrec 40)
                ·
                  have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                  have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                  have hS : t * prev q 5 16 + prev q 7 16 = MS2 t := by simp [prev, hq_11_p, hq_9_0, MS2, MS0] <;> ring
                  have hq_16_p : q 16 = 1 - MS2 t := forced_val (hqnn 16) (MS2_pos h0 h1) (by simpa [hS] using hrec 16)
                  have hS : t * prev q 5 21 + prev q 7 21 = MS155 t := by simp [prev, hq_16_p, hq_14_1, MS155, MS2] <;> ring
                  exact kill_gt (hqnn 21) (MS155_gt h0 h1) (by simpa [hS] using hrec 21)
              ·
                have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
                have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
                have hS : t * prev q 5 11 + prev q 7 11 = MS0 t := by simp [prev, hq_6_1, hq_4_0, MS0] <;> ring
                have hq_11_p : q 11 = 1 - MS0 t := forced_val (hqnn 11) (MS0_pos h0 h1) (by simpa [hS] using hrec 11)
                have hS : t * prev q 5 16 + prev q 7 16 = MS137 t := by simp [prev, hq_11_p, hq_9_1, MS137, MS0] <;> ring
                exact kill_gt (hqnn 16) (MS137_gt h0 h1) (by simpa [hS] using hrec 16)
            ·
              have hS : t * prev q 5 13 + prev q 7 13 = MS50 t := by simp [prev, hq_8_1, hq_6_1, MS50] <;> ring
              exact kill_gt (hqnn 13) (MS50_gt h0 h1) (by simpa [hS] using hrec 13)
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = MS0 t := by simp [prev, hq0, MS0] <;> ring
          have hq_5_p : q 5 = 1 - MS0 t := forced_val (hqnn 5) (MS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hqbin : q 6 = 0 ∨ q 6 = 1 := by simpa [prev, hq_1_0] using hrec 6
          rcases hqbin with hq_6_0 | hq_6_1
          ·
            have hS : t * prev q 5 7 + prev q 7 7 = MS1 t := by simp [prev, hq_2_0, hq0, MS1] <;> ring
            have hq_7_p : q 7 = 1 - MS1 t := forced_val (hqnn 7) (MS1_pos h0 h1) (by simpa [hS] using hrec 7)
            have hqbin : q 8 = 0 ∨ q 8 = 1 := by simpa [prev, hq_3_0, hq_1_0] using hrec 8
            rcases hqbin with hq_8_0 | hq_8_1
            ·
              have hS : t * prev q 5 9 + prev q 7 9 = MS0 t := by simp [prev, hq_4_1, hq_2_0, MS0] <;> ring
              have hq_9_p : q 9 = 1 - MS0 t := forced_val (hqnn 9) (MS0_pos h0 h1) (by simpa [hS] using hrec 9)
              have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
              have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
              have hS : t * prev q 5 11 + prev q 7 11 = MS1 t := by simp [prev, hq_6_0, hq_4_1, MS1] <;> ring
              have hq_11_p : q 11 = 1 - MS1 t := forced_val (hqnn 11) (MS1_pos h0 h1) (by simpa [hS] using hrec 11)
              have hS : t * prev q 5 12 + prev q 7 12 = MS3 t := by simp [prev, hq_7_p, hq_5_p, MS3, MS1, MS0] <;> ring
              have hq_12_p : q 12 = 1 - MS3 t := forced_val (hqnn 12) (MS3_pos h0 h1) (by simpa [hS] using hrec 12)
              have hqbin : q 13 = 0 ∨ q 13 = 1 := by simpa [prev, hq_8_0, hq_6_0] using hrec 13
              rcases hqbin with hq_13_0 | hq_13_1
              ·
                have hS : t * prev q 5 14 + prev q 7 14 = MS2 t := by simp [prev, hq_9_p, hq_7_p, MS2, MS0, MS1] <;> ring
                have hq_14_p : q 14 = 1 - MS2 t := forced_val (hqnn 14) (MS2_pos h0 h1) (by simpa [hS] using hrec 14)
                have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                have hS : t * prev q 5 16 + prev q 7 16 = MS3 t := by simp [prev, hq_11_p, hq_9_p, MS3, MS1, MS0] <;> ring
                have hq_16_p : q 16 = 1 - MS3 t := forced_val (hqnn 16) (MS3_pos h0 h1) (by simpa [hS] using hrec 16)
                have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
                have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
                have hqbin : q 18 = 0 ∨ q 18 = 1 := by simpa [prev, hq_13_0, hq_11_p, MS1] using hrec 18
                rcases hqbin with hq_18_0 | hq_18_1
                ·
                  have hS : t * prev q 5 19 + prev q 7 19 = MS164 t := by simp [prev, hq_14_p, hq_12_p, MS164, MS2, MS3] <;> ring
                  have hq_19_p : q 19 = 1 - MS164 t := forced_val (hqnn 19) (MS164_pos h0 h1) (by simpa [hS] using hrec 19)
                  have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                  have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                  have hS : t * prev q 5 21 + prev q 7 21 = MS5 t := by simp [prev, hq_16_p, hq_14_p, MS5, MS3, MS2] <;> ring
                  have hq_21_p : q 21 = 1 - MS5 t := forced_val (hqnn 21) (MS5_pos h0 h1) (by simpa [hS] using hrec 21)
                  have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
                  have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
                  have hS : t * prev q 5 23 + prev q 7 23 = MS0 t := by simp [prev, hq_18_0, hq_16_p, MS0, MS3] <;> ring
                  have hq_23_p : q 23 = 1 - MS0 t := forced_val (hqnn 23) (MS0_pos h0 h1) (by simpa [hS] using hrec 23)
                  have hS : t * prev q 5 24 + prev q 7 24 = MS165 t := by simp [prev, hq_19_p, hq_17_p, MS165, MS164, MS5] <;> ring
                  have hq_24_p : q 24 = 1 - MS165 t := forced_val (hqnn 24) (MS165_pos h0 h1) (by simpa [hS] using hrec 24)
                  have hS : t * prev q 5 25 + prev q 7 25 = MS9 t := by simp [prev, hq_20_p, hq_18_0, MS9, MS6] <;> ring
                  have hq_25_p : q 25 = 1 - MS9 t := forced_val (hqnn 25) (MS9_pos h0 h1) (by simpa [hS] using hrec 25)
                  have hS : t * prev q 5 26 + prev q 7 26 = MS166 t := by simp [prev, hq_21_p, hq_19_p, MS166, MS5, MS164] <;> ring
                  have hq_26_p : q 26 = 1 - MS166 t := forced_val (hqnn 26) (MS166_pos h0 h1) (by simpa [hS] using hrec 26)
                  have hS : t * prev q 5 27 + prev q 7 27 = MS10 t := by simp [prev, hq_22_p, hq_20_p, MS10, MS7, MS6] <;> ring
                  have hq_27_p : q 27 = 1 - MS10 t := forced_val (hqnn 27) (MS10_pos h0 h1) (by simpa [hS] using hrec 27)
                  have hS : t * prev q 5 28 + prev q 7 28 = MS8 t := by simp [prev, hq_23_p, hq_21_p, MS8, MS0, MS5] <;> ring
                  have hq_28_p : q 28 = 1 - MS8 t := forced_val (hqnn 28) (MS8_pos h0 h1) (by simpa [hS] using hrec 28)
                  have hS : t * prev q 5 29 + prev q 7 29 = MS167 t := by simp [prev, hq_24_p, hq_22_p, MS167, MS165, MS7] <;> ring
                  have hq_29_p : q 29 = 1 - MS167 t := forced_val (hqnn 29) (MS167_pos h0 h1) (by simpa [hS] using hrec 29)
                  have hS : t * prev q 5 30 + prev q 7 30 = MS168 t := by simp [prev, hq_25_p, hq_23_p, MS168, MS9, MS0] <;> ring
                  have hq_30_p : q 30 = 1 - MS168 t := forced_val (hqnn 30) (MS168_pos h0 h1) (by simpa [hS] using hrec 30)
                  have hS : t * prev q 5 31 + prev q 7 31 = MS169 t := by simp [prev, hq_26_p, hq_24_p, MS169, MS166, MS165] <;> ring
                  have hq_31_p : q 31 = 1 - MS169 t := forced_val (hqnn 31) (MS169_pos h0 h1) (by simpa [hS] using hrec 31)
                  have hS : t * prev q 5 32 + prev q 7 32 = MS14 t := by simp [prev, hq_27_p, hq_25_p, MS14, MS10, MS9] <;> ring
                  have hq_32_p : q 32 = 1 - MS14 t := forced_val (hqnn 32) (MS14_pos h0 h1) (by simpa [hS] using hrec 32)
                  have hS : t * prev q 5 33 + prev q 7 33 = MS170 t := by simp [prev, hq_28_p, hq_26_p, MS170, MS8, MS166] <;> ring
                  have hq_33_p : q 33 = 1 - MS170 t := forced_val (hqnn 33) (MS170_pos h0 h1) (by simpa [hS] using hrec 33)
                  have hS : t * prev q 5 34 + prev q 7 34 = MS171 t := by simp [prev, hq_29_p, hq_27_p, MS171, MS167, MS10] <;> ring
                  have hq_34_p : q 34 = 1 - MS171 t := forced_val (hqnn 34) (MS171_pos h0 h1) (by simpa [hS] using hrec 34)
                  have hS : t * prev q 5 35 + prev q 7 35 = MS172 t := by simp [prev, hq_30_p, hq_28_p, MS172, MS168, MS8] <;> ring
                  have hq_35_p : q 35 = 1 - MS172 t := forced_val (hqnn 35) (MS172_pos h0 h1) (by simpa [hS] using hrec 35)
                  have hS : t * prev q 5 36 + prev q 7 36 = MS173 t := by simp [prev, hq_31_p, hq_29_p, MS173, MS169, MS167] <;> ring
                  have hq_36_p : q 36 = 1 - MS173 t := forced_val (hqnn 36) (MS173_pos h0 h1) (by simpa [hS] using hrec 36)
                  have hS : t * prev q 5 37 + prev q 7 37 = MS174 t := by simp [prev, hq_32_p, hq_30_p, MS174, MS14, MS168] <;> ring
                  have hq_37_p : q 37 = 1 - MS174 t := forced_val (hqnn 37) (MS174_pos h0 h1) (by simpa [hS] using hrec 37)
                  have hS : t * prev q 5 38 + prev q 7 38 = MS175 t := by simp [prev, hq_33_p, hq_31_p, MS175, MS170, MS169] <;> ring
                  have hq_38_p : q 38 = 1 - MS175 t := forced_val (hqnn 38) (MS175_pos h0 h1) (by simpa [hS] using hrec 38)
                  have hS : t * prev q 5 39 + prev q 7 39 = MS176 t := by simp [prev, hq_34_p, hq_32_p, MS176, MS171, MS14] <;> ring
                  have hq_39_p : q 39 = 1 - MS176 t := forced_val (hqnn 39) (MS176_pos h0 h1) (by simpa [hS] using hrec 39)
                  have hS : t * prev q 5 44 + prev q 7 44 = MS177 t := by simp [prev, hq_39_p, hq_37_p, MS177, MS176, MS174] <;> ring
                  exact kill_gt (hqnn 44) (MS177_gt h0 h1) (by simpa [hS] using hrec 44)
                ·
                  have hS : t * prev q 5 19 + prev q 7 19 = MS164 t := by simp [prev, hq_14_p, hq_12_p, MS164, MS2, MS3] <;> ring
                  have hq_19_p : q 19 = 1 - MS164 t := forced_val (hqnn 19) (MS164_pos h0 h1) (by simpa [hS] using hrec 19)
                  have hS : t * prev q 5 20 + prev q 7 20 = MS6 t := by simp [prev, hq_15_p, hq_13_0, MS6, MS4] <;> ring
                  have hq_20_p : q 20 = 1 - MS6 t := forced_val (hqnn 20) (MS6_pos h0 h1) (by simpa [hS] using hrec 20)
                  have hS : t * prev q 5 25 + prev q 7 25 = MS51 t := by simp [prev, hq_20_p, hq_18_1, MS51, MS6] <;> ring
                  exact kill_gt (hqnn 25) (MS51_gt h0 h1) (by simpa [hS] using hrec 25)
              ·
                have hS : t * prev q 5 14 + prev q 7 14 = MS2 t := by simp [prev, hq_9_p, hq_7_p, MS2, MS0, MS1] <;> ring
                have hq_14_p : q 14 = 1 - MS2 t := forced_val (hqnn 14) (MS2_pos h0 h1) (by simpa [hS] using hrec 14)
                have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_0, MS4, MS2] <;> ring
                have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
                have hS : t * prev q 5 20 + prev q 7 20 = MS130 t := by simp [prev, hq_15_p, hq_13_1, MS130, MS4] <;> ring
                exact kill_gt (hqnn 20) (MS130_gt h0 h1) (by simpa [hS] using hrec 20)
            ·
              have hS : t * prev q 5 9 + prev q 7 9 = MS0 t := by simp [prev, hq_4_1, hq_2_0, MS0] <;> ring
              have hq_9_p : q 9 = 1 - MS0 t := forced_val (hqnn 9) (MS0_pos h0 h1) (by simpa [hS] using hrec 9)
              have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
              have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
              have hS : t * prev q 5 15 + prev q 7 15 = MS155 t := by simp [prev, hq_10_p, hq_8_1, MS155, MS2] <;> ring
              exact kill_gt (hqnn 15) (MS155_gt h0 h1) (by simpa [hS] using hrec 15)
          ·
            have hS : t * prev q 5 11 + prev q 7 11 = MS50 t := by simp [prev, hq_6_1, hq_4_1, MS50] <;> ring
            exact kill_gt (hqnn 11) (MS50_gt h0 h1) (by simpa [hS] using hrec 11)
      ·
        have hqbin : q 4 = 0 ∨ q 4 = 1 := by simpa [prev] using hrec 4
        rcases hqbin with hq_4_0 | hq_4_1
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = MS0 t := by simp [prev, hq0, MS0] <;> ring
          have hq_5_p : q 5 = 1 - MS0 t := forced_val (hqnn 5) (MS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 10 + prev q 7 10 = MS137 t := by simp [prev, hq_5_p, hq_3_1, MS137, MS0] <;> ring
          exact kill_gt (hqnn 10) (MS137_gt h0 h1) (by simpa [hS] using hrec 10)
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = MS0 t := by simp [prev, hq0, MS0] <;> ring
          have hq_5_p : q 5 = 1 - MS0 t := forced_val (hqnn 5) (MS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 10 + prev q 7 10 = MS137 t := by simp [prev, hq_5_p, hq_3_1, MS137, MS0] <;> ring
          exact kill_gt (hqnn 10) (MS137_gt h0 h1) (by simpa [hS] using hrec 10)
    ·
      have hS : t * prev q 5 7 + prev q 7 7 = MS50 t := by simp [prev, hq_2_1, hq0, MS50] <;> ring
      exact kill_gt (hqnn 7) (MS50_gt h0 h1) (by simpa [hS] using hrec 7)
  ·
    have hqbin : q 2 = 0 ∨ q 2 = 1 := by simpa [prev] using hrec 2
    rcases hqbin with hq_2_0 | hq_2_1
    ·
      have hqbin : q 3 = 0 ∨ q 3 = 1 := by simpa [prev] using hrec 3
      rcases hqbin with hq_3_0 | hq_3_1
      ·
        have hqbin : q 4 = 0 ∨ q 4 = 1 := by simpa [prev] using hrec 4
        rcases hqbin with hq_4_0 | hq_4_1
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = MS0 t := by simp [prev, hq0, MS0] <;> ring
          have hq_5_p : q 5 = 1 - MS0 t := forced_val (hqnn 5) (MS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 6 + prev q 7 6 = MS0 t := by simp [prev, hq_1_1, MS0] <;> ring
          have hq_6_p : q 6 = 1 - MS0 t := forced_val (hqnn 6) (MS0_pos h0 h1) (by simpa [hS] using hrec 6)
          have hS : t * prev q 5 7 + prev q 7 7 = MS1 t := by simp [prev, hq_2_0, hq0, MS1] <;> ring
          have hq_7_p : q 7 = 1 - MS1 t := forced_val (hqnn 7) (MS1_pos h0 h1) (by simpa [hS] using hrec 7)
          have hS : t * prev q 5 8 + prev q 7 8 = MS1 t := by simp [prev, hq_3_0, hq_1_1, MS1] <;> ring
          have hq_8_p : q 8 = 1 - MS1 t := forced_val (hqnn 8) (MS1_pos h0 h1) (by simpa [hS] using hrec 8)
          have hqbin : q 9 = 0 ∨ q 9 = 1 := by simpa [prev, hq_4_0, hq_2_0] using hrec 9
          rcases hqbin with hq_9_0 | hq_9_1
          ·
            have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
            have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
            have hS : t * prev q 5 11 + prev q 7 11 = MS2 t := by simp [prev, hq_6_p, hq_4_0, MS2, MS0] <;> ring
            have hq_11_p : q 11 = 1 - MS2 t := forced_val (hqnn 11) (MS2_pos h0 h1) (by simpa [hS] using hrec 11)
            have hS : t * prev q 5 12 + prev q 7 12 = MS3 t := by simp [prev, hq_7_p, hq_5_p, MS3, MS1, MS0] <;> ring
            have hq_12_p : q 12 = 1 - MS3 t := forced_val (hqnn 12) (MS3_pos h0 h1) (by simpa [hS] using hrec 12)
            have hS : t * prev q 5 13 + prev q 7 13 = MS3 t := by simp [prev, hq_8_p, hq_6_p, MS3, MS1, MS0] <;> ring
            have hq_13_p : q 13 = 1 - MS3 t := forced_val (hqnn 13) (MS3_pos h0 h1) (by simpa [hS] using hrec 13)
            have hqbin : q 14 = 0 ∨ q 14 = 1 := by simpa [prev, hq_9_0, hq_7_p, MS1] using hrec 14
            rcases hqbin with hq_14_0 | hq_14_1
            ·
              have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_p, MS4, MS2, MS1] <;> ring
              have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
              have hS : t * prev q 5 16 + prev q 7 16 = MS4 t := by simp [prev, hq_11_p, hq_9_0, MS4, MS2] <;> ring
              have hq_16_p : q 16 = 1 - MS4 t := forced_val (hqnn 16) (MS4_pos h0 h1) (by simpa [hS] using hrec 16)
              have hS : t * prev q 5 17 + prev q 7 17 = MS5 t := by simp [prev, hq_12_p, hq_10_p, MS5, MS3, MS2] <;> ring
              have hq_17_p : q 17 = 1 - MS5 t := forced_val (hqnn 17) (MS5_pos h0 h1) (by simpa [hS] using hrec 17)
              have hS : t * prev q 5 18 + prev q 7 18 = MS5 t := by simp [prev, hq_13_p, hq_11_p, MS5, MS3, MS2] <;> ring
              have hq_18_p : q 18 = 1 - MS5 t := forced_val (hqnn 18) (MS5_pos h0 h1) (by simpa [hS] using hrec 18)
              have hS : t * prev q 5 19 + prev q 7 19 = MS0 t := by simp [prev, hq_14_0, hq_12_p, MS0, MS3] <;> ring
              have hq_19_p : q 19 = 1 - MS0 t := forced_val (hqnn 19) (MS0_pos h0 h1) (by simpa [hS] using hrec 19)
              have hS : t * prev q 5 20 + prev q 7 20 = MS178 t := by simp [prev, hq_15_p, hq_13_p, MS178, MS4, MS3] <;> ring
              have hq_20_p : q 20 = 1 - MS178 t := forced_val (hqnn 20) (MS178_pos h0 h1) (by simpa [hS] using hrec 20)
              have hS : t * prev q 5 21 + prev q 7 21 = MS6 t := by simp [prev, hq_16_p, hq_14_0, MS6, MS4] <;> ring
              have hq_21_p : q 21 = 1 - MS6 t := forced_val (hqnn 21) (MS6_pos h0 h1) (by simpa [hS] using hrec 21)
              have hS : t * prev q 5 22 + prev q 7 22 = MS7 t := by simp [prev, hq_17_p, hq_15_p, MS7, MS5, MS4] <;> ring
              have hq_22_p : q 22 = 1 - MS7 t := forced_val (hqnn 22) (MS7_pos h0 h1) (by simpa [hS] using hrec 22)
              have hS : t * prev q 5 23 + prev q 7 23 = MS7 t := by simp [prev, hq_18_p, hq_16_p, MS7, MS5, MS4] <;> ring
              have hq_23_p : q 23 = 1 - MS7 t := forced_val (hqnn 23) (MS7_pos h0 h1) (by simpa [hS] using hrec 23)
              have hS : t * prev q 5 24 + prev q 7 24 = MS8 t := by simp [prev, hq_19_p, hq_17_p, MS8, MS0, MS5] <;> ring
              have hq_24_p : q 24 = 1 - MS8 t := forced_val (hqnn 24) (MS8_pos h0 h1) (by simpa [hS] using hrec 24)
              have hS : t * prev q 5 25 + prev q 7 25 = MS179 t := by simp [prev, hq_20_p, hq_18_p, MS179, MS178, MS5] <;> ring
              have hq_25_p : q 25 = 1 - MS179 t := forced_val (hqnn 25) (MS179_pos h0 h1) (by simpa [hS] using hrec 25)
              have hS : t * prev q 5 26 + prev q 7 26 = MS180 t := by simp [prev, hq_21_p, hq_19_p, MS180, MS6, MS0] <;> ring
              have hq_26_p : q 26 = 1 - MS180 t := forced_val (hqnn 26) (MS180_pos h0 h1) (by simpa [hS] using hrec 26)
              have hS : t * prev q 5 27 + prev q 7 27 = MS181 t := by simp [prev, hq_22_p, hq_20_p, MS181, MS7, MS178] <;> ring
              have hq_27_p : q 27 = 1 - MS181 t := forced_val (hqnn 27) (MS181_pos h0 h1) (by simpa [hS] using hrec 27)
              have hS : t * prev q 5 28 + prev q 7 28 = MS10 t := by simp [prev, hq_23_p, hq_21_p, MS10, MS7, MS6] <;> ring
              have hq_28_p : q 28 = 1 - MS10 t := forced_val (hqnn 28) (MS10_pos h0 h1) (by simpa [hS] using hrec 28)
              have hS : t * prev q 5 29 + prev q 7 29 = MS11 t := by simp [prev, hq_24_p, hq_22_p, MS11, MS8, MS7] <;> ring
              have hq_29_p : q 29 = 1 - MS11 t := forced_val (hqnn 29) (MS11_pos h0 h1) (by simpa [hS] using hrec 29)
              have hS : t * prev q 5 30 + prev q 7 30 = MS182 t := by simp [prev, hq_25_p, hq_23_p, MS182, MS179, MS7] <;> ring
              have hq_30_p : q 30 = 1 - MS182 t := forced_val (hqnn 30) (MS182_pos h0 h1) (by simpa [hS] using hrec 30)
              have hS : t * prev q 5 31 + prev q 7 31 = MS183 t := by simp [prev, hq_26_p, hq_24_p, MS183, MS180, MS8] <;> ring
              have hq_31_p : q 31 = 1 - MS183 t := forced_val (hqnn 31) (MS183_pos h0 h1) (by simpa [hS] using hrec 31)
              have hS : t * prev q 5 32 + prev q 7 32 = MS184 t := by simp [prev, hq_27_p, hq_25_p, MS184, MS181, MS179] <;> ring
              have hq_32_p : q 32 = 1 - MS184 t := forced_val (hqnn 32) (MS184_pos h0 h1) (by simpa [hS] using hrec 32)
              have hS : t * prev q 5 33 + prev q 7 33 = MS185 t := by simp [prev, hq_28_p, hq_26_p, MS185, MS10, MS180] <;> ring
              have hq_33_p : q 33 = 1 - MS185 t := forced_val (hqnn 33) (MS185_pos h0 h1) (by simpa [hS] using hrec 33)
              have hS : t * prev q 5 34 + prev q 7 34 = MS186 t := by simp [prev, hq_29_p, hq_27_p, MS186, MS11, MS181] <;> ring
              have hq_34_p : q 34 = 1 - MS186 t := forced_val (hqnn 34) (MS186_pos h0 h1) (by simpa [hS] using hrec 34)
              have hS : t * prev q 5 35 + prev q 7 35 = MS187 t := by simp [prev, hq_30_p, hq_28_p, MS187, MS182, MS10] <;> ring
              have hq_35_p : q 35 = 1 - MS187 t := forced_val (hqnn 35) (MS187_pos h0 h1) (by simpa [hS] using hrec 35)
              have hS : t * prev q 5 40 + prev q 7 40 = MS188 t := by simp [prev, hq_35_p, hq_33_p, MS188, MS187, MS185] <;> ring
              exact kill_gt (hqnn 40) (MS188_gt h0 h1) (by simpa [hS] using hrec 40)
            ·
              have hS : t * prev q 5 15 + prev q 7 15 = MS4 t := by simp [prev, hq_10_p, hq_8_p, MS4, MS2, MS1] <;> ring
              have hq_15_p : q 15 = 1 - MS4 t := forced_val (hqnn 15) (MS4_pos h0 h1) (by simpa [hS] using hrec 15)
              have hS : t * prev q 5 16 + prev q 7 16 = MS4 t := by simp [prev, hq_11_p, hq_9_0, MS4, MS2] <;> ring
              have hq_16_p : q 16 = 1 - MS4 t := forced_val (hqnn 16) (MS4_pos h0 h1) (by simpa [hS] using hrec 16)
              have hS : t * prev q 5 21 + prev q 7 21 = MS130 t := by simp [prev, hq_16_p, hq_14_1, MS130, MS4] <;> ring
              exact kill_gt (hqnn 21) (MS130_gt h0 h1) (by simpa [hS] using hrec 21)
          ·
            have hS : t * prev q 5 10 + prev q 7 10 = MS2 t := by simp [prev, hq_5_p, hq_3_0, MS2, MS0] <;> ring
            have hq_10_p : q 10 = 1 - MS2 t := forced_val (hqnn 10) (MS2_pos h0 h1) (by simpa [hS] using hrec 10)
            have hS : t * prev q 5 11 + prev q 7 11 = MS2 t := by simp [prev, hq_6_p, hq_4_0, MS2, MS0] <;> ring
            have hq_11_p : q 11 = 1 - MS2 t := forced_val (hqnn 11) (MS2_pos h0 h1) (by simpa [hS] using hrec 11)
            have hS : t * prev q 5 16 + prev q 7 16 = MS155 t := by simp [prev, hq_11_p, hq_9_1, MS155, MS2] <;> ring
            exact kill_gt (hqnn 16) (MS155_gt h0 h1) (by simpa [hS] using hrec 16)
        ·
          have hS : t * prev q 5 5 + prev q 7 5 = MS0 t := by simp [prev, hq0, MS0] <;> ring
          have hq_5_p : q 5 = 1 - MS0 t := forced_val (hqnn 5) (MS0_pos h0 h1) (by simpa [hS] using hrec 5)
          have hS : t * prev q 5 6 + prev q 7 6 = MS0 t := by simp [prev, hq_1_1, MS0] <;> ring
          have hq_6_p : q 6 = 1 - MS0 t := forced_val (hqnn 6) (MS0_pos h0 h1) (by simpa [hS] using hrec 6)
          have hS : t * prev q 5 11 + prev q 7 11 = MS137 t := by simp [prev, hq_6_p, hq_4_1, MS137, MS0] <;> ring
          exact kill_gt (hqnn 11) (MS137_gt h0 h1) (by simpa [hS] using hrec 11)
      ·
        have hS : t * prev q 5 8 + prev q 7 8 = MS50 t := by simp [prev, hq_3_1, hq_1_1, MS50] <;> ring
        exact kill_gt (hqnn 8) (MS50_gt h0 h1) (by simpa [hS] using hrec 8)
    ·
      have hS : t * prev q 5 7 + prev q 7 7 = MS50 t := by simp [prev, hq_2_1, hq0, MS50] <;> ring
      exact kill_gt (hqnn 7) (MS50_gt h0 h1) (by simpa [hS] using hrec 7)

end PaperScanDeg7H
