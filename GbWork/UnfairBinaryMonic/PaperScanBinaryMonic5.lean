import Mathlib

/-!
# Elimination of the two exceptional degree-five shapes

This file proves that neither `1 + t X^2 + X^5` nor `1 + t X^3 + X^5`,
with `0 < t < 1`, can have a nonnegative monic cofactor whose product has
only coefficients in `{0,1}`.

The proof is a finite recurrence contradiction.  For the `X^3` shape the
low-end diagonal recurrence is forced for 46 steps; a short branch analysis
forces the initial free coefficients to be zero.  The resulting polynomials
of `t` are negative on three rational intervals covering `(0,1)`.  Positivity
and negativity certificates use the Bernstein form on those intervals.
The `X^2` shape is reduced to the `X^3` shape by reversing the polynomials.
-/

open Polynomial

namespace PaperScanExc5

set_option maxHeartbeats 2000000
set_option linter.unusedTactic false

def P (n : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 0 => (1 : ℝ)
  | 1 => (0 : ℝ)
  | 2 => (0 : ℝ)
  | 3 => (1 : ℝ) + (-1 : ℝ) * t ^ 1
  | 4 => (0 : ℝ)
  | 5 => (0 : ℝ)
  | 6 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2
  | 7 => (0 : ℝ)
  | 8 => (1 : ℝ) * t ^ 1
  | 9 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3
  | 10 => (0 : ℝ)
  | 11 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2
  | 12 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4
  | 13 => (1 : ℝ) + (-1 : ℝ) * t ^ 1
  | 14 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3
  | 15 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5
  | 16 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (3 : ℝ) * t ^ 2
  | 17 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4
  | 18 => (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6
  | 19 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-6 : ℝ) * t ^ 3
  | 20 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5
  | 21 => (2 : ℝ) * t ^ 1 + (-3 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7
  | 22 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (10 : ℝ) * t ^ 4
  | 23 => (1 : ℝ) + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6
  | 24 => (2 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (9 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8
  | 25 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-15 : ℝ) * t ^ 5
  | 26 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (3 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7
  | 27 => (2 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-19 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9
  | 28 => (-1 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (21 : ℝ) * t ^ 6
  | 29 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-12 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8
  | 30 => (2 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (34 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10
  | 31 => (3 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-28 : ℝ) * t ^ 7
  | 32 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (31 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9
  | 33 => (1 : ℝ) + (1 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-55 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11
  | 34 => (3 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (14 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (36 : ℝ) * t ^ 8
  | 35 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-65 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10
  | 36 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (83 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12
  | 37 => (3 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-45 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-45 : ℝ) * t ^ 9
  | 38 => (-2 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 5 + (120 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11
  | 39 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (16 : ℝ) * t ^ 2 + (-15 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 + (-119 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12 + (-1 : ℝ) * t ^ 13
  | 40 => (3 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-80 : ℝ) * t ^ 4 + (110 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-46 : ℝ) * t ^ 9 + (55 : ℝ) * t ^ 10
  | 41 => (4 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 5 + (148 : ℝ) * t ^ 6 + (-203 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 + (-12 : ℝ) * t ^ 12
  | 42 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (16 : ℝ) * t ^ 2 + (-50 : ℝ) * t ^ 3 + (60 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 + (-128 : ℝ) * t ^ 8 + (164 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12 + (-1 : ℝ) * t ^ 13 + (1 : ℝ) * t ^ 14
  | 43 => (1 : ℝ) + (2 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-80 : ℝ) * t ^ 4 + (166 : ℝ) * t ^ 5 + (-230 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 + (-66 : ℝ) * t ^ 11
  | 44 => (4 : ℝ) * t ^ 1 + (-20 : ℝ) * t ^ 2 + (14 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 5 + (148 : ℝ) * t ^ 6 + (-239 : ℝ) * t ^ 7 + (322 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 + (-12 : ℝ) * t ^ 12 + (13 : ℝ) * t ^ 13
  | 45 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (16 : ℝ) * t ^ 2 + (-50 : ℝ) * t ^ 3 + (130 : ℝ) * t ^ 4 + (-170 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 + (-128 : ℝ) * t ^ 8 + (174 : ℝ) * t ^ 9 + (-219 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12 + (-1 : ℝ) * t ^ 13 + (1 : ℝ) * t ^ 14 + (-1 : ℝ) * t ^ 15
  | 46 => (1 : ℝ) + (-5 : ℝ) * t ^ 1 + (-3 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-80 : ℝ) * t ^ 4 + (166 : ℝ) * t ^ 5 + (-314 : ℝ) * t ^ 6 + (433 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 + (-67 : ℝ) * t ^ 11 + (78 : ℝ) * t ^ 12
  | _ => 0

lemma P_pos_6 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 6 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 6 t = (1 : ℝ) * (1 - (2 * t)) ^ 2 + ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 4) * (2 * t) ^ 2 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_8 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 8 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 8 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_9 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 9 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 9 t = (1 : ℝ) * (1 - (2 * t)) ^ 3 + ((5 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 2 + ((9 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 1 + ((5 : ℝ) / 8) * (2 * t) ^ 3 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_12 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 12 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 12 t = (1 : ℝ) * (1 - (2 * t)) ^ 4 + ((7 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 3 + ((19 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 2 + ((23 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 16) * (2 * t) ^ 4 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_13 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 13 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 13 t = (1 : ℝ) * (1 - (2 * t)) ^ 1 + ((1 : ℝ) / 2) * (2 * t) ^ 1 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_14 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 14 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 14 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 2 + ((1 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 8) * (2 * t) ^ 3 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_15 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 15 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 15 t = (1 : ℝ) * (1 - (2 * t)) ^ 5 + ((9 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 4 + ((33 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 3 + ((61 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 2 + ((57 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 1 + ((21 : ℝ) / 32) * (2 * t) ^ 5 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_16 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 16 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 16 t = (1 : ℝ) * (1 - (2 * t)) ^ 2 + (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 4) * (2 * t) ^ 2 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_17 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 17 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 17 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 3 + (1 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 2 + ((7 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 1 + ((1 : ℝ) / 8) * (2 * t) ^ 4 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_18 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 18 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 18 t = ((1 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 4 + ((7 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 3 + ((19 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 2 + ((23 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 64) * (2 * t) ^ 6 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_19 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 19 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 19 t = (1 : ℝ) * (1 - (2 * t)) ^ 3 + (2 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 2 + (2 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 1 + ((1 : ℝ) / 4) * (2 * t) ^ 3 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_20 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 20 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 20 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 4 + ((3 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 3 + ((15 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 2 + (1 : ℝ) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 1 + ((9 : ℝ) / 32) * (2 * t) ^ 5 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_21 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 21 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 21 t = (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 6 + ((21 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 5 + ((89 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 4 + ((193 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 3 + ((221 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 2 + ((121 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 1 + ((21 : ℝ) / 128) * (2 * t) ^ 7 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_22 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 22 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 22 t = (1 : ℝ) * (1 - (2 * t)) ^ 4 + (3 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 3 + (4 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 2 + ((17 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 4) * (2 * t) ^ 4 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_23 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 23 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 23 t = (1 : ℝ) * (1 - (2 * t)) ^ 6 + (6 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 5 + ((29 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 4 + ((147 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 3 + ((103 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 2 + ((153 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 16) * (2 * t) ^ 6 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_24 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 24 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 24 t = (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 7 + ((11 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 6 + ((105 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 5 + ((291 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 4 + ((527 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 3 + ((643 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 2 + ((487 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 1 + ((171 : ℝ) / 256) * (2 * t) ^ 8 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_25 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 25 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 25 t = (1 : ℝ) * (1 - (2 * t)) ^ 5 + (4 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 4 + (7 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 3 + ((49 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 2 + ((47 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 32) * (2 * t) ^ 5 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_26 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 26 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 26 t = (1 : ℝ) * (1 - (2 * t)) ^ 7 + ((11 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 6 + ((51 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 5 + ((133 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 4 + ((55 : ℝ) / 4) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 3 + ((245 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 2 + ((87 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 1 + ((63 : ℝ) / 128) * (2 * t) ^ 7 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_29 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 29 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 29 t = (1 : ℝ) * (1 - (2 * t)) ^ 8 + ((13 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 7 + ((79 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 6 + ((73 : ℝ) / 2) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 5 + ((87 : ℝ) / 2) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 4 + ((1045 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 3 + ((113 : ℝ) / 8) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 2 + ((363 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 128) * (2 * t) ^ 8 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_30 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 30 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 30 t = (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 9 + ((15 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 8 + ((205 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 7 + ((415 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 6 + ((1091 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 5 + ((3885 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 4 + ((4807 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 3 + ((4179 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 2 + ((2423 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 1 + ((715 : ℝ) / 1024) * (2 * t) ^ 10 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_31 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 31 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 31 t = ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 6 + ((17 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 5 + ((153 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 4 + ((355 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 3 + ((221 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 2 + ((141 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 1 + ((7 : ℝ) / 16) * (2 * t) ^ 7 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_32 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 32 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 32 t = (1 : ℝ) * (1 - (2 * t)) ^ 9 + ((15 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 8 + ((105 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 7 + (55 : ℝ) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 6 + ((1195 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 5 + ((2187 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 4 + ((1397 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 3 + ((2571 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 2 + ((407 : ℝ) / 64) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 1 + ((533 : ℝ) / 512) * (2 * t) ^ 9 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_33 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 33 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 33 t = (1 : ℝ) * (1 - (2 * t)) ^ 11 + ((23 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 10 + ((117 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 9 + ((1405 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 8 + ((695 : ℝ) / 2) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 7 + ((1909 : ℝ) / 4) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 6 + ((29769 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 5 + ((41177 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 4 + ((39393 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 3 + ((24381 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 2 + ((8377 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 1 + ((1045 : ℝ) / 2048) * (2 * t) ^ 11 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_34 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 34 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 34 t = ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 7 + ((15 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 6 + ((61 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 5 + ((271 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 4 + ((49 : ℝ) / 4) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 3 + ((223 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 2 + ((379 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 1 + ((89 : ℝ) / 128) * (2 * t) ^ 8 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_36 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 36 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 36 t = (1 : ℝ) * (1 - (2 * t)) ^ 12 + (10 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 11 + ((177 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 10 + ((913 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 9 + ((1515 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 8 + ((839 : ℝ) / 4) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 7 + ((4953 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 6 + ((9323 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 5 + ((5047 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 4 + ((1727 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 3 + ((2019 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 2 + ((2695 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 1 + ((1259 : ℝ) / 4096) * (2 * t) ^ 12 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_39 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 39 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 39 t = (1 : ℝ) * (1 - (2 * t)) ^ 13 + (11 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 12 + (58 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 11 + ((1569 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 10 + ((1899 : ℝ) / 4) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 9 + ((6883 : ℝ) / 8) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 8 + ((37825 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 7 + ((156823 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 6 + ((241397 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 5 + ((268381 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 4 + ((205473 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 3 + ((98893 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 2 + ((24185 : ℝ) / 4096) * (2 * t) ^ 12 * (1 - (2 * t)) ^ 1 + ((1237 : ℝ) / 8192) * (2 * t) ^ 13 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_40 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 40 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 40 t = ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 9 + ((21 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 8 + ((137 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 7 + ((267 : ℝ) / 4) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 6 + ((1339 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 5 + ((2249 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 4 + ((5411 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 3 + ((5159 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 2 + ((1877 : ℝ) / 256) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 1 + ((1447 : ℝ) / 1024) * (2 * t) ^ 10 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_41 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 41 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 41 t = (2 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 11 + ((89 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 10 + ((439 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 9 + ((2555 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 8 + ((9781 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 7 + ((1619 : ℝ) / 2) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 6 + ((96941 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 5 + ((63989 : ℝ) / 128) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 4 + ((115825 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 3 + ((16639 : ℝ) / 256) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 2 + ((20063 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 1 + ((805 : ℝ) / 2048) * (2 * t) ^ 12 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_42 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 42 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 42 t = (1 : ℝ) * (1 - (2 * t)) ^ 14 + (12 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 13 + (69 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 12 + ((999 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 11 + (628 : ℝ) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 10 + (1147 : ℝ) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 9 + ((49817 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 8 + ((203963 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 7 + ((159917 : ℝ) / 128) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 6 + (769 : ℝ) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 5 + ((393905 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 4 + ((326839 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 3 + ((215091 : ℝ) / 4096) * (2 * t) ^ 12 * (1 - (2 * t)) ^ 2 + ((96919 : ℝ) / 8192) * (2 * t) ^ 13 * (1 - (2 * t)) ^ 1 + ((21515 : ℝ) / 16384) * (2 * t) ^ 14 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_35_half (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 9 / 20) : 0 < P 35 t := by
  have hu0 : 0 ≤ 20 * t / 9 := by positivity
  have hu1 : 0 ≤ 1 - 20 * t / 9 := by linarith
  have hup : 0 < 20 * t / 9 := by positivity
  have h : P 35 t = (1 : ℝ) * (1 - (20 * t / 9)) ^ 10 + ((173 : ℝ) / 20) * (20 * t / 9) ^ 1 * (1 - (20 * t / 9)) ^ 9 + ((13869 : ℝ) / 400) * (20 * t / 9) ^ 2 * (1 - (20 * t / 9)) ^ 8 + ((335901 : ℝ) / 4000) * (20 * t / 9) ^ 3 * (1 - (20 * t / 9)) ^ 7 + ((10838643 : ℝ) / 80000) * (20 * t / 9) ^ 4 * (1 - (20 * t / 9)) ^ 6 + ((97266267 : ℝ) / 640000) * (20 * t / 9) ^ 5 * (1 - (20 * t / 9)) ^ 5 + ((3825794427 : ℝ) / 32000000) * (20 * t / 9) ^ 6 * (1 - (20 * t / 9)) ^ 4 + ((81986609103 : ℝ) / 1280000000) * (20 * t / 9) ^ 7 * (1 - (20 * t / 9)) ^ 3 + ((136936430703 : ℝ) / 6400000000) * (20 * t / 9) ^ 8 * (1 - (20 * t / 9)) ^ 2 + ((1831115301281 : ℝ) / 512000000000) * (20 * t / 9) ^ 9 * (1 - (20 * t / 9)) ^ 1 + ((123793324081 : ℝ) / 1024000000000) * (20 * t / 9) ^ 10 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_neg_37_upper (t : ℝ) (ht1 : 9 / 20 ≤ t) (ht2 : t ≤ 1 / 2) : 0 < -P 37 t := by
  have hu0 : 0 ≤ 20 * t - 9 := by linarith
  have hu1 : 0 ≤ 1 - (20 * t - 9) := by linarith
  have h : -P 37 t = ((2026722573 : ℝ) / 102400000000) * (1 - (20 * t - 9)) ^ 9 + ((23591532651 : ℝ) / 51200000000) * (20 * t - 9) ^ 1 * (1 - (20 * t - 9)) ^ 8 + ((1951958997 : ℝ) / 640000000) * (20 * t - 9) ^ 2 * (1 - (20 * t - 9)) ^ 7 + ((647663233 : ℝ) / 64000000) * (20 * t - 9) ^ 3 * (1 - (20 * t - 9)) ^ 6 + ((511484169 : ℝ) / 25600000) * (20 * t - 9) ^ 4 * (1 - (20 * t - 9)) ^ 5 + ((12846463 : ℝ) / 512000) * (20 * t - 9) ^ 5 * (1 - (20 * t - 9)) ^ 4 + ((65127 : ℝ) / 3200) * (20 * t - 9) ^ 6 * (1 - (20 * t - 9)) ^ 3 + ((33197 : ℝ) / 3200) * (20 * t - 9) ^ 7 * (1 - (20 * t - 9)) ^ 2 + ((3105 : ℝ) / 1024) * (20 * t - 9) ^ 8 * (1 - (20 * t - 9)) ^ 1 + ((199 : ℝ) / 512) * (20 * t - 9) ^ 9 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : 20 * t - 9 = 0
  · simp [huz]
  · have hup : 0 < 20 * t - 9 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_neg_46_mid (t : ℝ) (ht1 : 2 / 5 ≤ t) (ht2 : t ≤ 11 / 25) : 0 < -P 46 t := by
  have hu0 : 0 ≤ 25 * t - 10 := by linarith
  have hu1 : 0 ≤ 1 - (25 * t - 10) := by linarith
  have h : -P 46 t = ((51835117 : ℝ) / 244140625) * (1 - (25 * t - 10)) ^ 12 + ((2957116657 : ℝ) / 1220703125) * (25 * t - 10) ^ 1 * (1 - (25 * t - 10)) ^ 11 + ((76698122508 : ℝ) / 6103515625) * (25 * t - 10) ^ 2 * (1 - (25 * t - 10)) ^ 10 + ((238800373151 : ℝ) / 6103515625) * (25 * t - 10) ^ 3 * (1 - (25 * t - 10)) ^ 9 + ((2479707532593 : ℝ) / 30517578125) * (25 * t - 10) ^ 4 * (1 - (25 * t - 10)) ^ 8 + ((90198193211952 : ℝ) / 762939453125) * (25 * t - 10) ^ 5 * (1 - (25 * t - 10)) ^ 7 + ((469319064324102 : ℝ) / 3814697265625) * (25 * t - 10) ^ 6 * (1 - (25 * t - 10)) ^ 6 + ((1748020675256103 : ℝ) / 19073486328125) * (25 * t - 10) ^ 7 * (1 - (25 * t - 10)) ^ 5 + ((914963691170803 : ℝ) / 19073486328125) * (25 * t - 10) ^ 8 * (1 - (25 * t - 10)) ^ 4 + ((1608483526489119 : ℝ) / 95367431640625) * (25 * t - 10) ^ 9 * (1 - (25 * t - 10)) ^ 3 + ((8640039987167678 : ℝ) / 2384185791015625) * (25 * t - 10) ^ 10 * (1 - (25 * t - 10)) ^ 2 + ((4515326980697493 : ℝ) / 11920928955078125) * (25 * t - 10) ^ 11 * (1 - (25 * t - 10)) ^ 1 + ((390799912307312 : ℝ) / 59604644775390625) * (25 * t - 10) ^ 12 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : 25 * t - 10 = 0
  · simp [huz]
  · have hup : 0 < 25 * t - 10 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_neg_45_high (t : ℝ) (ht1 : 11 / 25 ≤ t) (ht2 : t ≤ 13 / 25) : 0 < -P 45 t := by
  have hu0 : 0 ≤ (25 * t - 11) / 2 := by linarith
  have hu1 : 0 ≤ 1 - (25 * t - 11) / 2 := by linarith
  have h : -P 45 t = ((134027019713442119626 : ℝ) / 931322574615478515625) * (1 - ((25 * t - 11) / 2)) ^ 15 + ((557961452776710288734 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 1 * (1 - ((25 * t - 11) / 2)) ^ 14 + ((5076788439514302929614 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 2 * (1 - ((25 * t - 11) / 2)) ^ 13 + ((27442416428570410488882 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 3 * (1 - ((25 * t - 11) / 2)) ^ 12 + ((99831611592988146108738 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 4 * (1 - ((25 * t - 11) / 2)) ^ 11 + ((1304436782940991030112854 : ℝ) / 931322574615478515625) * ((25 * t - 11) / 2) ^ 5 * (1 - ((25 * t - 11) / 2)) ^ 10 + ((508440636879269269703454 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 6 * (1 - ((25 * t - 11) / 2)) ^ 9 + ((755015724933336968842594 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 7 * (1 - ((25 * t - 11) / 2)) ^ 8 + ((863369617916130099748182 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 8 * (1 - ((25 * t - 11) / 2)) ^ 7 + ((761599183849463764130058 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 9 * (1 - ((25 * t - 11) / 2)) ^ 6 + ((2573560353974249688495522 : ℝ) / 931322574615478515625) * ((25 * t - 11) / 2) ^ 10 * (1 - ((25 * t - 11) / 2)) ^ 5 + ((261993231178312890894406 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 11 * (1 - ((25 * t - 11) / 2)) ^ 4 + ((97304873439665505783206 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 12 * (1 - ((25 * t - 11) / 2)) ^ 3 + ((24910469567851728444858 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 13 * (1 - ((25 * t - 11) / 2)) ^ 2 + ((3932699860858083528282 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 14 * (1 - ((25 * t - 11) / 2)) ^ 1 + ((1443801643536774094782 : ℝ) / 931322574615478515625) * ((25 * t - 11) / 2) ^ 15 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : (25 * t - 11) / 2 = 0
  · simp [huz]
  · have hup : 0 < (25 * t - 11) / 2 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_neg_28_low (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 2 / 5) : 0 < -P 28 t := by
  have hu0 : 0 ≤ 5 * t / 2 := by positivity
  have hu1 : 0 ≤ 1 - 5 * t / 2 := by linarith
  have hup : 0 < 5 * t / 2 := by positivity
  have h : -P 28 t = ((2 : ℝ) / 5) * (5 * t / 2) ^ 1 * (1 - (5 * t / 2)) ^ 5 + ((34 : ℝ) / 25) * (5 * t / 2) ^ 2 * (1 - (5 * t / 2)) ^ 4 + ((236 : ℝ) / 125) * (5 * t / 2) ^ 3 * (1 - (5 * t / 2)) ^ 3 + ((764 : ℝ) / 625) * (5 * t / 2) ^ 4 * (1 - (5 * t / 2)) ^ 2 + ((1202 : ℝ) / 3125) * (5 * t / 2) ^ 5 * (1 - (5 * t / 2)) ^ 1 + ((66 : ℝ) / 15625) * (5 * t / 2) ^ 6 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : 5 * t / 2 = 0
  · exfalso
    linarith
  · have hup : 0 < 5 * t / 2 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_rec (n : ℕ) (hn : 11 ≤ n) (hn46 : n ≤ 46) (t : ℝ) :
    P n t = 1 - t * P (n - 3) t - P (n - 5) t := by
  interval_cases n <;> simp [P] <;> ring

def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ := if d ≤ n then q (n - d) else 0

lemma P_prev_pos (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) (n : ℕ)
    (hn : 11 ≤ n) (hn46 : n ≤ 46) (hno : ∀ j < n, 0 ≤ P j t) :
    0 < t * P (n - 3) t + P (n - 5) t := by
  interval_cases n
  · have hk := P_pos_8 t ht0 ht
    have ho := hno 6 (by omega)
    have hm := mul_pos ht0 hk
    linarith
  · have hk := P_pos_9 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 7 (by omega)
    linarith
  · have hk := P_pos_8 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 10 (by omega))
    linarith
  · have hk := P_pos_9 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 11 (by omega))
    linarith
  · have hk := P_pos_12 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 10 (by omega)
    linarith
  · have hk := P_pos_13 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 11 (by omega)
    linarith
  · have hk := P_pos_12 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 14 (by omega))
    linarith
  · have hk := P_pos_15 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 13 (by omega)
    linarith
  · have hk := P_pos_16 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 14 (by omega)
    linarith
  · have hk := P_pos_15 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 17 (by omega))
    linarith
  · have hk := P_pos_18 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 16 (by omega)
    linarith
  · have hk := P_pos_17 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 19 (by omega))
    linarith
  · have hk := P_pos_20 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 18 (by omega)
    linarith
  · have hk := P_pos_19 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 21 (by omega))
    linarith
  · have hk := P_pos_22 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 20 (by omega)
    linarith
  · have hk := P_pos_21 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 23 (by omega))
    linarith
  · have hk := P_pos_24 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 22 (by omega)
    linarith
  · have hk := P_pos_23 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 25 (by omega))
    linarith
  · have hk := P_pos_26 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 24 (by omega)
    linarith
  · have hk := P_pos_25 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 27 (by omega))
    linarith
  · have hk := P_pos_26 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 28 (by omega))
    linarith
  · have hk := P_pos_29 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 27 (by omega)
    linarith
  · have hk := P_pos_30 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 28 (by omega)
    linarith
  · have hk := P_pos_31 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 29 (by omega)
    linarith
  · have hk := P_pos_32 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 30 (by omega)
    linarith
  · have hk := P_pos_33 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 31 (by omega)
    linarith
  · have hk := P_pos_34 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 32 (by omega)
    linarith
  · have hk := P_pos_33 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 35 (by omega))
    linarith
  · have hk := P_pos_36 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 34 (by omega)
    linarith
  · have h37 : 0 ≤ P 37 t := hno 37 (by omega)
    have hlt : t < 9 / 20 := by
      by_contra hge
      have hge' : 9 / 20 ≤ t := le_of_not_gt hge
      have hneg := P_neg_37_upper t hge' ht
      linarith
    have hk := P_pos_35_half t ht0 (le_of_lt hlt)
    have hm := mul_nonneg ht0.le h37
    linarith
  · have hk := P_pos_36 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 38 (by omega))
    linarith
  · have hk := P_pos_39 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 37 (by omega)
    linarith
  · have hk := P_pos_40 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 38 (by omega)
    linarith
  · have hk := P_pos_41 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 39 (by omega)
    linarith
  · have hk := P_pos_42 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 40 (by omega)
    linarith
  · have hk := P_pos_41 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 43 (by omega))
    linarith

theorem no_low_k3 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (q : ℕ → ℝ) (hq0 : q 0 = 1) (hqnn : ∀ n, 0 ≤ q n)
    (hR : ∀ n, q n + t * prev q 3 n + prev q 5 n = 0 ∨
                    q n + t * prev q 3 n + prev q 5 n = 1) : False := by
  have hq1mem : q 1 = 0 ∨ q 1 = 1 := by
    simpa [prev] using hR 1
  have hr3 : q 3 + t = 0 ∨ q 3 + t = 1 := by
    have h := hR 3
    have hp3 : prev q 3 3 = q 0 := by simp [prev]
    have hp5 : prev q 5 3 = 0 := by simp [prev]
    simpa [hp3, hp5, hq0] using h
  have hq3 : q 3 = 1 - t := by
    rcases hr3 with h | h
    · linarith [hqnn 3, ht0]
    · linarith
  have hr5 : q 5 + t * q 2 + 1 = 0 ∨ q 5 + t * q 2 + 1 = 1 := by
    have h := hR 5
    have hp3 : prev q 3 5 = q 2 := by simp [prev]
    have hp5 : prev q 5 5 = q 0 := by simp [prev]
    simpa [hp3, hp5, hq0] using h
  have htq2nonneg : 0 ≤ t * q 2 := mul_nonneg ht0.le (hqnn 2)
  have hq5 : q 5 = 0 := by
    rcases hr5 with h | h
    · linarith [hqnn 5, htq2nonneg]
    · exact le_antisymm (by linarith [htq2nonneg]) (hqnn 5)
  have hq2 : q 2 = 0 := by
    have hsum : q 5 + t * q 2 = 0 := by
      rcases hr5 with h | h
      · linarith [hqnn 5, htq2nonneg]
      · linarith
    have htq2 : t * q 2 = 0 := by linarith [hq5, hsum]
    exact (mul_eq_zero.mp htq2).resolve_left (ne_of_gt ht0)
  have htpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hr6 : q 6 + t * (1 - t) + q 1 = 0 ∨ q 6 + t * (1 - t) + q 1 = 1 := by
    have h := hR 6
    have hp3 : prev q 3 6 = q 3 := by simp [prev]
    have hp5 : prev q 5 6 = q 1 := by simp [prev]
    simpa [hp3, hp5, hq3] using h
  have hq1 : q 1 = 0 := by
    rcases hq1mem with h | h
    · exact h
    · exfalso
      rw [h] at hr6
      rcases hr6 with hh | hh <;> linarith [hqnn 6, htpos]
  have hr6' : q 6 + t * (1 - t) = 0 ∨ q 6 + t * (1 - t) = 1 := by
    simpa [hq1] using hr6
  have hq6 : q 6 = 1 - t + t ^ 2 := by
    rcases hr6' with h | h
    · linarith [hqnn 6, htpos]
    · nlinarith [h]
  have hq4mem : q 4 = 0 ∨ q 4 = 1 := by
    have h := hR 4
    have hp3 : prev q 3 4 = q 1 := by simp [prev]
    have hp5 : prev q 5 4 = 0 := by simp [prev]
    simpa [hp3, hp5, hq1] using h
  have hq6pos : 0 < q 6 := by
    rw [hq6]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hr8 : q 8 + (1 - t) = 0 ∨ q 8 + (1 - t) = 1 := by
    have h := hR 8
    have hp3 : prev q 3 8 = q 5 := by simp [prev]
    have hp5 : prev q 5 8 = q 3 := by simp [prev]
    simpa [hp3, hp5, hq5, hq3] using h
  have hq8 : q 8 = t := by
    rcases hr8 with h | h
    · linarith [hqnn 8, ht1]
    · linarith
  have hr9 : q 9 + t * q 6 + q 4 = 0 ∨ q 9 + t * q 6 + q 4 = 1 := by
    have h := hR 9
    have hp3 : prev q 3 9 = q 6 := by simp [prev]
    have hp5 : prev q 5 9 = q 4 := by simp [prev]
    simpa [hp3, hp5] using h
  have htq6pos : 0 < t * q 6 := mul_pos ht0 hq6pos
  have hq4 : q 4 = 0 := by
    rcases hq4mem with h | h
    · exact h
    · exfalso
      rw [h] at hr9
      rcases hr9 with hh | hh <;> linarith [hqnn 9, htq6pos]
  have hr9' : q 9 + t * q 6 = 0 ∨ q 9 + t * q 6 = 1 := by
    simpa [hq4] using hr9
  have hq9 : q 9 = 1 - t + t ^ 2 - t ^ 3 := by
    rcases hr9' with h | h
    · linarith [hqnn 9, htq6pos]
    · have heq : q 9 = 1 - t * q 6 := by linarith
      rw [heq, hq6]
      ring
  have hr10 : q 10 + t * q 7 = 0 ∨ q 10 + t * q 7 = 1 := by
    have h := hR 10
    have hp3 : prev q 3 10 = q 7 := by simp [prev]
    have hp5 : prev q 5 10 = q 5 := by simp [prev]
    simpa [hp3, hp5, hq5] using h
  have hq7mem : q 7 = 0 ∨ q 7 = 1 := by
    have h := hR 7
    have hp3 : prev q 3 7 = q 4 := by simp [prev]
    have hp5 : prev q 5 7 = q 2 := by simp [prev]
    simpa [hp3, hp5, hq4, hq2] using h
  have hq9pos : 0 < q 9 := by
    rw [hq9]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (by positivity)
  have hq7 : q 7 = 0 := by
    rcases hq7mem with h | h
    · exact h
    · exfalso
      have hr10' : q 10 + t = 0 ∨ q 10 + t = 1 := by
        simpa [h] using hr10
      have hq10' : q 10 = 1 - t := by
        rcases hr10' with hh | hh
        · linarith [hqnn 10, ht0]
        · linarith
      have hr12bad : q 12 + t * q 9 + 1 = 0 ∨ q 12 + t * q 9 + 1 = 1 := by
        have hh := hR 12
        have hp3 : prev q 3 12 = q 9 := by simp [prev]
        have hp5 : prev q 5 12 = q 7 := by simp [prev]
        simpa [hp3, hp5, h] using hh
      have htq9 : 0 < t * q 9 := mul_pos ht0 hq9pos
      rcases hr12bad with hh | hh <;> linarith [hqnn 12, htq9]
  have hq10mem : q 10 = 0 ∨ q 10 = 1 := by
    simpa [hq7] using hr10
  have hr12 : q 12 + t * q 9 = 0 ∨ q 12 + t * q 9 = 1 := by
    have hh := hR 12
    have hp3 : prev q 3 12 = q 9 := by simp [prev]
    have hp5 : prev q 5 12 = q 7 := by simp [prev]
    simpa [hp3, hp5, hq7] using hh
  have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
    rcases hr12 with h | h
    · linarith [hqnn 12, mul_pos ht0 hq9pos]
    · have heq : q 12 = 1 - t * q 9 := by linarith
      rw [heq, hq9]
      ring
  have hq12pos : 0 < q 12 := by
    rw [hq12]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 = (1 - t) * (1 + t ^ 2) + t ^ 4 := by ring
    rw [hfac]
    have hp : 0 < (1 - t) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
    have ht4 : 0 < t ^ 4 := pow_pos ht0 4
    linarith
  have hr11raw : q 11 + t * q 8 + q 6 = 0 ∨ q 11 + t * q 8 + q 6 = 1 := by
    have h := hR 11
    have hp3 : prev q 3 11 = q 8 := by simp [prev]
    have hp5 : prev q 5 11 = q 6 := by simp [prev]
    simpa [hp3, hp5] using h
  have hr11 : q 11 + (1 - t + 2 * t ^ 2) = 0 ∨ q 11 + (1 - t + 2 * t ^ 2) = 1 := by
    rw [hq8, hq6] at hr11raw
    convert hr11raw using 2 <;> ring
  have hq11 : q 11 = t - 2 * t ^ 2 := by
    rcases hr11 with h | h
    · exfalso
      nlinarith [hqnn 11, ht1, sq_nonneg t]
    · nlinarith [h]
  have ht_half : t ≤ 1 / 2 := by
    nlinarith [hqnn 11, hq11, ht0]
  have hq10 : q 10 = 0 := by
    rcases hq10mem with h | h
    · exact h
    · exfalso
      have hr15 : q 15 + t * q 12 + 1 = 0 ∨ q 15 + t * q 12 + 1 = 1 := by
        have hh := hR 15
        have hp3 : prev q 3 15 = q 12 := by simp [prev]
        have hp5 : prev q 5 15 = q 10 := by simp [prev]
        simpa [hp3, hp5, h] using hh
      have htq12 : 0 < t * q 12 := mul_pos ht0 hq12pos
      rcases hr15 with hh | hh <;> linarith [hqnn 15, htq12]
  have hqP : ∀ n, n ≤ 46 → q n = P n t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h11 : n < 11
      · interval_cases n <;> simp [P, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10] <;> ring
      · have hn11 : 11 ≤ n := by omega
        have hno : ∀ j < n, 0 ≤ P j t := by
          intro j hj
          rw [← ih j hj (by omega)]
          exact hqnn j
        have hp := P_prev_pos t ht0 ht_half n hn11 hn hno
        have hsumraw : q n + t * prev q 3 n + prev q 5 n = 0 ∨
            q n + t * prev q 3 n + prev q 5 n = 1 := hR n
        have hp3 : prev q 3 n = q (n - 3) := by
          have h3n : 3 ≤ n := by omega
          simp [prev, h3n]
        have hp5 : prev q 5 n = q (n - 5) := by
          have h5n : 5 ≤ n := by omega
          simp [prev, h5n]
        have h3 := ih (n - 3) (by omega) (by omega)
        have h5 := ih (n - 5) (by omega) (by omega)
        have hsum : q n + t * P (n - 3) t + P (n - 5) t = 0 ∨
            q n + t * P (n - 3) t + P (n - 5) t = 1 := by
          simpa [hp3, hp5, h3, h5] using hsumraw
        have hsum1 : q n + t * P (n - 3) t + P (n - 5) t = 1 := by
          rcases hsum with hh | hh
          · linarith [hqnn n]
          · exact hh
        have hqn : q n = 1 - t * P (n - 3) t - P (n - 5) t := by linarith
        rw [hqn, P_rec n hn11 hn t]
  by_cases hA : t ≤ 2 / 5
  · have hneg := P_neg_28_low t ht0 hA
    have hq28 := hqP 28 (by norm_num)
    linarith [hqnn 28, hneg, hq28]
  · have hA' : 2 / 5 < t := lt_of_not_ge hA
    by_cases hB : t ≤ 11 / 25
    · have hneg := P_neg_46_mid t (le_of_lt hA') hB
      have hq46 := hqP 46 (by norm_num)
      linarith [hqnn 46, hneg, hq46]
    · have hB' : 11 / 25 < t := lt_of_not_ge hB
      have hneg := P_neg_45_high t (le_of_lt hB') (by linarith [ht_half])
      have hq45 := hqP 45 (by norm_num)
      linarith [hqnn 45, hneg, hq45]

theorem no_exception_three (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ0 : Q.coeff 0 = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
               ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 1) : False := by
  apply no_low_k3 t ht0 ht1 Q.coeff hQ0 hQnn
  intro n
  have hcoeff : ((X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 3 n + prev Q.coeff 5 n := by
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul', one_mul, prev]
    ring
  rw [← hcoeff]
  exact hR n

theorem no_exception_two (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, ((X ^ 5 + C t * X ^ 2 + C 1) * Q).coeff i = 0 ∨
               ((X ^ 5 + C t * X ^ 2 + C 1) * Q).coeff i = 1) : False := by
  let P2 : Polynomial ℝ := X ^ 5 + C t * X ^ 2 + C 1
  let Qr : Polynomial ℝ := Q.reverse
  have hP2rev : P2.reverse = X ^ 5 + C t * X ^ 3 + C 1 := by
    dsimp [P2]
    ext n
    rw [Polynomial.coeff_reverse]
    have hdeg : (X ^ 5 + C t * X ^ 2 + C 1 : Polynomial ℝ).natDegree = 5 := by compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 5
    · rw [Polynomial.revAt_le hn]
      interval_cases n <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_one]
    · have hgt : 5 < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 5 + C t * X ^ 2 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : (X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ).natDegree = 5 := by compute_degree!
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
  have hrevprod : (X ^ 5 + C t * X ^ 3 + C 1) * Qr = (P2 * Q).reverse := by
    simp [Qr, hP2rev]
  apply no_exception_three t ht0 ht1 Qr hQr0 hQrnn
  intro i
  rw [hrevprod, Polynomial.coeff_reverse]
  exact hR (Polynomial.revAt (P2 * Q).natDegree i)

theorem no_exceptional_factors
    (P Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQ0 : Q.coeff 0 = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hshape : (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1) ∨
              (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1)) : False := by
  rcases hshape with ⟨t, ht0, ht1, hP⟩ | ⟨t, ht0, ht1, hP⟩
  · subst P
    exact no_exception_two t ht0 ht1 Q hQ hQnn hR
  · subst P
    exact no_exception_three t ht0 ht1 Q hQ0 hQnn hR

theorem no_exception_three_monic (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
               ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 1) : False := by
  by_cases hq0 : Q.coeff 0 = 1
  · exact no_exception_three t ht0 ht1 Q hq0 hQnn hR
  · have hq0mem : Q.coeff 0 = 0 ∨ Q.coeff 0 = 1 := by
      have h := hR 0
      have hc : ((X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ) * Q).coeff 0 = Q.coeff 0 := by
        simp
      rw [hc] at h
      exact h
    have hq0zero : Q.coeff 0 = 0 := hq0mem.resolve_right hq0
    have hex : ∃ j, Q.coeff j ≠ 0 :=
      ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
    let s := Nat.find hex
    have hqs_ne : Q.coeff s ≠ 0 := Nat.find_spec hex
    have hq_below : ∀ i < s, Q.coeff i = 0 := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi hne
    have hspos : 0 < s := by
      by_contra hnot
      have hs0 : s = 0 := by omega
      apply hqs_ne
      rw [hs0]
      exact hq0zero
    let Q1 : Polynomial ℝ := divX^[s] Q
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
    have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + s) := by
      intro k
      exact iterate_coeff s k
    have hQ1q0_ne : Q1.coeff 0 ≠ 0 := by
      rw [hQ1coeff 0]
      simpa using hqs_ne
    have hQfactor : Q = X ^ s * Q1 := by
      ext i
      by_cases hi : i < s
      · rw [Polynomial.coeff_X_pow_mul']
        rw [ite_eq_right (by omega : ¬ s ≤ i)]
        exact hq_below i hi
      · have hge : s ≤ i := by omega
        obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
        rw [hdd, Nat.add_comm s dd, Polynomial.coeff_X_pow_mul, hQ1coeff dd]
    have hQ1monic : Q1.Monic := by
      have hmul : (X ^ s * Q1).Monic := by
        rw [← hQfactor]
        exact hQ
      exact (monic_X_pow s).of_mul_monic_left hmul
    have hR1 : ∀ i, ((X ^ 5 + C t * X ^ 3 + C 1) * Q1).coeff i = 0 ∨
                    ((X ^ 5 + C t * X ^ 3 + C 1) * Q1).coeff i = 1 := by
      intro i
      have h := hR (i + s)
      have hprod : (X ^ 5 + C t * X ^ 3 + C 1) * Q =
          X ^ s * ((X ^ 5 + C t * X ^ 3 + C 1) * Q1) := by
        rw [hQfactor]
        ring
      have hcoeff : ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff (i + s) =
          ((X ^ 5 + C t * X ^ 3 + C 1) * Q1).coeff i := by
        rw [hprod, Polynomial.coeff_X_pow_mul]
      rwa [hcoeff] at h
    have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
      intro i
      rw [hQ1coeff i]
      exact hQnn (i + s)
    have hQ1const : Q1.coeff 0 = 1 := by
      have h := hR1 0
      have hc : ((X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ) * Q1).coeff 0 = Q1.coeff 0 := by
        simp
      rw [hc] at h
      rcases h with hh | hh
      · exact False.elim (hQ1q0_ne hh)
      · exact hh
    exact no_exception_three t ht0 ht1 Q1 hQ1const hQ1nn hR1

theorem no_exceptional_factors_monic
    (P Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hshape : (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1) ∨
              (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1)) : False := by
  rcases hshape with ⟨t, ht0, ht1, hP⟩ | ⟨t, ht0, ht1, hP⟩
  · subst P
    exact no_exception_two t ht0 ht1 Q hQ hQnn hR
  · subst P
    exact no_exception_three_monic t ht0 ht1 Q hQ hQnn hR

#print axioms PaperScanExc5.no_low_k3
#print axioms PaperScanExc5.no_exception_three
#print axioms PaperScanExc5.no_exception_three_monic
#print axioms PaperScanExc5.no_exception_two
#print axioms PaperScanExc5.no_exceptional_factors
#print axioms PaperScanExc5.no_exceptional_factors_monic

end PaperScanExc5
