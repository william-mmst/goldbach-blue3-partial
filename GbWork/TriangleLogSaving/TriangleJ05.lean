import Mathlib

/-!
# A sign/ray reduction for the `triangle-log-saving` recovery problem

For a finite point set `D`, a cut `U` returns the square of the signed linear
form `signed D U w`.  This file proves the elementary but useful criterion:
recovery fails exactly when there are a nonzero difference vector `d` and a
nonnegative vector `m` with at least three positive entries, containing the
support of `d`, such that every cut annihilates `d` or annihilates `m`.

This is the algebraic reduction used at the start of the verified J05 proof.
-/

namespace TriangleJ05
open Finset

/-- Signed linear reading of a weight function `z` on the cut `U`. -/
def signed (D U : Finset ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -z x else z x

lemma signed_add (D U : Finset ℕ) (a b : ℕ → ℝ) :
    signed D U (fun x => a x + b x) = signed D U a + signed D U b := by
  unfold signed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma signed_sub (D U : Finset ℕ) (a b : ℕ → ℝ) :
    signed D U (fun x => a x - b x) = signed D U a - signed D U b := by
  unfold signed
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma signed_const_mul (D U : Finset ℕ) (c : ℝ) (z : ℕ → ℝ) :
    signed D U (fun x => c * z x) = c * signed D U z := by
  unfold signed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- Admissible signal: nonnegative on `D`, with at least three positive entries. -/
def good (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

/-- Recovery from the squared readings of the cuts `cut U`, `U ∈ H`. -/
def recovers (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ)
    (H : Finset (Finset ℕ)) : Prop :=
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H, (signed D (cut U) w) ^ 2 = (signed D (cut U) v) ^ 2) →
    ∀ x ∈ D, w x = v x

/-- The linear-algebraic obstruction criterion for recovery. -/
def Criterion (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ)
    (H : Finset (Finset ℕ)) : Prop :=
  ∀ d m : ℕ → ℝ,
    (∃ x ∈ D, d x ≠ 0) →
    (∀ x ∈ D, 0 ≤ m x) →
    3 ≤ (D.filter fun x => 0 < m x).card →
    (∀ x ∈ D, m x = 0 → d x = 0) →
    ∃ U ∈ H, signed D (cut U) d ≠ 0 ∧ signed D (cut U) m ≠ 0

/-- Robustness under erasing one labeled reading. -/
def robust (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ)
    (H : Finset (Finset ℕ)) : Prop :=
  ∀ U ∈ H, recovers D cut (H.erase U)

theorem recovers_iff_criterion (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ)
    (H : Finset (Finset ℕ)) :
    recovers D cut H ↔ Criterion D cut H := by
  constructor
  · intro hrec d m hd hnonneg hthree hsupp
    by_contra hno
    have hdisj : ∀ U ∈ H,
        signed D (cut U) d = 0 ∨ signed D (cut U) m = 0 := by
      intro U hU
      by_contra h
      apply hno
      exact ⟨U, hU, by tauto⟩
    let P : Finset ℕ := D.filter fun x => 0 < m x
    let S : ℝ := ∑ x ∈ P, (m x)⁻¹
    have hPcard : 0 < P.card := by
      dsimp [P]
      omega
    have hSpos : 0 < S := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hPcard
      have hx' := Finset.mem_filter.mp hx
      have hnn : ∀ y ∈ P, 0 ≤ (m y)⁻¹ := by
        intro y hy
        exact inv_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hy).2)
      have hxpos : 0 < (m x)⁻¹ := inv_pos.mpr hx'.2
      exact lt_of_lt_of_le hxpos (Finset.single_le_sum hnn hx)
    have hSge : ∀ x ∈ D, 0 < m x → (m x)⁻¹ ≤ S := by
      intro x hx hmx
      apply Finset.single_le_sum (s := P) (f := fun y => (m y)⁻¹)
      · intro y hy
        exact inv_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hy).2)
      · exact Finset.mem_filter.mpr ⟨hx, hmx⟩
    let A : ℝ := ∑ x ∈ D, |d x|
    have hAnn : 0 ≤ A := Finset.sum_nonneg (fun x _ => abs_nonneg (d x))
    have hAle : ∀ x ∈ D, |d x| ≤ A := by
      intro x hx
      exact Finset.single_le_sum (fun y _ => abs_nonneg (d y)) hx
    let t : ℝ := (A + 1) * S
    have htpos : 0 < t := mul_pos (by linarith) hSpos
    have hlow : ∀ x ∈ D, 0 < m x → |d x| < t * m x := by
      intro x hx hmx
      have hSx : (m x)⁻¹ ≤ S := hSge x hx hmx
      have hmul := mul_le_mul_of_nonneg_right hSx (le_of_lt hmx)
      have hSx1 : 1 ≤ S * m x := by
        rwa [inv_mul_cancel₀ (ne_of_gt hmx)] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hSx1 (show 0 ≤ A + 1 by linarith)
      have hA1 : |d x| < A + 1 := by linarith [hAle x hx]
      have ht_eq : t * m x = (A + 1) * (S * m x) := by
        dsimp [t]
        ring
      rw [ht_eq]
      linarith [hA1, hmul2]
    let w : ℕ → ℝ := fun x => t * m x + d x
    let v : ℕ → ℝ := fun x => t * m x - d x
    have hpositive_w : ∀ x ∈ D, 0 < m x → 0 < w x := by
      intro x hx hmx
      have hb := (abs_lt.mp (hlow x hx hmx)).1
      dsimp [w]
      linarith
    have hpositive_v : ∀ x ∈ D, 0 < m x → 0 < v x := by
      intro x hx hmx
      have hb := (abs_lt.mp (hlow x hx hmx)).2
      dsimp [v]
      linarith
    have hwgood : good D w := by
      constructor
      · intro x hx
        by_cases hmx : 0 < m x
        · exact le_of_lt (hpositive_w x hx hmx)
        · have hm0 : m x = 0 := le_antisymm (not_lt.mp hmx) (hnonneg x hx)
          have hd0 : d x = 0 := hsupp x hx hm0
          simp [w, hm0, hd0]
      · apply hthree.trans
        apply Finset.card_le_card
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx'.1, hpositive_w x hx'.1 hx'.2⟩
    have hvgood : good D v := by
      constructor
      · intro x hx
        by_cases hmx : 0 < m x
        · exact le_of_lt (hpositive_v x hx hmx)
        · have hm0 : m x = 0 := le_antisymm (not_lt.mp hmx) (hnonneg x hx)
          have hd0 : d x = 0 := hsupp x hx hm0
          simp [v, hm0, hd0]
      · apply hthree.trans
        apply Finset.card_le_card
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx'.1, hpositive_v x hx'.1 hx'.2⟩
    have hwlin : ∀ U, signed D (cut U) w =
        t * signed D (cut U) m + signed D (cut U) d := by
      intro U
      change signed D (cut U) (fun x => t * m x + d x) = _
      rw [signed_add, signed_const_mul]
    have hvlin : ∀ U, signed D (cut U) v =
        t * signed D (cut U) m - signed D (cut U) d := by
      intro U
      change signed D (cut U) (fun x => t * m x - d x) = _
      rw [signed_sub, signed_const_mul]
    have hread : ∀ U ∈ H,
        (signed D (cut U) w) ^ 2 = (signed D (cut U) v) ^ 2 := by
      intro U hU
      rcases hdisj U hU with hd0 | hm0
      · rw [hwlin U, hvlin U, hd0]
        ring
      · rw [hwlin U, hvlin U, hm0]
        ring
    have hne : ¬ ∀ x ∈ D, w x = v x := by
      obtain ⟨x, hx, hdx⟩ := hd
      intro heq
      have h := heq x hx
      dsimp [w, v] at h
      apply hdx
      linarith
    exact hne (hrec w v hwgood hvgood hread)
  · intro hcrit w v hw hv hread
    let d : ℕ → ℝ := fun x => w x - v x
    let m : ℕ → ℝ := fun x => w x + v x
    have hmn : ∀ x ∈ D, 0 ≤ m x := by
      intro x hx
      dsimp [m]
      linarith [hw.1 x hx, hv.1 x hx]
    have hmthree : 3 ≤ (D.filter fun x => 0 < m x).card := by
      apply hw.2.trans
      apply Finset.card_le_card
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx'.1,
        add_pos_of_pos_of_nonneg hx'.2 (hv.1 x hx'.1)⟩
    have hsupp : ∀ x ∈ D, m x = 0 → d x = 0 := by
      intro x hx hm0
      have hw0 := hw.1 x hx
      have hv0 := hv.1 x hx
      dsimp [m] at hm0
      dsimp [d]
      linarith
    by_cases hd : ∃ x ∈ D, d x ≠ 0
    · obtain ⟨U, hU, hdU, hmU⟩ := hcrit d m hd hmn hmthree hsupp
      have hsq := hread U hU
      have hdval : signed D (cut U) d =
          signed D (cut U) w - signed D (cut U) v := by
        dsimp [d]
        rw [signed_sub]
      have hmval : signed D (cut U) m =
          signed D (cut U) w + signed D (cut U) v := by
        dsimp [m]
        rw [signed_add]
      have hfac : (signed D (cut U) w - signed D (cut U) v) *
          (signed D (cut U) w + signed D (cut U) v) = 0 := by
        have hsq' : (signed D (cut U) w) ^ 2 - (signed D (cut U) v) ^ 2 = 0 := by
          linarith
        calc
          (signed D (cut U) w - signed D (cut U) v) *
              (signed D (cut U) w + signed D (cut U) v)
              = (signed D (cut U) w) ^ 2 - (signed D (cut U) v) ^ 2 := by ring
          _ = 0 := hsq'
      rw [← hdval, ← hmval] at hfac
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (hdU h1).elim
      · exact (hmU h2).elim
    · push Not at hd
      intro x hx
      have hdx := hd x hx
      dsimp [d] at hdx
      linarith

theorem robust_iff_erasure_criterion (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ)
    (H : Finset (Finset ℕ)) :
    robust D cut H ↔ ∀ U ∈ H, Criterion D cut (H.erase U) := by
  simp only [robust, recovers_iff_criterion]

/-- The identity-cut specialization used by the J05 statement. -/
theorem recovers_id_iff_criterion (D : Finset ℕ) (H : Finset (Finset ℕ)) :
    recovers D id H ↔ Criterion D id H :=
  recovers_iff_criterion D id H

end TriangleJ05
