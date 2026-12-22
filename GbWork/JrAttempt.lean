import Mathlib

/-!
# General two-good-rows criterion for the `jr` batch of `triangle-log-saving`

This file contains no claim about any of the eight open platform targets.
It packages the elementary sign/ray criterion (adapted from the verified
`TriangleJ05.lean` in this directory) in the form used by the `jr` attempts:

* `recovers_iff_criterion : recovers ↔ Criterion`;
* `robust_iff_two_good : robust ↔ every admissible pair (d,m) is detected by
  at least two rows of H`;
* `robust_mono : robustness is monotone under adding rows`.

Here `d = w - v` and `m = w + v`, so `supp d ⊆ supp m` and `m ≥ 0` with at
least three strictly positive entries.
-/

namespace JrAttempt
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

/-- Recovery from the squared readings of the identity cuts in `H`. -/
def recovers (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H, (signed D U w) ^ 2 = (signed D U v) ^ 2) →
    ∀ x ∈ D, w x = v x

/-- Robustness under erasing one labeled reading. -/
def robust (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ H, recovers D (H.erase E)

/-- Obstruction form of recovery. -/
def Criterion (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ d m : ℕ → ℝ,
    (∃ x ∈ D, d x ≠ 0) →
    (∀ x ∈ D, 0 ≤ m x) →
    3 ≤ (D.filter fun x => 0 < m x).card →
    (∀ x ∈ D, m x = 0 → d x = 0) →
    ∃ U ∈ H, signed D U d ≠ 0 ∧ signed D U m ≠ 0

theorem recovers_iff_criterion (D : Finset ℕ) (H : Finset (Finset ℕ)) :
    recovers D H ↔ Criterion D H := by
  constructor
  · intro hrec d m hd hnonneg hthree hsupp
    by_contra hno
    have hdisj : ∀ U ∈ H, signed D U d = 0 ∨ signed D U m = 0 := by
      intro U hU
      by_contra h
      exact hno ⟨U, hU, by tauto⟩
    let P : Finset ℕ := D.filter fun x => 0 < m x
    let S : ℝ := ∑ x ∈ P, (m x)⁻¹
    have hPcard : 0 < P.card := by dsimp [P]; omega
    have hSpos : 0 < S := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hPcard
      have hx' := Finset.mem_filter.mp hx
      have hnn : ∀ y ∈ P, 0 ≤ (m y)⁻¹ := by
        intro y hy; exact inv_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hy).2)
      exact lt_of_lt_of_le (inv_pos.mpr hx'.2) (Finset.single_le_sum hnn hx)
    have hSge : ∀ x ∈ D, 0 < m x → (m x)⁻¹ ≤ S := by
      intro x hx hmx
      exact Finset.single_le_sum (s := P) (f := fun y => (m y)⁻¹)
        (fun y hy => inv_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hy).2))
        (Finset.mem_filter.mpr ⟨hx, hmx⟩)
    let A : ℝ := ∑ x ∈ D, |d x|
    have hA0 : 0 ≤ A := Finset.sum_nonneg (fun x _ => abs_nonneg (d x))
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
      have ht_eq : t * m x = (A + 1) * (S * m x) := by dsimp [t]; ring
      rw [ht_eq]; linarith
    let w : ℕ → ℝ := fun x => t * m x + d x
    let v : ℕ → ℝ := fun x => t * m x - d x
    have hpos_w : ∀ x ∈ D, 0 < m x → 0 < w x := by
      intro x hx hmx; have hb := (abs_lt.mp (hlow x hx hmx)).1; dsimp [w]; linarith
    have hpos_v : ∀ x ∈ D, 0 < m x → 0 < v x := by
      intro x hx hmx; have hb := (abs_lt.mp (hlow x hx hmx)).2; dsimp [v]; linarith
    have hwgood : good D w := by
      constructor
      · intro x hx
        by_cases hmx : 0 < m x
        · exact le_of_lt (hpos_w x hx hmx)
        · have hm0 : m x = 0 := le_antisymm (not_lt.mp hmx) (hnonneg x hx)
          have hd0 : d x = 0 := hsupp x hx hm0
          simp [w, hm0, hd0]
      · apply hthree.trans
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, hpos_w x hx1 hx2⟩
    have hvgood : good D v := by
      constructor
      · intro x hx
        by_cases hmx : 0 < m x
        · exact le_of_lt (hpos_v x hx hmx)
        · have hm0 : m x = 0 := le_antisymm (not_lt.mp hmx) (hnonneg x hx)
          have hd0 : d x = 0 := hsupp x hx hm0
          simp [v, hm0, hd0]
      · apply hthree.trans
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, hpos_v x hx1 hx2⟩
    have hwlin : ∀ U, signed D U w = t * signed D U m + signed D U d := by
      intro U
      change signed D U (fun x => t * m x + d x) = _
      rw [signed_add, signed_const_mul]
    have hvlin : ∀ U, signed D U v = t * signed D U m - signed D U d := by
      intro U
      change signed D U (fun x => t * m x - d x) = _
      rw [signed_sub, signed_const_mul]
    have hread : ∀ U ∈ H, (signed D U w) ^ 2 = (signed D U v) ^ 2 := by
      intro U hU
      rcases hdisj U hU with hd0 | hm0
      · rw [hwlin U, hvlin U, hd0]; ring
      · rw [hwlin U, hvlin U, hm0]; ring
    have hne : ¬ ∀ x ∈ D, w x = v x := by
      obtain ⟨x, hx, hdx⟩ := hd
      intro heq
      have h := heq x hx
      dsimp [w, v] at h
      exact hdx (by linarith)
    exact hne (hrec w v hwgood hvgood hread)
  · intro hcrit w v hw hv hread
    let d : ℕ → ℝ := fun x => w x - v x
    let m : ℕ → ℝ := fun x => w x + v x
    have hmn : ∀ x ∈ D, 0 ≤ m x := by
      intro x hx; dsimp [m]; linarith [hw.1 x hx, hv.1 x hx]
    have hmthree : 3 ≤ (D.filter fun x => 0 < m x).card := by
      apply hw.2.trans
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, add_pos_of_pos_of_nonneg hx2 (hv.1 x hx1)⟩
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
      have hdval : signed D U d = signed D U w - signed D U v := by
        dsimp [d]; rw [signed_sub]
      have hmval : signed D U m = signed D U w + signed D U v := by
        dsimp [m]; rw [signed_add]
      have hfac : (signed D U w - signed D U v) *
          (signed D U w + signed D U v) = 0 := by
        have hsq' : (signed D U w) ^ 2 - (signed D U v) ^ 2 = 0 := by linarith
        calc (signed D U w - signed D U v) * (signed D U w + signed D U v)
            = (signed D U w) ^ 2 - (signed D U v) ^ 2 := by ring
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

theorem robust_iff_erasure_criterion (D : Finset ℕ) (H : Finset (Finset ℕ)) :
    robust D H ↔ ∀ E ∈ H, Criterion D (H.erase E) := by
  simp only [robust, recovers_iff_criterion]

/-- The two-good-rows form: every admissible pair `(d, m)` is detected by at
least two rows of `H`.  We assume `H` is nonempty, which is automatic in all
platform statements (their families have `n + 4 ≥ 5` rows). -/
theorem robust_iff_two_good (D : Finset ℕ) (H : Finset (Finset ℕ))
    (hne : H.Nonempty) :
    robust D H ↔
      ∀ d m : ℕ → ℝ,
        (∃ x ∈ D, d x ≠ 0) →
        (∀ x ∈ D, 0 ≤ m x) →
        3 ≤ (D.filter fun x => 0 < m x).card →
        (∀ x ∈ D, m x = 0 → d x = 0) →
        2 ≤ (H.filter fun U => signed D U d ≠ 0 ∧ signed D U m ≠ 0).card := by
  rw [robust_iff_erasure_criterion]
  constructor
  · intro h d m hd hm hm3 hsupp
    by_contra hlt
    push Not at hlt
    let G : Finset (Finset ℕ) := H.filter fun U => signed D U d ≠ 0 ∧ signed D U m ≠ 0
    change G.card < 2 at hlt
    obtain ⟨E, hEH, hEunique⟩ : ∃ E ∈ H, ∀ U ∈ G, U = E := by
      have hc : G.card ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos G.card with h0 | hpos
      · obtain ⟨E, hEH⟩ := hne
        refine ⟨E, hEH, ?_⟩
        intro U hU
        have hpos' : 0 < G.card := Finset.card_pos.mpr ⟨U, hU⟩
        omega
      · have h1 : G.card = 1 := by omega
        obtain ⟨E, hEG⟩ := Finset.card_eq_one.mp h1
        have hEH : E ∈ H := (Finset.mem_filter.mp (hEG ▸ Finset.mem_singleton_self E)).1
        refine ⟨E, hEH, ?_⟩
        intro U hU
        rw [hEG, Finset.mem_singleton] at hU
        exact hU
    obtain ⟨U, hU, hdU, hmU⟩ := h E hEH d m hd hm hm3 hsupp
    have hUG : U ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hU, hdU, hmU⟩
    exact (Finset.mem_erase.mp hU).1 (hEunique U hUG)
  · intro hgood E hE d m hd hm hm3 hsupp
    have h2 := hgood d m hd hm hm3 hsupp
    by_contra hno
    have hno' : ∀ U ∈ H.erase E, signed D U d = 0 ∨ signed D U m = 0 := by
      intro U hU
      by_contra hc
      exact hno ⟨U, hU, by tauto⟩
    let G : Finset (Finset ℕ) := H.filter fun U => signed D U d ≠ 0 ∧ signed D U m ≠ 0
    have hsub : G ⊆ {E} := by
      intro U hUG
      obtain ⟨hUH, hdU, hmU⟩ := Finset.mem_filter.mp hUG
      rw [Finset.mem_singleton]
      by_contra hne
      rcases hno' U (Finset.mem_erase.mpr ⟨hne, hUH⟩) with h0 | h0
      · exact hdU h0
      · exact hmU h0
    have hle : G.card ≤ 1 := by
      calc G.card ≤ ({E} : Finset (Finset ℕ)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton E
    change 2 ≤ G.card at h2
    omega

/-- Robustness is monotone under adding more cuts. -/
theorem robust_mono (D : Finset ℕ) {H K : Finset (Finset ℕ)} (hHK : H ⊆ K)
    (hH : robust D H) (hne : H.Nonempty) : robust D K := by
  intro E hEK
  rw [recovers_iff_criterion]
  have hH' := (robust_iff_erasure_criterion D H).mp hH
  intro d m hd hm hm3 hsupp
  by_cases hEH : E ∈ H
  · obtain ⟨U, hU, h1, h2⟩ := hH' E hEH d m hd hm hm3 hsupp
    have hU' : U ∈ K.erase E :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hU).1, hHK (Finset.mem_erase.mp hU).2⟩
    exact ⟨U, hU', h1, h2⟩
  · obtain ⟨E0, hE0⟩ := hne
    obtain ⟨U, hU, h1, h2⟩ := hH' E0 hE0 d m hd hm hm3 hsupp
    have hUH : U ∈ H := Finset.mem_of_mem_erase hU
    have hU' : U ∈ K.erase E :=
      Finset.mem_erase.mpr ⟨fun hUE => hEH (hUE ▸ hUH), hHK hUH⟩
    exact ⟨U, hU', h1, h2⟩

end JrAttempt
