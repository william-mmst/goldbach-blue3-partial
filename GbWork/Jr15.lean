import Mathlib

/-!
# `jr15` attempt: verified partial facts (target NOT proved)

This file does **not** prove the open target `Conjectures.TriangleLogSaving.Jr15`.
It contains two rigorously checked observations from the attempt:

1. `robust_orthogonal_eq_zero`: the same general necessary condition as in
   `GbWork/Jr12.lean` (surviving sign rows of a robust family span `ℝ^D`).
   This applies to any family satisfying the `jr15` block-parity constraints,
   but does not contradict them.

2. `star_not_injective`: an explicit rational counterexample showing that the
   most naive local block scheme cannot work.  On one six-point block, the five
   star pair cuts `{0,j}` (`j=1..5`) all have even intersection with the block.
   The two strictly positive signals
   `w = (1,1,1,1,1,1)` and `v = (3/2,5/2,1/2,1/2,1/2,1/2)` have the same
   total mass `6` and give the same squared readings `4` on all five cuts,
   yet `w ≠ v`.  Thus even knowing the block total does not make five such
   local rows injective on nonnegative signals.  This is an obstruction for a
   particular product construction, not for the target statement.
-/

namespace Jr15Attempt
open Finset

/-- Signed linear reading of `z` on the cut `U`. -/
def signed (D U : Finset ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -z x else z x

lemma signed_add (D U : Finset ℕ) (a b : ℕ → ℝ) :
    signed D U (fun x => a x + b x) = signed D U a + signed D U b := by
  unfold signed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma signed_const_mul (D U : Finset ℕ) (c : ℝ) (a : ℕ → ℝ) :
    signed D U (fun x => c * a x) = c * signed D U a := by
  unfold signed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- The reading `R_U(z) = (s_U · z)^2`. -/
def sq (D U : Finset ℕ) (z : ℕ → ℝ) : ℝ := signed D U z ^ 2

/-- Admissible signal: nonnegative on `D`, positive at at least three points. -/
def good (D : Finset ℕ) (z : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ z x) ∧ 3 ≤ (D.filter fun x => 0 < z x).card

/-- One-erasure robustness, verbatim from the `jr15` statement. -/
def robust (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i

/-- General necessary condition for any robust family (used for both targets). -/
theorem robust_orthogonal_eq_zero {D : Finset ℕ} {H : Finset (Finset ℕ)}
    (hrob : robust D H) (hcard : 3 ≤ D.card) {E : Finset ℕ} (hE : E ∈ H)
    {d : ℕ → ℝ} (h0 : ∀ U ∈ H.erase E, signed D U d = 0) :
    ∀ x ∈ D, d x = 0 := by
  classical
  set S : ℝ := ∑ x ∈ D, |d x| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun x _ => abs_nonneg (d x))
  let ε : ℝ := 1 / (2 * (S + 1))
  have hSp : 0 < S + 1 := by linarith
  have hε : 0 < ε := by positivity
  have hmem : ∀ x ∈ D, |d x| ≤ S := by
    intro x hx
    rw [hSdef]
    exact Finset.single_le_sum (fun y _ => abs_nonneg (d y)) hx
  have hlt : ∀ x ∈ D, |ε * d x| < 1 / 2 := by
    intro x hx
    rw [abs_mul, abs_of_pos hε]
    have hxle : |d x| ≤ S := hmem x hx
    have hden : 0 < S + 1 := hSp
    calc ε * |d x| ≤ ε * S := by gcongr
      _ < ε * (S + 1) := by gcongr; linarith
      _ = 1 / 2 := by
        simp only [ε]
        field_simp
  let w : ℕ → ℝ := fun _ => 1
  let v : ℕ → ℝ := fun x => 1 + ε * d x
  have hw : good D w := by
    refine ⟨fun x _ => by norm_num [w], ?_⟩
    have hfil : (D.filter fun x => 0 < w x) = D := by
      apply Finset.filter_true_of_mem
      intro x _; norm_num [w]
    rw [hfil]
    exact hcard
  have hv : good D v := by
    refine ⟨fun x hx => ?_, ?_⟩
    · have := (abs_lt.mp (hlt x hx)).1
      simp only [v]
      linarith
    · have hfil : (D.filter fun x => 0 < v x) = D := by
        apply Finset.filter_true_of_mem
        intro x hx
        have := (abs_lt.mp (hlt x hx)).1
        simp only [v]
        linarith
      rw [hfil]
      exact hcard
  have heq : ∀ U ∈ H.erase E, sq D U w = sq D U v := by
    intro U hU
    have hz : signed D U d = 0 := h0 U hU
    have hlin : signed D U v = signed D U w := by
      have h1 : v = fun x => w x + ε * d x := by
        funext x; rfl
      rw [h1, signed_add, signed_const_mul, hz]
      ring
    unfold sq
    rw [hlin]
  intro x hx
  have hxv := hrob E hE w v hw hv heq x hx
  simp only [w, v] at hxv
  have hzero : ε * d x = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hε.ne'

/-- The six points of one `jr15` block. -/
def D6 : Finset ℕ := Finset.range 6

/-- First signal: all ones. -/
def wt1 : ℕ → ℝ := fun _ => 1

/-- Second signal: same total mass `6`, different pointwise. -/
noncomputable def wt2 : ℕ → ℝ := fun x =>
  if x = 0 then 3 / 2 else if x = 1 then 5 / 2 else 1 / 2

lemma good_wt1 : good D6 wt1 := by
  refine ⟨?_, ?_⟩
  · intro x _; norm_num [wt1]
  · have hfil : (D6.filter fun x => 0 < wt1 x) = D6 := by
      apply Finset.filter_true_of_mem
      intro x _; norm_num [wt1]
    rw [hfil]
    norm_num [D6]

lemma good_wt2 : good D6 wt2 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x < 6 := Finset.mem_range.mp hx
    by_cases h0 : x = 0
    · subst x; norm_num [wt2]
    · by_cases h1 : x = 1
      · subst x; norm_num [wt2]
      · have : wt2 x = 1 / 2 := by simp [wt2, h0, h1]
        rw [this]; norm_num
  · have hfil : (D6.filter fun x => 0 < wt2 x) = D6 := by
      apply Finset.filter_true_of_mem
      intro x hx
      have hx' : x < 6 := Finset.mem_range.mp hx
      by_cases h0 : x = 0
      · subst x; norm_num [wt2]
      · by_cases h1 : x = 1
        · subst x; norm_num [wt2]
        · have : wt2 x = 1 / 2 := by simp [wt2, h0, h1]
          rw [this]; norm_num
    rw [hfil]
    norm_num [D6]

lemma total_wt1 : ∑ x ∈ D6, wt1 x = 6 := by norm_num [D6, wt1]

lemma total_wt2 : ∑ x ∈ D6, wt2 x = 6 := by
  simp only [D6, wt2, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma star_readings :
    ∀ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      sq D6 {0, j} wt1 = sq D6 {0, j} wt2 := by
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [sq, signed, D6, wt1, wt2, Finset.sum_range_succ]

lemma star_witness_ne : ∃ x ∈ D6, wt1 x ≠ wt2 x := by
  refine ⟨0, ?_, ?_⟩
  · norm_num [D6]
  · norm_num [wt1, wt2]

/-- Packaged obstruction: same total, same five star readings, different signals. -/
theorem star_not_injective :
    good D6 wt1 ∧ good D6 wt2 ∧
    (∑ x ∈ D6, wt1 x = ∑ x ∈ D6, wt2 x) ∧
    (∀ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      sq D6 {0, j} wt1 = sq D6 {0, j} wt2) ∧
    ∃ x ∈ D6, wt1 x ≠ wt2 x :=
  ⟨good_wt1, good_wt2, by rw [total_wt1, total_wt2], star_readings, star_witness_ne⟩

end Jr15Attempt
