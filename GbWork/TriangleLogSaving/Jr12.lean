import Mathlib

/-!
# `jr12` attempt: a rigorous necessary condition

This file does **not** prove the open target `Conjectures.TriangleLogSaving.Jr12`.
It records a verified necessary condition for any robust family of cuts, which
is the only part of the `jr12`/`jr15` attempt that was formalised.

Main result: `robust_orthogonal_eq_zero`.  If `H` is robust on `D` and
`|D| ≥ 3`, then for every erased row `E ∈ H` there is no nonzero real vector
`d` on `D` which is orthogonal to all surviving sign rows.  Equivalently, the
surviving sign rows span `ℝ^D`.  The proof perturbs the strictly positive
signal `1` by a sufficiently small multiple of `d`: the readings (squares of
signed sums) stay unchanged on every surviving row, contradicting recovery.

`jr12` quantifies over `D = range n` with `n ≥ 80`, so the cardinality
hypothesis is harmless there.  For `jr15` the same argument applies literally.
Neither the parity constraint nor the exact count `n + 4` is used, so this is
only a necessary condition and is far from a proof of either target.
-/

namespace Jr12Attempt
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

/-- The reading `R_U(z) = (s_U · z)^2` from the platform statement. -/
def sq (D U : Finset ℕ) (z : ℕ → ℝ) : ℝ := signed D U z ^ 2

/-- Admissible signal: nonnegative on `D`, positive at at least three points. -/
def good (D : Finset ℕ) (z : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ z x) ∧ 3 ≤ (D.filter fun x => 0 < z x).card

/-- One-erasure robustness, verbatim from the `jr12`/`jr15` statement. -/
def robust (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i

/-- Any `d` orthogonal to all rows surviving an erasure must vanish on `D`. -/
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

end Jr12Attempt
