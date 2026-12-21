import Mathlib

/-!
# Weighted chi-square identities for `FB02`

`FB02` controls the weighted quadratic deviation

  `sum_p (h_p - A * w_p)^2 / w_p`,   `w_p = v_p / sum_j v_j`.

This file proves the exact algebraic identities behind it: positivity, the
expansion into a weighted second moment minus terms, and the decomposition
into weighted variance plus the square of the total-mass defect.  The
arithmetic estimates on `h_p` and `A` are not asserted here.
-/

open scoped BigOperators

namespace Fb02

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Weighted quadratic deviation from the target `A`. -/
def chi2 (w h : ι → ℝ) (A : ℝ) : ℝ :=
  ∑ i, (h i - A * w i)^2 / w i

lemma chi2_nonneg (w h : ι → ℝ) (A : ℝ) (hw0 : ∀ i, 0 ≤ w i) :
    0 ≤ chi2 w h A := by
  unfold chi2
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw0 i)

lemma chi2_expand (w h : ι → ℝ) (A : ℝ)
    (hw0 : ∀ i, w i ≠ 0) (hw : ∑ i, w i = 1) :
    chi2 w h A =
      (∑ i, h i^2 / w i) - 2 * A * (∑ i, h i) + A^2 := by
  unfold chi2
  have hterm : ∀ i, (h i - A * w i)^2 / w i =
      h i^2 / w i - 2 * A * h i + A^2 * w i := by
    intro i
    field_simp [hw0 i]
    ring
  calc
    ∑ i, (h i - A * w i)^2 / w i
        = ∑ i, (h i^2 / w i - 2 * A * h i + A^2 * w i) := by
          exact Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i, h i^2 / w i) - 2 * A * (∑ i, h i) + A^2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hw]
          ring

/-- Total mass `S = sum h`. -/
def totalMass (h : ι → ℝ) : ℝ := ∑ i, h i

/-- Weighted variance decomposition: the quadratic deviation from `A` equals
the weighted variance around the actual mass `S` plus the square `(S - A)^2`. -/
lemma chi2_decomp (w h : ι → ℝ) (A : ℝ)
    (hw0 : ∀ i, w i ≠ 0) (hw : ∑ i, w i = 1) :
    chi2 w h A =
      chi2 w h (totalMass h) + (totalMass h - A)^2 := by
  have h1 := chi2_expand w h A hw0 hw
  have h2 := chi2_expand (w := w) (h := h) (A := totalMass h) hw0 hw
  unfold totalMass at h2 ⊢
  rw [h1, h2]
  ring

/-- When the total mass equals `A`, `chi2` is simply the weighted second
moment minus `A^2`. -/
lemma chi2_eq_second_moment_sub_sq (w h : ι → ℝ) (A : ℝ)
    (hw0 : ∀ i, w i ≠ 0) (hw : ∑ i, w i = 1)
    (hS : ∑ i, h i = A) :
    chi2 w h A = (∑ i, h i^2 / w i) - A^2 := by
  rw [chi2_expand w h A hw0 hw, hS]
  ring

/-- Finset form with the exact `FB02` weights `w_p = v_p / sum_j v_j`. -/
lemma fb02_weights {J : Finset ℕ} (hJ : J.Nonempty) (v : ℕ → ℝ)
    (hv : ∀ p ∈ J, 0 < v p) :
    (∀ p ∈ J, 0 < v p / (∑ j ∈ J, v j)) ∧
      (∑ p ∈ J, v p / (∑ j ∈ J, v j) = 1) := by
  have hW : 0 < ∑ j ∈ J, v j := Finset.sum_pos' (fun j hj => le_of_lt (hv j hj))
    (by obtain ⟨j, hj⟩ := hJ; exact ⟨j, hj, hv j hj⟩)
  constructor
  · intro p hp
    exact div_pos (hv p hp) hW
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt hW)

/-- `FB02`-shaped identity on a finset `J`, with no analytic assumption other
than nonemptiness, positivity of `v`, and the total-mass matching. -/
lemma fb02_chi2_identity {J : Finset ℕ} (hJ : J.Nonempty) (v : ℕ → ℝ)
    (hv : ∀ p ∈ J, 0 < v p) (h : ℕ → ℝ) (A : ℝ)
    (hS : ∑ p ∈ J, h p = A) :
    let W := ∑ j ∈ J, v j
    ∑ p ∈ J, (h p - A * (v p / W))^2 / (v p / W) =
      (∑ p ∈ J, h p^2 / (v p / W)) - A^2 := by
  intro W
  have hW : 0 < W := Finset.sum_pos' (fun j hj => le_of_lt (hv j hj))
    (by obtain ⟨j, hj⟩ := hJ; exact ⟨j, hj, hv j hj⟩)
  -- Work over the subtype `{p // p ∈ J}`, where positivity is available.
  let w : {p // p ∈ J} → ℝ := fun p => v p.1 / W
  let hh : {p // p ∈ J} → ℝ := fun p => h p.1
  have hwpos : ∀ i : {p // p ∈ J}, 0 < w i := fun i => div_pos (hv i.1 i.2) hW
  have hwne : ∀ i : {p // p ∈ J}, w i ≠ 0 := fun i => ne_of_gt (hwpos i)
  have hwsum : ∑ i : {p // p ∈ J}, w i = 1 := by
    have : ∑ i : {p // p ∈ J}, w i = ∑ p ∈ J, v p / W := by
      simpa [w] using (Finset.sum_attach (s := J) (f := fun p => v p / W))
    rw [this, ← Finset.sum_div]
    exact div_self (ne_of_gt hW)
  have hSsub : ∑ i : {p // p ∈ J}, hh i = A := by
    have : ∑ i : {p // p ∈ J}, hh i = ∑ p ∈ J, h p := by
      simpa [hh] using (Finset.sum_attach (s := J) (f := h))
    rw [this, hS]
  have key := chi2_eq_second_moment_sub_sq w hh A hwne hwsum hSsub
  have hL : (∑ i : {p // p ∈ J}, (hh i - A * w i)^2 / w i) =
      ∑ p ∈ J, (h p - A * (v p / W))^2 / (v p / W) := by
    simpa [w, hh] using (Finset.sum_attach (s := J)
      (f := fun p => (h p - A * (v p / W))^2 / (v p / W)))
  have hR : (∑ i : {p // p ∈ J}, hh i^2 / w i) =
      ∑ p ∈ J, h p^2 / (v p / W) := by
    simpa [w, hh] using (Finset.sum_attach (s := J)
      (f := fun p => h p^2 / (v p / W)))
  rw [← hL, ← hR]
  exact key

end

end Fb02
