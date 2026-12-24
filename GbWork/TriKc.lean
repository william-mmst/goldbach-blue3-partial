import Mathlib

/-!
# `kc` batch (`triangle-log-saving`): verified gap-parity reduction

This file does **not** prove any of the open targets
`Conjectures.TriangleLogSaving.Kc01`, `Kc02`, `Kc03`, `Kc05`.
It records a self-contained algebraic reduction which is valid for every
scheme whose rows are encodable under a two-bit (doubly-even) label.

The two parity checks of `RG02` assign to each point a label in `(ZMod 2)^2`
such that a set is encodable (up to complement) exactly when the sum of the
labels of its points vanishes.  The complement is harmless because the sum
of all labels is zero.

For such a labelling, the gap of a parent is the parent row minus the union
of its children.  Its label sum is therefore zero as well.  Consequences:

* a singleton gap `{a}` has `label a = 0` (a zero-label point);
* a double gap `{x,y}` has `label x = label y` (both zero, or two points of
  the same nonzero label class).

These are the only facts about gaps used at the start of the cluster
argument for the `kc` batch.  This file proves them without any concrete
computation on the prime matrix.
-/

namespace TriKc
open Finset

/-- Two-bit labels. -/
abbrev Label := ZMod 2 × ZMod 2

/-- Sum of labels over a finite set of points. -/
def rowSum (f : ℕ → Label) (U : Finset ℕ) : Label :=
  ∑ x ∈ U, f x

lemma rowSum_empty (f : ℕ → Label) : rowSum f ∅ = 0 := by
  simp [rowSum]

lemma rowSum_singleton (f : ℕ → Label) (a : ℕ) : rowSum f {a} = f a := by
  simp [rowSum]

lemma rowSum_pair (f : ℕ → Label) {x y : ℕ} (hxy : x ≠ y) :
    rowSum f {x, y} = f x + f y := by
  simp [rowSum, sum_pair hxy]

/-- In `(ZMod 2)^2` every element is its own negative. -/
lemma neg_eq_self (a : Label) : -a = a := by
  rcases a with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;> decide

/-- Gap parity: if a parent row and all its children have label sum zero,
then the gap (the parent row minus the union of the children) has label sum
zero.  Only disjointness of same-parent children and containment in the
parent row are used. -/
lemma rowSum_gap_eq_zero
    (f : ℕ → Label) (r : ℕ → Finset ℕ) (kids : Finset ℕ) (p : ℕ)
    (hsub : ∀ i ∈ kids, r i ⊆ r p)
    (hdisj : (kids : Set ℕ).PairwiseDisjoint r)
    (hrow : rowSum f (r p) = 0)
    (hkid : ∀ i ∈ kids, rowSum f (r i) = 0) :
    rowSum f (r p \ kids.biUnion r) = 0 := by
  have hU : kids.biUnion r ⊆ r p := biUnion_subset.2 hsub
  have hsplit := sum_sdiff_eq_sub (f := f) hU
  have hunion : ∑ x ∈ kids.biUnion r, f x = ∑ i ∈ kids, rowSum f (r i) := by
    unfold rowSum
    exact sum_biUnion hdisj
  have hk : ∑ i ∈ kids, rowSum f (r i) = 0 :=
    sum_eq_zero (fun i hi => hkid i hi)
  unfold rowSum at hrow ⊢
  rw [hsplit, hunion, hrow, hk, sub_zero]

/-- A singleton gap consists of a zero-label point. -/
lemma gap_singleton_label_eq_zero
    (f : ℕ → Label) (r : ℕ → Finset ℕ) (kids : Finset ℕ) (p a : ℕ)
    (hsub : ∀ i ∈ kids, r i ⊆ r p)
    (hdisj : (kids : Set ℕ).PairwiseDisjoint r)
    (hrow : rowSum f (r p) = 0)
    (hkid : ∀ i ∈ kids, rowSum f (r i) = 0)
    (hgap : r p \ kids.biUnion r = {a}) :
    f a = 0 := by
  have h := rowSum_gap_eq_zero f r kids p hsub hdisj hrow hkid
  rw [hgap, rowSum_singleton] at h
  exact h

/-- The two points of a double gap have equal labels. -/
lemma gap_pair_labels_eq
    (f : ℕ → Label) (r : ℕ → Finset ℕ) (kids : Finset ℕ) (p x y : ℕ)
    (hsub : ∀ i ∈ kids, r i ⊆ r p)
    (hdisj : (kids : Set ℕ).PairwiseDisjoint r)
    (hrow : rowSum f (r p) = 0)
    (hkid : ∀ i ∈ kids, rowSum f (r i) = 0)
    (hxy : x ≠ y)
    (hgap : r p \ kids.biUnion r = {x, y}) :
    f x = f y := by
  have h := rowSum_gap_eq_zero f r kids p hsub hdisj hrow hkid
  rw [hgap, rowSum_pair f hxy] at h
  have h' : f x = -f y := eq_neg_of_add_eq_zero_left h
  rw [neg_eq_self] at h'
  exact h'

/-- Every point of a two-bit label has order two. -/
lemma add_self_eq_zero (a : Label) : a + a = 0 := by
  have h := neg_eq_self a
  nth_rewrite 1 [← h]
  exact neg_add_cancel a

end TriKc
