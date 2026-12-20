import Mathlib

/-!
# Young diagram partition graphs: the corner bound

For a Young diagram `μ`, two cells are adjacent in the partition graph when they lie
in a common row or a common column.  An independent set is therefore a set of
nonattacking rooks.  This file proves the corner bound (Chow--Tiefenbruck, Lemma 1):
an independent set contains at most `i + j` cells outside the southeast corner
`{x | i ≤ x.1 ∧ j ≤ x.2}`.

The bound is the elementary half of the min-max corner formula for `α_k`, the
maximum size of a union of `k` independent sets in the partition graph.
-/

namespace YoungColor

open Finset

/-- A finite set of cells is nonattacking if no two distinct cells share a row
or a column. -/
def Nonattacking (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1 ≠ b.1) ∧
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.2 ≠ b.2)

/-- The corner bound: an independent set in the partition graph of a Young diagram
has at most `i + j` cells outside the southeast corner `i, j`. -/
theorem corner_bound (μ : YoungDiagram) (i j : ℕ) (S : Finset (ℕ × ℕ))
    (_hS : S ⊆ μ.cells) (h : Nonattacking S) :
    (S.filter (fun x => ¬ (i ≤ x.1 ∧ j ≤ x.2))).card ≤ i + j := by
  classical
  set A := S.filter (fun x => x.1 < i) with hA
  set B := S.filter (fun x => x.2 < j) with hB
  have hsub : S.filter (fun x => ¬ (i ≤ x.1 ∧ j ≤ x.2)) ⊆ A ∪ B := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hlt : x.1 < i ∨ x.2 < j := by omega
    rcases hlt with h1 | h2
    · exact Finset.mem_union_left _ (by simp [hA, hx.1, h1])
    · exact Finset.mem_union_right _ (by simp [hB, hx.1, h2])
  calc
    (S.filter (fun x => ¬ (i ≤ x.1 ∧ j ≤ x.2))).card
        ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ i + j := by
      have hAcard : A.card ≤ i := by
        have hmaps : Set.MapsTo Prod.fst (A : Set (ℕ × ℕ)) (Finset.range i : Set ℕ) := by
          intro x hx
          simp only [Finset.mem_coe, hA, Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact hx.2
        have hinj : (A : Set (ℕ × ℕ)).InjOn Prod.fst := by
          intro a ha b hb hfst
          simp only [Finset.mem_coe, hA, Finset.mem_filter] at ha hb
          by_contra hne
          exact h.1 a ha.1 b hb.1 hne hfst
        have hc := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
        simpa using hc
      have hBcard : B.card ≤ j := by
        have hmaps : Set.MapsTo Prod.snd (B : Set (ℕ × ℕ)) (Finset.range j : Set ℕ) := by
          intro x hx
          simp only [Finset.mem_coe, hB, Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact hx.2
        have hinj : (B : Set (ℕ × ℕ)).InjOn Prod.snd := by
          intro a ha b hb hsnd
          simp only [Finset.mem_coe, hB, Finset.mem_filter] at ha hb
          by_contra hne
          exact h.2 a ha.1 b hb.1 hne hsnd
        have hc := Finset.card_le_card_of_injOn Prod.snd hmaps hinj
        simpa using hc
      omega

end YoungColor
