import Mathlib

/-!
# Tight-corner complementary slackness for bounded-degree edge sets

This file proves a finite, elementary form of complementary slackness for maximum
degree-bounded subgraphs of a bipartite graph whose edges are identified with cells
`(r, c) : ℕ × ℕ`.

Fix capacities `k`, a prefix corner `(a, b)`, an ambient edge set `E`, and `F ⊆ E`
with all row and column degrees at most `k`.  If `F` attains the cut upper bound

`|F| = k * (a + b) + |{e ∈ E : a ≤ e.1 ∧ b ≤ e.2}|`,

then:

* every southeast edge of `E` (`a ≤ e.1` and `b ≤ e.2`) belongs to `F`;
* no northwest edge (`e.1 < a` and `e.2 < b`) belongs to `F`.

For a Ferrers diagram, every optimal `k`-matching `F` which is tight at a prefix corner
satisfies both conclusions.  This is the forced-edge/forbidden-edge mechanism used to
test whether optimal `k`-matchings for different `k` can form a nested chain.
-/

namespace YoungRef

open Finset

/-- A finite edge set has row degrees at most `k`. -/
def RowDegLe (k : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ r : ℕ, (F.filter (fun e => e.1 = r)).card ≤ k

/-- A finite edge set has column degrees at most `k`. -/
def ColDegLe (k : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ c : ℕ, (F.filter (fun e => e.2 = c)).card ≤ k

/-- The cells of `F` lying in rows `< a` number at most `k * a`. -/
lemma card_filter_fst_lt_le (F : Finset (ℕ × ℕ)) {k a : ℕ}
    (h : RowDegLe k F) :
    (F.filter (fun e => e.1 < a)).card ≤ k * a := by
  induction a with
  | zero =>
      simp
  | succ a ih =>
      have hsplit : F.filter (fun e => e.1 < a + 1) =
          (F.filter (fun e => e.1 < a)) ∪ (F.filter (fun e => e.1 = a)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases he : e ∈ F
        · simp [he]
          omega
        · simp [he]
      have hdisj : Disjoint (F.filter (fun e => e.1 < a))
          (F.filter (fun e => e.1 = a)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_filter] at hx hy
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      calc
        (F.filter (fun e => e.1 < a)).card + (F.filter (fun e => e.1 = a)).card
            ≤ k * a + k := add_le_add ih (h a)
        _ = k * (a + 1) := by ring

/-- The cells of `F` lying in columns `< b` number at most `k * b`. -/
lemma card_filter_snd_lt_le (F : Finset (ℕ × ℕ)) {k b : ℕ}
    (h : ColDegLe k F) :
    (F.filter (fun e => e.2 < b)).card ≤ k * b := by
  induction b with
  | zero =>
      simp
  | succ b ih =>
      have hsplit : F.filter (fun e => e.2 < b + 1) =
          (F.filter (fun e => e.2 < b)) ∪ (F.filter (fun e => e.2 = b)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases he : e ∈ F
        · simp [he]
          omega
        · simp [he]
      have hdisj : Disjoint (F.filter (fun e => e.2 < b))
          (F.filter (fun e => e.2 = b)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_filter] at hx hy
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      calc
        (F.filter (fun e => e.2 < b)).card + (F.filter (fun e => e.2 = b)).card
            ≤ k * b + k := add_le_add ih (h b)
        _ = k * (b + 1) := by ring

/-- Tight-corner complementary slackness: a degree-`≤ k` edge set attaining the
prefix-cut bound at `(a,b)` contains every southeast edge of the ambient set and
contains no northwest edge. -/
theorem tight_corner_forces (E F : Finset (ℕ × ℕ)) (k a b : ℕ)
    (hFE : F ⊆ E) (hrow : RowDegLe k F) (hcol : ColDegLe k F)
    (heq : F.card = k * (a + b) +
      (E.filter (fun e => a ≤ e.1 ∧ b ≤ e.2)).card) :
    (∀ e ∈ E, a ≤ e.1 → b ≤ e.2 → e ∈ F) ∧
    (∀ e ∈ F, e.1 < a → e.2 < b → False) := by
  classical
  let B := F.filter (fun e => a ≤ e.1 ∧ b ≤ e.2)
  let A := F.filter (fun e => ¬ (a ≤ e.1 ∧ b ≤ e.2))
  let R := F.filter (fun e => e.1 < a)
  let C := F.filter (fun e => e.2 < b)
  let NW := F.filter (fun e => e.1 < a ∧ e.2 < b)
  let SE := E.filter (fun e => a ≤ e.1 ∧ b ≤ e.2)
  have hFB : B ⊆ SE := by
    intro e he
    simp only [B, SE, Finset.mem_filter] at he ⊢
    exact ⟨hFE he.1, he.2⟩
  have hBcard : B.card ≤ SE.card := Finset.card_le_card hFB
  have hRcard : R.card ≤ k * a := card_filter_fst_lt_le F hrow
  have hCcard : C.card ≤ k * b := card_filter_snd_lt_le F hcol
  have hAeq : A = R ∪ C := by
    ext e
    simp only [A, R, C, Finset.mem_filter, Finset.mem_union]
    by_cases he : e ∈ F
    · simp [he]
      omega
    · simp [he]
  have hNW_eq : R ∩ C = NW := by
    ext e
    simp only [NW, R, C, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hsum : A.card + NW.card = R.card + C.card := by
    rw [hAeq, ← hNW_eq, Finset.card_union_add_card_inter]
  have hsplit : F.card = B.card + A.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := F)
      (p := fun e => a ≤ e.1 ∧ b ≤ e.2)]
  have hle : F.card + NW.card ≤ F.card := by
    calc
      F.card + NW.card = B.card + (A.card + NW.card) := by rw [hsplit]; omega
      _ = B.card + (R.card + C.card) := by rw [hsum]
      _ ≤ SE.card + (k * a + k * b) := by
        gcongr
      _ = F.card := by
        rw [heq]
        ring
  have hNWcard : NW.card = 0 := by omega
  have hNWempty : NW = ∅ := Finset.card_eq_zero.mp hNWcard
  have hAcard : A.card = R.card + C.card := by
    omega
  have hA_le : A.card ≤ k * a + k * b := by
    rw [hAcard]
    exact add_le_add hRcard hCcard
  have hBge : SE.card ≤ B.card := by
    have h1 : F.card = B.card + A.card := hsplit
    have h2 : F.card = SE.card + (k * a + k * b) := by
      rw [heq]
      ring
    omega
  have hBcard_eq : B.card = SE.card := le_antisymm hBcard hBge
  have hB_eq : B = SE := Finset.eq_of_subset_of_card_le hFB (le_of_eq hBcard_eq.symm)
  constructor
  · intro e he ha hb
    have : e ∈ SE := by simp only [SE, Finset.mem_filter]; exact ⟨he, ha, hb⟩
    have hmem : e ∈ B := by rwa [hB_eq]
    simp only [B, Finset.mem_filter] at hmem
    exact hmem.1
  · intro e he ha hb
    have : e ∈ NW := by simp only [NW, Finset.mem_filter]; exact ⟨he, ha, hb⟩
    rw [hNWempty] at this
    simp at this

end YoungRef
