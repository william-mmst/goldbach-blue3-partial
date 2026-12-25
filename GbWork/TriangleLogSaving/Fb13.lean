import Mathlib

/-!
# Quantile-crossing characterization for `FB13`

For a finite set `S : Finset ℕ` and a prime threshold `p`, the condition that
the number of elements strictly below `p` is `< k` and the number of elements
at most `p` is `≥ k` says exactly that `p` is present in `S` and occupies the
`k`-th position (counting elements of `S` with multiplicity one).

`FB13` uses this with `S` the multiset of smallest prime factors of the
composite rough rows and `k = ⌈r/4⌉`.  This file proves the finite-set
order-statistic equivalence; the distributional input on smallest prime
factors is not asserted here.
-/

open scoped Classical

namespace Fb13

lemma card_filter_le_eq_lt_add_indicator (S : Finset ℕ) (p : ℕ) :
    (S.filter fun x => x ≤ p).card =
      (S.filter fun x => x < p).card + if p ∈ S then 1 else 0 := by
  by_cases hp : p ∈ S
  · have hB : S.filter (fun x => x ≤ p) =
        insert p (S.filter fun x => x < p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hle⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl rfl
      · rintro (hxp | ⟨hx, hlt⟩)
        · exact ⟨hxp.symm ▸ hp, le_of_eq hxp⟩
        · exact ⟨hx, le_of_lt hlt⟩
    have hpmem : p ∉ S.filter (fun x => x < p) := by
      simp
    rw [hB, Finset.card_insert_of_notMem hpmem, if_pos hp]
  · have hB : S.filter (fun x => x ≤ p) = S.filter fun x => x < p := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hle⟩
        refine ⟨hx, lt_of_le_of_ne hle ?_⟩
        intro hxp
        exact hp (hxp ▸ hx)
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, le_of_lt hlt⟩
    rw [hB, if_neg hp]
    omega

/-- The prime `p` is the `k`-th element of `S` iff the strict count is `< k`
and the non-strict count is `≥ k`. -/
lemma crossing_iff (S : Finset ℕ) (p k : ℕ) :
    (S.filter (fun x => x < p)).card < k ∧
        k ≤ (S.filter (fun x => x ≤ p)).card ↔
      p ∈ S ∧ (S.filter (fun x => x < p)).card + 1 = k := by
  have hcard := card_filter_le_eq_lt_add_indicator S p
  constructor
  · rintro ⟨hlt, hge⟩
    by_cases hp : p ∈ S
    · rw [if_pos hp] at hcard
      exact ⟨hp, by omega⟩
    · rw [if_neg hp] at hcard
      omega
  · rintro ⟨hp, heq⟩
    rw [if_pos hp, heq] at hcard
    omega

end Fb13
