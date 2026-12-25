import Mathlib

/-!
Abstract bookkeeping for the three Goldbach ATG targets.

Only the scalar inequalities and finite-sum accounting are checked here.
The analytic predicates `cutArc`, `flat` are arbitrary functions; the two
hypotheses are exactly the statements proved elsewhere / requested by the tasks.
-/

open Filter Finset
open scoped Topology

namespace AtgScout

/-- Target A (`flat ≥ -N/10`) together with the verified restoration estimate
`|cutArc N - flat N| ≤ N/40` implies target B (`cutArc N ≥ -N/8`). -/
lemma flat_tenth_to_weighted_eighth
    (cutArc flat : ℕ → ℝ)
    (hrest : ∀ᶠ n : ℕ in atTop, Even n → |cutArc n - flat n| ≤ (n : ℝ) / 40)
    (hA : ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(1 / 10 : ℝ) * n ≤ flat n) :
    ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(1 / 8 : ℝ) * n ≤ cutArc n := by
  obtain ⟨nA, hA0, hA⟩ := hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrest
  refine ⟨max nA N, le_max_of_le_left hA0, ?_⟩
  intro n hn he
  have hnA : n ≥ nA := (le_max_left _ _).trans hn
  have hnN : n ≥ N := (le_max_right _ _).trans hn
  have h1 := hA n hnA he
  have h2 := (abs_le.mp (hN n hnN he)).1
  linarith

/-- The loss used in target C. -/
noncomputable def lossOf (cutArc : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (0 : ℝ) (-(cutArc m) / (m : ℝ))

/-- Target C's two asserted estimates imply target B.
The proof is the contradiction indicated in the brief: a spike `> 1/8`
propagates to `≥ sqrt N / 4` indices of size `≥ 1/16`, whose squared losses
already sum to at least `sqrt N / 1024`. -/
lemma local_budget_to_weighted_eighth
    (cutArc : ℕ → ℝ)
    (hlocal : ∀ᶠ n : ℕ in atTop, Even n →
      ((∑ j ∈ Finset.range (Nat.sqrt n), (lossOf cutArc (n + 2 * j)) ^ 2) <
          (Nat.sqrt n : ℝ) / 1024) ∧
        ((1 / 8 : ℝ) < lossOf cutArc n →
          (Nat.sqrt n : ℝ) ≤
            4 * (((Finset.range (Nat.sqrt n)).filter
              (fun j => (1 / 16 : ℝ) ≤ lossOf cutArc (n + 2 * j))).card : ℝ))) :
    ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(1 / 8 : ℝ) * n ≤ cutArc n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlocal
  refine ⟨max 40003 N, le_max_left _ _, ?_⟩
  intro n hn he
  have hnN : n ≥ N := (le_max_right _ _).trans hn
  have hspec := hN n hnN he
  obtain ⟨hsum, hprop⟩ := hspec
  set win := Finset.range (Nat.sqrt n) with hwin
  set S := win.filter (fun j => (1 / 16 : ℝ) ≤ lossOf cutArc (n + 2 * j)) with hS
  by_contra hnot
  have hlt : cutArc n < -(1 / 8 : ℝ) * n := lt_of_not_ge hnot
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hratio : (1 / 8 : ℝ) < -(cutArc n) / (n : ℝ) := by
    rw [lt_div_iff₀ hnpos]
    nlinarith
  have hlossn : (1 / 8 : ℝ) < lossOf cutArc n :=
    lt_of_lt_of_le hratio (le_max_right _ _)
  have hcount : (Nat.sqrt n : ℝ) ≤ 4 * (S.card : ℝ) := hprop hlossn
  have hlower : (S.card : ℝ) * (1 / 256 : ℝ) ≤
      ∑ j ∈ S, (lossOf cutArc (n + 2 * j)) ^ 2 := by
    calc
      (S.card : ℝ) * (1 / 256 : ℝ) = ∑ _j ∈ S, (1 / 256 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (lossOf cutArc (n + 2 * j)) ^ 2 := by
        apply sum_le_sum
        intro j hj
        have hj' : (1 / 16 : ℝ) ≤ lossOf cutArc (n + 2 * j) :=
          (mem_filter.mp hj).2
        have hsq : (1 / 16 : ℝ) ^ 2 ≤ (lossOf cutArc (n + 2 * j)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hj' 2
        norm_num at hsq ⊢
        exact hsq
  have hSsum : ∑ j ∈ S, (lossOf cutArc (n + 2 * j)) ^ 2 ≤
      ∑ j ∈ win, (lossOf cutArc (n + 2 * j)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => sq_nonneg _)
  have hcard' : (Nat.sqrt n : ℝ) / 4 ≤ (S.card : ℝ) := by linarith
  have hmul : ((Nat.sqrt n : ℝ) / 4) * (1 / 256 : ℝ) ≤
      (S.card : ℝ) * (1 / 256 : ℝ) :=
    mul_le_mul_of_nonneg_right hcard' (by norm_num)
  have hmain : (Nat.sqrt n : ℝ) / 1024 ≤
      ∑ j ∈ win, (lossOf cutArc (n + 2 * j)) ^ 2 := by
    calc
      (Nat.sqrt n : ℝ) / 1024 = ((Nat.sqrt n : ℝ) / 4) * (1 / 256 : ℝ) := by ring
      _ ≤ (S.card : ℝ) * (1 / 256 : ℝ) := hmul
      _ ≤ ∑ j ∈ S, (lossOf cutArc (n + 2 * j)) ^ 2 := hlower
      _ ≤ ∑ j ∈ win, (lossOf cutArc (n + 2 * j)) ^ 2 := hSsum
  linarith

end AtgScout
