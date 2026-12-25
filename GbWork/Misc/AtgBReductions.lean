import Mathlib

/-!
# ATG B-target reductions (abstract bookkeeping, no analytic assumptions hidden)

These lemmas isolate three facts about the weighted-eighth target
`Ev fun n => -(1/8) * n ≤ cutArc n`.

* `q28_to_weighted_eighth`: the missing Q28 bound `flat ≥ -9N/100`
  together with the verified restoration estimate `|cutArc-flat| ≤ N/40`
  implies the target.
* `weighted_eighth_of_major_upper`: an upper bound `major ≤ N/20` on the
  major-arc contribution together with `arcErr ≥ -3N/40` implies the target.
* `eventual_goldbach_of_weighted_eighth`: B, combined with the already
  verified lower bounds for the model/mixed/residual pieces and the bottom
  interval bound, implies eventual binary Goldbach.  This explains why B is
  a strong analytic assertion rather than a formal consequence of the
  variance estimate.
-/

open Filter Finset
open scoped Topology

namespace AtgB

/-- Q28 (`flat ≥ -9N/100`) plus `AtgRestoreLogs` (`|cutArc-flat| ≤ N/40`)
implies B (`cutArc ≥ -N/8`). -/
lemma q28_to_weighted_eighth
    (cut flat : ℕ → ℝ)
    (hrest : ∀ᶠ n : ℕ in atTop, Even n → |cut n - flat n| ≤ (n : ℝ) / 40)
    (hQ28 : ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(9 / 100 : ℝ) * n ≤ flat n) :
    ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(1 / 8 : ℝ) * n ≤ cut n := by
  obtain ⟨nQ, hQ0, hQ⟩ := hQ28
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrest
  refine ⟨max nQ N, le_max_of_le_left hQ0, ?_⟩
  intro n hn he
  have hnQ : n ≥ nQ := (le_max_left _ _).trans hn
  have hnN : n ≥ N := (le_max_right _ _).trans hn
  have h1 := hQ n hnQ he
  have h2 := (abs_le.mp (hN n hnN he)).1
  linarith

/-- If the major-arc part is at most `N/20` and the full weighted arc is at
least `-3N/40`, then the minor arc `cut = arc - major` is at least `-N/8`. -/
lemma weighted_eighth_of_major_upper
    (cut major arc : ℕ → ℝ)
    (hsplit : ∀ᶠ n : ℕ in atTop, Even n → arc n = cut n + major n)
    (hmajor : ∀ᶠ n : ℕ in atTop, Even n → major n ≤ (1 / 20 : ℝ) * n)
    (harc : ∀ᶠ n : ℕ in atTop, Even n → -(3 / 40 : ℝ) * n ≤ arc n) :
    ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(1 / 8 : ℝ) * n ≤ cut n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsplit.and (hmajor.and harc))
  refine ⟨max 40003 N, le_max_left _ _, ?_⟩
  intro n hn he
  have hnN : n ≥ N := (le_max_right _ _).trans hn
  obtain ⟨hs, hm, ha⟩ := hN n hnN
  have hs := hs he
  have hm := hm he
  have ha := ha he
  linarith

/-- Abstract accounting behind `AtgWeightedEighth ⇒ eventual binary Goldbach`.
The hypotheses are exactly the shapes of the already verified estimates:
`AtgWheelTail` (`arcMM ≥ 18N/100`), `AtgMixedAbel` (`arcME ≥ -N/200`),
`AtgResidualMajor` (`arcEE - cut ≥ -8N/100`), and the bottom interval bound
`arcPP ≤ -49N/1200` under failure of a prime pair. -/
lemma eventual_goldbach_of_weighted_eighth
    (HasPair : ℕ → Prop)
    (arcPP arcMM arcME arcEE cut : ℕ → ℝ)
    (hsplit : ∀ᶠ n : ℕ in atTop, Even n → arcPP n = arcMM n + 2 * arcME n + arcEE n)
    (hfail : ∀ᶠ n : ℕ in atTop, Even n → ¬ HasPair n → arcPP n ≤ -(49 / 1200 : ℝ) * n)
    (hMM : ∀ᶠ n : ℕ in atTop, Even n → (18 / 100 : ℝ) * n ≤ arcMM n)
    (hME : ∀ᶠ n : ℕ in atTop, Even n → -(1 / 200 : ℝ) * n ≤ arcME n)
    (hRes : ∀ᶠ n : ℕ in atTop, Even n → -(8 / 100 : ℝ) * n ≤ arcEE n - cut n)
    (hB : ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → -(1 / 8 : ℝ) * n ≤ cut n) :
    ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → HasPair n := by
  obtain ⟨nB, hB0, hB⟩ := hB
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsplit.and (hfail.and (hMM.and (hME.and hRes))))
  refine ⟨max nB (max 40003 N), le_max_of_le_left hB0, ?_⟩
  intro n hn he
  have hnB : n ≥ nB := (le_max_left _ _).trans hn
  have hnN : n ≥ N := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have h40003 : 40003 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hB' := hB n hnB he
  obtain ⟨hs, hf, hmm, hme, hres⟩ := hN n hnN
  have hs := hs he
  have hf := hf he
  have hmm := hmm he
  have hme := hme he
  have hres := hres he
  by_contra hno
  have hupper := hf hno
  have hlow : -(7 / 200 : ℝ) * n ≤ arcPP n := by
    rw [hs]
    linarith
  have hstrict : -(49 / 1200 : ℝ) * n < -(7 / 200 : ℝ) * n := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith
  linarith

/-! ### Consequence of the moving-minor variance bound -/

/-- A single violation `a m < -m/8` at an even `m ∈ (n,2n]` contributes more
than `n^2/64` to the square sum.  Hence the variance estimate allows at most
`64 n / log n` violating evens in every dyadic interval. -/
lemma card_bad_le_of_variance
    (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hlog : 0 < Real.log n)
    (hvar : ∑ m ∈ (Ioc n (2 * n)).filter Even, (a m) ^ 2 ≤
      (n : ℝ) ^ 3 / Real.log n) :
    ((((Ioc n (2 * n)).filter Even).filter
        (fun m => a m < -(1 / 8 : ℝ) * (m : ℝ))).card : ℝ) ≤
      64 * (n : ℝ) / Real.log n := by
  classical
  let S : Finset ℕ := (Ioc n (2 * n)).filter Even
  let B : Finset ℕ := S.filter (fun m => a m < -(1 / 8 : ℝ) * (m : ℝ))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase (m : ℕ) (hm : m ∈ B) : ((n : ℝ) ^ 2) / 64 ≤ (a m) ^ 2 := by
    have hmS : m ∈ S := (mem_filter.mp hm).1
    have hp : a m < -(1 / 8 : ℝ) * (m : ℝ) := (mem_filter.mp hm).2
    have hmI : m ∈ Ioc n (2 * n) := (mem_filter.mp hmS).1
    have hnm : (n : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Ioc.mp hmI).1
    have hlt : a m < -(1 / 8 : ℝ) * (n : ℝ) := by nlinarith
    have hge : (n : ℝ) / 8 ≤ -(a m) := by nlinarith
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / 8) hge 2
    have heq : ((n : ℝ) / 8) ^ 2 = ((n : ℝ) ^ 2) / 64 := by ring
    have hsq' : ((n : ℝ) ^ 2) / 64 ≤ (-(a m)) ^ 2 := by
      simpa only [heq] using hsq
    simpa only [neg_sq] using hsq'
  have hsumB : (B.card : ℝ) * (((n : ℝ) ^ 2) / 64) ≤ ∑ m ∈ B, (a m) ^ 2 := by
    calc
      (B.card : ℝ) * (((n : ℝ) ^ 2) / 64) = ∑ _m ∈ B, (((n : ℝ) ^ 2) / 64) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ B, (a m) ^ 2 := by
        exact sum_le_sum (fun m hm => hbase m hm)
  have hsumS : ∑ m ∈ B, (a m) ^ 2 ≤ ∑ m ∈ S, (a m) ^ 2 := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => sq_nonneg _)
  have htotal : (B.card : ℝ) * (((n : ℝ) ^ 2) / 64) ≤ (n : ℝ) ^ 3 / Real.log n :=
    hsumB.trans (hsumS.trans hvar)
  have hpos : (0 : ℝ) < ((n : ℝ) ^ 2) / 64 := by positivity
  have hdiv : (B.card : ℝ) ≤ ((n : ℝ) ^ 3 / Real.log n) / (((n : ℝ) ^ 2) / 64) :=
    (le_div_iff₀ hpos).mpr htotal
  refine hdiv.trans_eq ?_
  field_simp

end AtgB
