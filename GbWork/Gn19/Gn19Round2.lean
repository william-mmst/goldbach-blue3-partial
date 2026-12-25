import Mathlib

/-!
# Square-ordinal primes: corrected asymptotic density (Round 2)

Let `A = {p_{j^2} : j >= 1}` and let `A(N) = #(A ∩ [1,N])`.
Round 1 proved the exact finite count

  `A(N) = Nat.sqrt (Nat.primeCounting N)`.

Here we derive its unconditional asymptotic from the prime number theorem:

  `A(N) ~ sqrt (N / log N)`.

Equivalently, since `pi(N) ~ N / log N` and
`sqrt (N / log N) / (N / log N) = sqrt (log N / N) -> 0`, we have
`A(N) / pi(N) ~ sqrt (log N / N)`, not `1 / sqrt (log N)`.
Thus `A` has zero relative density in the primes, with saving `N^{-1/2+o(1)}`.

This is only an asymptotic for the counting function of the candidate set.
It neither asserts nor advances the representation conjecture
`L-goldbach-gn19-square-ordinal`.
-/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace Gn19Round2

/-- The natural square root and the real square root of a natural number are
asymptotically equivalent. -/
theorem natSqrt_isEquivalent :
    (fun m : ℕ => (Nat.sqrt m : ℝ)) ~[atTop]
      (fun m : ℕ => Real.sqrt (m : ℝ)) := by
  have hden : ∀ᶠ m : ℕ in atTop, Real.sqrt (m : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ))).ne'
  rw [isEquivalent_iff_tendsto_one hden]
  have hsqrt_atTop : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun m : ℕ => 1 - 1 / Real.sqrt (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsqrt_atTop.inv_tendsto_atTop
  have hupper : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
    have hlt : Real.sqrt (m : ℝ) - 1 < (Nat.sqrt m : ℝ) := by
      have h := Real.real_sqrt_lt_nat_sqrt_succ (a := m)
      linarith
    have hdiv := div_le_div_of_nonneg_right hlt.le hs.le
    have hrewrite : 1 - 1 / Real.sqrt (m : ℝ) =
        (Real.sqrt (m : ℝ) - 1) / Real.sqrt (m : ℝ) := by
      field_simp [hs.ne']
    rw [hrewrite]
    exact hdiv
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
    exact (div_le_one hs).mpr Real.nat_sqrt_le_real_sqrt

/-- The prime number theorem, stated for the natural-number counting function. -/
theorem primeCounting_isEquivalent_nat :
    (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) := by
  have h := Nat.isEquivalent_primeCounting.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Nat.floor_natCast] using h

/-- Corrected sparsity: the number of square-ordinal primes at most `N` is
asymptotic to `sqrt (N / log N)`. -/
theorem squareIndexCount_isEquivalent :
    (fun N : ℕ => (Nat.sqrt (Nat.primeCounting N) : ℝ)) ~[atTop]
      (fun N : ℕ => Real.sqrt ((N : ℝ) / Real.log (N : ℝ))) := by
  have hnat : (fun N : ℕ => (Nat.sqrt (Nat.primeCounting N) : ℝ)) ~[atTop]
      (fun N : ℕ => Real.sqrt (Nat.primeCounting N : ℝ)) :=
    natSqrt_isEquivalent.comp_tendsto Nat.tendsto_primeCounting
  have hnonneg : 0 ≤ (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · by_cases h1 : N = 1
      · subst N
        norm_num
      · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
        positivity
  have hreal : (fun N : ℕ => Real.sqrt (Nat.primeCounting N : ℝ)) ~[atTop]
      (fun N : ℕ => Real.sqrt ((N : ℝ) / Real.log (N : ℝ))) := by
    have hr := primeCounting_isEquivalent_nat.rpow hnonneg (r := (1 / 2 : ℝ))
    have hr' : (fun N : ℕ => (Nat.primeCounting N : ℝ) ^ (1 / 2 : ℝ)) ~[atTop]
        (fun N : ℕ => ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := hr
    simpa [Real.sqrt_eq_rpow] using hr'
  exact hnat.trans hreal

end Gn19Round2

end
