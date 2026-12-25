import Mathlib

namespace GbWork

open scoped BigOperators

/--
The local `p`-adic obstruction for an Egyptian-fraction representation of `1`.

If a finite family of positive denominators summing reciprocally to `1` contains
a denominator `n i0` for which the `p`-adic valuation is positive and strictly
larger than the valuation of every other denominator, no such representation
exists.
-/
theorem padic_unique_max
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (hsum : (∑ i, (1 : ℚ) / (n i : ℚ)) = 1)
    (p : ℕ) (hp : p.Prime) (i0 : ι)
    (he : 0 < (n i0).factorization p)
    (hmax : ∀ i, i ≠ i0 → (n i).factorization p < (n i0).factorization p) :
    False := by
  classical
  set e : ℕ := (n i0).factorization p with he_def
  set L : ℕ := Finset.univ.lcm n with hL_def
  have hL_ne : L ≠ 0 := by
    rw [hL_def]
    exact Finset.lcm_ne_zero_iff.mpr (fun i _ => hn i)
  have hLfac : L.factorization p = e := by
    rw [hL_def, Finset.factorization_lcm (fun i _ => hn i) p]
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro i _
      by_cases hi : i = i0
      · subst hi
        rfl
      · exact le_of_lt (hmax i hi)
    · exact Finset.le_sup (s := (Finset.univ : Finset ι))
        (f := fun i => (n i).factorization p) (Finset.mem_univ i0)
  let d : ι → ℕ := fun i => L / n i
  have hdivL : ∀ i, n i ∣ L := by
    intro i
    rw [hL_def]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  have hdpos : ∀ i, 0 < d i := by
    intro i
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL_ne) (hdivL i))
      (Nat.pos_of_ne_zero (hn i))
  have hdi_fac : ∀ i, i ≠ i0 → (d i).factorization p = e - (n i).factorization p := by
    intro i _
    dsimp [d]
    rw [Nat.factorization_div (hdivL i), Finsupp.tsub_apply, hLfac]
  have hdvd : ∀ i, i ≠ i0 → p ∣ d i := by
    intro i hi
    rw [hp.dvd_iff_one_le_factorization (Nat.ne_of_gt (hdpos i))]
    rw [hdi_fac i hi]
    exact Nat.sub_pos_of_lt (by simpa [he_def] using hmax i hi)
  have hnotdvd0 : ¬ p ∣ d i0 := by
    rw [hp.dvd_iff_one_le_factorization (Nat.ne_of_gt (hdpos i0))]
    have h0 : (d i0).factorization p = 0 := by
      dsimp [d]
      rw [Nat.factorization_div (hdivL i0), Finsupp.tsub_apply, hLfac]
      rw [he_def]
      exact Nat.sub_self _
    rw [h0]
    omega
  have hsumQ : (∑ i, (d i : ℚ)) = (L : ℚ) := by
    calc
      (∑ i, (d i : ℚ)) = ∑ i, (L : ℚ) / (n i : ℚ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hniq : (n i : ℚ) ≠ 0 := by exact_mod_cast hn i
        dsimp [d]
        exact Nat.cast_div (hdivL i) hniq
      _ = (L : ℚ) * ∑ i, (1 : ℚ) / (n i : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (L : ℚ) := by rw [hsum, mul_one]
  have hsumNat : (∑ i, d i) = L := by
    exact_mod_cast hsumQ
  have hZ : (∑ i, ((d i : ℕ) : ZMod p)) = (L : ZMod p) := by
    rw [← Nat.cast_sum, hsumNat]
  have hsumZ : (∑ i, ((d i : ℕ) : ZMod p)) = (d i0 : ZMod p) := by
    apply Finset.sum_eq_single i0
    · intro i _ hi
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hdvd i hi)
    · intro hi
      exact (hi (Finset.mem_univ i0)).elim
  have hLzero : (L : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    rw [hp.dvd_iff_one_le_factorization hL_ne]
    omega
  have hzero : (d i0 : ZMod p) = 0 := by
    rw [hsumZ, hLzero] at hZ
    exact hZ
  exact hnotdvd0 ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

end GbWork
