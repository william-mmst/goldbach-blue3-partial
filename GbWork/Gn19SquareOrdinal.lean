import Mathlib

/-!
# Square-ordinal primes as an additive complement

The task `L-goldbach-gn19-square-ordinal` asks whether every even `n ≥ 65536`
has a representation `n = p + q` where `q` is prime and `p` is the prime in
position `j²` (one-based) for some `j > 0`.

This file gives:
* the exact definitions (`SquareIndexPrime`, `Statement`);
* elementary localization of the witness (`p = 2` or `p ≥ 7`, and for `n ≥ 6`
  the witness cannot be `2`);
* the implication to the binary Goldbach assertion on the same range;
* the finite-`j` reformulation `0 < repCount n`, and the sparsity theorem that
  there are exactly `⌊√(π(N))⌋` admissible primes at most `N`.

Nothing here asserts the conjecture itself.  In particular there is no `sorry`
and no added axiom.
-/

noncomputable section

namespace Gn19SquareOrdinal

/-- `SquareIndexPrime p`: `p` is prime and, numbering primes from `2` as
number one, `p` occurs at a positive square position `j²`. -/
def SquareIndexPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ j : ℕ, 0 < j ∧ p = Nat.nth Nat.Prime (j ^ 2 - 1)

/-- The exact frozen statement of `L-goldbach-gn19-square-ordinal`. -/
def Statement : Prop :=
  ∀ n : ℕ, 65536 ≤ n → Even n →
    ∃ p : ℕ, SquareIndexPrime p ∧ Nat.Prime (n - p)

theorem squareIndexPrime_prime {p : ℕ} (hp : SquareIndexPrime p) : Nat.Prime p :=
  hp.1

/-- The first admissible prime `p₁ = 2` corresponds to `j = 1`. -/
theorem two_is_squareIndexPrime : SquareIndexPrime 2 := by
  refine ⟨Nat.prime_two, 1, by norm_num, ?_⟩
  simp

/-- The second admissible prime `p₄ = 7` corresponds to `j = 2`. -/
theorem seven_is_squareIndexPrime : SquareIndexPrime 7 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  simp

/-- The admissible primes are either `2` (the `j = 1` case) or at least `7`. -/
theorem squareIndexPrime_eq_two_or_ge_seven {p : ℕ} (hp : SquareIndexPrime p) :
    p = 2 ∨ 7 ≤ p := by
  obtain ⟨-, j, hjpos, rfl⟩ := hp
  have hj_cases : j = 1 ∨ 2 ≤ j := by omega
  rcases hj_cases with rfl | hj2
  · left
    simp
  · right
    have hj_sq : 4 ≤ j ^ 2 := by
      calc 4 = 2 * 2 := rfl
        _ ≤ j * j := Nat.mul_le_mul hj2 hj2
        _ = j ^ 2 := by ring
    have hidx : 3 ≤ j ^ 2 - 1 := by omega
    have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hidx
    simpa [Nat.nth_prime_three_eq_seven] using hmono

/-- Every witness `p` in a representation of an even `n ≥ 6` is at least `7`:
the only even admissible prime is `2`, and `n - 2` is an even integer `≥ 4`. -/
theorem witness_ge_seven {n p : ℕ} (hn : 6 ≤ n) (he : Even n)
    (hp : SquareIndexPrime p) (hq : Nat.Prime (n - p)) : 7 ≤ p := by
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    subst p
    have hqprime : Nat.Prime (n - 2) := hq
    have hq_even : Even (n - 2) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    rcases hqprime.eq_two_or_odd' with h2 | hodd
    · omega
    · obtain ⟨k, hk⟩ := hq_even
      obtain ⟨m, hm⟩ := hodd
      omega
  rcases squareIndexPrime_eq_two_or_ge_seven hp with h2 | hge
  · exact (hp_ne_two h2).elim
  · exact hge

/-- A proof of the frozen statement gives binary Goldbach on the same range. -/
theorem statement_imp_large_goldbach (h : Statement) :
    ∀ n : ℕ, 65536 ≤ n → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  intro n hn he
  obtain ⟨p, hp, hq⟩ := h n hn he
  have hqpos : 0 < n - p := hq.pos
  exact ⟨p, n - p, hp.1, hq, by omega⟩

/-- Mathlib's prime counting function at the `k`-th prime (zero-based). -/
theorem primeCounting_nth_prime (k : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k

/-- The admissible primes in `[1, N]`, as a finite set. -/
def squareIndexPrimesUpTo (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter SquareIndexPrime

/-- The same finite set, parameterized by the square root `j` of the ordinal. -/
theorem squareIndexPrimesUpTo_eq_image (N : ℕ) :
    squareIndexPrimesUpTo N =
      (Finset.Icc 1 (Nat.sqrt (Nat.primeCounting N))).image
        (fun j : ℕ => Nat.nth Nat.Prime (j ^ 2 - 1)) := by
  classical
  ext p
  constructor
  · intro hp
    rw [squareIndexPrimesUpTo, Finset.mem_filter] at hp
    obtain ⟨hI, hp_prime, j, hjpos, hpj⟩ := hp
    have hpN : p ≤ N := (Finset.mem_Icc.mp hI).2
    have hp_pi : Nat.primeCounting p = j ^ 2 := by
      rw [hpj, primeCounting_nth_prime]
      have hj_sq_pos : 0 < j ^ 2 := pow_pos hjpos 2
      omega
    have hj_sq_le : j ^ 2 ≤ Nat.primeCounting N := by
      rw [← hp_pi]
      exact Nat.monotone_primeCounting hpN
    have hj_le : j ≤ Nat.sqrt (Nat.primeCounting N) := Nat.le_sqrt'.mpr hj_sq_le
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_le⟩, hpj.symm⟩
  · intro hp
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hjI
    have hj_sq_le : j ^ 2 ≤ Nat.primeCounting N := Nat.le_sqrt'.mp hjle
    have hj_sq_pos : 0 < j ^ 2 := pow_pos (by omega : 0 < j) 2
    have hidx_lt : j ^ 2 - 1 < Nat.count Nat.Prime (N + 1) := by
      have hpi : Nat.primeCounting N = Nat.count Nat.Prime (N + 1) := rfl
      omega
    have hpN_lt : Nat.nth Nat.Prime (j ^ 2 - 1) < N + 1 :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hidx_lt
    have hpN : Nat.nth Nat.Prime (j ^ 2 - 1) ≤ N := by omega
    rw [squareIndexPrimesUpTo, Finset.mem_filter]
    exact
      ⟨Finset.mem_Icc.mpr
          ⟨Nat.Prime.pos (Nat.prime_nth_prime _), hpN⟩,
        Nat.prime_nth_prime _,
        ⟨j, by omega, rfl⟩⟩

/-- Exact sparsity: up to `N` there are `⌊√π(N)⌋` square-ordinal primes. -/
theorem card_squareIndexPrimesUpTo (N : ℕ) :
    (squareIndexPrimesUpTo N).card = Nat.sqrt (Nat.primeCounting N) := by
  classical
  rw [squareIndexPrimesUpTo_eq_image]
  have hinj :
      Set.InjOn (fun j : ℕ => Nat.nth Nat.Prime (j ^ 2 - 1))
        (↑(Finset.Icc 1 (Nat.sqrt (Nat.primeCounting N))) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hidx : a ^ 2 - 1 = b ^ 2 - 1 :=
      Nat.nth_injective Nat.infinite_setOfPred_prime hab
    have ha_pos : 0 < a ^ 2 := pow_pos (by omega : 0 < a) 2
    have hb_pos : 0 < b ^ 2 := pow_pos (by omega : 0 < b) 2
    have hsq : a ^ 2 = b ^ 2 := by omega
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) hsq
  rw [Finset.card_image_of_injOn hinj]
  simp

/-- Number of representations `n = p_{j²} + q` with `q` prime and
`1 ≤ j ≤ √π(n)`.  This is a finite count. -/
def repCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nat.sqrt (Nat.primeCounting n))).filter
    (fun j : ℕ => Nat.Prime (n - Nat.nth Nat.Prime (j ^ 2 - 1)))).card

theorem repCount_pos_iff (n : ℕ) :
    0 < repCount n ↔ ∃ p : ℕ, SquareIndexPrime p ∧ Nat.Prime (n - p) := by
  classical
  constructor
  · intro hpos
    rw [repCount, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hjpos, -⟩, hq⟩ := hj
    exact ⟨Nat.nth Nat.Prime (j ^ 2 - 1),
      ⟨Nat.prime_nth_prime _, j, hjpos, rfl⟩, hq⟩
  · rintro ⟨p, ⟨hpprime, j, hjpos, hpj⟩, hq⟩
    have hqpos : 0 < n - p := hq.pos
    have hp_le : p ≤ n := by omega
    have hp_pi : Nat.primeCounting p = j ^ 2 := by
      rw [hpj, primeCounting_nth_prime]
      have hj_sq_pos : 0 < j ^ 2 := pow_pos hjpos 2
      omega
    have hj_sq_le : j ^ 2 ≤ Nat.primeCounting n := by
      rw [← hp_pi]
      exact Nat.monotone_primeCounting hp_le
    have hj_le : j ≤ Nat.sqrt (Nat.primeCounting n) := Nat.le_sqrt'.mpr hj_sq_le
    have hmem :
        j ∈ (Finset.Icc 1 (Nat.sqrt (Nat.primeCounting n))).filter
          (fun j : ℕ => Nat.Prime (n - Nat.nth Nat.Prime (j ^ 2 - 1))) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hj_le⟩, ?_⟩
      rw [← hpj]
      exact hq
    rw [repCount]
    exact Finset.card_pos.mpr ⟨j, hmem⟩

/-- The conjecture in finite counting form. -/
theorem statement_iff_repCount_pos :
    Statement ↔ ∀ n : ℕ, 65536 ≤ n → Even n → 0 < repCount n := by
  constructor
  · intro h n hn he
    exact (repCount_pos_iff n).mpr (h n hn he)
  · intro h n hn he
    exact (repCount_pos_iff n).mp (h n hn he)

end Gn19SquareOrdinal

end
