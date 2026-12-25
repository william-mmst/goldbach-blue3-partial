import Mathlib
import GbWork.Blue3.GaussConic
/-!
# Definite conic: a divisor bound for sums of two squares

This file proves a Gaussian-integer divisor bound for solutions of `x ^ 2 + y ^ 2 = N`.
-/

namespace DefiniteBound

open GaussianInt UniqueFactorizationMonoid
open scoped BigOperators ArithmeticFunction.Omega

noncomputable local instance normMonoidGaussianInt : NormalizationMonoid GaussianInt :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid :
    StrongNormalizationMonoid GaussianInt).toNormalizationMonoid

/-- The natural-number norm of a Gaussian integer. -/
noncomputable def natNorm (z : GaussianInt) : ℕ := z.norm.natAbs

lemma natNorm_mul (z w : GaussianInt) : natNorm (z * w) = natNorm z * natNorm w := by
  simp [natNorm, Int.natAbs_mul]

lemma natNorm_eq_zero {z : GaussianInt} : natNorm z = 0 ↔ z = 0 := by
  simp [natNorm, GaussianInt.norm_eq_zero]

lemma natNorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < natNorm z := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  exact hz (natNorm_eq_zero.mp h)

lemma natNorm_neg (z : GaussianInt) : natNorm (-z) = natNorm z := by
  simp [natNorm, Zsqrtd.norm]

lemma natNorm_natCast (n : ℕ) : natNorm (n : GaussianInt) = n * n := by
  have h : ((n : GaussianInt)).norm = (n : ℤ) * (n : ℤ) := by
    simp [Zsqrtd.norm]
  rw [natNorm, h]
  rw [Int.natAbs_mul, Int.natAbs_natCast]

lemma norm_eq_of_associated {z w : GaussianInt} (h : Associated z w) : z.norm = w.norm := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, GaussConic.norm_mul,
    GaussConic.norm_eq_one_of_isUnit (Units.isUnit u), mul_one]

lemma natNorm_eq_of_associated {z w : GaussianInt} (h : Associated z w) : natNorm z = natNorm w := by
  simp [natNorm, norm_eq_of_associated h]

lemma isUnit_of_natNorm_eq_one {z : GaussianInt} (h : natNorm z = 1) : IsUnit z := by
  exact Zsqrtd.norm_eq_one_iff.mp h

lemma irreducible_of_natNorm_prime {z : GaussianInt} {p : ℕ}
    (hz : natNorm z = p) (hp : p.Prime) : Irreducible z := by
  constructor
  · intro hu
    have h1 : natNorm z = 1 := by
      have := GaussConic.norm_eq_one_of_isUnit hu
      simp [natNorm, this]
    rw [hz] at h1
    exact hp.ne_one h1
  · intro a b hab
    have hm : natNorm a * natNorm b = p := by
      rw [← natNorm_mul, ← hab, hz]
    have hane : natNorm a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hm
      exact hp.ne_zero hm.symm
    have hbne : natNorm b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm
      exact hp.ne_zero hm.symm
    have hdvd : natNorm a ∣ p := ⟨natNorm b, hm.symm⟩
    rcases hp.eq_one_or_self_of_dvd (natNorm a) hdvd with h1 | h1
    · exact Or.inl (isUnit_of_natNorm_eq_one h1)
    · right
      have : natNorm b = 1 := by
        rw [h1] at hm
        have hm' : p * natNorm b = p * 1 := by simpa using hm
        exact Nat.mul_left_cancel hp.pos hm'
      exact isUnit_of_natNorm_eq_one this

lemma natNorm_star (z : GaussianInt) : natNorm (star z) = natNorm z := by
  simp [natNorm, Zsqrtd.norm]

lemma exists_irreducible_natNorm_prime {p : ℕ} (hp : p.Prime) (h : p % 4 ≠ 3) :
    ∃ z : GaussianInt, natNorm z = p ∧ Irreducible z := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) h
  have hcast : (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) = (p : ℤ) := by
    have hh := congrArg (fun n : ℕ => (n : ℤ)) hab
    push_cast at hh
    simpa [pow_two] using hh
  have hnorm : natNorm (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) = p := by
    have hz : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = (p : ℤ) := by
      simp only [Zsqrtd.norm]
      rw [show (a : ℤ) * (a : ℤ) - -1 * (b : ℤ) * (b : ℤ) =
        (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) by ring, hcast]
    rw [natNorm, hz, Int.natAbs_natCast]
  exact ⟨⟨(a : ℤ), (b : ℤ)⟩, hnorm,
    irreducible_of_natNorm_prime hnorm hp⟩

noncomputable def prim (p : ℕ) : GaussianInt :=
  by
    classical
    exact if h : ∃ z : GaussianInt, natNorm z = p ∧ Irreducible z then Classical.choose h else 0

lemma prim_spec {p : ℕ} (hp : p.Prime) (h : p % 4 ≠ 3) :
    natNorm (prim p) = p ∧ Irreducible (prim p) := by
  have hex : ∃ z : GaussianInt, natNorm z = p ∧ Irreducible z :=
    exists_irreducible_natNorm_prime hp h
  classical
  unfold prim
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- The chosen normalized Gaussian prime above the rational prime `p`. -/
noncomputable def q (p : ℕ) : GaussianInt :=
  if p % 4 = 3 then normalize (p : GaussianInt) else normalize (prim p)

/-- The conjugate normalized Gaussian prime (relevant for split primes). -/
noncomputable def r (p : ℕ) : GaussianInt :=
  normalize (star (prim p))

lemma q_normalize (p : ℕ) : normalize (q p) = q p := by
  rw [q]
  split_ifs with h
  · exact normalize_idem _
  · exact normalize_idem _

lemma r_normalize (p : ℕ) : normalize (r p) = r p := by
  exact normalize_idem _

lemma q_irreducible {p : ℕ} (hp : p.Prime) : Irreducible (q p) := by
  by_cases h3 : p % 4 = 3
  · rw [q, if_pos h3]
    haveI : Fact p.Prime := ⟨hp⟩
    have hprime : Prime (p : GaussianInt) :=
      GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
    exact (associated_normalize (p : GaussianInt)).irreducible_iff.mp hprime.irreducible
  · rw [q, if_neg h3]
    exact (associated_normalize (prim p)).irreducible_iff.mp (prim_spec hp h3).2

lemma r_irreducible {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) : Irreducible (r p) := by
  unfold r
  refine (associated_normalize (star (prim p))).irreducible_iff.mp ?_
  apply irreducible_of_natNorm_prime (p := p)
  · rw [natNorm_star]
    exact (prim_spec hp h3).1
  · exact hp

lemma q_natNorm {p : ℕ} (hp : p.Prime) :
    natNorm (q p) = if p % 4 = 3 then p ^ 2 else p := by
  by_cases h3 : p % 4 = 3
  · rw [q, if_pos h3, if_pos h3]
    have h := natNorm_eq_of_associated (associated_normalize (p : GaussianInt))
    rw [← h, natNorm_natCast, sq]
  · rw [q, if_neg h3, if_neg h3]
    rw [← natNorm_eq_of_associated (associated_normalize (prim p))]
    exact (prim_spec hp h3).1

lemma r_natNorm {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) : natNorm (r p) = p := by
  unfold r
  rw [← natNorm_eq_of_associated (associated_normalize (star (prim p)))]
  rw [natNorm_star]
  exact (prim_spec hp h3).1

lemma natNorm_eq_nat {z : GaussianInt} {p : ℕ} (h : natNorm z = p) : z.norm = (p : ℤ) := by
  change z.norm.natAbs = p at h
  have h0 : 0 ≤ z.norm := GaussianInt.norm_nonneg z
  have h1 : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg h0
  rw [h] at h1
  omega

lemma natCast_eq_prim_mul_star {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) :
    (p : GaussianInt) = prim p * star (prim p) := by
  rw [GaussConic.mul_star_eq_norm (prim p), natNorm_eq_nat (prim_spec hp h3).1]
  norm_num

lemma star_prim_ne_zero {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) : star (prim p) ≠ 0 := by
  intro h
  have h1 : star (star (prim p)) = star (0 : GaussianInt) := by rw [h]
  simp at h1
  exact (prim_spec hp h3).2.ne_zero h1

lemma normalizedFactors_nat_prime_ne_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) :
    normalizedFactors (p : GaussianInt) = {q p} + {r p} := by
  have hq : q p = normalize (prim p) := by simp [q, h3]
  have hr : r p = normalize (star (prim p)) := rfl
  rw [natCast_eq_prim_mul_star hp h3,
    normalizedFactors_mul (prim_spec hp h3).2.ne_zero (star_prim_ne_zero hp h3),
    normalizedFactors_irreducible (prim_spec hp h3).2,
    normalizedFactors_irreducible (irreducible_of_natNorm_prime (p := p) (by rw [natNorm_star]; exact (prim_spec hp h3).1) hp)]
  rw [hq, hr]

lemma normalizedFactors_nat_prime_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    normalizedFactors (p : GaussianInt) = {q p} := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  rw [normalizedFactors_irreducible hprime.irreducible]
  simp [q, h3]

lemma normalizedFactors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    normalizedFactors ((p : GaussianInt) ^ e) =
      if p % 4 = 3 then Multiset.replicate e (q p)
      else Multiset.replicate e (q p) + Multiset.replicate e (r p) := by
  by_cases h3 : p % 4 = 3
  · rw [if_pos h3, normalizedFactors_pow, normalizedFactors_nat_prime_three hp h3]
    simp [Multiset.nsmul_singleton]
  · rw [if_neg h3, normalizedFactors_pow, normalizedFactors_nat_prime_ne_three hp h3]
    simp only [smul_add, Multiset.nsmul_singleton]

noncomputable def unitNeg : GaussianIntˣ :=
  ⟨-1, -1, by ext <;> simp, by ext <;> simp⟩

noncomputable def unitI : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩

noncomputable def unitNegI : GaussianIntˣ :=
  ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩

lemma associated_star_of_eq_four {z : GaussianInt}
    (h : star z = z ∨ star z = -z ∨ star z = (⟨0, 1⟩ : GaussianInt) * z ∨
      star z = -((⟨0, 1⟩ : GaussianInt) * z)) : Associated z (star z) := by
  rcases h with h | h | h | h
  · exact ⟨1, by simp [h]⟩
  · refine ⟨unitNeg, ?_⟩
    rw [h]
    simp [unitNeg]
  · refine ⟨unitI, ?_⟩
    rw [h]
    simp [unitI, mul_comm]
  · refine ⟨unitNegI, ?_⟩
    rw [h]
    ext <;> simp [unitNegI]

lemma associated_star_of_natNorm_two {z : GaussianInt} (h : natNorm z = 2) :
    Associated z (star z) := by
  obtain ⟨r, i⟩ := z
  have hz : (⟨r, i⟩ : GaussianInt).norm = (2 : ℤ) := natNorm_eq_nat h
  have hcoord : r * r + i * i = 2 := by
    simp only [Zsqrtd.norm] at hz
    linarith
  have hr2 : r * r ≤ 2 := by nlinarith [mul_self_nonneg i]
  have hi2 : i * i ≤ 2 := by nlinarith [mul_self_nonneg r]
  have hr1 : r ≤ 1 := by nlinarith
  have hr2' : -1 ≤ r := by nlinarith
  have hi1 : i ≤ 1 := by nlinarith
  have hi2' : -1 ≤ i := by nlinarith
  apply associated_star_of_eq_four
  interval_cases r <;> interval_cases i <;> simp_all [Zsqrtd.star_mk] <;> decide

lemma q_two_eq_r_two : q 2 = r 2 := by
  have h2 : (2 : ℕ).Prime := by norm_num
  have h23 : 2 % 4 ≠ 3 := by norm_num
  have hprim : natNorm (prim 2) = 2 := (prim_spec h2 h23).1
  have hass : Associated (prim 2) (star (prim 2)) := associated_star_of_natNorm_two hprim
  have hnormeq : normalize (prim 2) = normalize (star (prim 2)) :=
    normalize_eq_normalize_iff_associated.mpr hass
  simp only [q, r, show 2 % 4 ≠ 3 by norm_num, if_false]
  exact hnormeq

lemma normalizedFactors_finset_prod {ι : Type*} (s : Finset ι) (f : ι → GaussianInt)
    (h : ∀ i ∈ s, f i ≠ 0) :
    normalizedFactors (∏ i ∈ s, f i) = ∑ i ∈ s, normalizedFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha0 : f a ≠ 0 := h a (Finset.mem_insert_self a s)
      have hs0 : ∏ i ∈ s, f i ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi => h i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, normalizedFactors_mul ha0 hs0,
        ih fun i hi => h i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma normalizedFactors_natCast (N : ℕ) (hN : N ≠ 0) :
    normalizedFactors (N : GaussianInt) =
      ∑ p ∈ N.primeFactors, normalizedFactors ((p : GaussianInt) ^ N.factorization p) := by
  have hnat : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (n := N) (f := fun p e => p ^ e),
      Nat.prod_factorization_pow_eq_self hN]
  have hcast : (N : GaussianInt) =
      ∏ p ∈ N.primeFactors, ((p : GaussianInt) ^ N.factorization p) := by
    calc (N : GaussianInt)
        = ((∏ p ∈ N.primeFactors, p ^ N.factorization p : ℕ) : GaussianInt) :=
          (congrArg (fun n : ℕ => (n : GaussianInt)) hnat.symm).symm
      _ = ∏ p ∈ N.primeFactors, ((p : GaussianInt) ^ N.factorization p) := by
          push_cast
          rfl
  rw [hcast, normalizedFactors_finset_prod]
  intro p hp
  exact pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma natNorm_multiset_prod (s : Multiset GaussianInt) :
    natNorm s.prod = (s.map natNorm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [natNorm]
  | cons a s ih => simp [natNorm_mul, ih]

lemma natNorm_mk_eq_of_sq_add_sq {r i : ℤ} {N : ℕ}
    (h : r ^ 2 + i ^ 2 = (N : ℤ)) : natNorm (⟨r, i⟩ : GaussianInt) = N := by
  have hz : (⟨r, i⟩ : GaussianInt).norm = (N : ℤ) := by
    simp only [Zsqrtd.norm]
    have h' : r * r + i * i = (N : ℤ) := by
      simpa [pow_two] using h
    linarith
  rw [natNorm, hz, Int.natAbs_natCast]

lemma mem_finset_sum_multiset {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Multiset α) (a : α) :
    a ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, a ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Multiset.mem_add, ih]
      constructor
      · rintro (h | ⟨i, hi, hfi⟩)
        · exact ⟨x, Finset.mem_insert_self x s, h⟩
        · exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
      · rintro ⟨i, hi, hfi⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Or.inl hfi
        · exact Or.inr ⟨i, hi', hfi⟩

lemma prime_pow_inj_one_two {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    {a b : ℕ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (h : p ^ a = r ^ b) : p = r := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simpa using h
  · rw [pow_one, sq] at h
    have hdvd : r ∣ p := ⟨r, by rw [h]⟩
    rcases hp.eq_one_or_self_of_dvd r hdvd with hr1 | hpr
    · exact absurd hr1 hr.ne_one
    · subst hpr
      nlinarith [hp.two_le]
  · rw [sq, pow_one] at h
    have hdvd : p ∣ r := ⟨p, by rw [← h]⟩
    rcases hr.eq_one_or_self_of_dvd p hdvd with hp1 | hpr
    · exact absurd hp1 hp.ne_one
    · exact hpr
  · rw [sq, sq] at h
    have hdvd : p ∣ r := by
      apply hp.dvd_of_dvd_pow (n := 2)
      rw [sq, ← h]
      exact dvd_mul_right p p
    rcases hr.eq_one_or_self_of_dvd p hdvd with hp1 | hpr
    · exact absurd hp1 hp.ne_one
    · exact hpr

lemma prod_prime_pow_inj {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {a b : ℕ → ℕ}
    (h : ∏ p ∈ s, p ^ a p = ∏ p ∈ s, p ^ b p) : ∀ q ∈ s, a q = b q := by
  intro q hq
  have evalq : ∀ f : ℕ → ℕ, (∏ p ∈ s, p ^ f p).factorization q = f q := by
    intro f
    rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hs p hp).ne_zero)]
    rw [Finset.sum_eq_single q]
    · rw [(hs q hq).factorization_pow]
      simp
    · intro p hp hpq
      rw [(hs p hp).factorization_pow]
      simp [Finsupp.single_apply, hpq]
    · intro hnot
      exact absurd hq hnot
  have hfac := congrArg (fun n : ℕ => n.factorization q) h
  simpa only [evalq] using hfac

/-- The Gaussian prime factors above the rational prime `p` occurring in `N`. -/
noncomputable def Fp (N p : ℕ) : Multiset GaussianInt :=
  normalizedFactors ((p : GaussianInt) ^ N.factorization p)

/-- The finite support of `Fp N p`. -/
noncomputable def supp (N p : ℕ) : Finset GaussianInt := by
  classical
  exact (Fp N p).toFinset

lemma mem_supp {N p : ℕ} {x : GaussianInt} :
    x ∈ supp N p ↔ x ∈ Fp N p := by
  classical
  simp [supp]

lemma factorization_pos_of_mem_primeFactors {N p : ℕ} (hp : p ∈ N.primeFactors) :
    0 < N.factorization p := by
  have hN : N ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have h := (hp'.dvd_iff_one_le_factorization hN).mp hdvd
  omega

lemma Fp_eq_of_mem {N p : ℕ} (hp : p ∈ N.primeFactors) :
    Fp N p = if p % 4 = 3 then Multiset.replicate (N.factorization p) (q p)
      else Multiset.replicate (N.factorization p) (q p) +
        Multiset.replicate (N.factorization p) (r p) := by
  unfold Fp
  exact normalizedFactors_prime_pow (Nat.prime_of_mem_primeFactors hp) _

lemma mem_supp_iff_of_eq_three {N p : ℕ} (hp : p ∈ N.primeFactors) (h3 : p % 4 = 3)
    {x : GaussianInt} : x ∈ supp N p ↔ x = q p := by
  classical
  rw [mem_supp, Fp_eq_of_mem hp]
  have he : N.factorization p ≠ 0 := (factorization_pos_of_mem_primeFactors hp).ne'
  rw [if_pos h3]
  rw [Multiset.mem_replicate]
  simp [he]

lemma mem_supp_iff_of_ne_three {N p : ℕ} (hp : p ∈ N.primeFactors) (h3 : p % 4 ≠ 3)
    {x : GaussianInt} : x ∈ supp N p ↔ x = q p ∨ x = r p := by
  classical
  rw [mem_supp, Fp_eq_of_mem hp]
  have he : N.factorization p ≠ 0 := (factorization_pos_of_mem_primeFactors hp).ne'
  rw [if_neg h3]
  rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨he, rfl⟩
    · exact Or.inr ⟨he, rfl⟩

lemma mem_supp_natNorm {N p : ℕ} (hp : p ∈ N.primeFactors) {x : GaussianInt}
    (hx : x ∈ supp N p) :
    natNorm x = if p % 4 = 3 then p ^ 2 else p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases h3 : p % 4 = 3
  · rw [mem_supp_iff_of_eq_three hp h3] at hx
    rw [hx, q_natNorm hpr, if_pos h3]
  · rw [mem_supp_iff_of_ne_three hp h3] at hx
    rw [if_neg h3]
    rcases hx with rfl | rfl
    · rw [q_natNorm hpr, if_neg h3]
    · exact r_natNorm hpr h3

/-- Supports above distinct rational primes are disjoint. -/
lemma supp_disjoint {N p r : ℕ} (hp : p ∈ N.primeFactors) (hr : r ∈ N.primeFactors)
    (hpr : p ≠ r) : Disjoint (supp N p) (supp N r) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxp hxr
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hrr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hxn : natNorm x = if p % 4 = 3 then p ^ 2 else p := mem_supp_natNorm hp hxp
  have hxn' : natNorm x = if r % 4 = 3 then r ^ 2 else r := mem_supp_natNorm hr hxr
  have ha : (if p % 4 = 3 then (2 : ℕ) else 1) = 1 ∨
      (if p % 4 = 3 then (2 : ℕ) else 1) = 2 := by
    by_cases h : p % 4 = 3 <;> simp [h]
  have hb : (if r % 4 = 3 then (2 : ℕ) else 1) = 1 ∨
      (if r % 4 = 3 then (2 : ℕ) else 1) = 2 := by
    by_cases h : r % 4 = 3 <;> simp [h]
  have hpow : p ^ (if p % 4 = 3 then (2 : ℕ) else 1) =
      r ^ (if r % 4 = 3 then (2 : ℕ) else 1) := by
    have hp' : p ^ (if p % 4 = 3 then (2 : ℕ) else 1) =
        (if p % 4 = 3 then p ^ 2 else p) := by
      by_cases h : p % 4 = 3 <;> simp [h]
    have hr' : r ^ (if r % 4 = 3 then (2 : ℕ) else 1) =
        (if r % 4 = 3 then r ^ 2 else r) := by
      by_cases h : r % 4 = 3 <;> simp [h]
    rw [hp', hr', ← hxn, hxn']
  exact hpr (prime_pow_inj_one_two hpp hrr ha hb hpow)

lemma product_over_normalizedFactors (N : ℕ) (hN : N ≠ 0) (g : GaussianInt → ℕ) :
    ∏ x ∈ (normalizedFactors (N : GaussianInt)).toFinset, g x =
      ∏ p ∈ N.primeFactors, ∏ x ∈ supp N p, g x := by
  classical
  have hF : normalizedFactors (N : GaussianInt) = ∑ p ∈ N.primeFactors, Fp N p :=
    normalizedFactors_natCast N hN
  have hunion : (normalizedFactors (N : GaussianInt)).toFinset =
      N.primeFactors.biUnion (supp N) := by
    ext x
    have h1 : x ∈ (normalizedFactors (N : GaussianInt)).toFinset ↔
        ∃ p ∈ N.primeFactors, x ∈ Fp N p := by
      rw [Multiset.mem_toFinset, hF]
      exact mem_finset_sum_multiset _ _ _
    rw [h1, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, hp, mem_supp.mpr hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, hp, mem_supp.mp hx⟩
  rw [hunion]
  apply Finset.prod_biUnion
  intro p hp r hr hpr
  exact supp_disjoint hp hr hpr

lemma not_prime_eq_mul_self {p : ℕ} (hp : p.Prime) {a : ℕ} (h : p = a * a) : False := by
  have hdvd : a ∣ p := ⟨a, h⟩
  rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | hap
  · subst a
    simp at h
    exact hp.ne_one h
  · rw [← hap] at h
    nlinarith [hp.two_le]

lemma prime_not_eq_int_sq {p : ℕ} (hp : p.Prime) {r : ℤ}
    (h : r * r = (p : ℤ)) : False := by
  have hnat : r.natAbs ^ 2 = p := by
    have := congrArg Int.natAbs h
    simpa [pow_two, Int.natAbs_mul] using this
  exact not_prime_eq_mul_self hp (by simpa [pow_two] using hnat.symm)

lemma not_associated_star_of_odd_prime {z : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hz : natNorm z = p) :
    ¬ Associated z (star z) := by
  intro hassoc
  obtain ⟨r, i⟩ := z
  have hzint : (⟨r, i⟩ : GaussianInt).norm = (p : ℤ) := natNorm_eq_nat hz
  have hnorm : r * r + i * i = (p : ℤ) := by
    simp only [Zsqrtd.norm] at hzint
    linarith
  have hstar : star (⟨r, i⟩ : GaussianInt) = ⟨r, -i⟩ := by
    simp [Zsqrtd.star_mk]
  rw [hstar] at hassoc
  have h4 := GaussConic.associated_eq_four hassoc.symm
  rcases h4 with h | h | h | h
  · have him : -i = i := by
      have := congrArg (fun w : GaussianInt => w.im) h
      simpa using this
    have hi0 : i = 0 := by omega
    rw [hi0] at hnorm
    norm_num at hnorm
    exact prime_not_eq_int_sq hp hnorm
  · have hre : r = -r := by
      have := congrArg (fun w : GaussianInt => w.re) h
      simpa using this
    have hr0 : r = 0 := by omega
    rw [hr0] at hnorm
    norm_num at hnorm
    exact prime_not_eq_int_sq hp hnorm
  · have hre : r = -i := by
      have := congrArg (fun w : GaussianInt => w.re) h
      simpa using this
    have hpow : r * r + i * i = 2 * (r * r) := by
      rw [hre]
      ring
    rw [hpow] at hnorm
    omega
  · have hre : r = i := by
      have := congrArg (fun w : GaussianInt => w.re) h
      simpa using this
    have hpow : r * r + i * i = 2 * (i * i) := by
      rw [hre]
      ring
    rw [hpow] at hnorm
    omega

lemma q_ne_r_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) (hp2 : p ≠ 2) :
    q p ≠ r p := by
  intro heq
  have hnormp : natNorm (prim p) = p := (prim_spec hp h3).1
  have hqeq : normalize (prim p) = normalize (star (prim p)) := by
    have h1 : q p = r p := heq
    simpa [q, r, h3] using h1
  have hass : Associated (prim p) (star (prim p)) :=
    normalize_eq_normalize_iff_associated.mp hqeq
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | ho
    · exact absurd h2 hp2
    · exact ho
  exact not_associated_star_of_odd_prime hp hodd hnormp hass

lemma prod_supp_natNorm_pow (N : ℕ) {p : ℕ} (hp : p ∈ N.primeFactors)
    (S : Multiset GaussianInt) :
    ∏ x ∈ supp N p, natNorm x ^ Multiset.count x S =
      p ^ (if p = 2 then Multiset.count (q p) S
           else if p % 4 = 3 then 2 * Multiset.count (q p) S
           else Multiset.count (q p) S + Multiset.count (r p) S) := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases h3 : p % 4 = 3
  · have hsupp : supp N p = {q p} := by
      ext x
      rw [mem_supp_iff_of_eq_three hp h3]
      simp
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      norm_num at h3
    rw [hsupp]
    simp only [Finset.prod_singleton]
    rw [q_natNorm hpr]
    simp only [if_pos h3]
    rw [show (p ^ 2) ^ Multiset.count (q p) S =
        p ^ (2 * Multiset.count (q p) S) by rw [pow_mul]]
    simp [hp2, h3]
  · by_cases hp2 : p = 2
    · subst p
      have h23 : ¬ ((2 : ℕ) % 4 = 3) := by norm_num
      have hsupp : supp N 2 = {q 2} := by
        ext x
        rw [mem_supp_iff_of_ne_three hp h23]
        simp [h23, q_two_eq_r_two]
      rw [hsupp]
      simp only [Finset.prod_singleton]
      rw [q_natNorm hpr]
      simp [h23, q_two_eq_r_two]
    · have hqp : q p ≠ r p := q_ne_r_of_prime_ne_two hpr h3 hp2
      have hsupp : supp N p = {q p, r p} := by
        ext x
        rw [mem_supp_iff_of_ne_three hp h3]
        simp
      rw [hsupp, Finset.prod_pair hqp]
      rw [q_natNorm hpr, r_natNorm hpr h3]
      simp only [if_neg h3]
      rw [← pow_add]
      simp [hp2, h3]

lemma natNorm_eq_prod_exp (N : ℕ) (hN : N ≠ 0) {w : GaussianInt} (hw : natNorm w = N) :
    natNorm w = ∏ p ∈ N.primeFactors,
      p ^ (if p = 2 then Multiset.count (q p) (normalizedFactors w)
           else if p % 4 = 3 then 2 * Multiset.count (q p) (normalizedFactors w)
           else Multiset.count (q p) (normalizedFactors w) +
                Multiset.count (r p) (normalizedFactors w)) := by
  classical
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp [natNorm] at hw
    exact hN hw.symm
  have hwdvd : w ∣ (N : GaussianInt) :=
    GaussConic.norm_eq_natCast_dvd (natNorm_eq_nat hw)
  have hNG0 : (N : GaussianInt) ≠ 0 := by exact_mod_cast hN
  have hle : normalizedFactors w ≤ normalizedFactors (N : GaussianInt) :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hw0 hNG0).mp hwdvd
  have hsub : (normalizedFactors w).toFinset ⊆ (normalizedFactors (N : GaussianInt)).toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx ⊢
    exact Multiset.mem_of_le hle hx
  have hmap : ((normalizedFactors w).map natNorm).prod =
      ∏ x ∈ (normalizedFactors w).toFinset, natNorm x ^ Multiset.count x (normalizedFactors w) :=
    Finset.prod_multiset_map_count _ natNorm
  have hprodF : ((normalizedFactors w).map natNorm).prod =
      ∏ x ∈ (normalizedFactors (N : GaussianInt)).toFinset,
        natNorm x ^ Multiset.count x (normalizedFactors w) := by
    rw [hmap]
    refine Finset.prod_subset hsub ?_
    intro x hxF hxS
    have hxnot : x ∉ normalizedFactors w := by
      intro hmem
      exact hxS ((Multiset.mem_toFinset).mpr hmem)
    rw [Multiset.count_eq_zero_of_notMem hxnot, pow_zero]
  calc natNorm w = natNorm (normalizedFactors w).prod :=
        (natNorm_eq_of_associated (prod_normalizedFactors hw0)).symm
    _ = ((normalizedFactors w).map natNorm).prod := natNorm_multiset_prod _
    _ = ∏ x ∈ (normalizedFactors (N : GaussianInt)).toFinset,
          natNorm x ^ Multiset.count x (normalizedFactors w) := hprodF
    _ = ∏ p ∈ N.primeFactors,
          ∏ x ∈ supp N p, natNorm x ^ Multiset.count x (normalizedFactors w) :=
        product_over_normalizedFactors N hN _
    _ = ∏ p ∈ N.primeFactors,
          p ^ (if p = 2 then Multiset.count (q p) (normalizedFactors w)
               else if p % 4 = 3 then 2 * Multiset.count (q p) (normalizedFactors w)
               else Multiset.count (q p) (normalizedFactors w) +
                    Multiset.count (r p) (normalizedFactors w)) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact prod_supp_natNorm_pow N hp _

lemma nat_eq_prod_factorization (N : ℕ) (hN : N ≠ 0) :
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors (n := N) (f := fun p e => p ^ e),
    Nat.prod_factorization_pow_eq_self hN]

lemma normalizedFactors_le_of_natNorm {N : ℕ} (hN : N ≠ 0) {w : GaussianInt}
    (hw : natNorm w = N) :
    normalizedFactors w ≤ normalizedFactors (N : GaussianInt) := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp [natNorm] at hw
    exact hN hw.symm
  have hwdvd : w ∣ (N : GaussianInt) :=
    GaussConic.norm_eq_natCast_dvd (natNorm_eq_nat hw)
  have hNG0 : (N : GaussianInt) ≠ 0 := by exact_mod_cast hN
  exact (dvd_iff_normalizedFactors_le_normalizedFactors hw0 hNG0).mp hwdvd

lemma exp_eq_factorization (N : ℕ) (hN : N ≠ 0) {w : GaussianInt} (hw : natNorm w = N)
    {p : ℕ} (hp : p ∈ N.primeFactors) :
    (if p = 2 then Multiset.count (q p) (normalizedFactors w)
     else if p % 4 = 3 then 2 * Multiset.count (q p) (normalizedFactors w)
     else Multiset.count (q p) (normalizedFactors w) +
          Multiset.count (r p) (normalizedFactors w)) = N.factorization p := by
  have h1 := natNorm_eq_prod_exp N hN hw
  rw [hw] at h1
  have h2 := nat_eq_prod_factorization N hN
  have hprod : ∏ p ∈ N.primeFactors,
      p ^ (if p = 2 then Multiset.count (q p) (normalizedFactors w)
           else if p % 4 = 3 then 2 * Multiset.count (q p) (normalizedFactors w)
           else Multiset.count (q p) (normalizedFactors w) +
                Multiset.count (r p) (normalizedFactors w)) =
      ∏ p ∈ N.primeFactors, p ^ N.factorization p := h1.symm.trans h2
  exact prod_prime_pow_inj (fun p hp => Nat.prime_of_mem_primeFactors hp) hprod p hp

lemma count_q_le_factorization (N : ℕ) (hN : N ≠ 0) {w : GaussianInt} (hw : natNorm w = N)
    {p : ℕ} (hp : p ∈ N.primeFactors) :
    Multiset.count (q p) (normalizedFactors w) ≤ N.factorization p := by
  have h := exp_eq_factorization N hN hw hp
  by_cases hp2 : p = 2
  · rw [if_pos hp2] at h
    omega
  · by_cases h3 : p % 4 = 3
    · rw [if_neg hp2, if_pos h3] at h
      omega
    · rw [if_neg hp2, if_neg h3] at h
      omega

lemma normalizedFactors_toFinset_eq_biUnion (N : ℕ) (hN : N ≠ 0) :
    (normalizedFactors (N : GaussianInt)).toFinset =
      N.primeFactors.biUnion (supp N) := by
  classical
  have hF : normalizedFactors (N : GaussianInt) = ∑ p ∈ N.primeFactors, Fp N p :=
    normalizedFactors_natCast N hN
  ext x
  have h1 : x ∈ (normalizedFactors (N : GaussianInt)).toFinset ↔
      ∃ p ∈ N.primeFactors, x ∈ Fp N p := by
    rw [Multiset.mem_toFinset, hF]
    exact mem_finset_sum_multiset _ _ _
  rw [h1, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, mem_supp.mpr hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, mem_supp.mp hx⟩

lemma eq_of_counts_eq_on_support {F S T : Multiset GaussianInt}
    (hS : S ≤ F) (hT : T ≤ F)
    (h : ∀ x ∈ F.toFinset, Multiset.count x S = Multiset.count x T) : S = T := by
  classical
  rw [Multiset.ext]
  intro x
  by_cases hx : x ∈ F.toFinset
  · exact h x hx
  · have hxS : x ∉ S := by
      intro hmem
      exact hx ((Multiset.mem_toFinset).mpr (Multiset.mem_of_le hS hmem))
    have hxT : x ∉ T := by
      intro hmem
      exact hx ((Multiset.mem_toFinset).mpr (Multiset.mem_of_le hT hmem))
    rw [Multiset.count_eq_zero_of_notMem hxS, Multiset.count_eq_zero_of_notMem hxT]

lemma card_normalizedFactors_image_le_divisors (N : ℕ) (hN : N ≠ 0)
    (W : Finset (Multiset GaussianInt))
    (hW : ∀ S ∈ W, ∃ w : GaussianInt, natNorm w = N ∧ normalizedFactors w = S) :
    W.card ≤ N.divisors.card := by
  classical
  let g : Multiset GaussianInt → ℕ := fun S =>
    ∏ p ∈ N.primeFactors, p ^ Multiset.count (q p) S
  have hg_mem : ∀ S ∈ W, g S ∈ N.divisors := by
    intro S hS
    obtain ⟨w, hw, hSw⟩ := hW S hS
    have ha : ∀ p ∈ N.primeFactors, Multiset.count (q p) S ≤ N.factorization p := by
      intro p hp
      rw [← hSw]
      exact count_q_le_factorization N hN hw hp
    have hdvdprod : (∏ p ∈ N.primeFactors, p ^ Multiset.count (q p) S) ∣
        (∏ p ∈ N.primeFactors, p ^ N.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => pow_dvd_pow p (ha p hp))
    have hEq : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
      (nat_eq_prod_factorization N hN).symm
    have hdvd : g S ∣ N := hEq ▸ hdvdprod
    exact Nat.mem_divisors.mpr ⟨hdvd, hN⟩
  have hg_inj : Set.InjOn g (W : Set (Multiset GaussianInt)) := by
    intro S hS T hT hg
    obtain ⟨wS, hwS, hSw⟩ := hW S hS
    obtain ⟨wT, hwT, hTw⟩ := hW T hT
    have hcount_eq : ∀ p ∈ N.primeFactors,
        Multiset.count (q p) S = Multiset.count (q p) T := by
      intro p hp
      have hg' : (∏ p ∈ N.primeFactors, p ^ Multiset.count (q p) S) =
          (∏ p ∈ N.primeFactors, p ^ Multiset.count (q p) T) := hg
      exact prod_prime_pow_inj (fun p hp => Nat.prime_of_mem_primeFactors hp) hg' p hp
    have hcount_all : ∀ x ∈ (normalizedFactors (N : GaussianInt)).toFinset,
        Multiset.count x S = Multiset.count x T := by
      intro x hx
      rw [normalizedFactors_toFinset_eq_biUnion N hN, Finset.mem_biUnion] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_cases h3 : p % 4 = 3
      · have hxq : x = q p := (mem_supp_iff_of_eq_three hp h3).mp hxp
        rw [hxq]
        exact hcount_eq p hp
      · have hxqr : x = q p ∨ x = r p := (mem_supp_iff_of_ne_three hp h3).mp hxp
        by_cases hp2 : p = 2
        · have hqr : q p = r p := by
            subst p
            exact q_two_eq_r_two
          rcases hxqr with hxq | hxr
          · rw [hxq]
            exact hcount_eq p hp
          · rw [hxr, ← hqr]
            exact hcount_eq p hp
        · have hsumS : Multiset.count (q p) S + Multiset.count (r p) S =
              N.factorization p := by
            have h := exp_eq_factorization N hN hwS hp
            rw [if_neg hp2, if_neg h3] at h
            rw [hSw] at h
            exact h
          have hsumT : Multiset.count (q p) T + Multiset.count (r p) T =
              N.factorization p := by
            have h := exp_eq_factorization N hN hwT hp
            rw [if_neg hp2, if_neg h3] at h
            rw [hTw] at h
            exact h
          have hb_eq : Multiset.count (r p) S = Multiset.count (r p) T := by
            have hq := hcount_eq p hp
            omega
          rcases hxqr with hxq | hxr
          · rw [hxq]
            exact hcount_eq p hp
          · rw [hxr]
            exact hb_eq
    have hleS : normalizedFactors wS ≤ normalizedFactors (N : GaussianInt) :=
      normalizedFactors_le_of_natNorm hN hwS
    have hleT : normalizedFactors wT ≤ normalizedFactors (N : GaussianInt) :=
      normalizedFactors_le_of_natNorm hN hwT
    have hcount_all' : ∀ x ∈ (normalizedFactors (N : GaussianInt)).toFinset,
        Multiset.count x (normalizedFactors wS) =
          Multiset.count x (normalizedFactors wT) := by
      intro x hx
      have := hcount_all x hx
      rwa [← hSw, ← hTw] at this
    have hSeq : normalizedFactors wS = normalizedFactors wT :=
      eq_of_counts_eq_on_support hleS hleT hcount_all'
    rw [← hSw, ← hTw, hSeq]
  have himg : (W.image g).card = W.card := Finset.card_image_of_injOn hg_inj
  have hsub : W.image g ⊆ N.divisors := by
    intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    exact hg_mem S hS
  calc W.card = (W.image g).card := himg.symm
    _ ≤ N.divisors.card := Finset.card_le_card hsub

lemma pair_fiber_card_le_four (w : GaussianInt) (A : Finset (ℤ × ℤ))
    (hassoc : ∀ p ∈ A, Associated (⟨p.1, p.2⟩ : GaussianInt) w) : A.card ≤ 4 := by
  classical
  have hmem : ∀ p ∈ A,
      (⟨p.1, p.2⟩ : GaussianInt) ∈
        ({w, -w, (⟨0, 1⟩ : GaussianInt) * w, -((⟨0, 1⟩ : GaussianInt) * w)} :
          Finset GaussianInt) := by
    intro p hp
    rcases GaussConic.associated_eq_four (hassoc p hp) with h | h | h | h <;> simp [h]
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) (A : Set (ℤ × ℤ)) := by
    intro a ha b hb heq
    exact GaussConic.toGauss_inj heq
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : A.image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) ⊆
      ({w, -w, (⟨0, 1⟩ : GaussianInt) * w, -((⟨0, 1⟩ : GaussianInt) * w)} :
        Finset GaussianInt) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hmem p hp
  have hcard4 : ({w, -w, (⟨0, 1⟩ : GaussianInt) * w,
      -((⟨0, 1⟩ : GaussianInt) * w)} : Finset GaussianInt).card ≤ 4 := by
    have heq : ({w, -w, (⟨0, 1⟩ : GaussianInt) * w,
        -((⟨0, 1⟩ : GaussianInt) * w)} : Finset GaussianInt) =
        {w} ∪ {-w} ∪ {(⟨0, 1⟩ : GaussianInt) * w} ∪
          {-((⟨0, 1⟩ : GaussianInt) * w)} := by
      ext x; simp
    rw [heq]
    have a := Finset.card_union_le ({w} : Finset GaussianInt) ({-w} : Finset GaussianInt)
    have b := Finset.card_union_le (({w} : Finset GaussianInt) ∪ {-w})
      ({(⟨0, 1⟩ : GaussianInt) * w} : Finset GaussianInt)
    have c := Finset.card_union_le (({w} : Finset GaussianInt) ∪ {-w} ∪
      {(⟨0, 1⟩ : GaussianInt) * w}) ({-((⟨0, 1⟩ : GaussianInt) * w)} : Finset GaussianInt)
    simp only [Finset.card_singleton] at a b c
    omega
  exact (Finset.card_le_card hsub).trans hcard4

/-- **Main bound**: a finite set of integer solutions of `x² + y² = N` has at most
`4 * τ(N)` elements. -/
theorem sq_add_sq_card_le_four_mul_divisors (N : ℕ) (hN : N ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)) :
    S.card ≤ 4 * N.divisors.card := by
  classical
  let z : ℤ × ℤ → GaussianInt := fun p => (⟨p.1, p.2⟩ : GaussianInt)
  have hz_norm : ∀ p ∈ S, natNorm (z p) = N := by
    intro p hp
    exact natNorm_mk_eq_of_sq_add_sq (hmem p hp)
  have hz0 : ∀ p ∈ S, z p ≠ 0 := by
    intro p hp hzero
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have h1 : natNorm (z p) = N := hz_norm p hp
    rw [hzero] at h1
    simp [natNorm] at h1
    omega
  let f : ℤ × ℤ → Multiset GaussianInt := fun p => normalizedFactors (z p)
  let W : Finset (Multiset GaussianInt) := S.image f
  have hW : ∀ A ∈ W, ∃ w : GaussianInt, natNorm w = N ∧ normalizedFactors w = A := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨z p, hz_norm p hp, rfl⟩
  have hWcard : W.card ≤ N.divisors.card :=
    card_normalizedFactors_image_le_divisors N hN W hW
  have hfiber : ∀ A ∈ W, (S.filter (fun p => f p = A)).card ≤ 4 := by
    intro A hA
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hA
    refine pair_fiber_card_le_four (z p0) (S.filter (fun p => f p = f p0)) ?_
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have heq : f p = f p0 := (Finset.mem_filter.mp hp).2
    have hzp : (⟨p.1, p.2⟩ : GaussianInt) = z p := rfl
    rw [hzp]
    exact (associated_iff_normalizedFactors_eq_normalizedFactors (hz0 p hpS) (hz0 p0 hp0)).mpr heq
  have hfW : ∀ p ∈ S, f p ∈ W := fun p hp => Finset.mem_image_of_mem f hp
  calc S.card = ∑ A ∈ W, (S.filter (fun p => f p = A)).card :=
        Finset.card_eq_sum_card_fiberwise hfW
    _ ≤ ∑ _A ∈ W, 4 := Finset.sum_le_sum hfiber
    _ = 4 * W.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 4 * N.divisors.card := Nat.mul_le_mul_left 4 hWcard

/-- The positive-box version: the number of pairs in `[1,M]²` with `x² + y² = N` is
at most `4 * τ(N)`. -/
theorem pi_sq_add_sq_card_le_four_mul_divisors (M N : ℕ) (hN : N ≠ 0) :
    (((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
      (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 = N)).card ≤ 4 * N.divisors.card := by
  classical
  let A : Finset (ℕ × ℕ) := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
    (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 = N)
  let castP : ℕ × ℕ → ℤ × ℤ := fun p => ((p.1 : ℤ), (p.2 : ℤ))
  let T : Finset (ℤ × ℤ) := A.image castP
  have hinj : Set.InjOn castP (A : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have h1 : (p.1 : ℤ) = (q.1 : ℤ) := congrArg Prod.fst hpq
    have h2 : (p.2 : ℤ) = (q.2 : ℤ) := congrArg Prod.snd hpq
    exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2)
  have hcard : T.card = A.card := Finset.card_image_of_injOn hinj
  have hmemT : ∀ q ∈ T, q.1 ^ 2 + q.2 ^ 2 = (N : ℤ) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have h := (Finset.mem_filter.mp hp).2
    dsimp [castP]
    exact_mod_cast h
  have hmain := sq_add_sq_card_le_four_mul_divisors N hN T hmemT
  rw [← hcard]
  exact hmain

/-- The case `k = s²`: the number of integer solutions of `v² + s² * u² = N`
is at most `4 * τ(N)` (for `s ≠ 0`). -/
theorem sq_add_sq_mul_sq_card_le_four_mul_divisors (s : ℕ) (hs : s ≠ 0)
    (N : ℕ) (hN : N ≠ 0) (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.1 ^ 2 + (s : ℤ) ^ 2 * p.2 ^ 2 = (N : ℤ)) :
    S.card ≤ 4 * N.divisors.card := by
  classical
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, (s : ℤ) * p.2)
  let T : Finset (ℤ × ℤ) := S.image g
  have hginj : Set.InjOn g (S : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    dsimp [g] at hpq
    injection hpq with h1 h2
    have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs
    have h3 : p.2 = q.2 := mul_left_cancel₀ hs' h2
    exact Prod.ext h1 h3
  have hcard : T.card = S.card := Finset.card_image_of_injOn hginj
  have hmemT : ∀ q ∈ T, q.1 ^ 2 + q.2 ^ 2 = (N : ℤ) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    dsimp [g]
    have hp' := hmem p hp
    have hsq : ((s : ℤ) * p.2) ^ 2 = (s : ℤ) ^ 2 * p.2 ^ 2 := by ring
    rw [hsq]
    exact hp'
  have hmain := sq_add_sq_card_le_four_mul_divisors N hN T hmemT
  rw [hcard] at hmain
  exact hmain

end DefiniteBound
