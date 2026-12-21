import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Elementary lemmas for the gn19 conditional-study notes

This file formalises the finite combinatorial core of
`notes_gn19_cond.md`, Section 8 (L1--L4, L6, and the exact finite
identity behind L7), including the square-index prime gap estimate L4
(which also doubles as Lemma 1.3 of the notes).

All statements are self-contained finite inequalities.  No analytic
input (prime number theorem, Hardy--Littlewood, etc.) is used.
-/

noncomputable section

open scoped Classical Pointwise Combinatorics.Additive

namespace Gn19Lemmas

open Finset

/-- The representation function `r_{B,C}(n) = #{(b,c) ∈ B × C : b+c=n}`. -/
def reprCount (B C : Finset ℤ) (n : ℤ) : ℕ :=
  ((B ×ˢ C).filter fun x : ℤ × ℤ => x.1 + x.2 = n).card

/-- The difference multiplicity `r_{B-B}(h) = #{(b,b') ∈ B² : b-b'=h}`. -/
def diffCount (B : Finset ℤ) (h : ℤ) : ℕ :=
  ((B ×ˢ B).filter fun x : ℤ × ℤ => x.1 - x.2 = h).card

private lemma diffCount_swap (C : Finset ℤ) (h : ℤ) :
    ((C ×ˢ C).filter fun x : ℤ × ℤ => x.2 - x.1 = h).card = diffCount C h := by
  rw [diffCount]
  refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
  · intro x _ y _ hxy
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.2 hxy.1
  · intro y hy
    refine ⟨(y.2, y.1), ?_, ?_⟩
    · rcases y with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hy ⊢
      exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
    · rfl

/-! ## L1: Cauchy--Schwarz support versus second moment -/

/-- **L1.** For finite sets `B, C ⊆ ℤ`,
`|B+C| * ∑_n r(n)² ≥ (|B| |C|)²`, the division-free form of
`|B+C| ≥ |B|² |C|² / ∑_n r(n)²`. -/
theorem L1_support_mul_second_moment_ge (B C : Finset ℤ) :
    (B.card * C.card) ^ 2 ≤
      (B + C).card * ∑ n ∈ B + C, (reprCount B C n) ^ 2 := by
  have hsum : (∑ n ∈ B + C, reprCount B C n) = B.card * C.card := by
    rw [Finset.add_def]
    simp only [reprCount]
    rw [← Finset.card_eq_sum_card_image (s := B ×ˢ C)
      (f := fun x : ℤ × ℤ => x.1 + x.2)]
    rw [Finset.card_product]
  have hcs := sq_sum_le_card_mul_sum_sq (s := B + C)
    (f := fun n => reprCount B C n)
  simpa [hsum] using hcs

/-! ## L2: second moment equals difference energy -/

/-- **L2 (quadruple/energy form).** Mathlib's `addEnergy B C`, the number
of quadruples `(b₁,b₂,c₁,c₂) ∈ B² × C²` with `b₁+c₁=b₂+c₂`, equals
`∑_h r_{B-B}(h) r_{C-C}(h)`. -/
theorem L2_addEnergy_eq_difference_sum (B C : Finset ℤ) :
    Finset.addEnergy B C =
      ∑ h ∈ B - B, diffCount B h * diffCount C h := by
  classical
  let D : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((B ×ˢ B) ×ˢ (C ×ˢ C)).filter
      (fun x => x.1.1 - x.1.2 = x.2.2 - x.2.1)
  have hD : D.card =
      ∑ h ∈ B - B, diffCount B h * diffCount C h := by
    have hmaps :
        (D : Set ((ℤ × ℤ) × (ℤ × ℤ))).MapsTo
          (fun x => x.1.1 - x.1.2) ((B - B : Finset ℤ) : Set ℤ) := by
      intro x hx
      simp only [D, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
      exact Finset.sub_mem_sub hx.1.1.1 hx.1.1.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl ?_
    intro h hh
    rw [diffCount, ← diffCount_swap C h, ← Finset.card_product]
    congr 1
    ext x
    rcases x with ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
    simp only [D, Finset.mem_filter, Finset.mem_product, diffCount, and_assoc]
    constructor
    · rintro ⟨hb₁, hb₂, hc₁, hc₂, heq, hx⟩
      exact ⟨hb₁, hb₂, hx, hc₁, hc₂, by omega⟩
    · rintro ⟨hb₁, hb₂, hx, hc₁, hc₂, hy⟩
      exact ⟨hb₁, hb₂, hc₁, hc₂, by omega, hx⟩
  have hE : Finset.addEnergy B C = D.card := by
    unfold Finset.addEnergy
    congr 1
    ext x
    rcases x with ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
    simp only [D, Finset.mem_filter]
    constructor
    · rintro ⟨hx, heq⟩
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx, by omega⟩
  rw [hE, hD]

/-- **L2.** The second moment of the representation function equals the
difference-energy sum:
`∑_n r(n)² = ∑_h r_{B-B}(h) r_{C-C}(h)`. -/
theorem L2_second_moment_eq_difference_sum (B C : Finset ℤ) :
    (∑ n ∈ B + C, (reprCount B C n) ^ 2) =
      ∑ h ∈ B - B, diffCount B h * diffCount C h := by
  have hAdd : Finset.addEnergy B C =
      ∑ n ∈ B + C, (reprCount B C n) ^ 2 := by
    simpa [reprCount] using Finset.addEnergy_eq_sum_sq' B C
  rw [← hAdd]
  exact L2_addEnergy_eq_difference_sum B C

/-! ## L3: Chebyshev support bound -/

/-- **L3.** If `∑_{n∈N} (R(n)-μ)² ≤ η μ² |N|` and `μ > 0`, then at most
`η |N|` points of `N` satisfy `R(n)=0`.  (Nonnegativity of `R` and
`η < 1` are not needed for this one-sided Chebyshev argument.) -/
theorem L3_chebyshev_support_bound {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (R : ι → ℝ) (μ η : ℝ) (hμ : 0 < μ)
    (hvar : ∑ n ∈ N, (R n - μ) ^ 2 ≤ η * μ ^ 2 * (N.card : ℝ)) :
    ((N.filter fun n => R n = 0).card : ℝ) ≤ η * (N.card : ℝ) := by
  classical
  let bad := N.filter fun n => R n = 0
  have hterm : ∀ n ∈ bad, (R n - μ) ^ 2 = μ ^ 2 := by
    intro n hn
    have hn0 : R n = 0 := (Finset.mem_filter.mp hn).2
    rw [hn0]
    ring
  have hsum_bad : ∑ n ∈ bad, (R n - μ) ^ 2 = (bad.card : ℝ) * μ ^ 2 := by
    rw [Finset.sum_congr rfl hterm]
    simp [mul_comm]
  have hle1 : ∑ n ∈ bad, (R n - μ) ^ 2 ≤ ∑ n ∈ N, (R n - μ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro n hn hnot
    positivity
  have hbad_mul : (bad.card : ℝ) * μ ^ 2 ≤ η * μ ^ 2 * (N.card : ℝ) := by
    calc
      (bad.card : ℝ) * μ ^ 2 = ∑ n ∈ bad, (R n - μ) ^ 2 := hsum_bad.symm
      _ ≤ ∑ n ∈ N, (R n - μ) ^ 2 := hle1
      _ ≤ η * μ ^ 2 * (N.card : ℝ) := hvar
  have hbad_mul' : (bad.card : ℝ) * μ ^ 2 ≤
      (η * (N.card : ℝ)) * μ ^ 2 := by
    calc
      (bad.card : ℝ) * μ ^ 2 ≤ η * μ ^ 2 * (N.card : ℝ) := hbad_mul
      _ = (η * (N.card : ℝ)) * μ ^ 2 := by ring
  exact le_of_mul_le_mul_right hbad_mul' (sq_pos_of_ne_zero hμ.ne')

/-! ## L4: gap lower bound for square-index primes -/

private lemma two_le_nth_prime_succ_sub (m : ℕ) (hm : 1 ≤ m) :
    2 ≤ Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m := by
  have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
  have hm_ne_zero : m ≠ 0 := by omega
  have hpm_ne_two : Nat.nth Nat.Prime m ≠ 2 := by
    intro h2
    have hEq : Nat.nth Nat.Prime m = Nat.nth Nat.Prime 0 := by
      rw [h2, Nat.nth_prime_zero_eq_two]
    have hm0 : m = 0 := Nat.nth_injective Nat.infinite_setOfPred_prime hEq
    omega
  have hpm1_ne_two : Nat.nth Nat.Prime (m + 1) ≠ 2 := by
    intro h2
    have hEq : Nat.nth Nat.Prime (m + 1) = Nat.nth Nat.Prime 0 := by
      rw [h2, Nat.nth_prime_zero_eq_two]
    have hm10 : m + 1 = 0 := Nat.nth_injective Nat.infinite_setOfPred_prime hEq
    omega
  have hodd_m : Odd (Nat.nth Nat.Prime m) :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m).odd_of_ne_two hpm_ne_two
  have hodd_m1 : Odd (Nat.nth Nat.Prime (m + 1)) :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m + 1)).odd_of_ne_two hpm1_ne_two
  obtain ⟨a, ha⟩ := hodd_m
  obtain ⟨b, hb⟩ := hodd_m1
  omega

private lemma two_mul_sub_le_nth_prime_sub {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * (b - a) ≤ Nat.nth Nat.Prime b - Nat.nth Nat.Prime a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hmain : ∀ d : ℕ,
      2 * d ≤ Nat.nth Nat.Prime (a + d) - Nat.nth Nat.Prime a := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep := two_le_nth_prime_succ_sub (a + d) (by omega)
        have hmono_a : Nat.nth Nat.Prime a ≤ Nat.nth Nat.Prime (a + d) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
        have hmono_ad :
            Nat.nth Nat.Prime (a + d) ≤ Nat.nth Nat.Prime (a + d + 1) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
        calc
          2 * (d + 1) = 2 * d + 2 := by omega
          _ ≤ (Nat.nth Nat.Prime (a + d) - Nat.nth Nat.Prime a) +
                (Nat.nth Nat.Prime (a + d + 1) -
                  Nat.nth Nat.Prime (a + d)) := add_le_add ih hstep
          _ = Nat.nth Nat.Prime (a + d + 1) - Nat.nth Nat.Prime a := by omega
  have hd : a + d - a = d := by omega
  simpa [hd] using hmain d

/-- **L4 / Lemma 1.3.** For `j ≥ 2`, the gap between the primes in
positions `j²` and `(j+1)²` (one-based numbering) is at least
`2(2j+1)`.  In zero-based `Nat.nth` notation this is the statement below. -/
theorem L4_squareIndexPrime_gap (j : ℕ) (hj : 2 ≤ j) :
    2 * (2 * j + 1) ≤
      Nat.nth Nat.Prime ((j + 1) ^ 2 - 1) -
        Nat.nth Nat.Prime (j ^ 2 - 1) := by
  have hj_sq : 4 ≤ j ^ 2 := by
    calc
      4 = 2 * 2 := rfl
      _ ≤ j * j := Nat.mul_le_mul hj hj
      _ = j ^ 2 := by ring
  have ha : 1 ≤ j ^ 2 - 1 := by omega
  have hexp : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  have hle : j ^ 2 - 1 ≤ (j + 1) ^ 2 - 1 := by omega
  have hsub : ((j + 1) ^ 2 - 1) - (j ^ 2 - 1) = 2 * j + 1 := by omega
  have hmain := two_mul_sub_le_nth_prime_sub (a := j ^ 2 - 1)
    (b := (j + 1) ^ 2 - 1) ha hle
  simpa [hsub] using hmain

/-! ## L6: abstract second-moment criterion -/

/-- **L6.** Abstract two-step second-moment criterion behind Theorem B.

`Good n` is the target representation predicate (for instance
`∃ a ∈ A, Nat.Prime (n-a)`); `r n` is the sharp representation count,
`R n` the weighted von Mangoldt sum, `R2 n` its prime-power contribution,
and `L` a logarithmic scale (in the notes, `L = log(4X)`).

Under the variance bound, the lower bound `s n ≥ sMin`, the decomposition
`R n ≤ R2 n + L * r n`, and the prime-power exception estimate, the number
of failures of `Good` is at most `(4η/sMin² + θ)|N|`; outside the
Chebyshev exception and prime-power exception, `r n ≥ sMin k / (4L)`. -/
theorem L6_abstract_second_moment {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good]
    (s R R2 r : ι → ℝ) (k sMin η θ L : ℝ)
    (hk : 0 < k) (hs : 0 < sMin) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, sMin ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => sMin * k / 4 ≤ R2 n).card : ℝ) ≤
      θ * (N.card : ℝ))
    (hgood : ∀ n ∈ N, 0 < r n → Good n) :
    ((N.filter fun n => ¬ Good n).card : ℝ) ≤
        (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) ∧
      ∀ n ∈ N, |R n - s n * k| < sMin * k / 2 →
        R2 n < sMin * k / 4 → sMin * k / (4 * L) ≤ r n := by
  classical
  let c : ℝ := sMin * k / 2
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  let B1 : Finset ι := N.filter fun n => c ≤ |R n - s n * k|
  have hB1_bound : (B1.card : ℝ) ≤
      (4 * η / sMin ^ 2) * (N.card : ℝ) := by
    have hsum1 : (B1.card : ℝ) * c ^ 2 ≤
        ∑ n ∈ N, (R n - s n * k) ^ 2 := by
      calc
        (B1.card : ℝ) * c ^ 2 = ∑ _n ∈ B1, c ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B1, (R n - s n * k) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hn' : n ∈ N ∧ c ≤ |R n - s n * k| := by
            simpa [B1] using hn
          have hle_abs : c ≤ |R n - s n * k| := hn'.2
          have hsq := pow_le_pow_left₀ hcpos.le hle_abs 2
          simpa [sq_abs] using hsq
        _ ≤ ∑ n ∈ N, (R n - s n * k) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) ?_
          intro n hn hnot
          positivity
    have hB1_mul : (B1.card : ℝ) * c ^ 2 ≤
        η * k ^ 2 * (N.card : ℝ) := le_trans hsum1 hvar
    have hc_sq : c ^ 2 = sMin ^ 2 * k ^ 2 / 4 := by
      dsimp [c]
      field_simp [hk.ne', hs.ne']
      ring
    have hrhs : (4 * η / sMin ^ 2 * (N.card : ℝ)) * c ^ 2 =
        η * k ^ 2 * (N.card : ℝ) := by
      rw [hc_sq]
      field_simp [hs.ne']
    have hmul : (B1.card : ℝ) * c ^ 2 ≤
        (4 * η / sMin ^ 2 * (N.card : ℝ)) * c ^ 2 := by
      simpa [hrhs] using hB1_mul
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hcpos)
  have hrem : ∀ n ∈ N, |R n - s n * k| < c →
      R2 n < sMin * k / 4 → sMin * k / (4 * L) ≤ r n := by
    intro n hn hdev hR2
    have hsk_le : sMin * k ≤ s n * k :=
      mul_le_mul_of_nonneg_right (hs_ge n hn) hk.le
    have hlow : c < R n := by
      have hleft : -c < R n - s n * k := (abs_lt.mp hdev).1
      dsimp [c] at hleft ⊢
      linarith
    have hR_gt : sMin * k / 4 < R n - R2 n := by
      dsimp [c] at hlow
      linarith
    have hLr : sMin * k / 4 < L * r n := by
      have hdecomp_n := hdecomp n hn
      linarith
    have hdiv_lt : sMin * k / (4 * L) < r n := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * L)]
      have h4 : sMin * k < 4 * (L * r n) := by linarith
      nlinarith
    exact le_of_lt hdiv_lt
  let B2 : Finset ι := N.filter fun n => sMin * k / 4 ≤ R2 n
  have hB2_bound : (B2.card : ℝ) ≤ θ * (N.card : ℝ) := by
    simpa [B2] using hbadpow
  let Bad : Finset ι := N.filter fun n => ¬ Good n
  have hBad_subset : Bad ⊆ B1 ∪ B2 := by
    intro n hn
    have hnN : n ∈ N := (Finset.mem_filter.mp hn).1
    have hnotGood : ¬ Good n := (Finset.mem_filter.mp hn).2
    by_contra hnot
    have hnotB1 : n ∉ B1 := fun h => hnot (Finset.mem_union_left _ h)
    have hnotB2 : n ∉ B2 := fun h => hnot (Finset.mem_union_right _ h)
    have hdev : |R n - s n * k| < c := by
      by_contra hge
      exact hnotB1 (by
        simp only [B1, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hR2 : R2 n < sMin * k / 4 := by
      by_contra hge
      exact hnotB2 (by
        simp only [B2, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hr_ge : sMin * k / (4 * L) ≤ r n := hrem n hnN hdev hR2
    have hrpos_threshold : 0 < sMin * k / (4 * L) := by positivity
    have hrpos : 0 < r n := lt_of_lt_of_le hrpos_threshold hr_ge
    exact hnotGood (hgood n hnN hrpos)
  have hcard_nat : Bad.card ≤ B1.card + B2.card :=
    le_trans (Finset.card_le_card hBad_subset) (Finset.card_union_le B1 B2)
  have hcard : (Bad.card : ℝ) ≤
      (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by
    calc
      (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
        exact_mod_cast hcard_nat
      _ ≤ (4 * η / sMin ^ 2) * (N.card : ℝ) + θ * (N.card : ℝ) :=
        add_le_add hB1_bound hB2_bound
      _ = (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by ring
  refine ⟨?_, ?_⟩
  · simpa [Bad] using hcard
  · intro n hn hdev hR2
    exact hrem n hn hdev hR2

/-! ## L7: discrete energy/congruence expansion -/

/-- Number of ordered pairs `(a,a') ∈ A²` with `a-a'=h`, `h > 0`
(the one-sided part of `r_A(h;X)`). -/
def posDiffCount (A : Finset ℕ) (h : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x : ℕ × ℕ => x.1 = x.2 + h).card

/-- Number of elements of `A` in the residue class `b mod d`. -/
def residueCount (A : Finset ℕ) (d b : ℕ) : ℕ :=
  (A.filter fun a : ℕ => a % d = b).card

/-- Odd squarefree divisors of `h`. -/
def oddSquarefreeDivisors (h : ℕ) : Finset ℕ :=
  (Nat.divisors h).filter fun d => Odd d ∧ Squarefree d

/-- The squarefree-divisor weight `∏_{p|d} 1/(p-2)`. -/
def divWeight (d : ℕ) : ℚ :=
  ∏ p ∈ d.primeFactors, (((p : ℚ) - 2)⁻¹)

/-- The odd-prime divisor weight `∏_{p|h, p>2} (p-1)/(p-2)`. -/
def singWeight (h : ℕ) : ℚ :=
  ∏ p ∈ h.primeFactors.filter (fun p => 2 < p),
    ((p : ℚ) - 1) / ((p : ℚ) - 2)

/-- Number of ordered, strictly decreasing pairs whose positive difference
is divisible by `d`. -/
def posDivPairs (A : Finset ℕ) (d : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x : ℕ × ℕ => x.2 < x.1 ∧ d ∣ (x.1 - x.2)).card

private lemma odd_prod_of_prime_gt_two {t : Finset ℕ}
    (h : ∀ p ∈ t, p.Prime ∧ 2 < p) : Odd (∏ p ∈ t, p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
      rw [Finset.prod_insert hp]
      have hp' : p.Prime ∧ 2 < p := h p (Finset.mem_insert_self p t)
      have ht' : ∀ q ∈ t, q.Prime ∧ 2 < q := by
        intro q hq
        exact h q (Finset.mem_insert_of_mem hq)
      exact (hp'.1.odd_of_ne_two (by omega)).mul (ih ht')

/-- The divisor-weight generating identity behind L7:
`∏_{p | h, p > 2} (p-1)/(p-2) = ∑_{d | h odd squarefree} ∏_{p | d} 1/(p-2)`. -/
lemma singWeight_eq_sum_divWeight {h : ℕ} (hh : h ≠ 0) :
    singWeight h = ∑ d ∈ oddSquarefreeDivisors h, divWeight d := by
  classical
  let S : Finset ℕ := h.primeFactors.filter fun p => 2 < p
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hSgt : ∀ p ∈ S, 2 < p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hfactor : ∀ p ∈ S,
      ((p : ℚ) - 1) / ((p : ℚ) - 2) = 1 + ((p : ℚ) - 2)⁻¹ := by
    intro p hp
    have hp3 : (3 : ℚ) ≤ (p : ℚ) := by
      have hpgt : 2 < p := hSgt p hp
      exact_mod_cast (by omega : 3 ≤ p)
    have hden : (p : ℚ) - 2 ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hpow :
      singWeight h = ∑ t ∈ S.powerset, ∏ p ∈ t, (((p : ℚ) - 2)⁻¹) := by
    unfold singWeight
    change ∏ p ∈ S, ((p : ℚ) - 1) / ((p : ℚ) - 2) = _
    rw [Finset.prod_congr rfl hfactor, Finset.prod_one_add]
  let prodSet : Finset ℕ := S.powerset.image fun t => ∏ p ∈ t, p
  have hprodInj :
      Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p)
        (↑S.powerset : Set (Finset ℕ)) := by
    intro t ht u hu htu
    have htS : t ⊆ S := Finset.mem_powerset.mp ht
    have huS : u ⊆ S := Finset.mem_powerset.mp hu
    have hpt : (∏ p ∈ t, p).primeFactors = t :=
      Nat.primeFactors_prod fun p hp => hSprime p (htS hp)
    have hpu : (∏ p ∈ u, p).primeFactors = u :=
      Nat.primeFactors_prod fun p hp => hSprime p (huS hp)
    have htu' : (∏ p ∈ t, p) = (∏ p ∈ u, p) := htu
    rw [← hpt, ← hpu, htu']
  have hprodSet_eq : prodSet = oddSquarefreeDivisors h := by
    ext d
    simp only [prodSet, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htS : t ⊆ S := Finset.mem_powerset.mp ht
      have htprime : ∀ p ∈ t, p.Prime := fun p hp => hSprime p (htS hp)
      have htgt : ∀ p ∈ t, 2 < p := fun p hp => hSgt p (htS hp)
      have hsubpf : t ⊆ h.primeFactors := fun p hp =>
        (Finset.mem_filter.mp (htS hp)).1
      have hdivAll : (∏ p ∈ t, p) ∣ ∏ p ∈ h.primeFactors, p := by
        simpa using Finset.prod_dvd_prod_of_subset t h.primeFactors
          (fun p => p) hsubpf
      have hdvd : (∏ p ∈ t, p) ∣ h :=
        dvd_trans hdivAll (Nat.prod_primeFactors_dvd h)
      have hsf : Squarefree (∏ p ∈ t, p) :=
        (Nat.squarefree_prod_primeFactors h).squarefree_of_dvd hdivAll
      have hodd : Odd (∏ p ∈ t, p) :=
        odd_prod_of_prime_gt_two fun p hp => ⟨htprime p hp, htgt p hp⟩
      simp only [oddSquarefreeDivisors, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdvd, hh⟩, hodd, hsf⟩
    · intro hd
      simp only [oddSquarefreeDivisors, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, -⟩, hodd, hsf⟩ := hd
      have htprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors hp
      refine ⟨d.primeFactors, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro p hp
        have hpprime : p.Prime := htprime p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hph : p ∣ h := dvd_trans hpd hdvd
        have hpne2 : p ≠ 2 := by
          intro hp2
          subst p
          exact hodd.not_two_dvd_nat hpd
        simp only [S, Finset.mem_filter, Nat.mem_primeFactors, hh, ne_eq, not_false_eq_true,
          and_true, and_assoc]
        have hpge2 : 2 ≤ p := hpprime.two_le
        exact ⟨hpprime, hph, by omega⟩
      · exact Nat.prod_primeFactors_of_squarefree hsf
  have hsum :
      (∑ t ∈ S.powerset, ∏ p ∈ t, (((p : ℚ) - 2)⁻¹)) =
        ∑ d ∈ prodSet, divWeight d := by
    symm
    change (∑ d ∈ S.powerset.image (fun t : Finset ℕ => ∏ p ∈ t, p), divWeight d) =
      ∑ t ∈ S.powerset, ∏ p ∈ t, (((p : ℚ) - 2)⁻¹)
    rw [Finset.sum_image hprodInj]
    refine Finset.sum_congr rfl ?_
    intro t ht
    unfold divWeight
    have htS : t ⊆ S := Finset.mem_powerset.mp ht
    rw [Nat.primeFactors_prod fun p hp => hSprime p (htS hp)]
  rw [hpow, hsum, hprodSet_eq]

/-- Counting same-residue ordered pairs by residue classes:
`#{(a,a')∈A² : a≡a' (mod d)} = ∑_b n_A(b;d)²`. -/
lemma card_sameResiduePairs_eq_sum_residueCount_sq (A : Finset ℕ) {d : ℕ}
    (hd : 0 < d) :
    ((A ×ˢ A).filter fun x : ℕ × ℕ => x.1 % d = x.2 % d).card =
      ∑ b ∈ Finset.range d, (residueCount A d b) ^ 2 := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter fun x : ℕ × ℕ => x.1 % d = x.2 % d
  change S.card = _
  have hmaps : (S : Set (ℕ × ℕ)).MapsTo (fun x => x.1 % d) (Finset.range d) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.mod_lt x.1 hd)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl ?_
  intro b hb
  simp only [sq, residueCount]
  rw [← Finset.card_product]
  congr 1
  ext x
  rcases x with ⟨a, a'⟩
  simp only [S, residueCount, Finset.mem_filter, Finset.mem_product, and_assoc]
  constructor
  · rintro ⟨ha, ha', hmod, hb1⟩
    refine ⟨ha, hb1, ha', ?_⟩
    omega
  · rintro ⟨ha, hb1, ha', hb2⟩
    exact ⟨ha, ha', by rw [hb1, hb2], hb1⟩

/-- Fiberwise sum: `∑_{1≤h≤X, d|h} r_A(h)⁺` counts ordered decreasing pairs
in `A` whose difference is divisible by `d`. -/
lemma sum_posDiffCount_eq_posDivPairs (A : Finset ℕ) (X d : ℕ)
    (hAX : ∀ a ∈ A, a ≤ X) :
    ∑ h ∈ (Finset.Icc 1 X).filter (fun h => d ∣ h), posDiffCount A h =
      posDivPairs A d := by
  classical
  let H : Finset ℕ := (Finset.Icc 1 X).filter fun h => d ∣ h
  let P : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter fun x : ℕ × ℕ => x.2 < x.1 ∧ d ∣ (x.1 - x.2)
  change (∑ h ∈ H, posDiffCount A h) = P.card
  have hmaps : (P : Set (ℕ × ℕ)).MapsTo (fun x => x.1 - x.2) H := by
    intro x hx
    simp only [P, H, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨ha, ha'⟩, hlt, hdvd⟩ := hx
    refine ⟨⟨?_, ?_⟩, hdvd⟩
    · omega
    · have hle := hAX x.1 ha
      omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl ?_
  intro h hh
  have hI : h ∈ Finset.Icc 1 X := (Finset.mem_filter.mp hh).1
  have hhpos : 0 < h := by
    have := (Finset.mem_Icc.mp hI).1
    omega
  rw [posDiffCount]
  dsimp only [P]
  have hdvd_h : d ∣ h := (Finset.mem_filter.mp hh).2
  rw [Finset.filter_filter]
  symm
  congr 1
  apply Finset.filter_congr
  intro x _
  rcases x with ⟨a, a'⟩
  constructor
  · rintro ⟨⟨hlt, -⟩, hdiff⟩
    omega
  · intro heq
    have hlt : a' < a := by omega
    have hdiff : a - a' = h := by omega
    refine ⟨⟨hlt, ?_⟩, hdiff⟩
    simpa [hdiff] using hdvd_h

/-- Ordered same-residue pairs split into `A.card` diagonal pairs and two
symmetric copies of the decreasing positive-difference pairs. -/
lemma sameResiduePairs_card_eq (A : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    ((A ×ˢ A).filter fun x : ℕ × ℕ => x.1 % d = x.2 % d).card =
      A.card + 2 * posDivPairs A d := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter fun x : ℕ × ℕ => x.1 % d = x.2 % d
  let Up : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter fun x : ℕ × ℕ => x.2 < x.1 ∧ d ∣ (x.1 - x.2)
  let Down : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter fun x : ℕ × ℕ => x.1 < x.2 ∧ d ∣ (x.2 - x.1)
  change S.card = A.card + 2 * Up.card
  have hdiag_sub : A.diag ⊆ S := by
    intro x hx
    rcases x with ⟨a, b⟩
    simp only [Finset.mem_diag] at hx
    obtain ⟨ha, rfl⟩ := hx
    simp only [S, Finset.mem_filter, Finset.mem_product, and_assoc]
    exact ⟨ha, ha, trivial⟩
  have hOff_eq : S \ A.diag = Up ∪ Down := by
    ext x
    rcases x with ⟨a, b⟩
    simp only [S, Up, Down, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_diag, and_assoc]
    constructor
    · rintro ⟨ha, hb, hmod, hnotdiag⟩
      have hne : a ≠ b := fun h => hnotdiag ⟨ha, h⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        have hdvd : d ∣ b - a := (Nat.modEq_iff_dvd' hlt.le).mp hmod
        exact ⟨ha, hb, hlt, hdvd⟩
      · left
        have hdvd : d ∣ a - b := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
        exact ⟨ha, hb, hgt, hdvd⟩
    · rintro (⟨ha, hb, hgt, hdvd⟩ | ⟨ha, hb, hlt, hdvd⟩)
      · have hmod : b ≡ a [MOD d] := (Nat.modEq_iff_dvd' hgt.le).mpr hdvd
        refine ⟨ha, hb, hmod.symm, ?_⟩
        intro hdiag
        have hab : a = b := hdiag.2
        omega
      · have hmod : a ≡ b [MOD d] := (Nat.modEq_iff_dvd' hlt.le).mpr hdvd
        refine ⟨ha, hb, hmod, ?_⟩
        intro hdiag
        have hab : a = b := hdiag.2
        omega
  have hdisj : Disjoint Up Down := by
    rw [Finset.disjoint_left]
    intro x hxU hxD
    rcases x with ⟨a, b⟩
    simp only [Up, Down, Finset.mem_filter, Finset.mem_product, and_assoc] at hxU hxD
    omega
  have hDown_eq_image :
      Down = Up.image (fun x : ℕ × ℕ => (x.2, x.1)) := by
    ext x
    rcases x with ⟨a, b⟩
    simp only [Down, Up, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hdvd⟩
      refine ⟨(b, a), ?_, ?_⟩
      · simp only [Up, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hb, ha⟩, hlt, hdvd⟩
      · exact ⟨rfl, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      rcases y with ⟨u, v⟩
      simp only [Up, Finset.mem_filter, Finset.mem_product] at hy
      rcases hy with ⟨⟨hu, hv⟩, hlt, hdvd⟩
      rcases hxy with ⟨rfl, rfl⟩
      simp only [Down, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hv, hu⟩, hlt, hdvd⟩
  have hDown_card : Down.card = Up.card := by
    have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.2, x.1)) (↑Up : Set (ℕ × ℕ)) := by
      intro x _ y _ hxy
      rcases x with ⟨a, b⟩
      rcases y with ⟨c, e⟩
      simp only [Prod.mk.injEq] at hxy ⊢
      exact ⟨hxy.2, hxy.1⟩
    rw [hDown_eq_image, Finset.card_image_of_injOn hinj]
  have hOff_card : (S \ A.diag).card + A.card = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hdiag_sub
    simpa using this
  have hOff_decomp : (S \ A.diag).card = Up.card + Down.card := by
    rw [hOff_eq, Finset.card_union_of_disjoint hdisj]
  have hsum : Up.card + Up.card + A.card = S.card := by omega
  omega

/-- **L7 (finite weighted difference/congruence identity).**

For a finite `A ⊆ [0,X]`, written on positive differences (the factor `2`
accounts for the two orientations; when all elements of `A` are odd, every
positive difference is even, so this is exactly the sum over nonzero even
`h` in the notes):

`2 ∑_{h=1}^{X} r_A(h)⁺ ∏_{p|h, p>2}(p-1)/(p-2)`
` = ∑_{d≤X, d odd squarefree} (∏_{p|d} 1/(p-2)) (∑_b n_A(b;d)² - |A|)`.

This is the exact finite core of (5.2); no `O(1)` correction is needed
because diagonal pairs are subtracted exactly. -/
theorem L7_weighted_difference_energy (A : Finset ℕ) (X : ℕ)
    (hAX : ∀ a ∈ A, a ≤ X) :
    (2 : ℚ) * ∑ h ∈ Finset.Icc 1 X,
        (posDiffCount A h : ℚ) * singWeight h =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d),
        divWeight d *
          ((∑ b ∈ Finset.range d, (residueCount A d b : ℚ) ^ 2) -
            (A.card : ℚ)) := by
  classical
  let H : Finset ℕ := Finset.Icc 1 X
  let D : Finset ℕ := (Finset.Icc 1 X).filter fun d => Odd d ∧ Squarefree d
  change (2 : ℚ) * ∑ h ∈ H,
      (posDiffCount A h : ℚ) * singWeight h =
    ∑ d ∈ D, divWeight d *
      ((∑ b ∈ Finset.range d, (residueCount A d b : ℚ) ^ 2) -
        (A.card : ℚ))
  have hdivset : ∀ h ∈ H, oddSquarefreeDivisors h = D.filter (fun d => d ∣ h) := by
    intro h hh
    have hhI : 1 ≤ h ∧ h ≤ X := Finset.mem_Icc.mp hh
    have hpos : 0 < h := by omega
    ext d
    simp only [oddSquarefreeDivisors, D, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_Icc, and_assoc]
    constructor
    · rintro ⟨hdvd, -, hodd, hsf⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hdle : d ≤ h := Nat.le_of_dvd hpos hdvd
      exact ⟨by omega, by omega, hodd, hsf, hdvd⟩
    · rintro ⟨hd1, hdX, hodd, hsf, hdvd⟩
      exact ⟨hdvd, by omega, hodd, hsf⟩
  have hstep1 :
      (2 : ℚ) * ∑ h ∈ H, (posDiffCount A h : ℚ) * singWeight h =
        (2 : ℚ) * ∑ h ∈ H, ∑ d ∈ oddSquarefreeDivisors h,
          divWeight d * (posDiffCount A h : ℚ) := by
    congr 1
    refine Finset.sum_congr rfl ?_
    intro h hh
    have hhpos : 0 < h := by
      have := (Finset.mem_Icc.mp hh).1
      omega
    rw [singWeight_eq_sum_divWeight hhpos.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    ring
  have hstep2 :
      ∑ h ∈ H, ∑ d ∈ oddSquarefreeDivisors h,
          divWeight d * (posDiffCount A h : ℚ) =
        ∑ d ∈ D, divWeight d * (posDivPairs A d : ℚ) := by
    calc
      ∑ h ∈ H, ∑ d ∈ oddSquarefreeDivisors h,
          divWeight d * (posDiffCount A h : ℚ)
        = ∑ h ∈ H, ∑ d ∈ D.filter (fun d => d ∣ h),
            divWeight d * (posDiffCount A h : ℚ) := by
          refine Finset.sum_congr rfl ?_
          intro h hh
          rw [hdivset h hh]
      _ = ∑ h ∈ H, ∑ d ∈ D,
            if d ∣ h then divWeight d * (posDiffCount A h : ℚ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro h hh
          rw [Finset.sum_filter]
      _ = ∑ d ∈ D, ∑ h ∈ H,
            if d ∣ h then divWeight d * (posDiffCount A h : ℚ) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ D, ∑ h ∈ H.filter (fun h => d ∣ h),
            divWeight d * (posDiffCount A h : ℚ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          rw [Finset.sum_filter]
      _ = ∑ d ∈ D, divWeight d * (posDivPairs A d : ℚ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          have hnat := sum_posDiffCount_eq_posDivPairs A X d hAX
          have hnat' : ∑ h ∈ H.filter (fun h => d ∣ h), posDiffCount A h =
              posDivPairs A d := by
            simpa [H] using hnat
          have hQ : (∑ h ∈ H.filter (fun h => d ∣ h),
              (posDiffCount A h : ℚ)) = (posDivPairs A d : ℚ) := by
            have hcast :
                ((∑ h ∈ H.filter (fun h => d ∣ h), posDiffCount A h : ℕ) : ℚ) =
                  ∑ h ∈ H.filter (fun h => d ∣ h), (posDiffCount A h : ℚ) := by
              push_cast
              rfl
            rw [← hcast]
            exact_mod_cast hnat'
          rw [← Finset.mul_sum, hQ]
  have hstep3 : ∀ d ∈ D,
      divWeight d *
          ((∑ b ∈ Finset.range d, (residueCount A d b : ℚ) ^ 2) -
            (A.card : ℚ)) =
        2 * (divWeight d * (posDivPairs A d : ℚ)) := by
    intro d hd
    have hdpos : 0 < d := by
      have hdI : 1 ≤ d ∧ d ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      omega
    have hsameNat := card_sameResiduePairs_eq_sum_residueCount_sq A hdpos
    have hsplitNat := sameResiduePairs_card_eq A hdpos
    have hnat : (∑ b ∈ Finset.range d, (residueCount A d b) ^ 2) =
        A.card + 2 * posDivPairs A d := by
      rw [← hsameNat]
      simpa [posDivPairs] using hsplitNat
    have hQ : (∑ b ∈ Finset.range d, (residueCount A d b : ℚ) ^ 2) =
        (A.card : ℚ) + 2 * (posDivPairs A d : ℚ) := by
      have hcast :
          ((∑ b ∈ Finset.range d, (residueCount A d b) ^ 2 : ℕ) : ℚ) =
            ∑ b ∈ Finset.range d, (residueCount A d b : ℚ) ^ 2 := by
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hnat
    rw [hQ]
    ring
  calc
    (2 : ℚ) * ∑ h ∈ H, (posDiffCount A h : ℚ) * singWeight h
      = (2 : ℚ) * ∑ d ∈ D, divWeight d * (posDivPairs A d : ℚ) := by
          rw [hstep1, hstep2]
    _ = ∑ d ∈ D, divWeight d *
          ((∑ b ∈ Finset.range d, (residueCount A d b : ℚ) ^ 2) -
            (A.card : ℚ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro d hd
          rw [← hstep3 d hd]

end Gn19Lemmas

end
