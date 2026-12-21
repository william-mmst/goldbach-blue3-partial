import Mathlib

/-!
# Concrete corollaries of the gn19 conditional study

This file collects self-contained, fully checked corollaries derived from the
conditional-study notes `notes_gn19_cond.md` (Sections 4, 5.2, 8).

* **Section 1** — representation counts and the exact finite first-moment
  identity `∑_n r(n) = |B| |C|`, together with its prime-counting
  specialisation `∑_n r(n) = |A| · π(2X)` (the finite form of (4.1)).
* **Section 2** — L1 (support vs. second moment, Cauchy–Schwarz) and its
  quantitative corollaries: the second-moment criterion
  `#support ≥ (∑ r)² / ∑ r²`, the max-count version
  `#support ≥ (∑ r)² / (R · ∑ r²)` (with `r(n) ≤ R`), and the pigeonhole
  bound `|B| |C| ≤ R · |B + C|`.
* **Section 3** — an abstract finite-set form of the Cauchy–Schwarz step in
  the unconditional Theorem 4.1, plus the `A + primes` specialization.
* **Section 4** — the abstract second-moment criterion L6 (restated here
  because `Gn19Lemmas.lean` is not available as an olean), the sharp
  Theorem B form with the constant `C₂`, and density/existence corollaries.
* **Section 5** — L4 (square-index prime gaps) recalled and telescoped to a
  gap-sum identity and the explicit lower bound
  `p_{(m+1)²} ≥ 2m² + 4m + 1` (one-based indexing).

No analytic input (prime number theorem, Hardy–Littlewood, etc.) is used;
every statement is a finite inequality or an elementary identity.
-/

noncomputable section

open scoped Classical Pointwise Combinatorics.Additive

namespace Gn19Corollaries

open Finset

/-! ## 1. Representation counts and the first-moment identity -/

/-- The representation function `r_{B,C}(n) = #{(b,c) ∈ B × C : b + c = n}`. -/
def reprCount (B C : Finset ℤ) (n : ℤ) : ℕ :=
  ((B ×ˢ C).filter fun x : ℤ × ℤ => x.1 + x.2 = n).card

/-- The natural-number representation function
`r_{A,P}(n) = #{(a,p) ∈ A × P : a + p = n}`. -/
def natReprCount (A P : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ P).filter fun x : ℕ × ℕ => x.1 + x.2 = n).card

/-- First-moment identity: `∑_n r_{B,C}(n) = |B| · |C|`. -/
theorem sum_reprCount_eq_card_mul_card (B C : Finset ℤ) :
    ∑ n ∈ B + C, reprCount B C n = B.card * C.card := by
  rw [Finset.add_def]
  simp only [reprCount]
  rw [← Finset.card_eq_sum_card_image (s := B ×ˢ C)
    (f := fun x : ℤ × ℤ => x.1 + x.2)]
  rw [Finset.card_product]

/-- First-moment identity over `ℕ`: `∑_n r_{A,P}(n) = |A| · |P|`. -/
theorem sum_natReprCount_eq_card_mul_card (A P : Finset ℕ) :
    ∑ n ∈ A + P, natReprCount A P n = A.card * P.card := by
  rw [Finset.add_def]
  simp only [natReprCount]
  rw [← Finset.card_eq_sum_card_image (s := A ×ˢ P)
    (f := fun x : ℕ × ℕ => x.1 + x.2)]
  rw [Finset.card_product]

/-- **First-moment identity behind (4.1).**  For any finite `A ⊆ ℕ` and `X`,
`∑_n r(n) = |A| · π(2X)`, where `r(n) = #{(a,p) ∈ A × primes≤2X : a + p = n}`. -/
theorem firstMoment_primesLE (A : Finset ℕ) (X : ℕ) :
    ∑ n ∈ A + Nat.primesLE (2 * X),
        natReprCount A (Nat.primesLE (2 * X)) n =
      A.card * Nat.primeCounting (2 * X) := by
  rw [sum_natReprCount_eq_card_mul_card, Nat.primesLE_card_eq_primeCounting]

/-! ## 2. L1: support versus second moment -/

/-- **L1.** For finite sets `B, C ⊆ ℤ`,
`|B+C| · ∑_n r(n)² ≥ (|B| |C|)²` (division-free form of L1). -/
theorem L1_support_mul_second_moment_ge (B C : Finset ℤ) :
    (B.card * C.card) ^ 2 ≤
      (B + C).card * ∑ n ∈ B + C, (reprCount B C n) ^ 2 := by
  have hsum : (∑ n ∈ B + C, reprCount B C n) = B.card * C.card :=
    sum_reprCount_eq_card_mul_card B C
  have hcs := sq_sum_le_card_mul_sum_sq (s := B + C)
    (f := fun n => reprCount B C n)
  simpa [hsum] using hcs

/-- **L1, rational ratio form.**  `|B+C| ≥ (∑ r)² / ∑ r²`. -/
theorem L1_support_ge_sum_sq_div_secondMoment (B C : Finset ℤ)
    (hQ : 0 < ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2) :
    (∑ n ∈ B + C, (reprCount B C n : ℚ)) ^ 2 /
        (∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2) ≤ ((B + C).card : ℚ) := by
  rw [div_le_iff₀ hQ]
  have h := L1_support_mul_second_moment_ge B C
  have hcast : ((B.card * C.card : ℕ) : ℚ) ^ 2 ≤
      ((B + C).card : ℚ) * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 := by
    exact_mod_cast h
  have hsum : ((B.card * C.card : ℕ) : ℚ) =
      ∑ n ∈ B + C, (reprCount B C n : ℚ) := by
    have := sum_reprCount_eq_card_mul_card B C
    rw [← this]
    push_cast
    rfl
  rwa [hsum] at hcast

/-- Under a max-count bound `r(n) ≤ R`, the second moment is at most
`R` times the first moment. -/
theorem L1_second_moment_le_max_mul_sum (B C : Finset ℤ) (R : ℕ)
    (hR : ∀ n ∈ B + C, reprCount B C n ≤ R) :
    ∑ n ∈ B + C, (reprCount B C n) ^ 2 ≤ R * (B.card * C.card) := by
  calc
    ∑ n ∈ B + C, (reprCount B C n) ^ 2
        = ∑ n ∈ B + C, reprCount B C n * reprCount B C n := by
          refine Finset.sum_congr rfl ?_
          intro n _
          ring
    _ ≤ ∑ n ∈ B + C, reprCount B C n * R := by
          refine Finset.sum_le_sum ?_
          intro n hn
          exact Nat.mul_le_mul_left (reprCount B C n) (hR n hn)
    _ = (∑ n ∈ B + C, reprCount B C n) * R := by
          rw [Finset.sum_mul]
    _ = (B.card * C.card) * R := by rw [sum_reprCount_eq_card_mul_card]
    _ = R * (B.card * C.card) := Nat.mul_comm _ _

/-- L1 specialized to a pointwise max-count bound `r(n) ≤ R`. -/
theorem L1_support_mul_sq_le_of_max (B C : Finset ℤ) (R : ℕ)
    (hR : ∀ n ∈ B + C, reprCount B C n ≤ R) :
    (B.card * C.card) ^ 2 ≤ (B + C).card * (R * (B.card * C.card)) := by
  calc
    (B.card * C.card) ^ 2
        ≤ (B + C).card * ∑ n ∈ B + C, (reprCount B C n) ^ 2 :=
          L1_support_mul_second_moment_ge B C
    _ ≤ (B + C).card * (R * (B.card * C.card)) :=
          Nat.mul_le_mul_left _ (L1_second_moment_le_max_mul_sum B C R hR)

/-- Pigeonhole form: if `r(n) ≤ R` on the sumset and `B, C ≠ ∅`, then
`|B| |C| ≤ R · |B + C|`. -/
theorem L1_card_mul_le_support_mul_of_max (B C : Finset ℤ) (R : ℕ)
    (hne : 0 < B.card * C.card)
    (hR : ∀ n ∈ B + C, reprCount B C n ≤ R) :
    B.card * C.card ≤ (B + C).card * R := by
  have h := L1_support_mul_sq_le_of_max B C R hR
  have h' : (B.card * C.card) * (B.card * C.card) ≤
      ((B + C).card * R) * (B.card * C.card) := by
    calc
      (B.card * C.card) * (B.card * C.card) = (B.card * C.card) ^ 2 := by ring
      _ ≤ (B + C).card * (R * (B.card * C.card)) := h
      _ = ((B + C).card * R) * (B.card * C.card) := by ring
  exact Nat.le_of_mul_le_mul_right h' hne

/-- **Quantitative max-count corollary of L1 (requested ratio form).**
If `r(n) ≤ R` on `B + C` and `∑ r² > 0` (so `R ≥ 1`), then
`|B + C| ≥ (∑ r)² / (R · ∑ r²)`. -/
theorem L1_support_ge_sum_sq_div_max_mul_secondMoment (B C : Finset ℤ) (R : ℚ)
    (hR : ∀ n ∈ B + C, (reprCount B C n : ℚ) ≤ R)
    (hQ : 0 < ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2) :
    (∑ n ∈ B + C, (reprCount B C n : ℚ)) ^ 2 /
        (R * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2) ≤ ((B + C).card : ℚ) := by
  have hex : ∃ n ∈ B + C, 0 < reprCount B C n := by
    by_contra h
    have hzero : ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have h0 : reprCount B C n = 0 := by
        by_contra hne
        exact h ⟨n, hn, Nat.pos_of_ne_zero hne⟩
      simp [h0]
    linarith
  obtain ⟨n, hn, hpos⟩ := hex
  have h1 : (1 : ℚ) ≤ (reprCount B C n : ℚ) := by exact_mod_cast hpos
  have hR1 : 1 ≤ R := le_trans h1 (hR n hn)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hL1 : (∑ n ∈ B + C, (reprCount B C n : ℚ)) ^ 2 ≤
      ((B + C).card : ℚ) * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 := by
    have hcast : ((B.card * C.card : ℕ) : ℚ) ^ 2 ≤
        ((B + C).card : ℚ) * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 := by
      exact_mod_cast L1_support_mul_second_moment_ge B C
    have hsum : ((B.card * C.card : ℕ) : ℚ) =
        ∑ n ∈ B + C, (reprCount B C n : ℚ) := by
      have := sum_reprCount_eq_card_mul_card B C
      rw [← this]
      push_cast
      rfl
    rwa [hsum] at hcast
  have hmul : ((B + C).card : ℚ) * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 ≤
      ((B + C).card : ℚ) * (R * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2
          = 1 * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 := (one_mul _).symm
      _ ≤ R * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right hR1 hQ.le
  have key : (∑ n ∈ B + C, (reprCount B C n : ℚ)) ^ 2 ≤
      ((B + C).card : ℚ) * (R * ∑ n ∈ B + C, (reprCount B C n : ℚ) ^ 2) :=
    le_trans hL1 hmul
  rw [div_le_iff₀ (mul_pos hRpos hQ)]
  exact key

/-! ## 3. Abstract Cauchy–Schwarz counting step (Theorem 4.1 finite skeleton) -/

/-- **Abstract support/second-moment inequality.**  For any finite `N` and
any real counts `r`,
`(∑_n r(n))² ≤ #{n : r(n) ≠ 0} · ∑_n r(n)²`. -/
theorem card_support_mul_second_moment_ge {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (r : ι → ℝ) :
    (∑ n ∈ N, r n) ^ 2 ≤
      ((N.filter fun n => r n ≠ 0).card : ℝ) * ∑ n ∈ N, (r n) ^ 2 := by
  classical
  have hsum : (∑ n ∈ N.filter (fun n => r n ≠ 0), r n) = ∑ n ∈ N, r n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases h : r n = 0 <;> simp [h]
  have hsq : (∑ n ∈ N.filter (fun n => r n ≠ 0), (r n) ^ 2) =
      ∑ n ∈ N, (r n) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases h : r n = 0 <;> simp [h]
  have h := sq_sum_le_card_mul_sum_sq (s := N.filter fun n => r n ≠ 0) (f := r)
  rw [hsum, hsq] at h
  exact h

/-- **Cauchy–Schwarz step of Theorem 4.1**: `#support ≥ (∑ r)² / ∑ r²`
whenever the second moment is positive. -/
theorem card_support_ge_div_second_moment {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (r : ι → ℝ) (hQ : 0 < ∑ n ∈ N, (r n) ^ 2) :
    (∑ n ∈ N, r n) ^ 2 / (∑ n ∈ N, (r n) ^ 2) ≤
      ((N.filter fun n => r n ≠ 0).card : ℝ) := by
  rw [div_le_iff₀ hQ]
  exact card_support_mul_second_moment_ge N r

/-- **Pigeonhole/max-count counting bound.**  If `0 ≤ r(n) ≤ R` on `N` and
`R > 0`, then `#support ≥ (∑ r) / R`. -/
theorem card_support_ge_sum_div_max {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (r : ι → ℝ) (R : ℝ)
    (h0 : ∀ n ∈ N, 0 ≤ r n) (hR : ∀ n ∈ N, r n ≤ R) (hRpos : 0 < R) :
    (∑ n ∈ N, r n) / R ≤ ((N.filter fun n => r n ≠ 0).card : ℝ) := by
  classical
  have hS_nonneg : 0 ≤ ∑ n ∈ N, r n := Finset.sum_nonneg h0
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0]
    simp
  have hsq : ∑ n ∈ N, (r n) ^ 2 ≤ R * ∑ n ∈ N, r n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    have h1 := h0 n hn
    have h2 := hR n hn
    nlinarith
  have hmain := card_support_mul_second_moment_ge N r
  have hle : (∑ n ∈ N, r n) ^ 2 ≤
      ((N.filter fun n => r n ≠ 0).card : ℝ) * (R * ∑ n ∈ N, r n) := by
    calc
      (∑ n ∈ N, r n) ^ 2
          ≤ ((N.filter fun n => r n ≠ 0).card : ℝ) * ∑ n ∈ N, (r n) ^ 2 := hmain
      _ ≤ ((N.filter fun n => r n ≠ 0).card : ℝ) * (R * ∑ n ∈ N, r n) :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have h2 : (∑ n ∈ N, r n) * (∑ n ∈ N, r n) ≤
      (((N.filter fun n => r n ≠ 0).card : ℝ) * R) * (∑ n ∈ N, r n) := by
    calc
      (∑ n ∈ N, r n) * (∑ n ∈ N, r n) = (∑ n ∈ N, r n) ^ 2 := by ring
      _ ≤ ((N.filter fun n => r n ≠ 0).card : ℝ) * (R * ∑ n ∈ N, r n) := hle
      _ = (((N.filter fun n => r n ≠ 0).card : ℝ) * R) * (∑ n ∈ N, r n) := by ring
  have h3 : ∑ n ∈ N, r n ≤ ((N.filter fun n => r n ≠ 0).card : ℝ) * R :=
    le_of_mul_le_mul_right h2 hSpos
  rw [div_le_iff₀ hRpos]
  exact h3

/-- **Theorem 4.1 Cauchy–Schwarz template.**  If the total mass is at least
`a > 0` and the second moment is at most `Q`, then the support has size at
least `a² / Q`. -/
theorem card_support_ge_sq_div_of_moment_bounds {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (r : ι → ℝ) (a Q : ℝ)
    (ha : 0 < a) (hsum : a ≤ ∑ n ∈ N, r n)
    (hQ : ∑ n ∈ N, (r n) ^ 2 ≤ Q) :
    a ^ 2 / Q ≤ ((N.filter fun n => r n ≠ 0).card : ℝ) := by
  classical
  have hSpos : 0 < ∑ n ∈ N, r n := lt_of_lt_of_le ha hsum
  have hQ'pos : 0 < ∑ n ∈ N, (r n) ^ 2 := by
    by_contra hnot
    have hle : ∑ n ∈ N, (r n) ^ 2 ≤ 0 := le_of_not_gt hnot
    have hmul : (N.card : ℝ) * ∑ n ∈ N, (r n) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    have hcs := sq_sum_le_card_mul_sum_sq (s := N) (f := r)
    have hsq : (∑ n ∈ N, r n) ^ 2 ≤ 0 := le_trans hcs hmul
    have hpos : 0 < (∑ n ∈ N, r n) ^ 2 := sq_pos_of_pos hSpos
    linarith
  have h1 : a ^ 2 / Q ≤ (∑ n ∈ N, r n) ^ 2 / (∑ n ∈ N, (r n) ^ 2) := by
    have ha2 : a ^ 2 ≤ (∑ n ∈ N, r n) ^ 2 := pow_le_pow_left₀ ha.le hsum 2
    have hleft : a ^ 2 / Q ≤ a ^ 2 / (∑ n ∈ N, (r n) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg a) hQ'pos hQ
    exact le_trans hleft (div_le_div_of_nonneg_right ha2 hQ'pos.le)
  exact le_trans h1 (card_support_ge_div_second_moment N r hQ'pos)

/-- **Theorem 4.1 Cauchy–Schwarz step for `A + primes ≤ 2X`.**
If the total mass `|A| · π(2X)` is positive and the second moment is at
most `Q`, then the number of represented `n` is at least
`(|A| · π(2X))² / Q`. -/
theorem theorem41_cauchySchwarz_step (A : Finset ℕ) (X : ℕ) (Q : ℝ)
    (hpos : 0 < A.card * Nat.primeCounting (2 * X))
    (hQ : ∑ n ∈ A + Nat.primesLE (2 * X),
        (natReprCount A (Nat.primesLE (2 * X)) n : ℝ) ^ 2 ≤ Q) :
    (((A.card * Nat.primeCounting (2 * X) : ℕ) : ℝ) ^ 2) / Q ≤
      (((A + Nat.primesLE (2 * X)).filter fun n =>
        natReprCount A (Nat.primesLE (2 * X)) n ≠ 0).card : ℝ) := by
  have hsum := firstMoment_primesLE A X
  have hsumR : ((A.card * Nat.primeCounting (2 * X) : ℕ) : ℝ) ≤
      ∑ n ∈ A + Nat.primesLE (2 * X),
        (natReprCount A (Nat.primesLE (2 * X)) n : ℝ) := by
    rw [← hsum]
    push_cast
    rfl
  have hmain := card_support_ge_sq_div_of_moment_bounds (A + Nat.primesLE (2 * X))
    (fun n => (natReprCount A (Nat.primesLE (2 * X)) n : ℝ))
    (((A.card * Nat.primeCounting (2 * X) : ℕ) : ℝ)) Q
    (by exact_mod_cast hpos) hsumR hQ
  have hfilter : ((A + Nat.primesLE (2 * X)).filter fun n =>
        (natReprCount A (Nat.primesLE (2 * X)) n : ℝ) ≠ 0) =
      ((A + Nat.primesLE (2 * X)).filter fun n =>
        natReprCount A (Nat.primesLE (2 * X)) n ≠ 0) := by
    refine Finset.filter_congr ?_
    intro n _
    exact Nat.cast_ne_zero
  rw [hfilter] at hmain
  exact hmain

/-! ## 4. Abstract second-moment criterion (L6 and Theorem B) -/

/-- Chebyshev deviation bound: at most `η k² |N| / t²` points of `N` satisfy
`t ≤ |R n - s n · k|`. -/
private lemma chebyshev_deviation_card_le {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (s R : ι → ℝ) (k η t : ℝ) (ht : 0 < t)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ)) :
    ((N.filter fun n => t ≤ |R n - s n * k|).card : ℝ) ≤
      η * k ^ 2 * (N.card : ℝ) / t ^ 2 := by
  classical
  let B : Finset ι := N.filter fun n => t ≤ |R n - s n * k|
  have hsum : (B.card : ℝ) * t ^ 2 ≤ ∑ n ∈ N, (R n - s n * k) ^ 2 := by
    calc
      (B.card : ℝ) * t ^ 2 = ∑ _n ∈ B, t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, (R n - s n * k) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro n hn
        have hle_abs : t ≤ |R n - s n * k| := (Finset.mem_filter.mp hn).2
        have hsq := pow_le_pow_left₀ ht.le hle_abs 2
        simpa [sq_abs] using hsq
      _ ≤ ∑ n ∈ N, (R n - s n * k) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro n _ _
        positivity
  have hmul : (B.card : ℝ) * t ^ 2 ≤
      (η * k ^ 2 * (N.card : ℝ) / t ^ 2) * t ^ 2 := by
    calc
      (B.card : ℝ) * t ^ 2 ≤ ∑ n ∈ N, (R n - s n * k) ^ 2 := hsum
      _ ≤ η * k ^ 2 * (N.card : ℝ) := hvar
      _ = (η * k ^ 2 * (N.card : ℝ) / t ^ 2) * t ^ 2 := by
        rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos ht))]
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos ht)

/-- **L6 (abstract second-moment criterion, Theorem B skeleton).**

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
  have hB1_bound :
      ((N.filter fun n => sMin * k / 2 ≤ |R n - s n * k|).card : ℝ) ≤
        (4 * η / sMin ^ 2) * (N.card : ℝ) := by
    have h := chebyshev_deviation_card_le N s R k η (sMin * k / 2) (by positivity) hvar
    have heq : η * k ^ 2 * (N.card : ℝ) / (sMin * k / 2) ^ 2 =
        (4 * η / sMin ^ 2) * (N.card : ℝ) := by
      field_simp [hk.ne', hs.ne']
      ring
    rwa [heq] at h
  have hrem : ∀ n ∈ N, |R n - s n * k| < sMin * k / 2 →
      R2 n < sMin * k / 4 → sMin * k / (4 * L) ≤ r n := by
    intro n hn hdev hR2
    have hsk_le : sMin * k ≤ s n * k :=
      mul_le_mul_of_nonneg_right (hs_ge n hn) hk.le
    have hlow : sMin * k / 2 < R n := by
      have hleft : -(sMin * k / 2) < R n - s n * k := (abs_lt.mp hdev).1
      linarith
    have hR_gt : sMin * k / 4 < R n - R2 n := by linarith
    have hLr : sMin * k / 4 < L * r n := by
      have hdecomp_n := hdecomp n hn
      linarith
    have hdiv_lt : sMin * k / (4 * L) < r n := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * L)]
      have h4 : sMin * k < 4 * (L * r n) := by linarith
      nlinarith
    exact le_of_lt hdiv_lt
  let B1 : Finset ι := N.filter fun n => sMin * k / 2 ≤ |R n - s n * k|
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
    have hdev : |R n - s n * k| < sMin * k / 2 := by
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
  have hcard : (Bad.card : ℝ) ≤ (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by
    calc
      (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (4 * η / sMin ^ 2) * (N.card : ℝ) + θ * (N.card : ℝ) := by
        exact add_le_add (by simpa [B1] using hB1_bound) hB2_bound
      _ = (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by ring
  refine ⟨?_, ?_⟩
  · simpa [Bad] using hcard
  · intro n hn hdev hR2
    exact hrem n hn hdev hR2

/-- If at most a `δ`-fraction of `N` fails `Good`, at least a `1 - δ`-fraction
satisfies `Good`. -/
theorem good_card_ge_of_bad_card_le {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good] (δ : ℝ)
    (hbad : ((N.filter fun n => ¬ Good n).card : ℝ) ≤ δ * (N.card : ℝ)) :
    (1 - δ) * (N.card : ℝ) ≤ ((N.filter fun n => Good n).card : ℝ) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := N) (fun n => Good n)
  have hpartR : ((N.filter fun n => Good n).card : ℝ) +
      ((N.filter fun n => ¬ Good n).card : ℝ) = (N.card : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- If a `< 1` fraction of `N` fails `Good` and `N ≠ ∅`, some `n ∈ N`
satisfies `Good`. -/
theorem exists_good_of_bad_card_le {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good] (δ : ℝ)
    (hbad : ((N.filter fun n => ¬ Good n).card : ℝ) ≤ δ * (N.card : ℝ))
    (hN : N.Nonempty) (hδ : δ < 1) :
    ∃ n ∈ N, Good n := by
  classical
  have hge := good_card_ge_of_bad_card_le N Good δ hbad
  have hNpos : (0 : ℝ) < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hN
  have hpos : 0 < ((N.filter fun n => Good n).card : ℝ) := by
    have hprod : 0 < (1 - δ) * (N.card : ℝ) := mul_pos (by linarith) hNpos
    linarith
  have hpos' : 0 < (N.filter fun n => Good n).card := by exact_mod_cast hpos
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos'
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- Density form of L6: under its hypotheses, at least
`(1 - (4η/sMin² + θ)) |N|` points of `N` are `Good`. -/
theorem L6_good_card_ge {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good]
    (s R R2 r : ι → ℝ) (k sMin η θ L : ℝ)
    (hk : 0 < k) (hs : 0 < sMin) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, sMin ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => sMin * k / 4 ≤ R2 n).card : ℝ) ≤
      θ * (N.card : ℝ))
    (hgood : ∀ n ∈ N, 0 < r n → Good n) :
    (1 - (4 * η / sMin ^ 2 + θ)) * (N.card : ℝ) ≤
      ((N.filter fun n => Good n).card : ℝ) :=
  good_card_ge_of_bad_card_le N Good _ (L6_abstract_second_moment N Good s R R2 r
    k sMin η θ L hk hs hL hvar hs_ge hdecomp hbadpow hgood).1

/-- Existence form of L6: if `4η/sMin² + θ < 1` and `N ≠ ∅`, some `Good`
point exists. -/
theorem L6_exists_good {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good]
    (s R R2 r : ι → ℝ) (k sMin η θ L : ℝ)
    (hk : 0 < k) (hs : 0 < sMin) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, sMin ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => sMin * k / 4 ≤ R2 n).card : ℝ) ≤
      θ * (N.card : ℝ))
    (hgood : ∀ n ∈ N, 0 < r n → Good n)
    (hN : N.Nonempty) (hδ : 4 * η / sMin ^ 2 + θ < 1) :
    ∃ n ∈ N, Good n :=
  exists_good_of_bad_card_le N Good _ (L6_abstract_second_moment N Good s R R2 r
    k sMin η θ L hk hs hL hvar hs_ge hdecomp hbadpow hgood).1 hN hδ

/-- **L6, lower-bound count form**: at most `(4η/sMin² + θ)|N|` points of `N`
have `r n < sMin · k / (4L)`. -/
theorem L6_low_repr_card_le {ι : Type*} [DecidableEq ι]
    (N : Finset ι)
    (s R R2 r : ι → ℝ) (k sMin η θ L : ℝ)
    (hk : 0 < k) (hs : 0 < sMin) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, sMin ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => sMin * k / 4 ≤ R2 n).card : ℝ) ≤
      θ * (N.card : ℝ)) :
    ((N.filter fun n => r n < sMin * k / (4 * L)).card : ℝ) ≤
      (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by
  classical
  let B1 : Finset ι := N.filter fun n => sMin * k / 2 ≤ |R n - s n * k|
  let B2 : Finset ι := N.filter fun n => sMin * k / 4 ≤ R2 n
  have hB1 : (B1.card : ℝ) ≤ (4 * η / sMin ^ 2) * (N.card : ℝ) := by
    have h := chebyshev_deviation_card_le N s R k η (sMin * k / 2) (by positivity) hvar
    have heq : η * k ^ 2 * (N.card : ℝ) / (sMin * k / 2) ^ 2 =
        (4 * η / sMin ^ 2) * (N.card : ℝ) := by
      field_simp [hk.ne', hs.ne']
      ring
    rw [heq] at h
    simpa [B1] using h
  have hB2 : (B2.card : ℝ) ≤ θ * (N.card : ℝ) := by
    simpa [B2] using hbadpow
  let Low : Finset ι := N.filter fun n => r n < sMin * k / (4 * L)
  have hsub : Low ⊆ B1 ∪ B2 := by
    intro n hn
    have hnN : n ∈ N := (Finset.mem_filter.mp hn).1
    have hrlt : r n < sMin * k / (4 * L) := (Finset.mem_filter.mp hn).2
    by_contra hnot
    have hnotB1 : n ∉ B1 := fun h => hnot (Finset.mem_union_left _ h)
    have hnotB2 : n ∉ B2 := fun h => hnot (Finset.mem_union_right _ h)
    have hdev : |R n - s n * k| < sMin * k / 2 := by
      by_contra hge
      exact hnotB1 (by
        simp only [B1, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hR2 : R2 n < sMin * k / 4 := by
      by_contra hge
      exact hnotB2 (by
        simp only [B2, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hsk_le : sMin * k ≤ s n * k :=
      mul_le_mul_of_nonneg_right (hs_ge n hnN) hk.le
    have hlow : sMin * k / 2 < R n := by
      have hleft : -(sMin * k / 2) < R n - s n * k := (abs_lt.mp hdev).1
      linarith
    have hLr : sMin * k / 4 < L * r n := by
      have hdecomp_n := hdecomp n hnN
      linarith
    have hdiv_lt : sMin * k / (4 * L) < r n := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * L)]
      have h4 : sMin * k < 4 * (L * r n) := by linarith
      nlinarith
    linarith
  have hcard_nat : Low.card ≤ B1.card + B2.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le B1 B2)
  have hcard : (Low.card : ℝ) ≤ (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by
    calc
      (Low.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (4 * η / sMin ^ 2) * (N.card : ℝ) + θ * (N.card : ℝ) := add_le_add hB1 hB2
      _ = (4 * η / sMin ^ 2 + θ) * (N.card : ℝ) := by ring
  simpa [Low] using hcard

/-- **Theorem B, abstract second-moment criterion with explicit constant `C₂`.**

This is the sharp form of L6 matching the proof of Theorem B in the notes:
with `s n ≥ 2 C₂`, deviation threshold `C₂ k / 2` and prime-power threshold
`C₂ k / 2`, at most `(4η/C₂² + θ)|N|` points fail `Good`, at most
`(4η/C₂² + θ)|N|` points have `r n < C₂ k / L`, and outside the two exception
sets `r n ≥ C₂ k / L`. -/
theorem theoremB_second_moment_criterion {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good]
    (s R R2 r : ι → ℝ) (k C2 η θ L : ℝ)
    (hk : 0 < k) (hC2 : 0 < C2) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, 2 * C2 ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => C2 * k / 2 ≤ R2 n).card : ℝ) ≤ θ * (N.card : ℝ))
    (hgood : ∀ n ∈ N, 0 < r n → Good n) :
    ((N.filter fun n => ¬ Good n).card : ℝ) ≤ (4 * η / C2 ^ 2 + θ) * (N.card : ℝ) ∧
    ((N.filter fun n => r n < C2 * k / L).card : ℝ) ≤
      (4 * η / C2 ^ 2 + θ) * (N.card : ℝ) ∧
    (∀ n ∈ N, |R n - s n * k| < C2 * k / 2 → R2 n < C2 * k / 2 →
      C2 * k / L ≤ r n) := by
  classical
  let B1 : Finset ι := N.filter fun n => C2 * k / 2 ≤ |R n - s n * k|
  let B2 : Finset ι := N.filter fun n => C2 * k / 2 ≤ R2 n
  have hB1 : (B1.card : ℝ) ≤ (4 * η / C2 ^ 2) * (N.card : ℝ) := by
    have h := chebyshev_deviation_card_le N s R k η (C2 * k / 2) (by positivity) hvar
    have heq : η * k ^ 2 * (N.card : ℝ) / (C2 * k / 2) ^ 2 =
        (4 * η / C2 ^ 2) * (N.card : ℝ) := by
      field_simp [hk.ne', hC2.ne']
      ring
    rw [heq] at h
    simpa [B1] using h
  have hB2 : (B2.card : ℝ) ≤ θ * (N.card : ℝ) := by simpa [B2] using hbadpow
  have hC2k : 0 < C2 * k := by positivity
  have hrem : ∀ n ∈ N, |R n - s n * k| < C2 * k / 2 →
      R2 n < C2 * k / 2 → C2 * k / L ≤ r n := by
    intro n hn hdev hR2
    have hsk_ge : 2 * C2 * k ≤ s n * k := by
      have h := mul_le_mul_of_nonneg_right (hs_ge n hn) hk.le
      calc
        2 * C2 * k = (2 * C2) * k := by ring
        _ ≤ s n * k := h
    have hlow : 3 * (C2 * k) / 2 < R n := by
      have hleft : -(C2 * k / 2) < R n - s n * k := (abs_lt.mp hdev).1
      linarith
    have hLr : C2 * k < L * r n := by
      have hd := hdecomp n hn
      linarith
    have hdiv : C2 * k / L ≤ r n := by
      rw [div_le_iff₀ hL]
      nlinarith
    exact hdiv
  let Bad : Finset ι := N.filter fun n => ¬ Good n
  have hBad_subset : Bad ⊆ B1 ∪ B2 := by
    intro n hn
    have hnN : n ∈ N := (Finset.mem_filter.mp hn).1
    have hnotGood : ¬ Good n := (Finset.mem_filter.mp hn).2
    by_contra hnot
    have hnotB1 : n ∉ B1 := fun h => hnot (Finset.mem_union_left _ h)
    have hnotB2 : n ∉ B2 := fun h => hnot (Finset.mem_union_right _ h)
    have hdev : |R n - s n * k| < C2 * k / 2 := by
      by_contra hge
      exact hnotB1 (by
        simp only [B1, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hR2 : R2 n < C2 * k / 2 := by
      by_contra hge
      exact hnotB2 (by
        simp only [B2, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hge := hrem n hnN hdev hR2
    have hcut : 0 < C2 * k / L := by positivity
    exact hnotGood (hgood n hnN (lt_of_lt_of_le hcut hge))
  let Low : Finset ι := N.filter fun n => r n < C2 * k / L
  have hLow_subset : Low ⊆ B1 ∪ B2 := by
    intro n hn
    have hnN : n ∈ N := (Finset.mem_filter.mp hn).1
    have hrlt : r n < C2 * k / L := (Finset.mem_filter.mp hn).2
    by_contra hnot
    have hnotB1 : n ∉ B1 := fun h => hnot (Finset.mem_union_left _ h)
    have hnotB2 : n ∉ B2 := fun h => hnot (Finset.mem_union_right _ h)
    have hdev : |R n - s n * k| < C2 * k / 2 := by
      by_contra hge
      exact hnotB1 (by
        simp only [B1, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hR2 : R2 n < C2 * k / 2 := by
      by_contra hge
      exact hnotB2 (by
        simp only [B2, Finset.mem_filter]
        exact ⟨hnN, le_of_not_gt hge⟩)
    have hge := hrem n hnN hdev hR2
    linarith
  have hcard_le : ∀ S : Finset ι, S ⊆ B1 ∪ B2 →
      (S.card : ℝ) ≤ (4 * η / C2 ^ 2 + θ) * (N.card : ℝ) := by
    intro S hS
    have hnat : S.card ≤ B1.card + B2.card :=
      le_trans (Finset.card_le_card hS) (Finset.card_union_le B1 B2)
    calc
      (S.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hnat
      _ ≤ (4 * η / C2 ^ 2) * (N.card : ℝ) + θ * (N.card : ℝ) := add_le_add hB1 hB2
      _ = (4 * η / C2 ^ 2 + θ) * (N.card : ℝ) := by ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [Bad] using hcard_le Bad hBad_subset
  · exact hcard_le Low hLow_subset
  · exact hrem

/-- Density form of Theorem B: at least `(1 - (4η/C₂² + θ)) |N|` points
of `N` are `Good`. -/
theorem theoremB_good_card_ge {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good]
    (s R R2 r : ι → ℝ) (k C2 η θ L : ℝ)
    (hk : 0 < k) (hC2 : 0 < C2) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, 2 * C2 ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => C2 * k / 2 ≤ R2 n).card : ℝ) ≤ θ * (N.card : ℝ))
    (hgood : ∀ n ∈ N, 0 < r n → Good n) :
    (1 - (4 * η / C2 ^ 2 + θ)) * (N.card : ℝ) ≤
      ((N.filter fun n => Good n).card : ℝ) :=
  good_card_ge_of_bad_card_le N Good _ (theoremB_second_moment_criterion N Good s R R2 r
    k C2 η θ L hk hC2 hL hvar hs_ge hdecomp hbadpow hgood).1

/-- Existence form of Theorem B: if `4η/C₂² + θ < 1` and `N ≠ ∅`, some
`Good` point exists. -/
theorem theoremB_exists_good {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (Good : ι → Prop) [DecidablePred Good]
    (s R R2 r : ι → ℝ) (k C2 η θ L : ℝ)
    (hk : 0 < k) (hC2 : 0 < C2) (hL : 0 < L)
    (hvar : ∑ n ∈ N, (R n - s n * k) ^ 2 ≤ η * k ^ 2 * (N.card : ℝ))
    (hs_ge : ∀ n ∈ N, 2 * C2 ≤ s n)
    (hdecomp : ∀ n ∈ N, R n ≤ R2 n + L * r n)
    (hbadpow : ((N.filter fun n => C2 * k / 2 ≤ R2 n).card : ℝ) ≤ θ * (N.card : ℝ))
    (hgood : ∀ n ∈ N, 0 < r n → Good n)
    (hN : N.Nonempty) (hδ : 4 * η / C2 ^ 2 + θ < 1) :
    ∃ n ∈ N, Good n :=
  exists_good_of_bad_card_le N Good _ (theoremB_second_moment_criterion N Good s R R2 r
    k C2 η θ L hk hC2 hL hvar hs_ge hdecomp hbadpow hgood).1 hN hδ

/-! ## 5. Square-index primes: L4 and its telescoped gap-sum corollaries -/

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

/-- **L4 / Lemma 1.3 (recalled).** For `j ≥ 2`, the gap between the primes
in zero-based positions `j² - 1` and `(j+1)² - 1` is at least `2(2j+1)`. -/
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

private lemma squareIndexNth_monotone :
    Monotone fun j : ℕ => Nat.nth Nat.Prime (j ^ 2 - 1) := by
  intro a b hab
  have hsq : a ^ 2 - 1 ≤ b ^ 2 - 1 := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
        have h1 : a + 1 ≤ b := by omega
        have h2 : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h1 2
        omega
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsq

/-- Telescoping identity on `ℕ`-valued monotone sequences:
`∑_{j=2}^{m} (f (j+1) - f j) = f (m+1) - f 2`. -/
private lemma sum_Icc_sub_eq_of_monotone (f : ℕ → ℕ) (hmono : Monotone f)
    (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, (f (j + 1) - f j) = f (m + 1) - f 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        rw [← Finset.insert_Icc_right_eq_Icc_add_one (a := 2) (b := m) (by omega)]
      have hnot : m + 1 ∉ Finset.Icc 2 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hstep : f (m + 1) ≤ f (m + 1 + 1) := hmono (by omega)
      have h2 : f 2 ≤ f (m + 1) := hmono (by omega)
      omega

/-- **Telescoped gap sum for square-index primes:**
`∑_{j=2}^{m} (p_{(j+1)²} - p_{j²}) = p_{(m+1)²} - p_4`
(written with zero-based `Nat.nth`). -/
theorem L4_gap_sum_squareIndexPrimes (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m,
        (Nat.nth Nat.Prime ((j + 1) ^ 2 - 1) -
          Nat.nth Nat.Prime (j ^ 2 - 1)) =
      Nat.nth Nat.Prime ((m + 1) ^ 2 - 1) -
        Nat.nth Nat.Prime (2 ^ 2 - 1) :=
  sum_Icc_sub_eq_of_monotone (fun j => Nat.nth Nat.Prime (j ^ 2 - 1))
    squareIndexNth_monotone m hm

/-- Sum of the L4 gap lower bounds. -/
theorem L4_gap_sum_lower_bound (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, 2 * (2 * j + 1) ≤
      Nat.nth Nat.Prime ((m + 1) ^ 2 - 1) -
        Nat.nth Nat.Prime (2 ^ 2 - 1) := by
  rw [← L4_gap_sum_squareIndexPrimes m hm]
  exact Finset.sum_le_sum fun j hj =>
    L4_squareIndexPrime_gap j (Finset.mem_Icc.mp hj).1

/-- Closed form: `∑_{j=2}^{m} 2(2j+1) = 2m² + 4m - 6` for `m ≥ 2`. -/
theorem sum_Icc_two_mul_two_mul_add_one (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, 2 * (2 * j + 1) = 2 * m ^ 2 + 4 * m - 6 := by
  have h1 : ∑ j ∈ Finset.Icc 2 m, 2 * (2 * j + 1) =
      ∑ j ∈ Finset.Icc 2 m, (2 * (j + 1) ^ 2 - 2 * j ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    have h : 2 * (j + 1) ^ 2 = 2 * j ^ 2 + 2 * (2 * j + 1) := by ring
    omega
  rw [h1, sum_Icc_sub_eq_of_monotone (fun j => 2 * j ^ 2)
    (fun a b hab => Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hab 2)) m hm]
  have h2 : 2 * (m + 1) ^ 2 - 2 * 2 ^ 2 = 2 * m ^ 2 + 4 * m - 6 := by
    have h : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
    omega
  exact h2

/-- **Concrete lower bound for square-index primes.**  For `m ≥ 2`, the
prime in zero-based position `(m+1)² - 1` (i.e. `p_{(m+1)²}` in one-based
numbering) is at least `2m² + 4m + 1`. -/
theorem L4_nth_prime_squareIndex_lower_bound (m : ℕ) (hm : 2 ≤ m) :
    2 * m ^ 2 + 4 * m + 1 ≤ Nat.nth Nat.Prime ((m + 1) ^ 2 - 1) := by
  have hsum := L4_gap_sum_lower_bound m hm
  have h7 : Nat.nth Nat.Prime (2 ^ 2 - 1) = 7 := by
    rw [show (2 : ℕ) ^ 2 - 1 = 3 by norm_num, Nat.nth_prime_three_eq_seven]
  rw [sum_Icc_two_mul_two_mul_add_one m hm, h7] at hsum
  have hp7 : 7 ≤ Nat.nth Nat.Prime ((m + 1) ^ 2 - 1) := by
    have h9 : 9 ≤ (m + 1) ^ 2 := by
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega : 3 ≤ m + 1) 2
    have hidx : 3 ≤ (m + 1) ^ 2 - 1 := by omega
    have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hidx
    simpa [Nat.nth_prime_three_eq_seven] using hmono
  have hm2 : 4 ≤ m ^ 2 := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hstep : 2 * m ^ 2 + 4 * m - 6 + 7 = 2 * m ^ 2 + 4 * m + 1 := by omega
  have h1 := Nat.add_le_add_right hsum 7
  rw [hstep, Nat.sub_add_cancel hp7] at h1
  exact h1

end Gn19Corollaries

end
