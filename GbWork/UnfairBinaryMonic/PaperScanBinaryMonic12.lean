import Mathlib

/-!
# `PaperScan`: the degree-six case of the unfair 0–1 polynomial conjecture

This file is standalone (the only import is `Mathlib`).  Because no compiled
olean is available for importing local modules, it inlines the degree `≤ 5`
development from `PaperScanBinaryMonic6.lean` (namespaces `PaperScan` and
`PaperScanExc5`).

The new degree-six contribution is in namespace `PaperScanDeg6`:

* `sextic_end_diagonals`: the low-end and high-end diagonals together force
  all five middle coefficients of a normalized monic sextic to be binary.
  This is a short hand classification (no pattern-by-pattern search).
* `binaryMonic_deg_six_normalized`: the normalized case with arbitrary monic
  cofactor degree.
* `binaryMonic_deg_six_pos`: the case where both constant terms are positive.
* `binaryMonic_deg_six`: the unconditional degree-six theorem for arbitrary
  monic nonnegative `P, Q` with `P.natDegree = 6`.
-/

open Polynomial

namespace PaperScan

/-- Degree-one case (inlined so that this file needs no imported olean). -/
theorem binaryMonic_deg_one
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 1)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 0 with ha_def
  have ha_nonneg : 0 ≤ a := hPnn 0
  have hPform : P = X + C a := by
    ext i
    match i with
    | 0 => simp [a]
    | 1 =>
        have h1 : P.coeff 1 = 1 := by
          rw [← hPdeg]
          exact hP.coeff_natDegree
        simp [h1]
    | (k + 2) =>
        have hlt : P.natDegree < k + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp [Polynomial.coeff_X]
  have hr : ∀ k : ℕ, (P * Q).coeff k =
      (if k = 0 then 0 else Q.coeff (k - 1)) + a * Q.coeff k := by
    intro k
    conv_lhs => rw [hPform]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    by_cases hk : k = 0
    · subst hk
      simp
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [Polynomial.coeff_X_mul]
  have hR' : ∀ k : ℕ,
      ((if k = 0 then 0 else Q.coeff (k - 1)) + a * Q.coeff k = 0) ∨
        ((if k = 0 then 0 else Q.coeff (k - 1)) + a * Q.coeff k = 1) := by
    intro k
    have := hR k
    rwa [hr k] at this
  rcases Nat.eq_zero_or_pos Q.natDegree with hm0 | hmpos
  · have hQone : Q = 1 := by
      ext i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have : Q.coeff 0 = 1 := by
          rw [← hm0]
          exact hQ.coeff_natDegree
        simpa using this
      · have hlt : Q.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        rw [Polynomial.coeff_one, if_neg (by omega : ¬ i = 0)]
    refine ⟨?_, ?_⟩
    · intro i
      have := hR i
      rw [hQone, mul_one] at this
      exact this
    · intro i
      rw [hQone]
      by_cases hi : i = 0
      · subst hi; right; simp [Polynomial.coeff_one]
      · left; rw [Polynomial.coeff_one, if_neg hi]
  · set m : ℕ := Q.natDegree with hm_def
    have hqm : Q.coeff m = 1 := hQ.coeff_natDegree
    have hqtop : Q.coeff (m + 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    have hled : Q.coeff (m - 1) + a = 0 ∨ Q.coeff (m - 1) + a = 1 := by
      have h := hR' m
      have hmne : m ≠ 0 := by omega
      simp only [if_neg hmne] at h
      rwa [hqm, mul_one] at h
    have ha_le_one : a ≤ 1 := by
      have hqnn : 0 ≤ Q.coeff (m - 1) := hQnn (m - 1)
      rcases hled with h | h <;> linarith
    by_cases ha0 : a = 0
    · have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases him : i = m
        · subst him; right; exact hqm
        · by_cases himlt : i < m
          · have h := hR' (i + 1)
            have hne : i + 1 ≠ 0 := by omega
            simp only [if_neg hne, Nat.add_sub_cancel, ha0, zero_mul, add_zero] at h
            exact h
          · have hlt : Q.natDegree < i := by omega
            left
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      refine ⟨?_, hQ01⟩
      intro i
      rw [hPform, ha0]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp
        · have h1i : ¬ (1 : ℕ) = i := by omega
          have : (X + C (0 : ℝ)).coeff i = 0 := by
            simp [Polynomial.coeff_X, Polynomial.coeff_C, hi0, h1i]
          rw [this]; left; rfl
    · have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
      have hex : ∃ j, Q.coeff j ≠ 0 := ⟨m, by rw [hqm]; norm_num⟩
      let j := Nat.find hex
      have hqj_ne : Q.coeff j ≠ 0 := Nat.find_spec hex
      have hqj_pos : 0 < Q.coeff j := lt_of_le_of_ne (hQnn j) (Ne.symm hqj_ne)
      have hq_below : ∀ i < j, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have hrj : a * Q.coeff j = 0 ∨ a * Q.coeff j = 1 := by
        have h := hR' j
        by_cases hj0 : j = 0
        · simpa [hj0] using h
        · have hprev : Q.coeff (j - 1) = 0 := hq_below (j - 1) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          simp only [if_neg hj0, hprev, zero_add] at h
          exact h
      have haqj : a * Q.coeff j = 1 := by
        rcases hrj with h | h
        · nlinarith
        · exact h
      have hrj1 : Q.coeff j + a * Q.coeff (j + 1) = 0 ∨
          Q.coeff j + a * Q.coeff (j + 1) = 1 := by
        have h := hR' (j + 1)
        have hne : j + 1 ≠ 0 := by omega
        simp only [if_neg hne, Nat.add_sub_cancel] at h
        exact h
      have hqj_le_one : Q.coeff j ≤ 1 := by
        have hnext : 0 ≤ a * Q.coeff (j + 1) := mul_nonneg ha_nonneg (hQnn (j + 1))
        rcases hrj1 with h | h <;> linarith
      have ha_eq_one : a = 1 := by
        nlinarith
      have hqj_eq_one : Q.coeff j = 1 := by
        nlinarith
      have hqj1_zero : Q.coeff (j + 1) = 0 := by
        have hnext : 0 ≤ a * Q.coeff (j + 1) := mul_nonneg ha_nonneg (hQnn (j + 1))
        rcases hrj1 with h | h
        · nlinarith
        · nlinarith
      have hup : ∀ t : ℕ, Q.coeff (j + 1 + t) = 0 ∨ Q.coeff (j + 1 + t) = 1 := by
        intro t
        induction t with
        | zero => left; simpa using hqj1_zero
        | succ t ih =>
            have hgoal : j + 1 + (t + 1) = j + 2 + t := by omega
            rw [hgoal]
            have hk := hR' (j + 2 + t)
            have hne : j + 2 + t ≠ 0 := by omega
            have hidx : j + 2 + t - 1 = j + 1 + t := by omega
            simp only [if_neg hne, hidx, ha_eq_one, one_mul] at hk
            rcases ih with h0 | h1
            · rw [h0, zero_add] at hk
              exact hk
            · rw [h1] at hk
              have hnn := hQnn (j + 2 + t)
              rcases hk with h | h
              · exfalso; linarith
              · left; linarith
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hlt : i < j
        · left; exact hq_below i hlt
        · by_cases heq : i = j
          · subst heq; right; exact hqj_eq_one
          · have hge : j + 1 ≤ i := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
            exact hup t
      have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
        intro i
        rw [hPform, ha_eq_one]
        by_cases hi0 : i = 0
        · subst hi0
          right
          simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
        · by_cases hi1 : i = 1
          · subst hi1
            right
            simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
          · left
            have h1i : ¬ (1 : ℕ) = i := by omega
            simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one, hi0, h1i]
      exact ⟨hP01, hQ01⟩

private lemma eq_quadratic_of_monic_natDegree_two
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 2) :
    P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 =>
      have h2 : P.coeff 2 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h2, Polynomial.coeff_X_pow]
  | (k + 3) =>
      have hlt : P.natDegree < k + 3 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

private lemma coeff_quad_shift
    (Q : Polynomial ℝ) (a b : ℝ) (k : ℕ) :
    ((X ^ 2 + C a * X + C b) * Q).coeff (k + 2) =
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) := by
  have hform : (X ^ 2 + C a * X + C b : Polynomial ℝ) * Q =
      X ^ 2 * Q + X * (C a * Q) + C b * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private lemma coeff_quad_zero
    (Q : Polynomial ℝ) (a b : ℝ) :
    ((X ^ 2 + C a * X + C b) * Q).coeff 0 = b * Q.coeff 0 := by
  have hform : (X ^ 2 + C a * X + C b : Polynomial ℝ) * Q =
      X ^ 2 * Q + X * (C a * Q) + C b * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]
  simp [Polynomial.coeff_X_pow_mul']

private lemma coeff_quad_one
    (Q : Polynomial ℝ) (a b : ℝ) :
    ((X ^ 2 + C a * X + C b) * Q).coeff 1 =
      a * Q.coeff 0 + b * Q.coeff 1 := by
  have hform : (X ^ 2 + C a * X + C b : Polynomial ℝ) * Q =
      X ^ 2 * Q + X * (C a * Q) + C b * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  norm_num

private lemma binaryMonic_deg_two_normalized
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 2)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hbpos : 0 < P.coeff 0) (hq0ne : Q.coeff 0 ≠ 0) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 1 with ha_def
  set b : ℝ := P.coeff 0 with hb_def
  have ha0 : 0 ≤ a := hPnn 1
  have hbpos' : 0 < b := hbpos
  have hq0pos : 0 < Q.coeff 0 :=
    lt_of_le_of_ne (hQnn 0) (Ne.symm hq0ne)
  have hPform : P = X ^ 2 + C a * X + C b := by
    simpa [a, b] using eq_quadratic_of_monic_natDegree_two P hP hPdeg
  have hr : ∀ k : ℕ,
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) = 0 ∨
        Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) = 1 := by
    intro k
    have h := hR (k + 2)
    rw [hPform, coeff_quad_shift] at h
    exact h
  have hr0 : b * Q.coeff 0 = 0 ∨ b * Q.coeff 0 = 1 := by
    have h := hR 0
    rwa [hPform, coeff_quad_zero] at h
  have hr1 : a * Q.coeff 0 + b * Q.coeff 1 = 0 ∨
      a * Q.coeff 0 + b * Q.coeff 1 = 1 := by
    have h := hR 1
    rwa [hPform, coeff_quad_one] at h
  set m : ℕ := Q.natDegree with hm_def
  have hqm : Q.coeff m = 1 := hQ.coeff_natDegree
  have hzero : ∀ k, m < k → Q.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hQone : Q = 1 := by
      ext i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h0 : Q.coeff 0 = 1 := by
          have := hqm
          rw [hm0] at this
          exact this
        simpa using h0
      · have hlt : Q.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        rw [Polynomial.coeff_one, if_neg (by omega : ¬ i = 0)]
    refine ⟨?_, ?_⟩
    · intro i
      have h := hR i
      rw [hQone, mul_one] at h
      exact h
    · intro i
      rw [hQone]
      by_cases hi : i = 0
      · subst hi; right; simp [Polynomial.coeff_one]
      · left; rw [Polynomial.coeff_one, if_neg hi]
  · have hbq0pos : 0 < b * Q.coeff 0 := mul_pos hbpos' hq0pos
    have hbq0 : b * Q.coeff 0 = 1 := by
      rcases hr0 with h | h
      · linarith
      · exact h
    have hb_le_one : b ≤ 1 := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have hm1 : m = 1 := by omega
        have h := hr1
        have hq1m : Q.coeff 1 = 1 := by
          have := hqm
          rw [hm1] at this
          exact this
        rw [hq1m] at h
        have hnonneg : 0 ≤ a * Q.coeff 0 := mul_nonneg ha0 (hQnn 0)
        rcases h with h | h <;> linarith
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm2
        have h := hr t
        have hqt : Q.coeff (t + 2) = 1 := by
          have htm : t + 2 = m := by omega
          rw [htm]
          exact hqm
        rw [hqt] at h
        have hn1 : 0 ≤ Q.coeff t := hQnn t
        have hn2 : 0 ≤ a * Q.coeff (t + 1) := mul_nonneg ha0 (hQnn (t + 1))
        rcases h with h | h <;> linarith
    have hq0_le_one : Q.coeff 0 ≤ 1 := by
      have h := hr 0
      have ha1 : 0 ≤ a * Q.coeff 1 := mul_nonneg ha0 (hQnn 1)
      have hb2 : 0 ≤ b * Q.coeff 2 := mul_nonneg hbpos'.le (hQnn 2)
      rcases h with h | h <;> linarith
    have hb_ge_one : 1 ≤ b := by
      by_contra hnot
      have hblt : b < 1 := lt_of_not_ge hnot
      have hmul_lt : b * Q.coeff 0 < 1 := by
        calc
          b * Q.coeff 0 < 1 * Q.coeff 0 :=
            mul_lt_mul_of_pos_right hblt hq0pos
          _ = Q.coeff 0 := one_mul _
          _ ≤ 1 := hq0_le_one
      linarith
    have hb_eq_one : b = 1 := le_antisymm hb_le_one hb_ge_one
    have hq0_eq_one : Q.coeff 0 = 1 := by
      rw [hb_eq_one, one_mul] at hbq0
      exact hbq0
    have hr2 : 1 + a * Q.coeff 1 + Q.coeff 2 = 0 ∨
        1 + a * Q.coeff 1 + Q.coeff 2 = 1 := by
      have h := hr 0
      simpa [hb_eq_one, hq0_eq_one] using h
    have haq1_nonneg : 0 ≤ a * Q.coeff 1 := mul_nonneg ha0 (hQnn 1)
    have hq2_nonneg : 0 ≤ Q.coeff 2 := hQnn 2
    have haq1_zero : a * Q.coeff 1 = 0 := by
      rcases hr2 with h | h <;> linarith
    have hq2_zero : Q.coeff 2 = 0 := by
      rcases hr2 with h | h <;> linarith
    by_cases ha_zero : a = 0
    · have hrec0 : ∀ k : ℕ,
          Q.coeff k + Q.coeff (k + 2) = 0 ∨
            Q.coeff k + Q.coeff (k + 2) = 1 := by
        intro k
        have h := hr k
        simpa [ha_zero, hb_eq_one] using h
      have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
        intro i
        rw [hPform, ha_zero, hb_eq_one]
        match i with
        | 0 => right; simp [Polynomial.coeff_one]
        | 1 => left; simp [Polynomial.coeff_one]
        | 2 => right; simp [Polynomial.coeff_one]
        | (k + 3) => left; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
      have htop : Q.coeff (m - 1) = 0 ∨ Q.coeff (m - 1) = 1 := by
        have h := hrec0 (m - 1)
        have hidx : (m - 1) + 2 = m + 1 := by omega
        have hz : Q.coeff (m + 1) = 0 := hzero (m + 1) (by omega)
        rw [hidx, hz, add_zero] at h
        exact h
      have hdownAux : ∀ r, r ≤ m → Q.coeff (m - r) = 0 ∨ Q.coeff (m - r) = 1 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
            intro hr
            by_cases hr0 : r = 0
            · subst hr0
              simp
              right
              exact hqm
            · by_cases hr1 : r = 1
              · subst hr1
                simpa using htop
              · have hr2 : 2 ≤ r := by omega
                have hsmall : r - 2 < r := by omega
                have hle : r - 2 ≤ m := by omega
                have hq2 : Q.coeff (m - (r - 2)) = 0 ∨
                    Q.coeff (m - (r - 2)) = 1 := ih (r - 2) hsmall hle
                have hrec := hrec0 (m - r)
                have hidx : m - r + 2 = m - (r - 2) := by omega
                rw [hidx] at hrec
                rcases hq2 with hq2 | hq2
                · rw [hq2, add_zero] at hrec
                  exact hrec
                · left
                  rw [hq2] at hrec
                  rcases hrec with h | h <;> linarith [hQnn (m - r)]
      have hdown : ∀ j, j ≤ m → Q.coeff j = 0 ∨ Q.coeff j = 1 := by
        intro j hj
        have h := hdownAux (m - j) (by omega)
        have hidx : m - (m - j) = j := by omega
        rwa [hidx] at h
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i ≤ m
        · exact hdown i hi
        · left
          exact hzero i (by omega)
      exact ⟨hP01, hQ01⟩
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      have hq1_zero : Q.coeff 1 = 0 :=
        (mul_eq_zero.mp haq1_zero).resolve_left ha_zero
      have hm_ge3 : 3 ≤ m := by
        rcases Nat.lt_or_ge m 3 with hlt | hge
        · have h1or2 : m = 1 ∨ m = 2 := by omega
          rcases h1or2 with hm1 | hm2
          · rw [hm1] at hqm
            rw [hq1_zero] at hqm
            exfalso
            exact zero_ne_one hqm
          · rw [hm2] at hqm
            rw [hq2_zero] at hqm
            exfalso
            exact zero_ne_one hqm
        · exact hge
      have htop01 : Q.coeff (m - 1) + a = 0 ∨ Q.coeff (m - 1) + a = 1 := by
        have h := hr (m - 1)
        have hidx2 : (m - 1) + 2 = m + 1 := by omega
        have hidx1 : (m - 1) + 1 = m := by omega
        have hz : Q.coeff (m + 1) = 0 := hzero (m + 1) (by omega)
        rw [hidx2, hidx1, hz, hb_eq_one, hqm] at h
        simpa using h
      have hrm01 : Q.coeff (m - 2) + a * Q.coeff (m - 1) + 1 = 0 ∨
          Q.coeff (m - 2) + a * Q.coeff (m - 1) + 1 = 1 := by
        have h := hr (m - 2)
        have hidx0 : (m - 2) + 2 = m := by omega
        have hidx1 : (m - 2) + 1 = m - 1 := by omega
        rw [hidx0, hidx1, hb_eq_one, hqm] at h
        simpa using h
      have hn1 : 0 ≤ Q.coeff (m - 2) := hQnn _
      have hn2 : 0 ≤ a * Q.coeff (m - 1) := mul_nonneg ha0 (hQnn _)
      have hsum_zero : Q.coeff (m - 2) + a * Q.coeff (m - 1) = 0 := by
        rcases hrm01 with h | h <;> linarith
      have haqm1_zero : a * Q.coeff (m - 1) = 0 := by linarith
      have hqm1_zero : Q.coeff (m - 1) = 0 :=
        (mul_eq_zero.mp haqm1_zero).resolve_left ha_zero
      have ha_eq_one : a = 1 := by
        rcases htop01 with h | h <;> linarith
      have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
        intro i
        rw [hPform, ha_eq_one, hb_eq_one]
        match i with
        | 0 => right; simp [Polynomial.coeff_one]
        | 1 => right; simp [Polynomial.coeff_X, Polynomial.coeff_one]
        | 2 => right; simp [Polynomial.coeff_X, Polynomial.coeff_one]
        | (k + 3) => left; simp [Polynomial.coeff_X, Polynomial.coeff_X_pow,
            Polynomial.coeff_one]
      have hrec1 : ∀ k : ℕ,
          Q.coeff k + Q.coeff (k + 1) + Q.coeff (k + 2) = 0 ∨
            Q.coeff k + Q.coeff (k + 1) + Q.coeff (k + 2) = 1 := by
        intro k
        have h := hr k
        simpa [ha_eq_one, hb_eq_one] using h
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        induction i using Nat.strong_induction_on with
        | ind i ih =>
            match i with
            | 0 => right; exact hq0_eq_one
            | 1 => left; exact hq1_zero
            | 2 => left; exact hq2_zero
            | (k + 3) =>
                have hrec := hrec1 (k + 1)
                have hidx : k + 1 + 2 = k + 3 := by omega
                rw [hidx] at hrec
                have h1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 :=
                  ih (k + 1) (by omega)
                have h2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 :=
                  ih (k + 2) (by omega)
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                · simpa [h1, h2] using hrec
                · left
                  rw [h1, h2] at hrec
                  rcases hrec with h | h <;> linarith [hQnn (k + 3)]
                · left
                  rw [h1, h2] at hrec
                  rcases hrec with h | h <;> linarith [hQnn (k + 3)]
                · rw [h1, h2] at hrec
                  rcases hrec with h | h <;> linarith [hQnn (k + 3)]
      exact ⟨hP01, hQ01⟩

/-- The quadratic monic case of the unfair 0-1 polynomial conjecture. -/
theorem binaryMonic_deg_two
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 2)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 1 with ha_def
  set b : ℝ := P.coeff 0 with hb_def
  have hb_nonneg : 0 ≤ b := hPnn 0
  have hPform : P = X ^ 2 + C a * X + C b := by
    simpa [a, b] using eq_quadratic_of_monic_natDegree_two P hP hPdeg
  by_cases hb0 : b = 0
  · have hPfac : P = X * (X + C a) := by
      rw [hPform, hb0]
      simp
      ring
    have hR' : ∀ i, ((X + C a) * Q).coeff i = 0 ∨
        ((X + C a) * Q).coeff i = 1 := by
      intro i
      have h := hR (i + 1)
      have hprod : P * Q = X * ((X + C a) * Q) := by
        rw [hPfac]
        ring
      have hcoeff : (P * Q).coeff (i + 1) = ((X + C a) * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at h
      exact h
    have hLin_nn : ∀ i, 0 ≤ (X + C a).coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = (X + C a).coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := binaryMonic_deg_one (X + C a) Q (monic_X_add_C a) hQ
      (by simp) hLin_nn hQnn hR'
    rcases hres with ⟨hline, hQ01⟩
    have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        left
        rw [hPfac]
        simp
      · obtain ⟨j, rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [hPfac, Polynomial.coeff_X_mul]
        exact hline j
    exact ⟨hP01, hQ01⟩
  · have hbpos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    by_cases hq0 : Q.coeff 0 = 0
    · have hex : ∃ j, Q.coeff j ≠ 0 :=
        ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
      let t := Nat.find hex
      have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
      have hq_below : ∀ i < t, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have htpos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := by omega
        apply hqt_ne
        rw [ht0]
        exact hq0
      let Q1 : Polynomial ℝ := divX^[t] Q
      have iterate_coeff : ∀ (r k : ℕ),
          (divX^[r] Q).coeff k = Q.coeff (k + r) := by
        intro r
        induction r with
        | zero =>
            intro k
            simp
        | succ r ih =>
            intro k
            rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
            congr 1
            omega
      have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := by
        intro k
        exact iterate_coeff t k
      have hQ1q0 : Q1.coeff 0 ≠ 0 := by
        rw [hQ1coeff 0]
        simpa using hqt_ne
      have hQfactor : Q = X ^ t * Q1 := by
        ext i
        by_cases hi : i < t
        · rw [Polynomial.coeff_X_pow_mul']
          rw [if_neg (by omega : ¬ t ≤ i)]
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          rw [hd, Nat.add_comm t d, Polynomial.coeff_X_pow_mul, hQ1coeff d]
      have hQ1monic : Q1.Monic := by
        have hmul : (X ^ t * Q1).Monic := by
          rw [← hQfactor]
          exact hQ
        exact (monic_X_pow t).of_mul_monic_left hmul
      have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
        intro i
        have h := hR (i + t)
        have hprod : P * Q = X ^ t * (P * Q1) := by
          rw [hQfactor]
          ring
        have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
          rw [hprod, Polynomial.coeff_X_pow_mul]
        rw [hcoeff] at h
        exact h
      have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
        intro i
        rw [hQ1coeff i]
        exact hQnn (i + t)
      have hbposP : 0 < P.coeff 0 := hbpos
      have hres := binaryMonic_deg_two_normalized P Q1 hP hQ1monic hPdeg
        hPnn hQ1nn hR1 hbposP hQ1q0
      rcases hres with ⟨hP01, hQ101⟩
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i < t
        · left
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          rw [hd]
          have htemp : Q.coeff (t + d) = Q1.coeff d := by
            rw [hQfactor, Nat.add_comm t d, Polynomial.coeff_X_pow_mul]
          rw [htemp]
          exact hQ101 d
      exact ⟨hP01, hQ01⟩
    · exact binaryMonic_deg_two_normalized P Q hP hQ hPdeg hPnn hQnn hR
        hbpos hq0

/-- The monic case with `P.natDegree ≤ 2`. -/
theorem binaryMonic_deg_le_two
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree ≤ 2)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  rcases Nat.lt_or_ge P.natDegree 2 with hlt2 | hge2
  · rcases Nat.lt_or_ge P.natDegree 1 with hlt1 | hge1
    · have hdeg0 : P.natDegree = 0 := by omega
      have hPone : P = 1 := by
        ext i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · have h0 : P.coeff 0 = 1 := by
            have := hP.coeff_natDegree
            rw [hdeg0] at this
            exact this
          simpa [Polynomial.coeff_one] using h0
        · have hlt : P.natDegree < i := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
          rw [Polynomial.coeff_one, if_neg (by omega : ¬ i = 0)]
      refine ⟨?_, ?_⟩
      · intro i
        rw [hPone]
        by_cases hi : i = 0
        · subst hi; right; simp [Polynomial.coeff_one]
        · left; rw [Polynomial.coeff_one, if_neg hi]
      · intro i
        have h := hR i
        rw [hPone, one_mul] at h
        exact h
    · have hdeg1 : P.natDegree = 1 := by omega
      exact binaryMonic_deg_one P Q hP hQ hdeg1 hPnn hQnn hR
  · have hdeg2 : P.natDegree = 2 := by omega
    exact binaryMonic_deg_two P Q hP hQ hdeg2 hPnn hQnn hR

/-! ### Cubic case -/

private lemma eq_cubic_of_monic_natDegree_three
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 3) :
    P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 =>
      have h3 : P.coeff 3 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h3, Polynomial.coeff_X_pow]
  | (k + 4) =>
      have hlt : P.natDegree < k + 4 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

private lemma coeff_cubic_shift
    (Q : Polynomial ℝ) (a b c : ℝ) (k : ℕ) :
    ((X ^ 3 + C a * X ^ 2 + C b * X + C c) * Q).coeff (k + 3) =
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
        c * Q.coeff (k + 3) := by
  have hform : (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℝ) * Q =
      X ^ 3 * Q + X ^ 2 * (C a * Q) + X * (C b * Q) + C c * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private lemma coeff_cubic_zero
    (Q : Polynomial ℝ) (a b c : ℝ) :
    ((X ^ 3 + C a * X ^ 2 + C b * X + C c) * Q).coeff 0 =
      c * Q.coeff 0 := by
  have hform : (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℝ) * Q =
      X ^ 3 * Q + X ^ 2 * (C a * Q) + X * (C b * Q) + C c * Q := by ring
  rw [hform]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  simp [Polynomial.coeff_X_pow_mul']

private lemma coeff_cubic_one
    (Q : Polynomial ℝ) (a b c : ℝ) :
    ((X ^ 3 + C a * X ^ 2 + C b * X + C c) * Q).coeff 1 =
      b * Q.coeff 0 + c * Q.coeff 1 := by
  have hform : (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℝ) * Q =
      X ^ 3 * Q + X ^ 2 * (C a * Q) + X * (C b * Q) + C c * Q := by ring
  have h3 : (X ^ 3 * Q).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C a * Q)).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have hx : (X * (C b * Q)).coeff 1 = b * Q.coeff 0 := by
    simp [Polynomial.coeff_C_mul]
  have hc : (C c * Q).coeff 1 = c * Q.coeff 1 := by
    simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h3, h2, hx, hc]
  ring

private lemma coeff_cubic_two
    (Q : Polynomial ℝ) (a b c : ℝ) :
    ((X ^ 3 + C a * X ^ 2 + C b * X + C c) * Q).coeff 2 =
      a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 := by
  have hform : (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℝ) * Q =
      X ^ 3 * Q + X ^ 2 * (C a * Q) + X * (C b * Q) + C c * Q := by ring
  have h3 : (X ^ 3 * Q).coeff 2 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C a * Q)).coeff 2 = a * Q.coeff 0 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C b * Q)).coeff 2 = b * Q.coeff 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hc : (C c * Q).coeff 2 = c * Q.coeff 2 := by
    simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h3, h2, hx, hc]
  ring

private lemma mul_binary {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma add_three_binary {x y z w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hw : 0 ≤ w) (h : x + y + z + w = 0 ∨ x + y + z + w = 1) :
    w = 0 ∨ w = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl
  all_goals
    rcases h with h | h
    · left; linarith
    · first | (left; linarith) | (right; linarith) | linarith

private lemma binaryMonic_deg_three_normalized
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 3)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hcpos : 0 < P.coeff 0) (hq0ne : Q.coeff 0 ≠ 0) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 2 with ha_def
  set b : ℝ := P.coeff 1 with hb_def
  set c : ℝ := P.coeff 0 with hc_def
  have ha0 : 0 ≤ a := hPnn 2
  have hb0 : 0 ≤ b := hPnn 1
  have hcpos' : 0 < c := hcpos
  have hq0pos : 0 < Q.coeff 0 :=
    lt_of_le_of_ne (hQnn 0) (Ne.symm hq0ne)
  have hPform : P = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
    simpa [a, b, c] using eq_cubic_of_monic_natDegree_three P hP hPdeg
  have hr : ∀ k : ℕ,
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
          c * Q.coeff (k + 3) = 0 ∨
        Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
          c * Q.coeff (k + 3) = 1 := by
    intro k
    have h := hR (k + 3)
    rw [hPform, coeff_cubic_shift] at h
    exact h
  have hr0 : c * Q.coeff 0 = 0 ∨ c * Q.coeff 0 = 1 := by
    have h := hR 0
    rwa [hPform, coeff_cubic_zero] at h
  have hr1 : b * Q.coeff 0 + c * Q.coeff 1 = 0 ∨
      b * Q.coeff 0 + c * Q.coeff 1 = 1 := by
    have h := hR 1
    rwa [hPform, coeff_cubic_one] at h
  have hr2 : a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 = 0 ∨
      a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 = 1 := by
    have h := hR 2
    rwa [hPform, coeff_cubic_two] at h
  set m : ℕ := Q.natDegree with hm_def
  have hqm : Q.coeff m = 1 := hQ.coeff_natDegree
  have hzero : ∀ k, m < k → Q.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hQone : Q = 1 := by
      ext i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h0 : Q.coeff 0 = 1 := by
          have := hqm
          rw [hm0] at this
          exact this
        simpa using h0
      · have hlt : Q.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        rw [Polynomial.coeff_one, if_neg (by omega : ¬ i = 0)]
    refine ⟨?_, ?_⟩
    · intro i
      have h := hR i
      rw [hQone, mul_one] at h
      exact h
    · intro i
      rw [hQone]
      by_cases hi : i = 0
      · subst hi; right; simp [Polynomial.coeff_one]
      · left; rw [Polynomial.coeff_one, if_neg hi]
  · have hcq0pos : 0 < c * Q.coeff 0 := mul_pos hcpos' hq0pos
    have hcq0 : c * Q.coeff 0 = 1 := by
      rcases hr0 with h | h
      · linarith
      · exact h
    have hq0_le_one : Q.coeff 0 ≤ 1 := by
      have h := hr 0
      have ha1 : 0 ≤ a * Q.coeff 1 := mul_nonneg ha0 (hQnn 1)
      have hb2 : 0 ≤ b * Q.coeff 2 := mul_nonneg hb0 (hQnn 2)
      have hc3 : 0 ≤ c * Q.coeff 3 := mul_nonneg hcpos'.le (hQnn 3)
      rcases h with h | h <;> linarith
    have hc_le_one : c ≤ 1 := by
      rcases Nat.lt_or_ge m 3 with hmlt | hmge
      · have h1or2 : m = 1 ∨ m = 2 := by omega
        rcases h1or2 with hm1 | hm2
        · have hq1m : Q.coeff 1 = 1 := by simpa [hm1] using hqm
          have hbin : b * Q.coeff 0 + c = 0 ∨ b * Q.coeff 0 + c = 1 := by
            have h := hr1
            simpa [hq1m] using h
          rcases hbin with h | h <;> linarith [mul_nonneg hb0 (hQnn 0)]
        · have hq2m : Q.coeff 2 = 1 := by simpa [hm2] using hqm
          have hbin : a * Q.coeff 0 + b * Q.coeff 1 + c = 0 ∨
              a * Q.coeff 0 + b * Q.coeff 1 + c = 1 := by
            have h := hr2
            simpa [hq2m] using h
          rcases hbin with h | h <;>
            linarith [mul_nonneg ha0 (hQnn 0), mul_nonneg hb0 (hQnn 1)]
      · have h := hr (m - 3)
        have hidx : (m - 3) + 3 = m := by omega
        rw [hidx, hqm] at h
        have hbin : Q.coeff (m - 3) + a * Q.coeff ((m - 3) + 1) +
            b * Q.coeff ((m - 3) + 2) + c = 0 ∨
            Q.coeff (m - 3) + a * Q.coeff ((m - 3) + 1) +
              b * Q.coeff ((m - 3) + 2) + c = 1 := by
          simpa using h
        rcases hbin with h | h <;>
          linarith [hQnn (m - 3), mul_nonneg ha0 (hQnn ((m - 3) + 1)),
            mul_nonneg hb0 (hQnn ((m - 3) + 2))]
    have hc_ge_one : 1 ≤ c := by
      by_contra hnot
      have hclt : c < 1 := lt_of_not_ge hnot
      have hmul_lt : c * Q.coeff 0 < 1 := by
        calc
          c * Q.coeff 0 < 1 * Q.coeff 0 :=
            mul_lt_mul_of_pos_right hclt hq0pos
          _ = Q.coeff 0 := one_mul _
          _ ≤ 1 := hq0_le_one
      linarith
    have hc_eq_one : c = 1 := le_antisymm hc_le_one hc_ge_one
    have hq0_eq_one : Q.coeff 0 = 1 := by
      rw [hc_eq_one, one_mul] at hcq0
      exact hcq0
    have hr3 : 1 + a * Q.coeff 1 + b * Q.coeff 2 + Q.coeff 3 = 0 ∨
        1 + a * Q.coeff 1 + b * Q.coeff 2 + Q.coeff 3 = 1 := by
      have h := hr 0
      simpa [hc_eq_one, hq0_eq_one] using h
    have ha1_nonneg : 0 ≤ a * Q.coeff 1 := mul_nonneg ha0 (hQnn 1)
    have hb2_nonneg : 0 ≤ b * Q.coeff 2 := mul_nonneg hb0 (hQnn 2)
    have hq3_nonneg : 0 ≤ Q.coeff 3 := hQnn 3
    have haq1_zero : a * Q.coeff 1 = 0 := by
      rcases hr3 with h | h <;> linarith
    have hbq2_zero : b * Q.coeff 2 = 0 := by
      rcases hr3 with h | h <;> linarith
    have hq3_zero : Q.coeff 3 = 0 := by
      rcases hr3 with h | h <;> linarith
    have finish : (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
          (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
      intro hab01 hbb01
      have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
        intro i
        rw [hPform, hc_eq_one]
        match i with
        | 0 => right; simp [Polynomial.coeff_one]
        | 1 =>
            have hcoef : (X ^ 3 + C a * X ^ 2 + C b * X + C 1 : Polynomial ℝ).coeff 1 =
                b := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            rw [hcoef]
            exact hbb01
        | 2 =>
            have hcoef : (X ^ 3 + C a * X ^ 2 + C b * X + C 1 : Polynomial ℝ).coeff 2 =
                a := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            rw [hcoef]
            exact hab01
        | 3 =>
            have hcoef : (X ^ 3 + C a * X ^ 2 + C b * X + C 1 : Polynomial ℝ).coeff 3 =
                1 := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            right
            exact hcoef
        | (k + 4) =>
            left
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      have hq1_01 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := by
        have h : b + Q.coeff 1 = 0 ∨ b + Q.coeff 1 = 1 := by
          have hh := hr1
          simpa [hc_eq_one, hq0_eq_one] using hh
        rcases hbb01 with hb0' | hb1'
        · simpa [hb0'] using h
        · left
          rw [hb1'] at h
          rcases h with h | h <;> linarith [hQnn 1]
      have hs_01 : a + b * Q.coeff 1 = 0 ∨ a + b * Q.coeff 1 = 1 := by
        rcases hab01 with haz | hao
        · rw [haz, zero_add]
          rcases hbb01 with hbz | hbo <;> rcases hq1_01 with hqz | hqo
          · left; rw [hbz, hqz]; norm_num
          · left; rw [hbz, hqo]; norm_num
          · left; rw [hbo, hqz]; norm_num
          · right; rw [hbo, hqo]; norm_num
        · have hq1z : Q.coeff 1 = 0 := by
            rw [hao] at haq1_zero
            simpa using haq1_zero
          rw [hao, hq1z]
          rcases hbb01 with hbz | hbo
          · right; rw [hbz]; norm_num
          · right; rw [hbo]; norm_num
      have hr2' : a + b * Q.coeff 1 + Q.coeff 2 = 0 ∨
          a + b * Q.coeff 1 + Q.coeff 2 = 1 := by
        have hh := hr2
        simpa [hc_eq_one, hq0_eq_one] using hh
      have hq2_01 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := by
        rcases hs_01 with hs | hs
        · rw [hs, zero_add] at hr2'
          exact hr2'
        · left
          rw [hs] at hr2'
          rcases hr2' with h | h <;> linarith [hQnn 2]
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        induction i using Nat.strong_induction_on with
        | ind i ih =>
            match i with
            | 0 => right; exact hq0_eq_one
            | 1 => exact hq1_01
            | 2 => exact hq2_01
            | (k + 3) =>
                have hrec : Q.coeff k + a * Q.coeff (k + 1) +
                    b * Q.coeff (k + 2) + Q.coeff (k + 3) = 0 ∨
                    Q.coeff k + a * Q.coeff (k + 1) +
                      b * Q.coeff (k + 2) + Q.coeff (k + 3) = 1 := by
                  have hh := hr k
                  simpa [hc_eq_one] using hh
                have hk : Q.coeff k = 0 ∨ Q.coeff k = 1 := ih k (by omega)
                have hk1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 :=
                  ih (k + 1) (by omega)
                have hk2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 :=
                  ih (k + 2) (by omega)
                have hak1 : a * Q.coeff (k + 1) = 0 ∨
                    a * Q.coeff (k + 1) = 1 := mul_binary hab01 hk1
                have hbk2 : b * Q.coeff (k + 2) = 0 ∨
                    b * Q.coeff (k + 2) = 1 := mul_binary hbb01 hk2
                exact add_three_binary hk hak1 hbk2 (hQnn (k + 3)) hrec
      exact ⟨hP01, hQ01⟩
    by_cases hm_small : m < 3
    · have h1or2 : m = 1 ∨ m = 2 := by omega
      rcases h1or2 with hm1 | hm2
      · have hq1m : Q.coeff 1 = 1 := by simpa [hm1] using hqm
        have hab01 : a = 0 ∨ a = 1 := by
          left
          have h := haq1_zero
          rw [hq1m, mul_one] at h
          exact h
        have hbb01 : b = 0 ∨ b = 1 := by
          left
          have hbin : b + 1 = 0 ∨ b + 1 = 1 := by
            have h := hr1
            simpa [hq0_eq_one, hq1m, hc_eq_one] using h
          rcases hbin with h | h <;> linarith [hb0]
        exact finish hab01 hbb01
      · have hq2m : Q.coeff 2 = 1 := by simpa [hm2] using hqm
        have hb_zero : b = 0 := by
          have h := hbq2_zero
          rw [hq2m] at h
          simpa using h
        have hbb01 : b = 0 ∨ b = 1 := Or.inl hb_zero
        have hab01 : a = 0 ∨ a = 1 := by
          left
          have hbin : a + 1 = 0 ∨ a + 1 = 1 := by
            have h := hr2
            simpa [hq0_eq_one, hq2m, hc_eq_one, hb_zero] using h
          rcases hbin with h | h <;> linarith [ha0]
        exact finish hab01 hbb01
    · have hm3 : 3 ≤ m := by omega
      have hA_bin : Q.coeff (m - 3) + a * Q.coeff ((m - 3) + 1) +
          b * Q.coeff ((m - 3) + 2) + 1 = 0 ∨
          Q.coeff (m - 3) + a * Q.coeff ((m - 3) + 1) +
            b * Q.coeff ((m - 3) + 2) + 1 = 1 := by
        have h := hr (m - 3)
        have hidx : (m - 3) + 3 = m := by omega
        rw [hidx, hqm, hc_eq_one] at h
        simpa using h
      have ha0n : 0 ≤ Q.coeff (m - 3) := hQnn (m - 3)
      have hb0n : 0 ≤ a * Q.coeff ((m - 3) + 1) :=
        mul_nonneg ha0 (hQnn ((m - 3) + 1))
      have hc0n : 0 ≤ b * Q.coeff ((m - 3) + 2) :=
        mul_nonneg hb0 (hQnn ((m - 3) + 2))
      have hA_sum : Q.coeff (m - 3) + a * Q.coeff ((m - 3) + 1) +
          b * Q.coeff ((m - 3) + 2) = 0 := by
        rcases hA_bin with h | h <;> linarith
      have hqm3_zero : Q.coeff (m - 3) = 0 := by linarith
      have ham2_zero : a * Q.coeff ((m - 3) + 1) = 0 := by linarith
      have hbm1_zero : b * Q.coeff ((m - 3) + 2) = 0 := by linarith
      have ham2_zero' : a * Q.coeff (m - 2) = 0 := by
        have hidx : (m - 3) + 1 = m - 2 := by omega
        rwa [hidx] at ham2_zero
      have hbm1_zero' : b * Q.coeff (m - 1) = 0 := by
        have hidx : (m - 3) + 2 = m - 1 := by omega
        rwa [hidx] at hbm1_zero
      have hBbin : Q.coeff (m - 2) + a * Q.coeff (m - 1) + b = 0 ∨
          Q.coeff (m - 2) + a * Q.coeff (m - 1) + b = 1 := by
        have h := hr (m - 2)
        have h3 : (m - 2) + 3 = m + 1 := by omega
        have h1 : (m - 2) + 1 = m - 1 := by omega
        have h2 : (m - 2) + 2 = m := by omega
        have hz : Q.coeff (m + 1) = 0 := hzero (m + 1) (by omega)
        rw [h3, h1, h2, hqm, hc_eq_one, hz] at h
        simpa using h
      have hCbin : Q.coeff (m - 1) + a = 0 ∨ Q.coeff (m - 1) + a = 1 := by
        have h := hr (m - 1)
        have h3 : (m - 1) + 3 = m + 2 := by omega
        have h1 : (m - 1) + 1 = m := by omega
        have h2 : (m - 1) + 2 = m + 1 := by omega
        have hz1 : Q.coeff (m + 1) = 0 := hzero (m + 1) (by omega)
        have hz2 : Q.coeff (m + 2) = 0 := hzero (m + 2) (by omega)
        rw [h3, h1, h2, hqm, hc_eq_one, hz1, hz2] at h
        simpa using h
      have hbb01 : b = 0 ∨ b = 1 := by
        by_cases hb_zero : b = 0
        · left; exact hb_zero
        · right
          have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
          by_cases ha_zero : a = 0
          · have hbin1 : b + Q.coeff 1 = 0 ∨ b + Q.coeff 1 = 1 := by
              have h := hr1
              simpa [hq0_eq_one, hc_eq_one] using h
            have hq1eq : Q.coeff 1 = 1 - b := by
              rcases hbin1 with h | h
              · linarith [hQnn 1, hbpos]
              · linarith
            have hq2zero : Q.coeff 2 = 0 :=
              (mul_eq_zero.mp hbq2_zero).resolve_left hb_zero
            have hbin2 : b * Q.coeff 1 + Q.coeff 2 = 0 ∨
                b * Q.coeff 1 + Q.coeff 2 = 1 := by
              have h := hr2
              simpa [ha_zero, hq0_eq_one, hc_eq_one] using h
            rw [hq1eq, hq2zero, add_zero] at hbin2
            have hb_le1 : b ≤ 1 := by
              rcases hBbin with h | h <;>
                linarith [hQnn (m - 2), mul_nonneg ha0 (hQnn (m - 1))]
            by_contra hbne1
            have hblt : b < 1 := lt_of_le_of_ne hb_le1 hbne1
            have hpos : 0 < b * (1 - b) := mul_pos hbpos (by linarith)
            have hlt1 : b * (1 - b) < 1 := by nlinarith [sq_nonneg b]
            rcases hbin2 with h | h <;> linarith
          · have hqm2zero : Q.coeff (m - 2) = 0 :=
              (mul_eq_zero.mp ham2_zero').resolve_left ha_zero
            have hqm1zero : Q.coeff (m - 1) = 0 :=
              (mul_eq_zero.mp hbm1_zero').resolve_left hb_zero
            have hB' : b = 0 ∨ b = 1 := by
              rw [hqm2zero, hqm1zero] at hBbin
              simpa using hBbin
            rcases hB' with h | h
            · linarith [hbpos, h]
            · exact h
      have hab01 : a = 0 ∨ a = 1 := by
        by_cases ha_zero : a = 0
        · left; exact ha_zero
        · right
          have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
          rcases hbb01 with hbzero | hbone
          · have hqm2zero : Q.coeff (m - 2) = 0 :=
              (mul_eq_zero.mp ham2_zero').resolve_left ha_zero
            have hprod : a * Q.coeff (m - 1) = 0 ∨
                a * Q.coeff (m - 1) = 1 := by
              have h := hBbin
              rw [hbzero, hqm2zero, zero_add] at h
              simpa using h
            rcases hprod with hp | hp
            · have hqm1zero : Q.coeff (m - 1) = 0 :=
                (mul_eq_zero.mp hp).resolve_left ha_zero
              rw [hqm1zero, zero_add] at hCbin
              rcases hCbin with h | h
              · linarith [hapos]
              · exact h
            · rcases hCbin with hs | hs
              · nlinarith [hQnn (m - 1), hapos]
              · exfalso
                nlinarith [sq_nonneg (a - Q.coeff (m - 1))]
          · have hqm1zero : Q.coeff (m - 1) = 0 := by
              have h := hbm1_zero'
              rw [hbone] at h
              simpa using h
            rw [hqm1zero, zero_add] at hCbin
            rcases hCbin with h | h
            · linarith [hapos]
            · exact h
      exact finish hab01 hbb01

/-- The cubic monic case of the unfair 0-1 polynomial conjecture. -/
theorem binaryMonic_deg_three
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 3)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 2 with ha_def
  set b : ℝ := P.coeff 1 with hb_def
  set c : ℝ := P.coeff 0 with hc_def
  have hc_nonneg : 0 ≤ c := hPnn 0
  have hPform : P = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
    simpa [a, b, c] using eq_cubic_of_monic_natDegree_three P hP hPdeg
  by_cases hc0 : c = 0
  · set S : Polynomial ℝ := X ^ 2 + C a * X + C b with hS_def
    have hPfac : P = X * S := by
      rw [hPform, hc0]
      simp [S]
      ring
    have hSX : (S * X).Monic := by
      rw [mul_comm, ← hPfac]
      exact hP
    have hSmonic : S.Monic := monic_X.of_mul_monic_right hSX
    have hSdeg : S.natDegree = 2 := by
      have hq := Polynomial.natDegree_quadratic (a := (1 : ℝ)) (b := a) (c := b) one_ne_zero
      simpa [S] using hq
    have hR' : ∀ i, (S * Q).coeff i = 0 ∨ (S * Q).coeff i = 1 := by
      intro i
      have h := hR (i + 1)
      have hprod : P * Q = X * (S * Q) := by
        rw [hPfac]
        ring
      have hcoeff : (P * Q).coeff (i + 1) = (S * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at h
      exact h
    have hSnn : ∀ i, 0 ≤ S.coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := binaryMonic_deg_two S Q hSmonic hQ hSdeg hSnn hQnn hR'
    rcases hres with ⟨hS01, hQ01⟩
    have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        left
        rw [hPfac]
        simp
      · obtain ⟨j, rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [hPfac, Polynomial.coeff_X_mul]
        exact hS01 j
    exact ⟨hP01, hQ01⟩
  · have hcpos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    by_cases hq0 : Q.coeff 0 = 0
    · have hex : ∃ j, Q.coeff j ≠ 0 :=
        ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
      let t := Nat.find hex
      have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
      have hq_below : ∀ i < t, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have htpos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := by omega
        apply hqt_ne
        rw [ht0]
        exact hq0
      let Q1 : Polynomial ℝ := divX^[t] Q
      have iterate_coeff : ∀ (r k : ℕ),
          (divX^[r] Q).coeff k = Q.coeff (k + r) := by
        intro r
        induction r with
        | zero =>
            intro k
            simp
        | succ r ih =>
            intro k
            rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
            congr 1
            omega
      have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := by
        intro k
        exact iterate_coeff t k
      have hQ1q0 : Q1.coeff 0 ≠ 0 := by
        rw [hQ1coeff 0]
        simpa using hqt_ne
      have hQfactor : Q = X ^ t * Q1 := by
        ext i
        by_cases hi : i < t
        · rw [Polynomial.coeff_X_pow_mul']
          rw [if_neg (by omega : ¬ t ≤ i)]
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          rw [hd, Nat.add_comm t d, Polynomial.coeff_X_pow_mul, hQ1coeff d]
      have hQ1monic : Q1.Monic := by
        have hmul : (X ^ t * Q1).Monic := by
          rw [← hQfactor]
          exact hQ
        exact (monic_X_pow t).of_mul_monic_left hmul
      have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
        intro i
        have h := hR (i + t)
        have hprod : P * Q = X ^ t * (P * Q1) := by
          rw [hQfactor]
          ring
        have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
          rw [hprod, Polynomial.coeff_X_pow_mul]
        rw [hcoeff] at h
        exact h
      have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
        intro i
        rw [hQ1coeff i]
        exact hQnn (i + t)
      have hcposP : 0 < P.coeff 0 := hcpos
      have hres := binaryMonic_deg_three_normalized P Q1 hP hQ1monic hPdeg
        hPnn hQ1nn hR1 hcposP hQ1q0
      rcases hres with ⟨hP01, hQ101⟩
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i < t
        · left
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          rw [hd]
          have htemp : Q.coeff (t + d) = Q1.coeff d := by
            rw [hQfactor, Nat.add_comm t d, Polynomial.coeff_X_pow_mul]
          rw [htemp]
          exact hQ101 d
      exact ⟨hP01, hQ01⟩
    · exact binaryMonic_deg_three_normalized P Q hP hQ hPdeg hPnn hQnn hR
        hcpos hq0

/-- The monic case with `P.natDegree ≤ 3`. -/
theorem binaryMonic_deg_le_three
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree ≤ 3)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  rcases Nat.lt_or_ge P.natDegree 3 with hlt3 | hge3
  · exact binaryMonic_deg_le_two P Q hP hQ (by omega) hPnn hQnn hR
  · have hdeg3 : P.natDegree = 3 := by omega
    exact binaryMonic_deg_three P Q hP hQ hdeg3 hPnn hQnn hR

/-! ### Quartic case -/

private lemma eq_quartic_of_monic_natDegree_four
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 4) :
    P = X ^ 4 + C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 =>
      have h4 : P.coeff 4 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h4, Polynomial.coeff_X_pow]
  | (k + 5) =>
      have hlt : P.natDegree < k + 5 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

private lemma coeff_quartic_shift
    (Q : Polynomial ℝ) (a b c d : ℝ) (k : ℕ) :
    ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) * Q).coeff (k + 4) =
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
        c * Q.coeff (k + 3) + d * Q.coeff (k + 4) := by
  have hform : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial ℝ) * Q =
      X ^ 4 * Q + X ^ 3 * (C a * Q) + X ^ 2 * (C b * Q) +
        X * (C c * Q) + C d * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul]

private lemma coeff_quartic_zero
    (Q : Polynomial ℝ) (a b c d : ℝ) :
    ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) * Q).coeff 0 =
      d * Q.coeff 0 := by
  have hform : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial ℝ) * Q =
      X ^ 4 * Q + X ^ 3 * (C a * Q) + X ^ 2 * (C b * Q) +
        X * (C c * Q) + C d * Q := by ring
  rw [hform]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  simp [Polynomial.coeff_X_pow_mul']

private lemma coeff_quartic_one
    (Q : Polynomial ℝ) (a b c d : ℝ) :
    ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) * Q).coeff 1 =
      c * Q.coeff 0 + d * Q.coeff 1 := by
  have hform : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial ℝ) * Q =
      X ^ 4 * Q + X ^ 3 * (C a * Q) + X ^ 2 * (C b * Q) +
        X * (C c * Q) + C d * Q := by ring
  have h4 : (X ^ 4 * Q).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C a * Q)).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C b * Q)).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have hx : (X * (C c * Q)).coeff 1 = c * Q.coeff 0 := by
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 1 = d * Q.coeff 1 := by
    simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h4, h3, h2, hx, hd]
  ring

private lemma coeff_quartic_two
    (Q : Polynomial ℝ) (a b c d : ℝ) :
    ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) * Q).coeff 2 =
      b * Q.coeff 0 + c * Q.coeff 1 + d * Q.coeff 2 := by
  have hform : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial ℝ) * Q =
      X ^ 4 * Q + X ^ 3 * (C a * Q) + X ^ 2 * (C b * Q) +
        X * (C c * Q) + C d * Q := by ring
  have h4 : (X ^ 4 * Q).coeff 2 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C a * Q)).coeff 2 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C b * Q)).coeff 2 = b * Q.coeff 0 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have hx : (X * (C c * Q)).coeff 2 = c * Q.coeff 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 2 = d * Q.coeff 2 := by
    simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h4, h3, h2, hx, hd]
  ring

private lemma coeff_quartic_three
    (Q : Polynomial ℝ) (a b c d : ℝ) :
    ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) * Q).coeff 3 =
      a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 + d * Q.coeff 3 := by
  have hform : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial ℝ) * Q =
      X ^ 4 * Q + X ^ 3 * (C a * Q) + X ^ 2 * (C b * Q) +
        X * (C c * Q) + C d * Q := by ring
  have h4 : (X ^ 4 * Q).coeff 3 = 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C a * Q)).coeff 3 = a * Q.coeff 0 := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have h2 : (X ^ 2 * (C b * Q)).coeff 3 = b * Q.coeff 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have hx : (X * (C c * Q)).coeff 3 = c * Q.coeff 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 3 = d * Q.coeff 3 := by
    simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h4, h3, h2, hx, hd]
  ring

private lemma add_four_binary {x y z t w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + w = 0 ∨ x + y + z + t + w = 1) :
    w = 0 ∨ w = 1 := by
  have htnn : 0 ≤ t := by
    rcases ht with rfl | rfl <;> norm_num
  have htw_nn : 0 ≤ t + w := by linarith
  have h3 : x + y + z + (t + w) = 0 ∨ x + y + z + (t + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have htw : t + w = 0 ∨ t + w = 1 := add_three_binary hx hy hz htw_nn h3
  rcases ht with rfl | rfl
  · simpa using htw
  · rcases htw with h0 | h1
    · exfalso; linarith
    · left; linarith

/--
The low-end trinary contradiction for the quartic case.

The six real parameters are the three middle coefficients `A, B, C` of
`1 + C X + B X² + A X³ + X⁴` and the first four coefficients `q1,…,q4` of
the cofactor.  The four diagonal sums `h1`--`h3` are binary, while `h4`
says that the fourth diagonal equals `1`.  If at least one of `A,B,C` is
strictly between `0` and `1`, contradiction follows unless `C = 0` and
`0 < A < 1`; that sole exception is handled by applying the same lemma to
the reversed polynomial.
-/
private lemma quartic_low_contra
    (A B C q1 q2 q3 q4 : ℝ)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (h1 : C + q1 = 0 ∨ C + q1 = 1)
    (h2 : B + C * q1 + q2 = 0 ∨ B + C * q1 + q2 = 1)
    (h3 : A + B * q1 + C * q2 + q3 = 0 ∨ A + B * q1 + C * q2 + q3 = 1)
    (h4 : q4 + A * q1 + B * q2 + C * q3 = 0)
    (hfrac : (A ≠ 0 ∧ A ≠ 1) ∨ (B ≠ 0 ∧ B ≠ 1) ∨ (C ≠ 0 ∧ C ≠ 1))
    (hnotexc : ¬ (C = 0 ∧ 0 < A ∧ A < 1)) : False := by
  have hAq1nn : 0 ≤ A * q1 := mul_nonneg hA0 hq1
  have hBq2nn : 0 ≤ B * q2 := mul_nonneg hB0 hq2
  have hCq3nn : 0 ≤ C * q3 := mul_nonneg hC0 hq3
  have hAq1 : A * q1 = 0 := by linarith
  have hBq2 : B * q2 = 0 := by linarith
  have hCq3 : C * q3 = 0 := by linarith
  have hq4z : q4 = 0 := by linarith
  rcases hC0.eq_or_lt with hC0eq | hCpos
  · have hCz : C = 0 := hC0eq.symm
    have hA01 : A = 0 ∨ A = 1 := by
      by_cases hAz : A = 0
      · exact Or.inl hAz
      · right
        have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
        have hAnotlt : ¬ A < 1 := fun hlt => hnotexc ⟨hCz, hApos, hlt⟩
        have hAge : 1 ≤ A := le_of_not_gt hAnotlt
        linarith
    have hBf : B ≠ 0 ∧ B ≠ 1 := by
      rcases hfrac with ⟨hAne0, hAne1⟩ | hBf | ⟨hCne0, _⟩
      · rcases hA01 with h | h
        · exact absurd h hAne0
        · exact absurd h hAne1
      · exact hBf
      · exact absurd hCz hCne0
    have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBf.1)
    have hBlt : B < 1 := lt_of_le_of_ne hB1 hBf.2
    have h2' : B + q2 = 0 ∨ B + q2 = 1 := by simpa [hCz] using h2
    have hq2pos : 0 < q2 := by
      rcases h2' with h | h <;> linarith
    have hprodpos : 0 < B * q2 := mul_pos hBpos hq2pos
    linarith
  · have hCne0 : C ≠ 0 := ne_of_gt hCpos
    rcases lt_or_eq_of_le hC1 with hClt | hCeq1
    · -- 0 < C < 1
      have hq1eq : q1 = 1 - C := by
        rcases h1 with h | h <;> linarith
      have hq1pos : 0 < q1 := by linarith
      have hAz : A = 0 := (mul_eq_zero.mp hAq1).resolve_right (ne_of_gt hq1pos)
      have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left hCne0
      have hCq1pos : 0 < C * q1 := mul_pos hCpos hq1pos
      have hCq1lt1 : C * q1 < 1 := by
        calc C * q1 < C * 1 := mul_lt_mul_of_pos_left (by linarith) hCpos
          _ = C := mul_one C
          _ < 1 := hClt
      have h2eq : B + C * q1 + q2 = 1 := by
        rcases h2 with h | h
        · linarith
        · exact h
      have h3' : B * q1 + C * q2 = 0 ∨ B * q1 + C * q2 = 1 := by
        simpa [hAz, hq3z] using h3
      by_cases hBz : B = 0
      · have h2'' : C * q1 + q2 = 1 := by simpa [hBz] using h2eq
        have h3'' : C * q2 = 0 ∨ C * q2 = 1 := by simpa [hBz] using h3'
        rcases h3'' with h | h
        · have hq2z : q2 = 0 := (mul_eq_zero.mp h).resolve_left hCne0
          linarith
        · have hq2lt1 : q2 < 1 := by linarith
          have hlt : C * q2 < C := by
            calc C * q2 < C * 1 := mul_lt_mul_of_pos_left hq2lt1 hCpos
              _ = C := mul_one C
          linarith
      · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
        by_cases hBone : B = 1
        · rw [hBone] at h2eq
          linarith
        · have hBlt1 : B < 1 := lt_of_le_of_ne hB1 hBone
          have hq2z : q2 = 0 := (mul_eq_zero.mp hBq2).resolve_left hBz
          rw [hq2z, add_zero] at h2eq
          have h3'' : B * q1 = 0 ∨ B * q1 = 1 := by
            simpa [hq2z] using h3'
          have hprodpos : 0 < B * q1 := mul_pos hBpos hq1pos
          have hprodlt : B * q1 < 1 := by
            calc B * q1 < 1 * q1 := mul_lt_mul_of_pos_right hBlt1 hq1pos
              _ = q1 := one_mul q1
              _ < 1 := by linarith
          rcases h3'' with h | h <;> linarith
    · -- C = 1
      have hq1z : q1 = 0 := by
        rcases h1 with h | h <;> linarith
      have hq3z : q3 = 0 := by
        rw [hCeq1, one_mul] at hCq3
        exact hCq3
      have h2' : B + q2 = 0 ∨ B + q2 = 1 := by
        simpa [hCeq1, hq1z] using h2
      have h3' : A + q2 = 0 ∨ A + q2 = 1 := by
        simpa [hCeq1, hq1z, hq3z] using h3
      rcases hfrac with ⟨hAne0, hAne1⟩ | ⟨hBne0, hBne1⟩ | ⟨hCne0', hCne1'⟩
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAne0)
        have hAlt : A < 1 := lt_of_le_of_ne hA1 hAne1
        have hsum : A + q2 = 1 := by
          rcases h3' with h | h <;> linarith
        have hq2pos : 0 < q2 := by linarith
        have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
        rw [hBz, zero_add] at h2'
        rcases h2' with h | h <;> linarith
      · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBne0)
        have hq2z : q2 = 0 := (mul_eq_zero.mp hBq2).resolve_left hBne0
        rw [hq2z, add_zero] at h2'
        rcases h2' with h | h
        · exact hBne0 h
        · exact hBne1 h
      · exact (hCne1' hCeq1).elim

private lemma quartic_binary_cofactor
    (Q : Polynomial ℝ) (a b c : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1) * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => right; exact hq0
    | 1 =>
        have h := hR 1
        rw [coeff_quartic_one] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        rcases hc with rfl | rfl
        · rcases h with h | h
          · left; linarith
          · right; linarith
        · rcases h with h | h
          · exfalso; linarith [hQnn 1]
          · left; linarith
    | 2 =>
        have h := hR 2
        rw [coeff_quartic_two] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have h' : b + c * Q.coeff 1 + 0 + Q.coeff 2 = 0 ∨
            b + c * Q.coeff 1 + 0 + Q.coeff 2 = 1 := by
          simpa using h
        exact add_three_binary hb (mul_binary hc hq1) (Or.inl rfl) (hQnn 2) h'
    | 3 =>
        have h := hR 3
        rw [coeff_quartic_three] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have h' : a + b * Q.coeff 1 + c * Q.coeff 2 + Q.coeff 3 = 0 ∨
            a + b * Q.coeff 1 + c * Q.coeff 2 + Q.coeff 3 = 1 := by
          simpa using h
        exact add_three_binary ha (mul_binary hb hq1) (mul_binary hc hq2) (hQnn 3) h'
    | (k + 4) =>
        have hk0 : Q.coeff k = 0 ∨ Q.coeff k = 1 := ih k (by omega)
        have hk1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 := ih (k + 1) (by omega)
        have hk2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 := ih (k + 2) (by omega)
        have hk3 : Q.coeff (k + 3) = 0 ∨ Q.coeff (k + 3) = 1 := ih (k + 3) (by omega)
        have h := hR (k + 4)
        rw [coeff_quartic_shift Q a b c 1 k] at h
        simp only [one_mul] at h
        exact add_four_binary hk0 (mul_binary ha hk1) (mul_binary hb hk2)
          (mul_binary hc hk3) (hQnn (k + 4)) h

private lemma binaryMonic_deg_four_normalized
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 4)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hdpos : 0 < P.coeff 0) (hq0ne : Q.coeff 0 ≠ 0) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 3 with ha_def
  set b : ℝ := P.coeff 2 with hb_def
  set c : ℝ := P.coeff 1 with hc_def
  set d : ℝ := P.coeff 0 with hd_def
  have ha0 : 0 ≤ a := hPnn 3
  have hb0 : 0 ≤ b := hPnn 2
  have hc0 : 0 ≤ c := hPnn 1
  have hdpos' : 0 < d := hdpos
  have hq0pos : 0 < Q.coeff 0 := lt_of_le_of_ne (hQnn 0) (Ne.symm hq0ne)
  have hPform : P = X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d := by
    simpa [a, b, c, d] using eq_quartic_of_monic_natDegree_four P hP hPdeg
  set m : ℕ := Q.natDegree with hm_def
  have hqm : Q.coeff m = 1 := hQ.coeff_natDegree
  have hzero : ∀ k, m < k → Q.coeff k = 0 := by
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases Nat.lt_or_ge m 4 with hmlt | hmge
  · have hQdeg : Q.natDegree ≤ 3 := by omega
    have hRswap : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
      intro i
      rw [mul_comm]
      exact hR i
    have hres := binaryMonic_deg_le_three Q P hQ hP hQdeg hQnn hPnn hRswap
    exact ⟨hres.2, hres.1⟩
  · have hm4 : 4 ≤ m := hmge
    -- low diagonals
    have hR1raw : c * Q.coeff 0 + d * Q.coeff 1 = 0 ∨
        c * Q.coeff 0 + d * Q.coeff 1 = 1 := by
      have h := hR 1
      rw [hPform, coeff_quartic_one] at h
      exact h
    have hR4 : Q.coeff 0 + a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
        d * Q.coeff 4 = 0 ∨
        Q.coeff 0 + a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
          d * Q.coeff 4 = 1 := by
      have h := hR 4
      rw [hPform, coeff_quartic_shift Q a b c d 0] at h
      simpa using h
    have hq0_le_one : Q.coeff 0 ≤ 1 := by
      have h1 := mul_nonneg ha0 (hQnn 1)
      have h2 := mul_nonneg hb0 (hQnn 2)
      have h3 := mul_nonneg hc0 (hQnn 3)
      have h4 := mul_nonneg hdpos'.le (hQnn 4)
      rcases hR4 with h | h <;> linarith
    -- top diagonal at degree m
    have hRm : Q.coeff (m - 4) + a * Q.coeff (m - 3) + b * Q.coeff (m - 2) +
        c * Q.coeff (m - 1) + d * Q.coeff m = 0 ∨
        Q.coeff (m - 4) + a * Q.coeff (m - 3) + b * Q.coeff (m - 2) +
          c * Q.coeff (m - 1) + d * Q.coeff m = 1 := by
      have h := hR m
      rw [hPform] at h
      have hcoef := coeff_quartic_shift Q a b c d (m - 4)
      rw [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega,
        show m - 4 + 3 = m - 1 by omega,
        show (m - 4) + 4 = m by omega] at hcoef
      rw [hcoef] at h
      exact h
    rw [hqm, mul_one] at hRm
    have hd_le_one : d ≤ 1 := by
      have h1 := hQnn (m - 4)
      have h2 := mul_nonneg ha0 (hQnn (m - 3))
      have h3 := mul_nonneg hb0 (hQnn (m - 2))
      have h4 := mul_nonneg hc0 (hQnn (m - 1))
      rcases hRm with h | h <;> linarith
    have hR0 : d * Q.coeff 0 = 0 ∨ d * Q.coeff 0 = 1 := by
      have h := hR 0
      rw [hPform, coeff_quartic_zero] at h
      exact h
    have hdq0 : d * Q.coeff 0 = 1 := by
      rcases hR0 with h | h
      · exfalso
        have hpos : 0 < d * Q.coeff 0 := mul_pos hdpos' hq0pos
        linarith
      · exact h
    have hd_eq_one : d = 1 := by
      by_contra hne
      have hdlt : d < 1 := lt_of_le_of_ne hd_le_one hne
      have hlt : d * Q.coeff 0 < 1 * Q.coeff 0 :=
        mul_lt_mul_of_pos_right hdlt hq0pos
      rw [one_mul] at hlt
      linarith
    have hq0_eq_one : Q.coeff 0 = 1 := by
      rw [hd_eq_one, one_mul] at hdq0
      exact hdq0
    have hR1 : c + Q.coeff 1 = 0 ∨ c + Q.coeff 1 = 1 := by
      rw [hq0_eq_one, hd_eq_one] at hR1raw
      simpa using hR1raw
    have hc_le_one : c ≤ 1 := by
      have hq1n := hQnn 1
      rcases hR1 with h | h <;> linarith
    -- top diagonals at m+3, m+2, m+1
    have hT1 : Q.coeff (m - 1) + a = 0 ∨ Q.coeff (m - 1) + a = 1 := by
      have h := hR (m + 3)
      rw [hPform] at h
      have hcoef := coeff_quartic_shift Q a b c d (m - 1)
      rw [show (m - 1) + 4 = m + 3 by omega] at hcoef
      rw [hcoef] at h
      rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega,
        show m - 1 + 3 = m + 2 by omega,
        hqm, hzero (m + 1) (by omega), hzero (m + 2) (by omega),
        hzero (m + 3) (by omega), hd_eq_one] at h
      simpa using h
    have ha_le_one : a ≤ 1 := by
      have hq := hQnn (m - 1)
      rcases hT1 with h | h <;> linarith
    have hT2raw : Q.coeff (m - 2) + a * Q.coeff (m - 1) + b = 0 ∨
        Q.coeff (m - 2) + a * Q.coeff (m - 1) + b = 1 := by
      have h := hR (m + 2)
      rw [hPform] at h
      have hcoef := coeff_quartic_shift Q a b c d (m - 2)
      rw [show (m - 2) + 4 = m + 2 by omega] at hcoef
      rw [hcoef] at h
      rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega,
        show m - 2 + 3 = m + 1 by omega,
        hqm, hzero (m + 1) (by omega), hzero (m + 2) (by omega),
        hd_eq_one] at h
      simpa using h
    have hT2 : b + a * Q.coeff (m - 1) + Q.coeff (m - 2) = 0 ∨
        b + a * Q.coeff (m - 1) + Q.coeff (m - 2) = 1 := by
      rcases hT2raw with h | h
      · left; linarith
      · right; linarith
    have hb_le_one : b ≤ 1 := by
      have hq := hQnn (m - 2)
      have hq' := mul_nonneg ha0 (hQnn (m - 1))
      rcases hT2 with h | h <;> linarith
    have hT3raw : Q.coeff (m - 3) + a * Q.coeff (m - 2) + b * Q.coeff (m - 1) +
        c = 0 ∨
        Q.coeff (m - 3) + a * Q.coeff (m - 2) + b * Q.coeff (m - 1) +
          c = 1 := by
      have h := hR (m + 1)
      rw [hPform] at h
      have hcoef := coeff_quartic_shift Q a b c d (m - 3)
      rw [show (m - 3) + 4 = m + 1 by omega] at hcoef
      rw [hcoef] at h
      rw [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega,
        show m - 3 + 3 = m by omega,
        hqm, hzero (m + 1) (by omega), hd_eq_one] at h
      simpa using h
    have hT3 : c + b * Q.coeff (m - 1) + a * Q.coeff (m - 2) + Q.coeff (m - 3) = 0 ∨
        c + b * Q.coeff (m - 1) + a * Q.coeff (m - 2) + Q.coeff (m - 3) = 1 := by
      rcases hT3raw with h | h
      · left; linarith
      · right; linarith
    rw [hd_eq_one] at hRm
    have hT4 : Q.coeff (m - 4) + a * Q.coeff (m - 3) + b * Q.coeff (m - 2) +
        c * Q.coeff (m - 1) = 0 := by
      have h1 := hQnn (m - 4)
      have h2 := mul_nonneg ha0 (hQnn (m - 3))
      have h3 := mul_nonneg hb0 (hQnn (m - 2))
      have h4 := mul_nonneg hc0 (hQnn (m - 1))
      rcases hRm with h | h <;> linarith
    -- remaining low diagonals, after d = 1 and q0 = 1
    have hR2 : b + c * Q.coeff 1 + Q.coeff 2 = 0 ∨
        b + c * Q.coeff 1 + Q.coeff 2 = 1 := by
      have h := hR 2
      rw [hPform, coeff_quartic_two, hq0_eq_one, hd_eq_one] at h
      simpa using h
    have hR3 : a + b * Q.coeff 1 + c * Q.coeff 2 + Q.coeff 3 = 0 ∨
        a + b * Q.coeff 1 + c * Q.coeff 2 + Q.coeff 3 = 1 := by
      have h := hR 3
      rw [hPform, coeff_quartic_three, hq0_eq_one, hd_eq_one] at h
      simpa using h
    have hlow4 : Q.coeff 4 + a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 = 0 := by
      rw [hd_eq_one, hq0_eq_one] at hR4
      have h1 := mul_nonneg ha0 (hQnn 1)
      have h2 := mul_nonneg hb0 (hQnn 2)
      have h3 := mul_nonneg hc0 (hQnn 3)
      have h4 := hQnn 4
      rcases hR4 with h | h <;> linarith
    by_cases hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1
    · have ha01 : a = 0 ∨ a = 1 := by simpa [a] using hP01 3
      have hb01 : b = 0 ∨ b = 1 := by simpa [b] using hP01 2
      have hc01 : c = 0 ∨ c = 1 := by simpa [c] using hP01 1
      have hRq : ∀ i, ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1) * Q).coeff i = 0 ∨
          ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1) * Q).coeff i = 1 := by
        intro i
        have h := hR i
        rw [hPform, hd_eq_one] at h
        exact h
      exact ⟨hP01, quartic_binary_cofactor Q a b c ha01 hb01 hc01 hQnn hq0_eq_one hRq⟩
    · have hfrac_low : (a ≠ 0 ∧ a ≠ 1) ∨ (b ≠ 0 ∧ b ≠ 1) ∨ (c ≠ 0 ∧ c ≠ 1) := by
        by_contra hcon
        push_neg at hcon
        rcases hcon with ⟨ha01, hb01, hc01⟩
        apply hP01
        intro i
        rw [hPform, hd_eq_one]
        match i with
        | 0 => right; simp
        | 1 =>
            have hcoef : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1).coeff 1 = c := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            rw [hcoef]
            by_cases hc0 : c = 0
            · left; exact hc0
            · right; exact hc01 hc0
        | 2 =>
            have hcoef : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1).coeff 2 = b := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            rw [hcoef]
            by_cases hb0 : b = 0
            · left; exact hb0
            · right; exact hb01 hb0
        | 3 =>
            have hcoef : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1).coeff 3 = a := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            rw [hcoef]
            by_cases ha0' : a = 0
            · left; exact ha0'
            · right; exact ha01 ha0'
        | 4 =>
            have hcoef : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C 1).coeff 4 = 1 := by
              simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
            right
            exact hcoef
        | (k + 5) =>
            left
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      by_cases hexc : c = 0 ∧ 0 < a ∧ a < 1
      · -- apply the low-end lemma to the reversed end
        have htop1 : a + Q.coeff (m - 1) = 0 ∨ a + Q.coeff (m - 1) = 1 := by
          rcases hT1 with h | h
          · left; linarith
          · right; linarith
        have htop2 : b + a * Q.coeff (m - 1) + Q.coeff (m - 2) = 0 ∨
            b + a * Q.coeff (m - 1) + Q.coeff (m - 2) = 1 := hT2
        have htop3 : c + b * Q.coeff (m - 1) + a * Q.coeff (m - 2) +
            Q.coeff (m - 3) = 0 ∨
            c + b * Q.coeff (m - 1) + a * Q.coeff (m - 2) +
              Q.coeff (m - 3) = 1 := hT3
        have htop4 : Q.coeff (m - 4) + c * Q.coeff (m - 1) + b * Q.coeff (m - 2) +
            a * Q.coeff (m - 3) = 0 := by linarith [hT4]
        have hfrac_top : (c ≠ 0 ∧ c ≠ 1) ∨ (b ≠ 0 ∧ b ≠ 1) ∨ (a ≠ 0 ∧ a ≠ 1) := by
          rcases hfrac_low with ⟨h0, h1⟩ | hB | ⟨h0, h1⟩
          · exact Or.inr (Or.inr ⟨h0, h1⟩)
          · exact Or.inr (Or.inl hB)
          · exact Or.inl ⟨h0, h1⟩
        have hnotexc_top : ¬ (a = 0 ∧ 0 < c ∧ c < 1) := by
          intro h
          exact (ne_of_gt hexc.2.1) h.1
        exfalso
        exact quartic_low_contra c b a (Q.coeff (m - 1)) (Q.coeff (m - 2))
          (Q.coeff (m - 3)) (Q.coeff (m - 4))
          hc0 hc_le_one hb0 hb_le_one ha0 ha_le_one
          (hQnn (m - 1)) (hQnn (m - 2)) (hQnn (m - 3)) (hQnn (m - 4))
          htop1 htop2 htop3 htop4 hfrac_top hnotexc_top
      · exfalso
        exact quartic_low_contra a b c (Q.coeff 1) (Q.coeff 2) (Q.coeff 3) (Q.coeff 4)
          ha0 ha_le_one hb0 hb_le_one hc0 hc_le_one
          (hQnn 1) (hQnn 2) (hQnn 3) (hQnn 4)
          hR1 hR2 hR3 hlow4 hfrac_low hexc

/-- The quartic monic case of the unfair 0-1 polynomial conjecture. -/
theorem binaryMonic_deg_four
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 4)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 3 with ha_def
  set b : ℝ := P.coeff 2 with hb_def
  set c : ℝ := P.coeff 1 with hc_def
  set d : ℝ := P.coeff 0 with hd_def
  have hd_nonneg : 0 ≤ d := hPnn 0
  have hPform : P = X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d := by
    simpa [a, b, c, d] using eq_quartic_of_monic_natDegree_four P hP hPdeg
  by_cases hd0 : d = 0
  · set S : Polynomial ℝ := X ^ 3 + C a * X ^ 2 + C b * X + C c with hS_def
    have hPfac : P = X * S := by
      rw [hPform, hd0]
      simp [S]
      ring
    have hSX : (S * X).Monic := by
      rw [mul_comm, ← hPfac]
      exact hP
    have hSmonic : S.Monic := monic_X.of_mul_monic_right hSX
    have hSdeg : S.natDegree = 3 := by
      simpa [S] using
        Polynomial.natDegree_cubic (a := (1 : ℝ)) (b := a) (c := b) (d := c) one_ne_zero
    have hR' : ∀ i, (S * Q).coeff i = 0 ∨ (S * Q).coeff i = 1 := by
      intro i
      have h := hR (i + 1)
      have hprod : P * Q = X * (S * Q) := by
        rw [hPfac]
        ring
      have hcoeff : (P * Q).coeff (i + 1) = (S * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at h
      exact h
    have hSnn : ∀ i, 0 ≤ S.coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := binaryMonic_deg_three S Q hSmonic hQ hSdeg hSnn hQnn hR'
    rcases hres with ⟨hS01, hQ01⟩
    have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        left
        rw [hPfac]
        simp
      · obtain ⟨j, rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [hPfac, Polynomial.coeff_X_mul]
        exact hS01 j
    exact ⟨hP01, hQ01⟩
  · have hdpos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    by_cases hq0 : Q.coeff 0 = 0
    · have hex : ∃ j, Q.coeff j ≠ 0 :=
        ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
      let t := Nat.find hex
      have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
      have hq_below : ∀ i < t, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have htpos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := by omega
        apply hqt_ne
        rw [ht0]
        exact hq0
      let Q1 : Polynomial ℝ := divX^[t] Q
      have iterate_coeff : ∀ (r k : ℕ),
          (divX^[r] Q).coeff k = Q.coeff (k + r) := by
        intro r
        induction r with
        | zero =>
            intro k
            simp
        | succ r ih =>
            intro k
            rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
            congr 1
            omega
      have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := by
        intro k
        exact iterate_coeff t k
      have hQ1q0 : Q1.coeff 0 ≠ 0 := by
        rw [hQ1coeff 0]
        simpa using hqt_ne
      have hQfactor : Q = X ^ t * Q1 := by
        ext i
        by_cases hi : i < t
        · rw [Polynomial.coeff_X_pow_mul']
          rw [if_neg (by omega : ¬ t ≤ i)]
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
          rw [hdd, Nat.add_comm t dd, Polynomial.coeff_X_pow_mul, hQ1coeff dd]
      have hQ1monic : Q1.Monic := by
        have hmul : (X ^ t * Q1).Monic := by
          rw [← hQfactor]
          exact hQ
        exact (monic_X_pow t).of_mul_monic_left hmul
      have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
        intro i
        have h := hR (i + t)
        have hprod : P * Q = X ^ t * (P * Q1) := by
          rw [hQfactor]
          ring
        have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
          rw [hprod, Polynomial.coeff_X_pow_mul]
        rw [hcoeff] at h
        exact h
      have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
        intro i
        rw [hQ1coeff i]
        exact hQnn (i + t)
      have hdposP : 0 < P.coeff 0 := hdpos
      have hres := binaryMonic_deg_four_normalized P Q1 hP hQ1monic hPdeg
        hPnn hQ1nn hR1 hdposP hQ1q0
      rcases hres with ⟨hP01, hQ101⟩
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i < t
        · left
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
          rw [hdd]
          have htemp : Q.coeff (t + dd) = Q1.coeff dd := by
            rw [hQfactor, Nat.add_comm t dd, Polynomial.coeff_X_pow_mul]
          rw [htemp]
          exact hQ101 dd
      exact ⟨hP01, hQ01⟩
    · exact binaryMonic_deg_four_normalized P Q hP hQ hPdeg hPnn hQnn hR
        hdpos hq0

/-- The monic case with `P.natDegree ≤ 4`. -/
theorem binaryMonic_deg_le_four
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree ≤ 4)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  rcases Nat.lt_or_ge P.natDegree 4 with hlt4 | hge4
  · exact binaryMonic_deg_le_three P Q hP hQ (by omega) hPnn hQnn hR
  · have hdeg4 : P.natDegree = 4 := by omega
    exact binaryMonic_deg_four P Q hP hQ hdeg4 hPnn hQnn hR

private lemma eq_quintic_of_monic_natDegree_five
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 5) :
    P = X ^ 5 + C (P.coeff 4) * X ^ 4 + C (P.coeff 3) * X ^ 3 +
      C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 =>
      have h5 : P.coeff 5 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h5, Polynomial.coeff_X_pow]
  | (k + 6) =>
      have hlt : P.natDegree < k + 6 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

private lemma coeff_quintic_shift
    (Q : Polynomial ℝ) (a b c e d : ℝ) (k : ℕ) :
    ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d) * Q).coeff (k + 5) =
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
        c * Q.coeff (k + 3) + e * Q.coeff (k + 4) + d * Q.coeff (k + 5) := by
  have hform : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d : Polynomial ℝ) * Q =
      X ^ 5 * Q + X ^ 4 * (C a * Q) + X ^ 3 * (C b * Q) + X ^ 2 * (C c * Q) +
        X * (C e * Q) + C d * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private lemma coeff_quintic_zero
    (Q : Polynomial ℝ) (a b c e d : ℝ) :
    ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d) * Q).coeff 0 =
      d * Q.coeff 0 := by
  have hform : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d : Polynomial ℝ) * Q =
      X ^ 5 * Q + X ^ 4 * (C a * Q) + X ^ 3 * (C b * Q) + X ^ 2 * (C c * Q) +
        X * (C e * Q) + C d * Q := by ring
  rw [hform]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  simp [Polynomial.coeff_X_pow_mul']

private lemma coeff_quintic_one
    (Q : Polynomial ℝ) (a b c e d : ℝ) :
    ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d) * Q).coeff 1 =
      e * Q.coeff 0 + d * Q.coeff 1 := by
  have hform : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d : Polynomial ℝ) * Q =
      X ^ 5 * Q + X ^ 4 * (C a * Q) + X ^ 3 * (C b * Q) + X ^ 2 * (C c * Q) +
        X * (C e * Q) + C d * Q := by ring
  have h5 : (X ^ 5 * Q).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C a * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C b * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C c * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have hx : (X * (C e * Q)).coeff 1 = e * Q.coeff 0 := by
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 1 = d * Q.coeff 1 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, h5, h4, h3, h2, hx, hd]
  ring

private lemma coeff_quintic_two
    (Q : Polynomial ℝ) (a b c e d : ℝ) :
    ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d) * Q).coeff 2 =
      c * Q.coeff 0 + e * Q.coeff 1 + d * Q.coeff 2 := by
  have hform : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d : Polynomial ℝ) * Q =
      X ^ 5 * Q + X ^ 4 * (C a * Q) + X ^ 3 * (C b * Q) + X ^ 2 * (C c * Q) +
        X * (C e * Q) + C d * Q := by ring
  have h5 : (X ^ 5 * Q).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C a * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C b * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C c * Q)).coeff 2 = c * Q.coeff 0 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have hx : (X * (C e * Q)).coeff 2 = e * Q.coeff 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 2 = d * Q.coeff 2 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, h5, h4, h3, h2, hx, hd]
  ring

private lemma coeff_quintic_three
    (Q : Polynomial ℝ) (a b c e d : ℝ) :
    ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d) * Q).coeff 3 =
      b * Q.coeff 0 + c * Q.coeff 1 + e * Q.coeff 2 + d * Q.coeff 3 := by
  have hform : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d : Polynomial ℝ) * Q =
      X ^ 5 * Q + X ^ 4 * (C a * Q) + X ^ 3 * (C b * Q) + X ^ 2 * (C c * Q) +
        X * (C e * Q) + C d * Q := by ring
  have h5 : (X ^ 5 * Q).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C a * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C b * Q)).coeff 3 = b * Q.coeff 0 := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have h2 : (X ^ 2 * (C c * Q)).coeff 3 = c * Q.coeff 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have hx : (X * (C e * Q)).coeff 3 = e * Q.coeff 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 3 = d * Q.coeff 3 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, h5, h4, h3, h2, hx, hd]
  ring

private lemma coeff_quintic_four
    (Q : Polynomial ℝ) (a b c e d : ℝ) :
    ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d) * Q).coeff 4 =
      a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 + e * Q.coeff 3 + d * Q.coeff 4 := by
  have hform : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C d : Polynomial ℝ) * Q =
      X ^ 5 * Q + X ^ 4 * (C a * Q) + X ^ 3 * (C b * Q) + X ^ 2 * (C c * Q) +
        X * (C e * Q) + C d * Q := by ring
  have h5 : (X ^ 5 * Q).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C a * Q)).coeff 4 = a * Q.coeff 0 := by
    rw [show (4 : ℕ) = 0 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have h3 : (X ^ 3 * (C b * Q)).coeff 4 = b * Q.coeff 1 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have h2 : (X ^ 2 * (C c * Q)).coeff 4 = c * Q.coeff 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp [Polynomial.coeff_C_mul]
  have hx : (X * (C e * Q)).coeff 4 = e * Q.coeff 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hd : (C d * Q).coeff 4 = d * Q.coeff 4 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, h5, h4, h3, h2, hx, hd]
  ring

private lemma add_five_binary {x y z t u w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + u + w = 0 ∨ x + y + z + t + u + w = 1) :
    w = 0 ∨ w = 1 := by
  have htnn : 0 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have hunn : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have huw_nn : 0 ≤ u + w := by linarith
  have h4 : x + y + z + t + (u + w) = 0 ∨ x + y + z + t + (u + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have huw : u + w = 0 ∨ u + w = 1 := add_four_binary hx hy hz ht huw_nn h4
  rcases hu with rfl | rfl
  · simpa using huw
  · rcases huw with h0 | h1
    · exfalso; linarith
    · left; linarith

private lemma quintic_binary_cofactor
    (Q : Polynomial ℝ) (a b c e : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (he : e = 0 ∨ e = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C e * X + C 1) * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => right; exact hq0
    | 1 =>
        have h := hR 1
        rw [coeff_quintic_one] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        rcases he with rfl | rfl
        · rcases h with h | h
          · left; linarith
          · right; linarith
        · rcases h with h | h
          · exfalso; linarith [hQnn 1]
          · left; linarith
    | 2 =>
        have h := hR 2
        rw [coeff_quintic_two] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have h' : c + e * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 0 ∨
            c + e * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 1 := by
          simpa using h
        exact add_three_binary hc (mul_binary he hq1) (Or.inl rfl) (hQnn 2) h'
    | 3 =>
        have h := hR 3
        rw [coeff_quintic_three] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have h' : b + c * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 0 ∨
            b + c * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 1 := by
          simpa using h
        exact add_three_binary hb (mul_binary hc hq1) (mul_binary he hq2) (hQnn 3) h'
    | 4 =>
        have h := hR 4
        rw [coeff_quintic_four] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have h' : a + b * Q.coeff 1 + c * Q.coeff 2 + e * Q.coeff 3 + Q.coeff 4 = 0 ∨
            a + b * Q.coeff 1 + c * Q.coeff 2 + e * Q.coeff 3 + Q.coeff 4 = 1 := by
          simpa using h
        exact add_four_binary ha (mul_binary hb hq1) (mul_binary hc hq2)
          (mul_binary he hq3) (hQnn 4) h'
    | (k + 5) =>
        have hk0 : Q.coeff k = 0 ∨ Q.coeff k = 1 := ih k (by omega)
        have hk1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 := ih (k + 1) (by omega)
        have hk2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 := ih (k + 2) (by omega)
        have hk3 : Q.coeff (k + 3) = 0 ∨ Q.coeff (k + 3) = 1 := ih (k + 3) (by omega)
        have hk4 : Q.coeff (k + 4) = 0 ∨ Q.coeff (k + 4) = 1 := ih (k + 4) (by omega)
        have h := hR (k + 5)
        rw [coeff_quintic_shift Q a b c e 1 k] at h
        simp only [one_mul] at h
        exact add_five_binary hk0 (mul_binary ha hk1) (mul_binary hb hk2)
          (mul_binary hc hk3) (mul_binary he hk4) (hQnn (k + 5)) h

private lemma quintic_low_shape
    (A B C D q1 q2 q3 q4 q5 : ℝ)
    (hA0 : 0 ≤ A) (hA_le : A ≤ 1) (hB0 : 0 ≤ B) (hB_le : B ≤ 1)
    (hC0 : 0 ≤ C) (hC_le : C ≤ 1) (hD0 : 0 ≤ D) (hD_le : D ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (hq5 : 0 ≤ q5)
    (h1 : D + q1 = 0 ∨ D + q1 = 1)
    (h2 : C + D * q1 + q2 = 0 ∨ C + D * q1 + q2 = 1)
    (h3 : B + C * q1 + D * q2 + q3 = 0 ∨ B + C * q1 + D * q2 + q3 = 1)
    (h4 : A + B * q1 + C * q2 + D * q3 + q4 = 0 ∨
      A + B * q1 + C * q2 + D * q3 + q4 = 1)
    (h5 : q5 + A * q1 + B * q2 + C * q3 + D * q4 = 0) :
    (D = 0 ∨ D = 1) ∧
      ((B ≠ 0 ∧ B ≠ 1) → C = 0) ∧
      ((B ≠ 0 ∧ B ≠ 1) → (D = 1 → A = B)) ∧
      ((C ≠ 0 ∧ C ≠ 1) → B = 0 ∧ D = 0) := by
  have hAq1 : A * q1 = 0 := by
    linarith [h5, mul_nonneg hA0 hq1, mul_nonneg hB0 hq2, mul_nonneg hC0 hq3,
      mul_nonneg hD0 hq4, hq5]
  have hBq2 : B * q2 = 0 := by
    linarith [h5, mul_nonneg hA0 hq1, mul_nonneg hB0 hq2, mul_nonneg hC0 hq3,
      mul_nonneg hD0 hq4, hq5]
  have hCq3 : C * q3 = 0 := by
    linarith [h5, mul_nonneg hA0 hq1, mul_nonneg hB0 hq2, mul_nonneg hC0 hq3,
      mul_nonneg hD0 hq4, hq5]
  have hDq4 : D * q4 = 0 := by
    linarith [h5, mul_nonneg hA0 hq1, mul_nonneg hB0 hq2, mul_nonneg hC0 hq3,
      mul_nonneg hD0 hq4, hq5]
  have hq5z : q5 = 0 := by
    linarith [h5, mul_nonneg hA0 hq1, mul_nonneg hB0 hq2, mul_nonneg hC0 hq3,
      mul_nonneg hD0 hq4, hq5]
  rcases eq_or_lt_of_le hD0 with hDzero | hDpos
  · -- D = 0
    have hDz : D = 0 := hDzero.symm
    have hq1cases : q1 = 0 ∨ q1 = 1 := by
      rw [hDz] at h1
      simpa using h1
    have h2z : C + q2 = 0 ∨ C + q2 = 1 := by simpa [hDz] using h2
    have h3z : B + C * q1 + q3 = 0 ∨ B + C * q1 + q3 = 1 := by
      simpa [hDz] using h3
    have h4z : A + B * q1 + C * q2 + q4 = 0 ∨
        A + B * q1 + C * q2 + q4 = 1 := by
      simpa [hDz] using h4
    rcases hq1cases with hq1zero | hq1one
    · -- D = 0, q1 = 0
      have h3q0 : B + q3 = 0 ∨ B + q3 = 1 := by simpa [hq1zero] using h3z
      have h4q0 : A + C * q2 + q4 = 0 ∨ A + C * q2 + q4 = 1 := by
        simpa [hq1zero] using h4z
      have hB_to_C : (B ≠ 0 ∧ B ≠ 1) → C = 0 := by
        intro hBf
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBf.1)
        have hBlt1 : B < 1 := lt_of_le_of_ne hB_le hBf.2
        have h3one : B + q3 = 1 := by
          rcases h3q0 with h | h
          · exfalso; linarith
          · exact h
        have hq3pos : 0 < q3 := by linarith
        exact (mul_eq_zero.mp hCq3).resolve_right (ne_of_gt hq3pos)
      have hC_to_BD : (C ≠ 0 ∧ C ≠ 1) → B = 0 ∧ D = 0 := by
        intro hCf
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCf.1)
        have hClt1 : C < 1 := lt_of_le_of_ne hC_le hCf.2
        have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left (ne_of_gt hCpos)
        have h2one : C + q2 = 1 := by
          rcases h2z with h | h
          · exfalso; linarith
          · exact h
        have hq2pos : 0 < q2 := by linarith
        have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
        exact ⟨hBz, hDz⟩
      refine ⟨Or.inl hDz, hB_to_C, ?_, hC_to_BD⟩
      intro hBf hDone
      rw [hDz] at hDone
      norm_num at hDone
    · -- D = 0, q1 = 1
      have hAz : A = 0 := by
        rw [hq1one, mul_one] at hAq1
        exact hAq1
      have h3q1 : B + C + q3 = 0 ∨ B + C + q3 = 1 := by
        simpa [hq1one] using h3z
      have h4q1 : B + C * q2 + q4 = 0 ∨ B + C * q2 + q4 = 1 := by
        simpa [hq1one, hAz] using h4z
      have hB_to_C : (B ≠ 0 ∧ B ≠ 1) → C = 0 := by
        intro hBf
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBf.1)
        have hBlt1 : B < 1 := lt_of_le_of_ne hB_le hBf.2
        have h3one : B + C + q3 = 1 := by
          rcases h3q1 with h | h
          · exfalso; linarith
          · exact h
        by_contra hCne
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCne)
        have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left (ne_of_gt hCpos)
        have hCeq : C = 1 - B := by linarith
        have hCpos' : 0 < C := hCpos
        by_cases hq2z : q2 = 0
        · rw [hq2z] at h2z
          simp only [add_zero] at h2z
          rcases h2z with h | h
          · linarith
          · linarith
        · have hq2pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm hq2z)
          have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
          linarith
      have hC_to_BD : (C ≠ 0 ∧ C ≠ 1) → B = 0 ∧ D = 0 := by
        intro hCf
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCf.1)
        have hClt1 : C < 1 := lt_of_le_of_ne hC_le hCf.2
        have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left (ne_of_gt hCpos)
        have h2one : C + q2 = 1 := by
          rcases h2z with h | h
          · exfalso; linarith
          · exact h
        have hq2pos : 0 < q2 := by linarith
        have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
        rw [hq3z, hBz] at h3q1
        simp only [zero_add, add_zero] at h3q1
        rcases h3q1 with h | h
        · exfalso; exact hCf.1 h
        · exfalso; exact hCf.2 h
      refine ⟨Or.inl hDz, hB_to_C, ?_, hC_to_BD⟩
      intro hBf hDone
      rw [hDz] at hDone
      norm_num at hDone
  · -- D > 0
    rcases lt_or_eq_of_le hD_le with hDlt | hDeq
    · -- 0 < D < 1: impossible
      exfalso
      have hq1pos : 0 < q1 := by rcases h1 with h | h <;> linarith
      have hq1eq : q1 = 1 - D := by rcases h1 with h | h <;> linarith
      have hAz : A = 0 := (mul_eq_zero.mp hAq1).resolve_right (ne_of_gt hq1pos)
      have hq4z : q4 = 0 := (mul_eq_zero.mp hDq4).resolve_left (ne_of_gt hDpos)
      have hDq1pos : 0 < D * q1 := mul_pos hDpos hq1pos
      have h2one : C + D * q1 + q2 = 1 := by
        rcases h2 with h | h
        · exfalso; linarith
        · exact h
      by_cases hCz : C = 0
      · -- C = 0
        have hq2eq : q2 = 1 - D * (1 - D) := by
          rw [hCz, hq1eq] at h2one
          linarith
        have hDlt1D : D * (1 - D) < 1 := by
          have h1Dpos : 0 < 1 - D := by linarith
          have hlt : D * (1 - D) < 1 * (1 - D) :=
            mul_lt_mul_of_pos_right hDlt h1Dpos
          linarith
        have hq2pos : 0 < q2 := by linarith
        have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
        have h3one : D * q2 + q3 = 1 := by
          rw [hBz, hCz] at h3
          simp only [zero_mul, zero_add] at h3
          rcases h3 with h | h
          · exfalso; have := mul_pos hDpos hq2pos; linarith
          · exact h
        have hq3pos : 0 < q3 := by
          have hD1Dpos : 0 < D * (1 - D) := mul_pos hDpos (sub_pos.mpr hDlt)
          have hq2lt1 : q2 < 1 := by linarith [hq2eq, hD1Dpos]
          have hDq2lt1 : D * q2 < 1 := by
            have hlt := mul_lt_mul_of_pos_left hq2lt1 hDpos
            linarith [hlt, hDlt]
          linarith [h3one, hDq2lt1]
        have h4' : D * q3 = 0 ∨ D * q3 = 1 := by
          rw [hAz, hBz, hCz, hq4z] at h4
          simp only [zero_mul, zero_add, add_zero] at h4
          exact h4
        have hq3_le_one : q3 ≤ 1 := by
          have hDq2nn : 0 ≤ D * q2 := mul_nonneg hDpos.le hq2pos.le
          linarith
        rcases h4' with h | h
        · have := mul_pos hDpos hq3pos
          linarith
        · have hlt : D * q3 < 1 * q3 := mul_lt_mul_of_pos_right hDlt hq3pos
          linarith
      · -- C > 0
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCz)
        have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left (ne_of_gt hCpos)
        by_cases hq2z : q2 = 0
        · -- C > 0, q2 = 0
          have h3' : B + C * q1 = 0 ∨ B + C * q1 = 1 := by
            rw [hq2z, hq3z] at h3
            simpa using h3
          have h4' : B * q1 = 0 ∨ B * q1 = 1 := by
            rw [hAz, hq2z, hq3z, hq4z] at h4
            simpa using h4
          have hq1lt1 : q1 < 1 := by linarith
          rcases h4' with hBq1zero | hBq1one
          · have hBz : B = 0 := (mul_eq_zero.mp hBq1zero).resolve_right (ne_of_gt hq1pos)
            rw [hBz] at h3'
            rcases h3' with h | h
            · exfalso; have := mul_pos hCpos hq1pos; linarith
            · have hlt : C * q1 < C * 1 := mul_lt_mul_of_pos_left hq1lt1 hCpos
              linarith
          · have hBpos : 0 < B := by nlinarith [hBq1one, hq1pos]
            have hBgt1 : 1 < B := by
              have hlt : B * q1 < B * 1 := mul_lt_mul_of_pos_left hq1lt1 hBpos
              linarith
            have hCq1pos := mul_pos hCpos hq1pos
            rcases h3' with h | h <;> linarith
        · -- C > 0, q2 > 0
          have hq2pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm hq2z)
          have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
          have h4' : C * q2 = 0 ∨ C * q2 = 1 := by
            rw [hAz, hBz, hq3z, hq4z] at h4
            simp only [zero_mul, zero_add, mul_zero, add_zero] at h4
            exact h4
          have hCq2pos : 0 < C * q2 := mul_pos hCpos hq2pos
          have hCq2lt1 : C * q2 < 1 := by
            have hDq1pos' := hDq1pos
            have hq2lt1 : q2 < 1 := by linarith
            have hlt : C * q2 < C * 1 := mul_lt_mul_of_pos_left hq2lt1 hCpos
            linarith
          rcases h4' with h | h <;> linarith
    · -- D = 1
      have hDz1 : D = 1 := hDeq
      have hq1z : q1 = 0 := by
        rw [hDz1] at h1
        rcases h1 with h | h <;> linarith
      have hq4z : q4 = 0 := by
        rw [hDz1, one_mul] at hDq4
        exact hDq4
      have h2' : C + q2 = 0 ∨ C + q2 = 1 := by
        simpa [hDz1, hq1z] using h2
      have h3' : B + q2 + q3 = 0 ∨ B + q2 + q3 = 1 := by
        simpa [hDz1, hq1z] using h3
      have h4' : A + C * q2 + q3 = 0 ∨ A + C * q2 + q3 = 1 := by
        simpa [hDz1, hq4z, hq1z] using h4
      have hBfacts : (B ≠ 0 ∧ B ≠ 1) → C = 0 ∧ A = B := by
        intro hBf
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBf.1)
        have hBlt1 : B < 1 := lt_of_le_of_ne hB_le hBf.2
        have h3one : B + q2 + q3 = 1 := by
          rcases h3' with h | h
          · exfalso; linarith
          · exact h
        have hsum : q2 + q3 = 1 - B := by linarith
        have hq2q3pos : 0 < q2 + q3 := by linarith
        have hCz : C = 0 := by
          by_contra hCne
          have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCne)
          have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left (ne_of_gt hCpos)
          have hq2pos : 0 < q2 := by linarith
          have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
          exact hBf.1 hBz
        have h2'' : q2 = 0 ∨ q2 = 1 := by simpa [hCz] using h2'
        have hq2z : q2 = 0 := by
          rcases h2'' with h | h
          · exact h
          · exfalso; linarith [h, hsum, hq3]
        have hq3eq : q3 = 1 - B := by linarith
        have hq3pos : 0 < q3 := by linarith
        have h4'' : A + q3 = 0 ∨ A + q3 = 1 := by simpa [hCz] using h4'
        have hAeq : A = B := by
          rcases h4'' with h | h
          · exfalso; linarith
          · linarith
        exact ⟨hCz, hAeq⟩
      have hCimpossible : (C ≠ 0 ∧ C ≠ 1) → False := by
        intro hCf
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCf.1)
        have hClt1 : C < 1 := lt_of_le_of_ne hC_le hCf.2
        have hq3z : q3 = 0 := (mul_eq_zero.mp hCq3).resolve_left (ne_of_gt hCpos)
        have h2one : C + q2 = 1 := by
          rcases h2' with h | h
          · exfalso; linarith
          · exact h
        have hq2pos : 0 < q2 := by linarith
        have hBz : B = 0 := (mul_eq_zero.mp hBq2).resolve_right (ne_of_gt hq2pos)
        rw [hBz, hq3z] at h3'
        simp only [zero_add] at h3'
        have hq2lt1 : q2 < 1 := by linarith
        rcases h3' with h | h <;> linarith
      refine ⟨Or.inr hDz1, ?_, ?_, ?_⟩
      · intro hBf
        exact (hBfacts hBf).1
      · intro hBf _
        exact (hBfacts hBf).2
      · intro hCf
        exfalso
        exact hCimpossible hCf

private lemma binaryMonic_deg_five_normalized_not_exceptional
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 5)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hdpos : 0 < P.coeff 0) (hq0ne : Q.coeff 0 ≠ 0)
    (hnotC : ¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1)
    (hnotB : ¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 4 with ha_def
  set b : ℝ := P.coeff 3 with hb_def
  set c : ℝ := P.coeff 2 with hc_def
  set e : ℝ := P.coeff 1 with he_def
  set d : ℝ := P.coeff 0 with hd_def
  have ha0 : 0 ≤ a := by simpa [a] using hPnn 4
  have hb0 : 0 ≤ b := by simpa [b] using hPnn 3
  have hc0 : 0 ≤ c := by simpa [c] using hPnn 2
  have he0 : 0 ≤ e := by simpa [e] using hPnn 1
  have hdpos' : 0 < d := hdpos
  have hq0pos : 0 < Q.coeff 0 := lt_of_le_of_ne (hQnn 0) (Ne.symm hq0ne)
  have hPform : P = X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 +
      C e * X + C d := by
    simpa [a, b, c, e, d] using eq_quintic_of_monic_natDegree_five P hP hPdeg
  set m : ℕ := Q.natDegree with hm_def
  have hqm : Q.coeff m = 1 := hQ.coeff_natDegree
  have hzero : ∀ k, m < k → Q.coeff k = 0 := by
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases Nat.lt_or_ge m 5 with hmlt | hmge
  · have hQdeg : Q.natDegree ≤ 4 := by omega
    have hRswap : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
      intro i
      rw [mul_comm]
      exact hR i
    have hres := binaryMonic_deg_le_four Q P hQ hP hQdeg hQnn hPnn hRswap
    exact ⟨hres.2, hres.1⟩
  · have hm5 : 5 ≤ m := hmge
    -- The low diagonal of degree 5 shows `Q.coeff 0 ≤ 1`.
    have hR5gen : Q.coeff 0 + a * Q.coeff 1 + b * Q.coeff 2 +
        c * Q.coeff 3 + e * Q.coeff 4 + d * Q.coeff 5 = 0 ∨
        Q.coeff 0 + a * Q.coeff 1 + b * Q.coeff 2 +
          c * Q.coeff 3 + e * Q.coeff 4 + d * Q.coeff 5 = 1 := by
      have h := hR 5
      rw [hPform, coeff_quintic_shift Q a b c e d 0] at h
      simpa using h
    have haq1nn : 0 ≤ a * Q.coeff 1 := mul_nonneg ha0 (hQnn 1)
    have hbq2nn : 0 ≤ b * Q.coeff 2 := mul_nonneg hb0 (hQnn 2)
    have hcq3nn : 0 ≤ c * Q.coeff 3 := mul_nonneg hc0 (hQnn 3)
    have heq4nn : 0 ≤ e * Q.coeff 4 := mul_nonneg he0 (hQnn 4)
    have hdq5nn : 0 ≤ d * Q.coeff 5 := mul_nonneg hdpos'.le (hQnn 5)
    have hq0_le_one : Q.coeff 0 ≤ 1 := by
      rcases hR5gen with h | h <;> linarith
    -- The diagonal at degree `m` shows `d ≤ 1`.
    have hRmraw : Q.coeff (m - 5) + a * Q.coeff (m - 4) +
        b * Q.coeff (m - 3) + c * Q.coeff (m - 2) +
        e * Q.coeff (m - 1) + d * Q.coeff m = 0 ∨
        Q.coeff (m - 5) + a * Q.coeff (m - 4) +
          b * Q.coeff (m - 3) + c * Q.coeff (m - 2) +
          e * Q.coeff (m - 1) + d * Q.coeff m = 1 := by
      have h := hR m
      rw [hPform] at h
      have hcoef := coeff_quintic_shift Q a b c e d (m - 5)
      rw [show m - 5 + 5 = m by omega,
        show m - 5 + 1 = m - 4 by omega,
        show m - 5 + 2 = m - 3 by omega,
        show m - 5 + 3 = m - 2 by omega,
        show m - 5 + 4 = m - 1 by omega] at hcoef
      rw [hcoef] at h
      exact h
    rw [hqm, mul_one] at hRmraw
    have hd_le_one : d ≤ 1 := by
      have hqA := hQnn (m - 5)
      have haq := mul_nonneg ha0 (hQnn (m - 4))
      have hbq := mul_nonneg hb0 (hQnn (m - 3))
      have hcq := mul_nonneg hc0 (hQnn (m - 2))
      have heq := mul_nonneg he0 (hQnn (m - 1))
      rcases hRmraw with h | h <;> linarith
    have hR0 : d * Q.coeff 0 = 0 ∨ d * Q.coeff 0 = 1 := by
      have h := hR 0
      rw [hPform, coeff_quintic_zero] at h
      exact h
    have hdq0 : d * Q.coeff 0 = 1 := by
      rcases hR0 with h | h
      · exfalso
        have hpos : 0 < d * Q.coeff 0 := mul_pos hdpos' hq0pos
        linarith
      · exact h
    have hd_eq_one : d = 1 := by
      by_contra hne
      have hdlt : d < 1 := lt_of_le_of_ne hd_le_one hne
      have hlt : d * Q.coeff 0 < 1 * Q.coeff 0 :=
        mul_lt_mul_of_pos_right hdlt hq0pos
      rw [one_mul] at hlt
      linarith
    have hq0_eq_one : Q.coeff 0 = 1 := by
      rw [hd_eq_one, one_mul] at hdq0
      exact hdq0
    -- Low diagonals after normalization.
    have h1 : e + Q.coeff 1 = 0 ∨ e + Q.coeff 1 = 1 := by
      have h := hR 1
      rw [hPform, coeff_quintic_one, hq0_eq_one, hd_eq_one] at h
      simpa using h
    have h2 : c + e * Q.coeff 1 + Q.coeff 2 = 0 ∨
        c + e * Q.coeff 1 + Q.coeff 2 = 1 := by
      have h := hR 2
      rw [hPform, coeff_quintic_two, hq0_eq_one, hd_eq_one] at h
      simpa using h
    have h3 : b + c * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 0 ∨
        b + c * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 1 := by
      have h := hR 3
      rw [hPform, coeff_quintic_three, hq0_eq_one, hd_eq_one] at h
      simpa using h
    have h4 : a + b * Q.coeff 1 + c * Q.coeff 2 + e * Q.coeff 3 +
        Q.coeff 4 = 0 ∨
        a + b * Q.coeff 1 + c * Q.coeff 2 + e * Q.coeff 3 +
          Q.coeff 4 = 1 := by
      have h := hR 4
      rw [hPform, coeff_quintic_four, hq0_eq_one, hd_eq_one] at h
      simpa using h
    have h5zero : Q.coeff 5 + a * Q.coeff 1 + b * Q.coeff 2 +
        c * Q.coeff 3 + e * Q.coeff 4 = 0 := by
      have h := hR5gen
      rw [hq0_eq_one, hd_eq_one, one_mul] at h
      rcases h with h | h
      · exfalso
        linarith [h, haq1nn, hbq2nn, hcq3nn, heq4nn, hQnn 5]
      · linarith [h, haq1nn, hbq2nn, hcq3nn, heq4nn, hQnn 5]
    -- Top diagonals, expressed in the orientation of the reversed factor.
    have hT1raw : Q.coeff (m - 1) + a = 0 ∨ Q.coeff (m - 1) + a = 1 := by
      have h := hR (m + 4)
      rw [hPform] at h
      have hcoef := coeff_quintic_shift Q a b c e d (m - 1)
      rw [show m - 1 + 5 = m + 4 by omega,
        show m - 1 + 1 = m by omega,
        show m - 1 + 2 = m + 1 by omega,
        show m - 1 + 3 = m + 2 by omega,
        show m - 1 + 4 = m + 3 by omega] at hcoef
      rw [hcoef] at h
      rw [hqm, hzero (m + 1) (by omega), hzero (m + 2) (by omega),
        hzero (m + 3) (by omega), hzero (m + 4) (by omega), hd_eq_one] at h
      simpa using h
    have hT1 : a + Q.coeff (m - 1) = 0 ∨ a + Q.coeff (m - 1) = 1 := by
      rcases hT1raw with h | h
      · left; linarith
      · right; linarith
    have hT2raw : Q.coeff (m - 2) + a * Q.coeff (m - 1) + b = 0 ∨
        Q.coeff (m - 2) + a * Q.coeff (m - 1) + b = 1 := by
      have h := hR (m + 3)
      rw [hPform] at h
      have hcoef := coeff_quintic_shift Q a b c e d (m - 2)
      rw [show m - 2 + 5 = m + 3 by omega,
        show m - 2 + 1 = m - 1 by omega,
        show m - 2 + 2 = m by omega,
        show m - 2 + 3 = m + 1 by omega,
        show m - 2 + 4 = m + 2 by omega] at hcoef
      rw [hcoef] at h
      rw [hqm, hzero (m + 1) (by omega), hzero (m + 2) (by omega),
        hzero (m + 3) (by omega), hd_eq_one] at h
      simpa using h
    have hT2 : b + a * Q.coeff (m - 1) + Q.coeff (m - 2) = 0 ∨
        b + a * Q.coeff (m - 1) + Q.coeff (m - 2) = 1 := by
      rcases hT2raw with h | h
      · left; linarith
      · right; linarith
    have hT3raw : Q.coeff (m - 3) + a * Q.coeff (m - 2) +
        b * Q.coeff (m - 1) + c = 0 ∨
        Q.coeff (m - 3) + a * Q.coeff (m - 2) +
          b * Q.coeff (m - 1) + c = 1 := by
      have h := hR (m + 2)
      rw [hPform] at h
      have hcoef := coeff_quintic_shift Q a b c e d (m - 3)
      rw [show m - 3 + 5 = m + 2 by omega,
        show m - 3 + 1 = m - 2 by omega,
        show m - 3 + 2 = m - 1 by omega,
        show m - 3 + 3 = m by omega,
        show m - 3 + 4 = m + 1 by omega] at hcoef
      rw [hcoef] at h
      rw [hqm, hzero (m + 1) (by omega), hzero (m + 2) (by omega),
        hd_eq_one] at h
      simpa using h
    have hT3 : c + b * Q.coeff (m - 1) + a * Q.coeff (m - 2) +
        Q.coeff (m - 3) = 0 ∨
        c + b * Q.coeff (m - 1) + a * Q.coeff (m - 2) +
          Q.coeff (m - 3) = 1 := by
      rcases hT3raw with h | h
      · left; linarith
      · right; linarith
    have hT4raw : Q.coeff (m - 4) + a * Q.coeff (m - 3) +
        b * Q.coeff (m - 2) + c * Q.coeff (m - 1) + e = 0 ∨
        Q.coeff (m - 4) + a * Q.coeff (m - 3) +
          b * Q.coeff (m - 2) + c * Q.coeff (m - 1) + e = 1 := by
      have h := hR (m + 1)
      rw [hPform] at h
      have hcoef := coeff_quintic_shift Q a b c e d (m - 4)
      rw [show m - 4 + 5 = m + 1 by omega,
        show m - 4 + 1 = m - 3 by omega,
        show m - 4 + 2 = m - 2 by omega,
        show m - 4 + 3 = m - 1 by omega,
        show m - 4 + 4 = m by omega] at hcoef
      rw [hcoef] at h
      rw [hqm, hzero (m + 1) (by omega), hd_eq_one] at h
      simpa using h
    have hT4 : e + c * Q.coeff (m - 1) + b * Q.coeff (m - 2) +
        a * Q.coeff (m - 3) + Q.coeff (m - 4) = 0 ∨
        e + c * Q.coeff (m - 1) + b * Q.coeff (m - 2) +
          a * Q.coeff (m - 3) + Q.coeff (m - 4) = 1 := by
      rcases hT4raw with h | h
      · left; linarith
      · right; linarith
    have hTzeroRaw : Q.coeff (m - 5) + a * Q.coeff (m - 4) +
        b * Q.coeff (m - 3) + c * Q.coeff (m - 2) +
        e * Q.coeff (m - 1) + 1 = 0 ∨
        Q.coeff (m - 5) + a * Q.coeff (m - 4) +
          b * Q.coeff (m - 3) + c * Q.coeff (m - 2) +
          e * Q.coeff (m - 1) + 1 = 1 := by
      have h := hR m
      rw [hPform] at h
      have hcoef := coeff_quintic_shift Q a b c e d (m - 5)
      rw [show m - 5 + 5 = m by omega,
        show m - 5 + 1 = m - 4 by omega,
        show m - 5 + 2 = m - 3 by omega,
        show m - 5 + 3 = m - 2 by omega,
        show m - 5 + 4 = m - 1 by omega] at hcoef
      rw [hcoef] at h
      rw [hqm, hd_eq_one, one_mul] at h
      simpa using h
    have hTzero : Q.coeff (m - 5) + e * Q.coeff (m - 1) +
        c * Q.coeff (m - 2) + b * Q.coeff (m - 3) +
        a * Q.coeff (m - 4) = 0 := by
      have haq4 := mul_nonneg ha0 (hQnn (m - 4))
      have hbq3 := mul_nonneg hb0 (hQnn (m - 3))
      have hcq2 := mul_nonneg hc0 (hQnn (m - 2))
      have heq1 := mul_nonneg he0 (hQnn (m - 1))
      have hq5nn := hQnn (m - 5)
      rcases hTzeroRaw with h | h
      · exfalso; linarith [h, hq5nn, haq4, hbq3, hcq2, heq1]
      · linarith [h, hq5nn, haq4, hbq3, hcq2, heq1]
    -- Bounds on all middle coefficients of `P`.
    have he_le_one : e ≤ 1 := by
      have hq1nn := hQnn 1
      rcases h1 with h | h <;> linarith
    have ha_le_one : a ≤ 1 := by
      have hqnn := hQnn (m - 1)
      rcases hT1 with h | h <;> linarith
    have hb_le_one : b ≤ 1 := by
      have hq2nn := hQnn (m - 2)
      have haq1 := mul_nonneg ha0 (hQnn (m - 1))
      rcases hT2 with h | h <;> linarith
    have hc_le_one : c ≤ 1 := by
      have hq3nn := hQnn (m - 3)
      have haq2 := mul_nonneg ha0 (hQnn (m - 2))
      have hbq1 := mul_nonneg hb0 (hQnn (m - 1))
      rcases hT3 with h | h <;> linarith
    have hlow := quintic_low_shape a b c e
      (Q.coeff 1) (Q.coeff 2) (Q.coeff 3) (Q.coeff 4) (Q.coeff 5)
      ha0 ha_le_one hb0 hb_le_one hc0 hc_le_one he0 he_le_one
      (hQnn 1) (hQnn 2) (hQnn 3) (hQnn 4) (hQnn 5)
      h1 h2 h3 h4 h5zero
    have htop := quintic_low_shape e c b a
      (Q.coeff (m - 1)) (Q.coeff (m - 2)) (Q.coeff (m - 3))
      (Q.coeff (m - 4)) (Q.coeff (m - 5))
      he0 he_le_one hc0 hc_le_one hb0 hb_le_one ha0 ha_le_one
      (hQnn (m - 1)) (hQnn (m - 2)) (hQnn (m - 3))
      (hQnn (m - 4)) (hQnn (m - 5))
      hT1 hT2 hT3 hT4 hTzero
    rcases hlow with ⟨he01, hlow_b_c, hlow_b_ab, hlow_c_bde⟩
    rcases htop with ⟨ha01, htop_c_b, htop_c_ae, htop_b_acd⟩
    by_cases hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1
    · have ha01' : a = 0 ∨ a = 1 := by simpa [a] using hP01 4
      have hb01 : b = 0 ∨ b = 1 := by simpa [b] using hP01 3
      have hc01 : c = 0 ∨ c = 1 := by simpa [c] using hP01 2
      have he01' : e = 0 ∨ e = 1 := by simpa [e] using hP01 1
      have hRq : ∀ i, ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
          C c * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
          ((X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
            C c * X ^ 2 + C e * X + C 1) * Q).coeff i = 1 := by
        intro i
        have h := hR i
        rw [hPform, hd_eq_one] at h
        exact h
      exact ⟨hP01, quintic_binary_cofactor Q a b c e ha01' hb01 hc01 he01'
        hQnn hq0_eq_one hRq⟩
    · have hb_or_hc : (b ≠ 0 ∧ b ≠ 1) ∨ (c ≠ 0 ∧ c ≠ 1) := by
        by_cases hbF : b ≠ 0 ∧ b ≠ 1
        · exact Or.inl hbF
        · by_cases hcF : c ≠ 0 ∧ c ≠ 1
          · exact Or.inr hcF
          · exfalso
            have hb01 : b = 0 ∨ b = 1 := by
              by_cases hbz : b = 0
              · exact Or.inl hbz
              · have hb1 : b = 1 := by
                  by_contra hne1
                  exact hbF ⟨hbz, hne1⟩
                exact Or.inr hb1
            have hc01 : c = 0 ∨ c = 1 := by
              by_cases hcz : c = 0
              · exact Or.inl hcz
              · have hc1 : c = 1 := by
                  by_contra hne1
                  exact hcF ⟨hcz, hne1⟩
                exact Or.inr hc1
            apply hP01
            intro i
            rw [hPform, hd_eq_one]
            match i with
            | 0 => right; simp
            | 1 =>
                have hcoef : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
                    C c * X ^ 2 + C e * X + C 1).coeff 1 = e := by
                  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
                rw [hcoef]
                exact he01
            | 2 =>
                have hcoef : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
                    C c * X ^ 2 + C e * X + C 1).coeff 2 = c := by
                  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
                rw [hcoef]
                exact hc01
            | 3 =>
                have hcoef : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
                    C c * X ^ 2 + C e * X + C 1).coeff 3 = b := by
                  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
                rw [hcoef]
                exact hb01
            | 4 =>
                have hcoef : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
                    C c * X ^ 2 + C e * X + C 1).coeff 4 = a := by
                  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
                rw [hcoef]
                exact ha01
            | 5 =>
                have hcoef : (X ^ 5 + C a * X ^ 4 + C b * X ^ 3 +
                    C c * X ^ 2 + C e * X + C 1).coeff 5 = 1 := by
                  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
                right
                exact hcoef
            | (k + 6) =>
                left
                simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · rcases hb_or_hc with hbF | hcF
        · -- The surviving shape is `X^5 + b X^3 + 1`.
          have hc_z : c = 0 := (htop_b_acd hbF).1
          have ha_z : a = 0 := (htop_b_acd hbF).2
          have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbF.1)
          have hblt1 : b < 1 := lt_of_le_of_ne hb_le_one hbF.2
          have he_z : e = 0 := by
            rcases he01 with h | h
            · exact h
            · exfalso
              have hab : a = b := hlow_b_ab hbF h
              rw [ha_z] at hab
              exact hbF.1 hab.symm
          have hPshape : P = X ^ 5 + C b * X ^ 3 + C 1 := by
            rw [hPform, hd_eq_one, ha_z, hc_z, he_z]
            simp
          exfalso
          exact hnotB ⟨b, hbpos, hblt1, hPshape⟩
        · -- The surviving shape is `X^5 + c X^2 + 1`.
          have hb_z : b = 0 := (hlow_c_bde hcF).1
          have he_z : e = 0 := (hlow_c_bde hcF).2
          have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcF.1)
          have hclt1 : c < 1 := lt_of_le_of_ne hc_le_one hcF.2
          have ha_z : a = 0 := by
            rcases ha01 with h | h
            · exact h
            · exfalso
              have hec : e = c := htop_c_ae hcF h
              linarith
          have hPshape : P = X ^ 5 + C c * X ^ 2 + C 1 := by
            rw [hPform, hd_eq_one, ha_z, hb_z, he_z]
            simp
          exfalso
          exact hnotC ⟨c, hcpos, hclt1, hPshape⟩

/--
The degree-five case of the unfair 0–1 polynomial conjecture, except for the
two trinomial shapes `1 + t X^2 + X^5` and `1 + t X^3 + X^5` (`0 < t < 1`).

The hypotheses `hnotC` and `hnotB` exclude exactly those two shapes.  Reducing
an arbitrary factor to the normalized case (`P(0) = Q(0) = 1`) is handled
below by factoring powers of `X` and swapping factors when the cofactor has
degree at most four.
-/
theorem binaryMonic_deg_five_not_exceptional
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 5)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hnotC : ¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1)
    (hnotB : ¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 4 with ha_def
  set b : ℝ := P.coeff 3 with hb_def
  set c : ℝ := P.coeff 2 with hc_def
  set e : ℝ := P.coeff 1 with he_def
  set d : ℝ := P.coeff 0 with hd_def
  have hd_nonneg : 0 ≤ d := by simpa [d] using hPnn 0
  have hPform : P = X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 +
      C e * X + C d := by
    simpa [a, b, c, e, d] using eq_quintic_of_monic_natDegree_five P hP hPdeg
  by_cases hd0 : d = 0
  · set S : Polynomial ℝ := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 +
        C c * X + C e with hS_def
    have hPfac : P = X * S := by
      rw [hPform, hd0]
      simp [S]
      ring
    have hSX : (S * X).Monic := by
      rw [mul_comm, ← hPfac]
      exact hP
    have hSmonic : S.Monic := monic_X.of_mul_monic_right hSX
    have hSdeg : S.natDegree = 4 := by
      have hcomm : P = S * X := by rw [hPfac, mul_comm]
      have hSne : S ≠ 0 := hSmonic.ne_zero
      have hn := congrArg Polynomial.natDegree hcomm
      simp only [Polynomial.natDegree_mul_X hSne, hPdeg] at hn
      omega
    have hR' : ∀ i, (S * Q).coeff i = 0 ∨ (S * Q).coeff i = 1 := by
      intro i
      have h := hR (i + 1)
      have hprod : P * Q = X * (S * Q) := by
        rw [hPfac]
        ring
      have hcoeff : (P * Q).coeff (i + 1) = (S * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at h
      exact h
    have hSnn : ∀ i, 0 ≤ S.coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := binaryMonic_deg_four S Q hSmonic hQ hSdeg hSnn hQnn hR'
    rcases hres with ⟨hS01, hQ01⟩
    have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        left
        rw [hPfac]
        simp
      · obtain ⟨j, rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [hPfac, Polynomial.coeff_X_mul]
        exact hS01 j
    exact ⟨hP01, hQ01⟩
  · have hdpos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    by_cases hq0 : Q.coeff 0 = 0
    · have hex : ∃ j, Q.coeff j ≠ 0 :=
        ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
      let t := Nat.find hex
      have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
      have hq_below : ∀ i < t, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have htpos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := by omega
        apply hqt_ne
        rw [ht0]
        exact hq0
      let Q1 : Polynomial ℝ := divX^[t] Q
      have iterate_coeff : ∀ (r k : ℕ),
          (divX^[r] Q).coeff k = Q.coeff (k + r) := by
        intro r
        induction r with
        | zero =>
            intro k
            simp
        | succ r ih =>
            intro k
            rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
            congr 1
            omega
      have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := by
        intro k
        exact iterate_coeff t k
      have hQ1q0 : Q1.coeff 0 ≠ 0 := by
        rw [hQ1coeff 0]
        simpa using hqt_ne
      have hQfactor : Q = X ^ t * Q1 := by
        ext i
        by_cases hi : i < t
        · rw [Polynomial.coeff_X_pow_mul']
          rw [if_neg (by omega : ¬ t ≤ i)]
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
          rw [hdd, Nat.add_comm t dd, Polynomial.coeff_X_pow_mul, hQ1coeff dd]
      have hQ1monic : Q1.Monic := by
        have hmul : (X ^ t * Q1).Monic := by
          rw [← hQfactor]
          exact hQ
        exact (monic_X_pow t).of_mul_monic_left hmul
      have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
        intro i
        have h := hR (i + t)
        have hprod : P * Q = X ^ t * (P * Q1) := by
          rw [hQfactor]
          ring
        have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
          rw [hprod, Polynomial.coeff_X_pow_mul]
        rw [hcoeff] at h
        exact h
      have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
        intro i
        rw [hQ1coeff i]
        exact hQnn (i + t)
      have hres := binaryMonic_deg_five_normalized_not_exceptional P Q1 hP hQ1monic
        hPdeg hPnn hQ1nn hR1 hdpos hQ1q0 hnotC hnotB
      rcases hres with ⟨hP01, hQ101⟩
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i < t
        · left
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
          rw [hdd]
          have htemp : Q.coeff (t + dd) = Q1.coeff dd := by
            rw [hQfactor, Nat.add_comm t dd, Polynomial.coeff_X_pow_mul]
          rw [htemp]
          exact hQ101 dd
      exact ⟨hP01, hQ01⟩
    · exact binaryMonic_deg_five_normalized_not_exceptional P Q hP hQ hPdeg
        hPnn hQnn hR hdpos hq0 hnotC hnotB

end PaperScan

namespace PaperScanExc5

set_option maxHeartbeats 2000000
set_option linter.unusedTactic false

def P (n : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 0 => (1 : ℝ)
  | 1 => (0 : ℝ)
  | 2 => (0 : ℝ)
  | 3 => (1 : ℝ) + (-1 : ℝ) * t ^ 1
  | 4 => (0 : ℝ)
  | 5 => (0 : ℝ)
  | 6 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2
  | 7 => (0 : ℝ)
  | 8 => (1 : ℝ) * t ^ 1
  | 9 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3
  | 10 => (0 : ℝ)
  | 11 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2
  | 12 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4
  | 13 => (1 : ℝ) + (-1 : ℝ) * t ^ 1
  | 14 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3
  | 15 => (1 : ℝ) + (-1 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5
  | 16 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (3 : ℝ) * t ^ 2
  | 17 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4
  | 18 => (1 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6
  | 19 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-6 : ℝ) * t ^ 3
  | 20 => (1 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5
  | 21 => (2 : ℝ) * t ^ 1 + (-3 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7
  | 22 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (10 : ℝ) * t ^ 4
  | 23 => (1 : ℝ) + (-2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6
  | 24 => (2 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (9 : ℝ) * t ^ 3 + (1 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8
  | 25 => (1 : ℝ) + (-2 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-15 : ℝ) * t ^ 5
  | 26 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (3 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7
  | 27 => (2 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-19 : ℝ) * t ^ 4 + (-1 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9
  | 28 => (-1 : ℝ) * t ^ 1 + (4 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (21 : ℝ) * t ^ 6
  | 29 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-12 : ℝ) * t ^ 3 + (-4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8
  | 30 => (2 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (34 : ℝ) * t ^ 5 + (1 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10
  | 31 => (3 : ℝ) * t ^ 1 + (-2 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-28 : ℝ) * t ^ 7
  | 32 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (31 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9
  | 33 => (1 : ℝ) + (1 : ℝ) * t ^ 1 + (-6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-55 : ℝ) * t ^ 6 + (-1 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11
  | 34 => (3 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (14 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (36 : ℝ) * t ^ 8
  | 35 => (1 : ℝ) + (-3 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-65 : ℝ) * t ^ 5 + (-6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10
  | 36 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (83 : ℝ) * t ^ 7 + (1 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12
  | 37 => (3 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-45 : ℝ) * t ^ 4 + (-16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-45 : ℝ) * t ^ 9
  | 38 => (-2 : ℝ) * t ^ 1 + (9 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 5 + (120 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11
  | 39 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (16 : ℝ) * t ^ 2 + (-15 : ℝ) * t ^ 3 + (-24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 + (-119 : ℝ) * t ^ 8 + (-1 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12 + (-1 : ℝ) * t ^ 13
  | 40 => (3 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-80 : ℝ) * t ^ 4 + (110 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-46 : ℝ) * t ^ 9 + (55 : ℝ) * t ^ 10
  | 41 => (4 : ℝ) * t ^ 1 + (1 : ℝ) * t ^ 2 + (-22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 5 + (148 : ℝ) * t ^ 6 + (-203 : ℝ) * t ^ 7 + (-8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 + (-12 : ℝ) * t ^ 12
  | 42 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (16 : ℝ) * t ^ 2 + (-50 : ℝ) * t ^ 3 + (60 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 + (-128 : ℝ) * t ^ 8 + (164 : ℝ) * t ^ 9 + (1 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12 + (-1 : ℝ) * t ^ 13 + (1 : ℝ) * t ^ 14
  | 43 => (1 : ℝ) + (2 : ℝ) * t ^ 1 + (-12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-80 : ℝ) * t ^ 4 + (166 : ℝ) * t ^ 5 + (-230 : ℝ) * t ^ 6 + (-29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 + (-66 : ℝ) * t ^ 11
  | 44 => (4 : ℝ) * t ^ 1 + (-20 : ℝ) * t ^ 2 + (14 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 5 + (148 : ℝ) * t ^ 6 + (-239 : ℝ) * t ^ 7 + (322 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 + (-10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 + (-12 : ℝ) * t ^ 12 + (13 : ℝ) * t ^ 13
  | 45 => (1 : ℝ) + (-4 : ℝ) * t ^ 1 + (16 : ℝ) * t ^ 2 + (-50 : ℝ) * t ^ 3 + (130 : ℝ) * t ^ 4 + (-170 : ℝ) * t ^ 5 + (-62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 + (-128 : ℝ) * t ^ 8 + (174 : ℝ) * t ^ 9 + (-219 : ℝ) * t ^ 10 + (-1 : ℝ) * t ^ 11 + (1 : ℝ) * t ^ 12 + (-1 : ℝ) * t ^ 13 + (1 : ℝ) * t ^ 14 + (-1 : ℝ) * t ^ 15
  | 46 => (1 : ℝ) + (-5 : ℝ) * t ^ 1 + (-3 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 + (-80 : ℝ) * t ^ 4 + (166 : ℝ) * t ^ 5 + (-314 : ℝ) * t ^ 6 + (433 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 + (-46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 + (-67 : ℝ) * t ^ 11 + (78 : ℝ) * t ^ 12
  | _ => 0

lemma P_pos_6 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 6 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 6 t = (1 : ℝ) * (1 - (2 * t)) ^ 2 + ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 4) * (2 * t) ^ 2 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_8 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 8 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 8 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_9 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 9 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 9 t = (1 : ℝ) * (1 - (2 * t)) ^ 3 + ((5 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 2 + ((9 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 1 + ((5 : ℝ) / 8) * (2 * t) ^ 3 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_12 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 12 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 12 t = (1 : ℝ) * (1 - (2 * t)) ^ 4 + ((7 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 3 + ((19 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 2 + ((23 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 16) * (2 * t) ^ 4 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_13 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 13 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 13 t = (1 : ℝ) * (1 - (2 * t)) ^ 1 + ((1 : ℝ) / 2) * (2 * t) ^ 1 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_14 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 14 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 14 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 2 + ((1 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 8) * (2 * t) ^ 3 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_15 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 15 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 15 t = (1 : ℝ) * (1 - (2 * t)) ^ 5 + ((9 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 4 + ((33 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 3 + ((61 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 2 + ((57 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 1 + ((21 : ℝ) / 32) * (2 * t) ^ 5 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_16 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 16 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 16 t = (1 : ℝ) * (1 - (2 * t)) ^ 2 + (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 4) * (2 * t) ^ 2 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_17 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 17 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 17 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 3 + (1 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 2 + ((7 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 1 + ((1 : ℝ) / 8) * (2 * t) ^ 4 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_18 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 18 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 18 t = ((1 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 4 + ((7 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 3 + ((19 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 2 + ((23 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 64) * (2 * t) ^ 6 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_19 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 19 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 19 t = (1 : ℝ) * (1 - (2 * t)) ^ 3 + (2 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 2 + (2 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 1 + ((1 : ℝ) / 4) * (2 * t) ^ 3 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_20 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 20 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 20 t = ((1 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 4 + ((3 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 3 + ((15 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 2 + (1 : ℝ) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 1 + ((9 : ℝ) / 32) * (2 * t) ^ 5 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_21 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 21 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 21 t = (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 6 + ((21 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 5 + ((89 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 4 + ((193 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 3 + ((221 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 2 + ((121 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 1 + ((21 : ℝ) / 128) * (2 * t) ^ 7 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_22 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 22 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 22 t = (1 : ℝ) * (1 - (2 * t)) ^ 4 + (3 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 3 + (4 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 2 + ((17 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 1 + ((3 : ℝ) / 4) * (2 * t) ^ 4 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_23 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 23 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 23 t = (1 : ℝ) * (1 - (2 * t)) ^ 6 + (6 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 5 + ((29 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 4 + ((147 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 3 + ((103 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 2 + ((153 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 16) * (2 * t) ^ 6 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_24 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 24 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 24 t = (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 7 + ((11 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 6 + ((105 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 5 + ((291 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 4 + ((527 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 3 + ((643 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 2 + ((487 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 1 + ((171 : ℝ) / 256) * (2 * t) ^ 8 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_25 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 25 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 25 t = (1 : ℝ) * (1 - (2 * t)) ^ 5 + (4 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 4 + (7 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 3 + ((49 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 2 + ((47 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 32) * (2 * t) ^ 5 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_26 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 26 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 26 t = (1 : ℝ) * (1 - (2 * t)) ^ 7 + ((11 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 6 + ((51 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 5 + ((133 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 4 + ((55 : ℝ) / 4) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 3 + ((245 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 2 + ((87 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 1 + ((63 : ℝ) / 128) * (2 * t) ^ 7 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_29 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 29 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 29 t = (1 : ℝ) * (1 - (2 * t)) ^ 8 + ((13 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 7 + ((79 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 6 + ((73 : ℝ) / 2) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 5 + ((87 : ℝ) / 2) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 4 + ((1045 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 3 + ((113 : ℝ) / 8) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 2 + ((363 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 1 + ((11 : ℝ) / 128) * (2 * t) ^ 8 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_30 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 30 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 30 t = (1 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 9 + ((15 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 8 + ((205 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 7 + ((415 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 6 + ((1091 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 5 + ((3885 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 4 + ((4807 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 3 + ((4179 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 2 + ((2423 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 1 + ((715 : ℝ) / 1024) * (2 * t) ^ 10 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_31 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 31 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 31 t = ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 6 + ((17 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 5 + ((153 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 4 + ((355 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 3 + ((221 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 2 + ((141 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 1 + ((7 : ℝ) / 16) * (2 * t) ^ 7 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_32 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 32 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 32 t = (1 : ℝ) * (1 - (2 * t)) ^ 9 + ((15 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 8 + ((105 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 7 + (55 : ℝ) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 6 + ((1195 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 5 + ((2187 : ℝ) / 32) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 4 + ((1397 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 3 + ((2571 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 2 + ((407 : ℝ) / 64) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 1 + ((533 : ℝ) / 512) * (2 * t) ^ 9 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_33 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 33 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 33 t = (1 : ℝ) * (1 - (2 * t)) ^ 11 + ((23 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 10 + ((117 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 9 + ((1405 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 8 + ((695 : ℝ) / 2) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 7 + ((1909 : ℝ) / 4) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 6 + ((29769 : ℝ) / 64) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 5 + ((41177 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 4 + ((39393 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 3 + ((24381 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 2 + ((8377 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 1 + ((1045 : ℝ) / 2048) * (2 * t) ^ 11 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_34 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 34 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 34 t = ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 7 + ((15 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 6 + ((61 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 5 + ((271 : ℝ) / 16) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 4 + ((49 : ℝ) / 4) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 3 + ((223 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 2 + ((379 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 1 + ((89 : ℝ) / 128) * (2 * t) ^ 8 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_36 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 36 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 36 t = (1 : ℝ) * (1 - (2 * t)) ^ 12 + (10 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 11 + ((177 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 10 + ((913 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 9 + ((1515 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 8 + ((839 : ℝ) / 4) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 7 + ((4953 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 6 + ((9323 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 5 + ((5047 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 4 + ((1727 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 3 + ((2019 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 2 + ((2695 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 1 + ((1259 : ℝ) / 4096) * (2 * t) ^ 12 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_39 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 39 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 39 t = (1 : ℝ) * (1 - (2 * t)) ^ 13 + (11 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 12 + (58 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 11 + ((1569 : ℝ) / 8) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 10 + ((1899 : ℝ) / 4) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 9 + ((6883 : ℝ) / 8) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 8 + ((37825 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 7 + ((156823 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 6 + ((241397 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 5 + ((268381 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 4 + ((205473 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 3 + ((98893 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 2 + ((24185 : ℝ) / 4096) * (2 * t) ^ 12 * (1 - (2 * t)) ^ 1 + ((1237 : ℝ) / 8192) * (2 * t) ^ 13 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_40 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 40 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 40 t = ((3 : ℝ) / 2) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 9 + ((21 : ℝ) / 2) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 8 + ((137 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 7 + ((267 : ℝ) / 4) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 6 + ((1339 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 5 + ((2249 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 4 + ((5411 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 3 + ((5159 : ℝ) / 256) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 2 + ((1877 : ℝ) / 256) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 1 + ((1447 : ℝ) / 1024) * (2 * t) ^ 10 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_41 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 41 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 41 t = (2 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 11 + ((89 : ℝ) / 4) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 10 + ((439 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 9 + ((2555 : ℝ) / 8) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 8 + ((9781 : ℝ) / 16) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 7 + ((1619 : ℝ) / 2) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 6 + ((96941 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 5 + ((63989 : ℝ) / 128) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 4 + ((115825 : ℝ) / 512) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 3 + ((16639 : ℝ) / 256) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 2 + ((20063 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 1 + ((805 : ℝ) / 2048) * (2 * t) ^ 12 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_42 (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < P 42 t := by
  have hu0 : 0 ≤ 2 * t := by linarith
  have hu1 : 0 ≤ 1 - 2 * t := by linarith
  have hup : 0 < 2 * t := by linarith
  have h : P 42 t = (1 : ℝ) * (1 - (2 * t)) ^ 14 + (12 : ℝ) * (2 * t) ^ 1 * (1 - (2 * t)) ^ 13 + (69 : ℝ) * (2 * t) ^ 2 * (1 - (2 * t)) ^ 12 + ((999 : ℝ) / 4) * (2 * t) ^ 3 * (1 - (2 * t)) ^ 11 + (628 : ℝ) * (2 * t) ^ 4 * (1 - (2 * t)) ^ 10 + (1147 : ℝ) * (2 * t) ^ 5 * (1 - (2 * t)) ^ 9 + ((49817 : ℝ) / 32) * (2 * t) ^ 6 * (1 - (2 * t)) ^ 8 + ((203963 : ℝ) / 128) * (2 * t) ^ 7 * (1 - (2 * t)) ^ 7 + ((159917 : ℝ) / 128) * (2 * t) ^ 8 * (1 - (2 * t)) ^ 6 + (769 : ℝ) * (2 * t) ^ 9 * (1 - (2 * t)) ^ 5 + ((393905 : ℝ) / 1024) * (2 * t) ^ 10 * (1 - (2 * t)) ^ 4 + ((326839 : ℝ) / 2048) * (2 * t) ^ 11 * (1 - (2 * t)) ^ 3 + ((215091 : ℝ) / 4096) * (2 * t) ^ 12 * (1 - (2 * t)) ^ 2 + ((96919 : ℝ) / 8192) * (2 * t) ^ 13 * (1 - (2 * t)) ^ 1 + ((21515 : ℝ) / 16384) * (2 * t) ^ 14 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_pos_35_half (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 9 / 20) : 0 < P 35 t := by
  have hu0 : 0 ≤ 20 * t / 9 := by positivity
  have hu1 : 0 ≤ 1 - 20 * t / 9 := by linarith
  have hup : 0 < 20 * t / 9 := by positivity
  have h : P 35 t = (1 : ℝ) * (1 - (20 * t / 9)) ^ 10 + ((173 : ℝ) / 20) * (20 * t / 9) ^ 1 * (1 - (20 * t / 9)) ^ 9 + ((13869 : ℝ) / 400) * (20 * t / 9) ^ 2 * (1 - (20 * t / 9)) ^ 8 + ((335901 : ℝ) / 4000) * (20 * t / 9) ^ 3 * (1 - (20 * t / 9)) ^ 7 + ((10838643 : ℝ) / 80000) * (20 * t / 9) ^ 4 * (1 - (20 * t / 9)) ^ 6 + ((97266267 : ℝ) / 640000) * (20 * t / 9) ^ 5 * (1 - (20 * t / 9)) ^ 5 + ((3825794427 : ℝ) / 32000000) * (20 * t / 9) ^ 6 * (1 - (20 * t / 9)) ^ 4 + ((81986609103 : ℝ) / 1280000000) * (20 * t / 9) ^ 7 * (1 - (20 * t / 9)) ^ 3 + ((136936430703 : ℝ) / 6400000000) * (20 * t / 9) ^ 8 * (1 - (20 * t / 9)) ^ 2 + ((1831115301281 : ℝ) / 512000000000) * (20 * t / 9) ^ 9 * (1 - (20 * t / 9)) ^ 1 + ((123793324081 : ℝ) / 1024000000000) * (20 * t / 9) ^ 10 := by
    simp [P]
    try ring
  rw [h]
  positivity

lemma P_neg_37_upper (t : ℝ) (ht1 : 9 / 20 ≤ t) (ht2 : t ≤ 1 / 2) : 0 < -P 37 t := by
  have hu0 : 0 ≤ 20 * t - 9 := by linarith
  have hu1 : 0 ≤ 1 - (20 * t - 9) := by linarith
  have h : -P 37 t = ((2026722573 : ℝ) / 102400000000) * (1 - (20 * t - 9)) ^ 9 + ((23591532651 : ℝ) / 51200000000) * (20 * t - 9) ^ 1 * (1 - (20 * t - 9)) ^ 8 + ((1951958997 : ℝ) / 640000000) * (20 * t - 9) ^ 2 * (1 - (20 * t - 9)) ^ 7 + ((647663233 : ℝ) / 64000000) * (20 * t - 9) ^ 3 * (1 - (20 * t - 9)) ^ 6 + ((511484169 : ℝ) / 25600000) * (20 * t - 9) ^ 4 * (1 - (20 * t - 9)) ^ 5 + ((12846463 : ℝ) / 512000) * (20 * t - 9) ^ 5 * (1 - (20 * t - 9)) ^ 4 + ((65127 : ℝ) / 3200) * (20 * t - 9) ^ 6 * (1 - (20 * t - 9)) ^ 3 + ((33197 : ℝ) / 3200) * (20 * t - 9) ^ 7 * (1 - (20 * t - 9)) ^ 2 + ((3105 : ℝ) / 1024) * (20 * t - 9) ^ 8 * (1 - (20 * t - 9)) ^ 1 + ((199 : ℝ) / 512) * (20 * t - 9) ^ 9 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : 20 * t - 9 = 0
  · simp [huz]
  · have hup : 0 < 20 * t - 9 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_neg_46_mid (t : ℝ) (ht1 : 2 / 5 ≤ t) (ht2 : t ≤ 11 / 25) : 0 < -P 46 t := by
  have hu0 : 0 ≤ 25 * t - 10 := by linarith
  have hu1 : 0 ≤ 1 - (25 * t - 10) := by linarith
  have h : -P 46 t = ((51835117 : ℝ) / 244140625) * (1 - (25 * t - 10)) ^ 12 + ((2957116657 : ℝ) / 1220703125) * (25 * t - 10) ^ 1 * (1 - (25 * t - 10)) ^ 11 + ((76698122508 : ℝ) / 6103515625) * (25 * t - 10) ^ 2 * (1 - (25 * t - 10)) ^ 10 + ((238800373151 : ℝ) / 6103515625) * (25 * t - 10) ^ 3 * (1 - (25 * t - 10)) ^ 9 + ((2479707532593 : ℝ) / 30517578125) * (25 * t - 10) ^ 4 * (1 - (25 * t - 10)) ^ 8 + ((90198193211952 : ℝ) / 762939453125) * (25 * t - 10) ^ 5 * (1 - (25 * t - 10)) ^ 7 + ((469319064324102 : ℝ) / 3814697265625) * (25 * t - 10) ^ 6 * (1 - (25 * t - 10)) ^ 6 + ((1748020675256103 : ℝ) / 19073486328125) * (25 * t - 10) ^ 7 * (1 - (25 * t - 10)) ^ 5 + ((914963691170803 : ℝ) / 19073486328125) * (25 * t - 10) ^ 8 * (1 - (25 * t - 10)) ^ 4 + ((1608483526489119 : ℝ) / 95367431640625) * (25 * t - 10) ^ 9 * (1 - (25 * t - 10)) ^ 3 + ((8640039987167678 : ℝ) / 2384185791015625) * (25 * t - 10) ^ 10 * (1 - (25 * t - 10)) ^ 2 + ((4515326980697493 : ℝ) / 11920928955078125) * (25 * t - 10) ^ 11 * (1 - (25 * t - 10)) ^ 1 + ((390799912307312 : ℝ) / 59604644775390625) * (25 * t - 10) ^ 12 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : 25 * t - 10 = 0
  · simp [huz]
  · have hup : 0 < 25 * t - 10 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_neg_45_high (t : ℝ) (ht1 : 11 / 25 ≤ t) (ht2 : t ≤ 13 / 25) : 0 < -P 45 t := by
  have hu0 : 0 ≤ (25 * t - 11) / 2 := by linarith
  have hu1 : 0 ≤ 1 - (25 * t - 11) / 2 := by linarith
  have h : -P 45 t = ((134027019713442119626 : ℝ) / 931322574615478515625) * (1 - ((25 * t - 11) / 2)) ^ 15 + ((557961452776710288734 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 1 * (1 - ((25 * t - 11) / 2)) ^ 14 + ((5076788439514302929614 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 2 * (1 - ((25 * t - 11) / 2)) ^ 13 + ((27442416428570410488882 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 3 * (1 - ((25 * t - 11) / 2)) ^ 12 + ((99831611592988146108738 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 4 * (1 - ((25 * t - 11) / 2)) ^ 11 + ((1304436782940991030112854 : ℝ) / 931322574615478515625) * ((25 * t - 11) / 2) ^ 5 * (1 - ((25 * t - 11) / 2)) ^ 10 + ((508440636879269269703454 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 6 * (1 - ((25 * t - 11) / 2)) ^ 9 + ((755015724933336968842594 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 7 * (1 - ((25 * t - 11) / 2)) ^ 8 + ((863369617916130099748182 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 8 * (1 - ((25 * t - 11) / 2)) ^ 7 + ((761599183849463764130058 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 9 * (1 - ((25 * t - 11) / 2)) ^ 6 + ((2573560353974249688495522 : ℝ) / 931322574615478515625) * ((25 * t - 11) / 2) ^ 10 * (1 - ((25 * t - 11) / 2)) ^ 5 + ((261993231178312890894406 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 11 * (1 - ((25 * t - 11) / 2)) ^ 4 + ((97304873439665505783206 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 12 * (1 - ((25 * t - 11) / 2)) ^ 3 + ((24910469567851728444858 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 13 * (1 - ((25 * t - 11) / 2)) ^ 2 + ((3932699860858083528282 : ℝ) / 186264514923095703125) * ((25 * t - 11) / 2) ^ 14 * (1 - ((25 * t - 11) / 2)) ^ 1 + ((1443801643536774094782 : ℝ) / 931322574615478515625) * ((25 * t - 11) / 2) ^ 15 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : (25 * t - 11) / 2 = 0
  · simp [huz]
  · have hup : 0 < (25 * t - 11) / 2 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_neg_28_low (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 2 / 5) : 0 < -P 28 t := by
  have hu0 : 0 ≤ 5 * t / 2 := by positivity
  have hu1 : 0 ≤ 1 - 5 * t / 2 := by linarith
  have hup : 0 < 5 * t / 2 := by positivity
  have h : -P 28 t = ((2 : ℝ) / 5) * (5 * t / 2) ^ 1 * (1 - (5 * t / 2)) ^ 5 + ((34 : ℝ) / 25) * (5 * t / 2) ^ 2 * (1 - (5 * t / 2)) ^ 4 + ((236 : ℝ) / 125) * (5 * t / 2) ^ 3 * (1 - (5 * t / 2)) ^ 3 + ((764 : ℝ) / 625) * (5 * t / 2) ^ 4 * (1 - (5 * t / 2)) ^ 2 + ((1202 : ℝ) / 3125) * (5 * t / 2) ^ 5 * (1 - (5 * t / 2)) ^ 1 + ((66 : ℝ) / 15625) * (5 * t / 2) ^ 6 := by
    simp [P]
    try ring
  rw [h]
  by_cases huz : 5 * t / 2 = 0
  · exfalso
    linarith
  · have hup : 0 < 5 * t / 2 := lt_of_le_of_ne hu0 (Ne.symm huz)
    positivity

lemma P_rec (n : ℕ) (hn : 11 ≤ n) (hn46 : n ≤ 46) (t : ℝ) :
    P n t = 1 - t * P (n - 3) t - P (n - 5) t := by
  interval_cases n <;> simp [P] <;> ring

def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ := if d ≤ n then q (n - d) else 0

lemma P_prev_pos (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) (n : ℕ)
    (hn : 11 ≤ n) (hn46 : n ≤ 46) (hno : ∀ j < n, 0 ≤ P j t) :
    0 < t * P (n - 3) t + P (n - 5) t := by
  interval_cases n
  · have hk := P_pos_8 t ht0 ht
    have ho := hno 6 (by omega)
    have hm := mul_pos ht0 hk
    linarith
  · have hk := P_pos_9 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 7 (by omega)
    linarith
  · have hk := P_pos_8 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 10 (by omega))
    linarith
  · have hk := P_pos_9 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 11 (by omega))
    linarith
  · have hk := P_pos_12 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 10 (by omega)
    linarith
  · have hk := P_pos_13 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 11 (by omega)
    linarith
  · have hk := P_pos_12 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 14 (by omega))
    linarith
  · have hk := P_pos_15 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 13 (by omega)
    linarith
  · have hk := P_pos_16 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 14 (by omega)
    linarith
  · have hk := P_pos_15 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 17 (by omega))
    linarith
  · have hk := P_pos_18 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 16 (by omega)
    linarith
  · have hk := P_pos_17 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 19 (by omega))
    linarith
  · have hk := P_pos_20 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 18 (by omega)
    linarith
  · have hk := P_pos_19 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 21 (by omega))
    linarith
  · have hk := P_pos_22 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 20 (by omega)
    linarith
  · have hk := P_pos_21 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 23 (by omega))
    linarith
  · have hk := P_pos_24 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 22 (by omega)
    linarith
  · have hk := P_pos_23 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 25 (by omega))
    linarith
  · have hk := P_pos_26 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 24 (by omega)
    linarith
  · have hk := P_pos_25 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 27 (by omega))
    linarith
  · have hk := P_pos_26 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 28 (by omega))
    linarith
  · have hk := P_pos_29 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 27 (by omega)
    linarith
  · have hk := P_pos_30 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 28 (by omega)
    linarith
  · have hk := P_pos_31 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 29 (by omega)
    linarith
  · have hk := P_pos_32 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 30 (by omega)
    linarith
  · have hk := P_pos_33 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 31 (by omega)
    linarith
  · have hk := P_pos_34 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 32 (by omega)
    linarith
  · have hk := P_pos_33 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 35 (by omega))
    linarith
  · have hk := P_pos_36 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 34 (by omega)
    linarith
  · have h37 : 0 ≤ P 37 t := hno 37 (by omega)
    have hlt : t < 9 / 20 := by
      by_contra hge
      have hge' : 9 / 20 ≤ t := le_of_not_gt hge
      have hneg := P_neg_37_upper t hge' ht
      linarith
    have hk := P_pos_35_half t ht0 (le_of_lt hlt)
    have hm := mul_nonneg ht0.le h37
    linarith
  · have hk := P_pos_36 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 38 (by omega))
    linarith
  · have hk := P_pos_39 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 37 (by omega)
    linarith
  · have hk := P_pos_40 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 38 (by omega)
    linarith
  · have hk := P_pos_41 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 39 (by omega)
    linarith
  · have hk := P_pos_42 t ht0 ht
    have hm := mul_pos ht0 hk
    have ho := hno 40 (by omega)
    linarith
  · have hk := P_pos_41 t ht0 ht
    have hm := mul_nonneg ht0.le (hno 43 (by omega))
    linarith

theorem no_low_k3 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (q : ℕ → ℝ) (hq0 : q 0 = 1) (hqnn : ∀ n, 0 ≤ q n)
    (hR : ∀ n, q n + t * prev q 3 n + prev q 5 n = 0 ∨
                    q n + t * prev q 3 n + prev q 5 n = 1) : False := by
  have hq1mem : q 1 = 0 ∨ q 1 = 1 := by
    simpa [prev] using hR 1
  have hr3 : q 3 + t = 0 ∨ q 3 + t = 1 := by
    have h := hR 3
    have hp3 : prev q 3 3 = q 0 := by simp [prev]
    have hp5 : prev q 5 3 = 0 := by simp [prev]
    simpa [hp3, hp5, hq0] using h
  have hq3 : q 3 = 1 - t := by
    rcases hr3 with h | h
    · linarith [hqnn 3, ht0]
    · linarith
  have hr5 : q 5 + t * q 2 + 1 = 0 ∨ q 5 + t * q 2 + 1 = 1 := by
    have h := hR 5
    have hp3 : prev q 3 5 = q 2 := by simp [prev]
    have hp5 : prev q 5 5 = q 0 := by simp [prev]
    simpa [hp3, hp5, hq0] using h
  have htq2nonneg : 0 ≤ t * q 2 := mul_nonneg ht0.le (hqnn 2)
  have hq5 : q 5 = 0 := by
    rcases hr5 with h | h
    · linarith [hqnn 5, htq2nonneg]
    · exact le_antisymm (by linarith [htq2nonneg]) (hqnn 5)
  have hq2 : q 2 = 0 := by
    have hsum : q 5 + t * q 2 = 0 := by
      rcases hr5 with h | h
      · linarith [hqnn 5, htq2nonneg]
      · linarith
    have htq2 : t * q 2 = 0 := by linarith [hq5, hsum]
    exact (mul_eq_zero.mp htq2).resolve_left (ne_of_gt ht0)
  have htpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hr6 : q 6 + t * (1 - t) + q 1 = 0 ∨ q 6 + t * (1 - t) + q 1 = 1 := by
    have h := hR 6
    have hp3 : prev q 3 6 = q 3 := by simp [prev]
    have hp5 : prev q 5 6 = q 1 := by simp [prev]
    simpa [hp3, hp5, hq3] using h
  have hq1 : q 1 = 0 := by
    rcases hq1mem with h | h
    · exact h
    · exfalso
      rw [h] at hr6
      rcases hr6 with hh | hh <;> linarith [hqnn 6, htpos]
  have hr6' : q 6 + t * (1 - t) = 0 ∨ q 6 + t * (1 - t) = 1 := by
    simpa [hq1] using hr6
  have hq6 : q 6 = 1 - t + t ^ 2 := by
    rcases hr6' with h | h
    · linarith [hqnn 6, htpos]
    · nlinarith [h]
  have hq4mem : q 4 = 0 ∨ q 4 = 1 := by
    have h := hR 4
    have hp3 : prev q 3 4 = q 1 := by simp [prev]
    have hp5 : prev q 5 4 = 0 := by simp [prev]
    simpa [hp3, hp5, hq1] using h
  have hq6pos : 0 < q 6 := by
    rw [hq6]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hr8 : q 8 + (1 - t) = 0 ∨ q 8 + (1 - t) = 1 := by
    have h := hR 8
    have hp3 : prev q 3 8 = q 5 := by simp [prev]
    have hp5 : prev q 5 8 = q 3 := by simp [prev]
    simpa [hp3, hp5, hq5, hq3] using h
  have hq8 : q 8 = t := by
    rcases hr8 with h | h
    · linarith [hqnn 8, ht1]
    · linarith
  have hr9 : q 9 + t * q 6 + q 4 = 0 ∨ q 9 + t * q 6 + q 4 = 1 := by
    have h := hR 9
    have hp3 : prev q 3 9 = q 6 := by simp [prev]
    have hp5 : prev q 5 9 = q 4 := by simp [prev]
    simpa [hp3, hp5] using h
  have htq6pos : 0 < t * q 6 := mul_pos ht0 hq6pos
  have hq4 : q 4 = 0 := by
    rcases hq4mem with h | h
    · exact h
    · exfalso
      rw [h] at hr9
      rcases hr9 with hh | hh <;> linarith [hqnn 9, htq6pos]
  have hr9' : q 9 + t * q 6 = 0 ∨ q 9 + t * q 6 = 1 := by
    simpa [hq4] using hr9
  have hq9 : q 9 = 1 - t + t ^ 2 - t ^ 3 := by
    rcases hr9' with h | h
    · linarith [hqnn 9, htq6pos]
    · have heq : q 9 = 1 - t * q 6 := by linarith
      rw [heq, hq6]
      ring
  have hr10 : q 10 + t * q 7 = 0 ∨ q 10 + t * q 7 = 1 := by
    have h := hR 10
    have hp3 : prev q 3 10 = q 7 := by simp [prev]
    have hp5 : prev q 5 10 = q 5 := by simp [prev]
    simpa [hp3, hp5, hq5] using h
  have hq7mem : q 7 = 0 ∨ q 7 = 1 := by
    have h := hR 7
    have hp3 : prev q 3 7 = q 4 := by simp [prev]
    have hp5 : prev q 5 7 = q 2 := by simp [prev]
    simpa [hp3, hp5, hq4, hq2] using h
  have hq9pos : 0 < q 9 := by
    rw [hq9]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (by positivity)
  have hq7 : q 7 = 0 := by
    rcases hq7mem with h | h
    · exact h
    · exfalso
      have hr10' : q 10 + t = 0 ∨ q 10 + t = 1 := by
        simpa [h] using hr10
      have hq10' : q 10 = 1 - t := by
        rcases hr10' with hh | hh
        · linarith [hqnn 10, ht0]
        · linarith
      have hr12bad : q 12 + t * q 9 + 1 = 0 ∨ q 12 + t * q 9 + 1 = 1 := by
        have hh := hR 12
        have hp3 : prev q 3 12 = q 9 := by simp [prev]
        have hp5 : prev q 5 12 = q 7 := by simp [prev]
        simpa [hp3, hp5, h] using hh
      have htq9 : 0 < t * q 9 := mul_pos ht0 hq9pos
      rcases hr12bad with hh | hh <;> linarith [hqnn 12, htq9]
  have hq10mem : q 10 = 0 ∨ q 10 = 1 := by
    simpa [hq7] using hr10
  have hr12 : q 12 + t * q 9 = 0 ∨ q 12 + t * q 9 = 1 := by
    have hh := hR 12
    have hp3 : prev q 3 12 = q 9 := by simp [prev]
    have hp5 : prev q 5 12 = q 7 := by simp [prev]
    simpa [hp3, hp5, hq7] using hh
  have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
    rcases hr12 with h | h
    · linarith [hqnn 12, mul_pos ht0 hq9pos]
    · have heq : q 12 = 1 - t * q 9 := by linarith
      rw [heq, hq9]
      ring
  have hq12pos : 0 < q 12 := by
    rw [hq12]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 = (1 - t) * (1 + t ^ 2) + t ^ 4 := by ring
    rw [hfac]
    have hp : 0 < (1 - t) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
    have ht4 : 0 < t ^ 4 := pow_pos ht0 4
    linarith
  have hr11raw : q 11 + t * q 8 + q 6 = 0 ∨ q 11 + t * q 8 + q 6 = 1 := by
    have h := hR 11
    have hp3 : prev q 3 11 = q 8 := by simp [prev]
    have hp5 : prev q 5 11 = q 6 := by simp [prev]
    simpa [hp3, hp5] using h
  have hr11 : q 11 + (1 - t + 2 * t ^ 2) = 0 ∨ q 11 + (1 - t + 2 * t ^ 2) = 1 := by
    rw [hq8, hq6] at hr11raw
    convert hr11raw using 2 <;> ring
  have hq11 : q 11 = t - 2 * t ^ 2 := by
    rcases hr11 with h | h
    · exfalso
      nlinarith [hqnn 11, ht1, sq_nonneg t]
    · nlinarith [h]
  have ht_half : t ≤ 1 / 2 := by
    nlinarith [hqnn 11, hq11, ht0]
  have hq10 : q 10 = 0 := by
    rcases hq10mem with h | h
    · exact h
    · exfalso
      have hr15 : q 15 + t * q 12 + 1 = 0 ∨ q 15 + t * q 12 + 1 = 1 := by
        have hh := hR 15
        have hp3 : prev q 3 15 = q 12 := by simp [prev]
        have hp5 : prev q 5 15 = q 10 := by simp [prev]
        simpa [hp3, hp5, h] using hh
      have htq12 : 0 < t * q 12 := mul_pos ht0 hq12pos
      rcases hr15 with hh | hh <;> linarith [hqnn 15, htq12]
  have hqP : ∀ n, n ≤ 46 → q n = P n t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h11 : n < 11
      · interval_cases n <;> simp [P, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10] <;> ring
      · have hn11 : 11 ≤ n := by omega
        have hno : ∀ j < n, 0 ≤ P j t := by
          intro j hj
          rw [← ih j hj (by omega)]
          exact hqnn j
        have hp := P_prev_pos t ht0 ht_half n hn11 hn hno
        have hsumraw : q n + t * prev q 3 n + prev q 5 n = 0 ∨
            q n + t * prev q 3 n + prev q 5 n = 1 := hR n
        have hp3 : prev q 3 n = q (n - 3) := by
          have h3n : 3 ≤ n := by omega
          simp [prev, h3n]
        have hp5 : prev q 5 n = q (n - 5) := by
          have h5n : 5 ≤ n := by omega
          simp [prev, h5n]
        have h3 := ih (n - 3) (by omega) (by omega)
        have h5 := ih (n - 5) (by omega) (by omega)
        have hsum : q n + t * P (n - 3) t + P (n - 5) t = 0 ∨
            q n + t * P (n - 3) t + P (n - 5) t = 1 := by
          simpa [hp3, hp5, h3, h5] using hsumraw
        have hsum1 : q n + t * P (n - 3) t + P (n - 5) t = 1 := by
          rcases hsum with hh | hh
          · linarith [hqnn n]
          · exact hh
        have hqn : q n = 1 - t * P (n - 3) t - P (n - 5) t := by linarith
        rw [hqn, P_rec n hn11 hn t]
  by_cases hA : t ≤ 2 / 5
  · have hneg := P_neg_28_low t ht0 hA
    have hq28 := hqP 28 (by norm_num)
    linarith [hqnn 28, hneg, hq28]
  · have hA' : 2 / 5 < t := lt_of_not_ge hA
    by_cases hB : t ≤ 11 / 25
    · have hneg := P_neg_46_mid t (le_of_lt hA') hB
      have hq46 := hqP 46 (by norm_num)
      linarith [hqnn 46, hneg, hq46]
    · have hB' : 11 / 25 < t := lt_of_not_ge hB
      have hneg := P_neg_45_high t (le_of_lt hB') (by linarith [ht_half])
      have hq45 := hqP 45 (by norm_num)
      linarith [hqnn 45, hneg, hq45]

theorem no_exception_three (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ0 : Q.coeff 0 = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
               ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 1) : False := by
  apply no_low_k3 t ht0 ht1 Q.coeff hQ0 hQnn
  intro n
  have hcoeff : ((X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 3 n + prev Q.coeff 5 n := by
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul', one_mul, prev]
    ring
  rw [← hcoeff]
  exact hR n

theorem no_exception_two (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, ((X ^ 5 + C t * X ^ 2 + C 1) * Q).coeff i = 0 ∨
               ((X ^ 5 + C t * X ^ 2 + C 1) * Q).coeff i = 1) : False := by
  let P2 : Polynomial ℝ := X ^ 5 + C t * X ^ 2 + C 1
  let Qr : Polynomial ℝ := Q.reverse
  have hP2rev : P2.reverse = X ^ 5 + C t * X ^ 3 + C 1 := by
    dsimp [P2]
    ext n
    rw [Polynomial.coeff_reverse]
    have hdeg : (X ^ 5 + C t * X ^ 2 + C 1 : Polynomial ℝ).natDegree = 5 := by compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 5
    · rw [Polynomial.revAt_le hn]
      interval_cases n <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_one]
    · have hgt : 5 < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 5 + C t * X ^ 2 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : (X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ).natDegree = 5 := by compute_degree!
        omega
      rw [h1, h2]
  have hQr0 : Qr.coeff 0 = 1 := by
    dsimp [Qr]
    rw [Polynomial.coeff_zero_reverse]
    exact hQ.leadingCoeff
  have hQrnn : ∀ i, 0 ≤ Qr.coeff i := by
    intro i
    dsimp [Qr]
    rw [Polynomial.coeff_reverse]
    by_cases h : i ≤ Q.natDegree
    · rw [Polynomial.revAt_le h]
      exact hQnn _
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      exact hQnn _
  have hrevprod : (X ^ 5 + C t * X ^ 3 + C 1) * Qr = (P2 * Q).reverse := by
    simp [Qr, hP2rev]
  apply no_exception_three t ht0 ht1 Qr hQr0 hQrnn
  intro i
  rw [hrevprod, Polynomial.coeff_reverse]
  exact hR (Polynomial.revAt (P2 * Q).natDegree i)

theorem no_exceptional_factors
    (P Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQ0 : Q.coeff 0 = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hshape : (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1) ∨
              (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1)) : False := by
  rcases hshape with ⟨t, ht0, ht1, hP⟩ | ⟨t, ht0, ht1, hP⟩
  · subst P
    exact no_exception_two t ht0 ht1 Q hQ hQnn hR
  · subst P
    exact no_exception_three t ht0 ht1 Q hQ0 hQnn hR

theorem no_exception_three_monic (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
               ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff i = 1) : False := by
  by_cases hq0 : Q.coeff 0 = 1
  · exact no_exception_three t ht0 ht1 Q hq0 hQnn hR
  · have hq0mem : Q.coeff 0 = 0 ∨ Q.coeff 0 = 1 := by
      have h := hR 0
      have hc : ((X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ) * Q).coeff 0 = Q.coeff 0 := by
        simp
      rw [hc] at h
      exact h
    have hq0zero : Q.coeff 0 = 0 := hq0mem.resolve_right hq0
    have hex : ∃ j, Q.coeff j ≠ 0 :=
      ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
    let s := Nat.find hex
    have hqs_ne : Q.coeff s ≠ 0 := Nat.find_spec hex
    have hq_below : ∀ i < s, Q.coeff i = 0 := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi hne
    have hspos : 0 < s := by
      by_contra hnot
      have hs0 : s = 0 := by omega
      apply hqs_ne
      rw [hs0]
      exact hq0zero
    let Q1 : Polynomial ℝ := divX^[s] Q
    have iterate_coeff : ∀ (r k : ℕ), (divX^[r] Q).coeff k = Q.coeff (k + r) := by
      intro r
      induction r with
      | zero =>
          intro k
          simp
      | succ r ih =>
          intro k
          rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
          congr 1
          omega
    have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + s) := by
      intro k
      exact iterate_coeff s k
    have hQ1q0_ne : Q1.coeff 0 ≠ 0 := by
      rw [hQ1coeff 0]
      simpa using hqs_ne
    have hQfactor : Q = X ^ s * Q1 := by
      ext i
      by_cases hi : i < s
      · rw [Polynomial.coeff_X_pow_mul']
        rw [ite_eq_right (by omega : ¬ s ≤ i)]
        exact hq_below i hi
      · have hge : s ≤ i := by omega
        obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
        rw [hdd, Nat.add_comm s dd, Polynomial.coeff_X_pow_mul, hQ1coeff dd]
    have hQ1monic : Q1.Monic := by
      have hmul : (X ^ s * Q1).Monic := by
        rw [← hQfactor]
        exact hQ
      exact (monic_X_pow s).of_mul_monic_left hmul
    have hR1 : ∀ i, ((X ^ 5 + C t * X ^ 3 + C 1) * Q1).coeff i = 0 ∨
                    ((X ^ 5 + C t * X ^ 3 + C 1) * Q1).coeff i = 1 := by
      intro i
      have h := hR (i + s)
      have hprod : (X ^ 5 + C t * X ^ 3 + C 1) * Q =
          X ^ s * ((X ^ 5 + C t * X ^ 3 + C 1) * Q1) := by
        rw [hQfactor]
        ring
      have hcoeff : ((X ^ 5 + C t * X ^ 3 + C 1) * Q).coeff (i + s) =
          ((X ^ 5 + C t * X ^ 3 + C 1) * Q1).coeff i := by
        rw [hprod, Polynomial.coeff_X_pow_mul]
      rwa [hcoeff] at h
    have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
      intro i
      rw [hQ1coeff i]
      exact hQnn (i + s)
    have hQ1const : Q1.coeff 0 = 1 := by
      have h := hR1 0
      have hc : ((X ^ 5 + C t * X ^ 3 + C 1 : Polynomial ℝ) * Q1).coeff 0 = Q1.coeff 0 := by
        simp
      rw [hc] at h
      rcases h with hh | hh
      · exact False.elim (hQ1q0_ne hh)
      · exact hh
    exact no_exception_three t ht0 ht1 Q1 hQ1const hQ1nn hR1

theorem no_exceptional_factors_monic
    (P Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hshape : (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1) ∨
              (∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1)) : False := by
  rcases hshape with ⟨t, ht0, ht1, hP⟩ | ⟨t, ht0, ht1, hP⟩
  · subst P
    exact no_exception_two t ht0 ht1 Q hQ hQnn hR
  · subst P
    exact no_exception_three_monic t ht0 ht1 Q hQ hQnn hR

#print axioms PaperScanExc5.no_low_k3
#print axioms PaperScanExc5.no_exception_three
#print axioms PaperScanExc5.no_exception_three_monic
#print axioms PaperScanExc5.no_exception_two
#print axioms PaperScanExc5.no_exceptional_factors
#print axioms PaperScanExc5.no_exceptional_factors_monic

end PaperScanExc5

open Polynomial

namespace PaperScan

/-- The monic degree-five case of the unfair 0–1 polynomial conjecture, with
no exceptional shapes: if monic `P, Q` have nonnegative real coefficients,
`P.natDegree = 5`, and `P * Q` has only coefficients in `{0, 1}`, then both
`P` and `Q` have only coefficients in `{0, 1}`. -/
theorem binaryMonic_deg_five
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 5)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  by_cases hC : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 2 + C 1
  · exfalso
    exact PaperScanExc5.no_exceptional_factors_monic P Q hQ hQnn hR (Or.inl hC)
  · by_cases hB : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = X ^ 5 + C t * X ^ 3 + C 1
    · exfalso
      exact PaperScanExc5.no_exceptional_factors_monic P Q hQ hQnn hR (Or.inr hB)
    · exact PaperScan.binaryMonic_deg_five_not_exceptional P Q hP hQ hPdeg
        hPnn hQnn hR hC hB

/-- The monic case with `P.natDegree ≤ 5`. -/
theorem binaryMonic_deg_le_five
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree ≤ 5)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  rcases Nat.lt_or_ge P.natDegree 5 with hlt5 | hge5
  · exact binaryMonic_deg_le_four P Q hP hQ (by omega) hPnn hQnn hR
  · have hdeg5 : P.natDegree = 5 := by omega
    exact binaryMonic_deg_five P Q hP hQ hdeg5 hPnn hQnn hR

#print axioms PaperScan.binaryMonic_deg_five
#print axioms PaperScan.binaryMonic_deg_le_five

end PaperScan

namespace PaperScanDeg6

set_option maxHeartbeats 1000000
set_option linter.unusedTactic false

/-- A monic polynomial of degree six is determined by its five middle
coefficients and its constant term. -/
private lemma eq_sextic_of_monic_natDegree_six
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 6) :
    P = X ^ 6 + C (P.coeff 5) * X ^ 5 + C (P.coeff 4) * X ^ 4 +
      C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp
  | 6 =>
      have h6 : P.coeff 6 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h6, Polynomial.coeff_X_pow]
  | (k + 7) =>
      have hlt : P.natDegree < k + 7 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

/-- Coefficient formula for a monic sextic at the first diagonal. -/
private lemma coeff_sextic_one
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 1 =
      e * Q.coeff 0 + f * Q.coeff 1 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C c * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C d * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have hx : (X * (C e * Q)).coeff 1 = e * Q.coeff 0 := by simp
  have hf : (C f * Q).coeff 1 = f * Q.coeff 1 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the second diagonal. -/
private lemma coeff_sextic_two
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 2 =
      d * Q.coeff 0 + e * Q.coeff 1 + f * Q.coeff 2 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C c * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C d * Q)).coeff 2 = d * Q.coeff 0 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 2 = e * Q.coeff 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 2 = f * Q.coeff 2 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the third diagonal. -/
private lemma coeff_sextic_three
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 3 =
      c * Q.coeff 0 + d * Q.coeff 1 + e * Q.coeff 2 + f * Q.coeff 3 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C c * Q)).coeff 3 = c * Q.coeff 0 := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C d * Q)).coeff 3 = d * Q.coeff 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 3 = e * Q.coeff 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 3 = f * Q.coeff 3 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the fourth diagonal. -/
private lemma coeff_sextic_four
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 4 =
      b * Q.coeff 0 + c * Q.coeff 1 + d * Q.coeff 2 +
        e * Q.coeff 3 + f * Q.coeff 4 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C b * Q)).coeff 4 = b * Q.coeff 0 := by
    rw [show (4 : ℕ) = 0 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C c * Q)).coeff 4 = c * Q.coeff 1 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C d * Q)).coeff 4 = d * Q.coeff 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 4 = e * Q.coeff 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 4 = f * Q.coeff 4 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- Coefficient formula for a monic sextic at the fifth diagonal. -/
private lemma coeff_sextic_five
    (Q : Polynomial ℝ) (a b c d e f : ℝ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff 5 =
      a * Q.coeff 0 + b * Q.coeff 1 + c * Q.coeff 2 +
        d * Q.coeff 3 + e * Q.coeff 4 + f * Q.coeff 5 := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  have h6 : (X ^ 6 * Q).coeff 5 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C a * Q)).coeff 5 = a * Q.coeff 0 := by
    rw [show (5 : ℕ) = 0 + 5 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h4 : (X ^ 4 * (C b * Q)).coeff 5 = b * Q.coeff 1 := by
    rw [show (5 : ℕ) = 1 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C c * Q)).coeff 5 = c * Q.coeff 2 := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C d * Q)).coeff 5 = d * Q.coeff 3 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C e * Q)).coeff 5 = e * Q.coeff 4 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hf : (C f * Q).coeff 5 = f * Q.coeff 5 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    h6, h5, h4, h3, h2, hx, hf]
  ring

/-- The general coefficient formula from degree six onward. -/
private lemma coeff_sextic_shift
    (Q : Polynomial ℝ) (a b c d e f : ℝ) (k : ℕ) :
    ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f) * Q).coeff (k + 6) =
      Q.coeff k + a * Q.coeff (k + 1) + b * Q.coeff (k + 2) +
        c * Q.coeff (k + 3) + d * Q.coeff (k + 4) +
          e * Q.coeff (k + 5) + f * Q.coeff (k + 6) := by
  have hform : (X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f : Polynomial ℝ) * Q =
      X ^ 6 * Q + X ^ 5 * (C a * Q) + X ^ 4 * (C b * Q) +
        X ^ 3 * (C c * Q) + X ^ 2 * (C d * Q) +
        X * (C e * Q) + C f * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private lemma mul_binary {x y : ℝ} (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) : x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma add_three_binary {x y z w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hw : 0 ≤ w) (h : x + y + z + w = 0 ∨ x + y + z + w = 1) :
    w = 0 ∨ w = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl
  all_goals
    rcases h with h | h
    · left; linarith
    · first | (left; linarith) | (right; linarith)

private lemma add_four_binary {x y z t w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + w = 0 ∨ x + y + z + t + w = 1) :
    w = 0 ∨ w = 1 := by
  have htnn : 0 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have htw_nn : 0 ≤ t + w := by linarith
  have h3 : x + y + z + (t + w) = 0 ∨ x + y + z + (t + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have htw : t + w = 0 ∨ t + w = 1 := add_three_binary hx hy hz htw_nn h3
  rcases ht with rfl | rfl
  · simpa using htw
  · rcases htw with h0 | h1
    · exfalso; linarith
    · left; linarith

private lemma add_five_binary {x y z t u w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + u + w = 0 ∨ x + y + z + t + u + w = 1) :
    w = 0 ∨ w = 1 := by
  have hunn : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have huw_nn : 0 ≤ u + w := by linarith
  have h4 : x + y + z + t + (u + w) = 0 ∨ x + y + z + t + (u + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have huw : u + w = 0 ∨ u + w = 1 := add_four_binary hx hy hz ht huw_nn h4
  rcases hu with rfl | rfl
  · simpa using huw
  · rcases huw with h0 | h1
    · exfalso; linarith
    · left; linarith

/-- Binary addition with six known binary summands and one unknown summand. -/
private lemma add_six_binary {x y z t u v w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : 0 ≤ w)
    (h : x + y + z + t + u + v + w = 0 ∨
      x + y + z + t + u + v + w = 1) :
    w = 0 ∨ w = 1 := by
  have hvnn : 0 ≤ v := by rcases hv with rfl | rfl <;> norm_num
  have hvw_nn : 0 ≤ v + w := by linarith
  have h5 : x + y + z + t + u + (v + w) = 0 ∨
      x + y + z + t + u + (v + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have hvw : v + w = 0 ∨ v + w = 1 :=
    add_five_binary hx hy hz ht hu hvw_nn h5
  rcases hv with rfl | rfl
  · simpa using hvw
  · rcases hvw with h0 | h1
    · exfalso; linarith
    · left; linarith

/-- If the five middle coefficients of a normalized monic sextic are `0/1`,
then every coefficient of its monic (indeed merely constant-one) cofactor is
`0/1`. -/
private lemma sextic_binary_cofactor
    (Q : Polynomial ℝ) (a b c d e : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (he : e = 0 ∨ e = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i,
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact Or.inr hq0
    | 1 =>
        have h := hR 1
        rw [coeff_sextic_one] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have h' : e + (0 : ℝ) + 0 + Q.coeff 1 = 0 ∨
            e + (0 : ℝ) + 0 + Q.coeff 1 = 1 := by
          simpa using h
        exact add_three_binary he (Or.inl rfl) (Or.inl rfl) (hQnn 1) h'
    | 2 =>
        have h := hR 2
        rw [coeff_sextic_two] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have h' : d + e * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 0 ∨
            d + e * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 1 := by
          simpa using h
        exact add_three_binary hd (mul_binary he hq1) (Or.inl rfl)
          (hQnn 2) h'
    | 3 =>
        have h := hR 3
        rw [coeff_sextic_three] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have h' : c + d * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 0 ∨
            c + d * Q.coeff 1 + e * Q.coeff 2 + Q.coeff 3 = 1 := by
          simpa using h
        exact add_three_binary hc (mul_binary hd hq1) (mul_binary he hq2)
          (hQnn 3) h'
    | 4 =>
        have h := hR 4
        rw [coeff_sextic_four] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have h' : b + c * Q.coeff 1 + d * Q.coeff 2 + e * Q.coeff 3 +
            Q.coeff 4 = 0 ∨
            b + c * Q.coeff 1 + d * Q.coeff 2 + e * Q.coeff 3 +
              Q.coeff 4 = 1 := by
          simpa using h
        exact add_four_binary hb (mul_binary hc hq1) (mul_binary hd hq2)
          (mul_binary he hq3) (hQnn 4) h'
    | 5 =>
        have h := hR 5
        rw [coeff_sextic_five] at h
        rw [hq0] at h
        simp only [mul_one, one_mul] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have hq4 : Q.coeff 4 = 0 ∨ Q.coeff 4 = 1 := ih 4 (by omega)
        have h' : a + b * Q.coeff 1 + c * Q.coeff 2 + d * Q.coeff 3 +
            e * Q.coeff 4 + Q.coeff 5 = 0 ∨
            a + b * Q.coeff 1 + c * Q.coeff 2 + d * Q.coeff 3 +
              e * Q.coeff 4 + Q.coeff 5 = 1 := by
          simpa using h
        exact add_five_binary ha (mul_binary hb hq1) (mul_binary hc hq2)
          (mul_binary hd hq3) (mul_binary he hq4) (hQnn 5) h'
    | (k + 6) =>
        have hk0 : Q.coeff k = 0 ∨ Q.coeff k = 1 := ih k (by omega)
        have hk1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 :=
          ih (k + 1) (by omega)
        have hk2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 :=
          ih (k + 2) (by omega)
        have hk3 : Q.coeff (k + 3) = 0 ∨ Q.coeff (k + 3) = 1 :=
          ih (k + 3) (by omega)
        have hk4 : Q.coeff (k + 4) = 0 ∨ Q.coeff (k + 4) = 1 :=
          ih (k + 4) (by omega)
        have hk5 : Q.coeff (k + 5) = 0 ∨ Q.coeff (k + 5) = 1 :=
          ih (k + 5) (by omega)
        have h := hR (k + 6)
        rw [coeff_sextic_shift Q a b c d e 1 k] at h
        simp only [one_mul] at h
        exact add_six_binary hk0 (mul_binary ha hk1) (mul_binary hb hk2)
          (mul_binary hc hk3) (mul_binary hd hk4) (mul_binary he hk5)
          (hQnn (k + 6)) h

/-- Low-end diagonal consequences at degree six.  In the normalized situation
the degree-six coefficient of the product is `1`, so all its positive
summands vanish. -/
private lemma sextic_low_zero_products
    (Q : Polynomial ℝ) (a b c d e : ℝ)
    (hQ1 : 0 ≤ Q.coeff 1)
    (hQ2 : 0 ≤ Q.coeff 2) (hQ3 : 0 ≤ Q.coeff 3)
    (hQ4 : 0 ≤ Q.coeff 4) (hQ5 : 0 ≤ Q.coeff 5)
    (hQ6 : 0 ≤ Q.coeff 6)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hq0 : Q.coeff 0 = 1)
    (h6 : ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C 1) * Q).coeff 6 = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff 6 = 1) :
    Q.coeff 6 = 0 ∧ a * Q.coeff 1 = 0 ∧ b * Q.coeff 2 = 0 ∧
      c * Q.coeff 3 = 0 ∧ d * Q.coeff 4 = 0 ∧ e * Q.coeff 5 = 0 := by
  have h := h6
  rw [coeff_sextic_shift Q a b c d e 1 0] at h
  rw [hq0] at h
  simp only [one_mul, zero_add] at h
  have haq1 : 0 ≤ a * Q.coeff 1 := mul_nonneg ha hQ1
  have hbq2 : 0 ≤ b * Q.coeff 2 := mul_nonneg hb hQ2
  have hcq3 : 0 ≤ c * Q.coeff 3 := mul_nonneg hc hQ3
  have hdq4 : 0 ≤ d * Q.coeff 4 := mul_nonneg hd hQ4
  have heq5 : 0 ≤ e * Q.coeff 5 := mul_nonneg he hQ5
  have hsum : (1 : ℝ) + (a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
      d * Q.coeff 4 + e * Q.coeff 5 + Q.coeff 6) = 0 ∨
      (1 : ℝ) + (a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
        d * Q.coeff 4 + e * Q.coeff 5 + Q.coeff 6) = 1 := by
    rcases h with h0 | h1
    · left; linarith
    · right; linarith
  have htot : a * Q.coeff 1 + b * Q.coeff 2 + c * Q.coeff 3 +
      d * Q.coeff 4 + e * Q.coeff 5 + Q.coeff 6 = 0 := by
    rcases hsum with h0 | h1 <;> linarith
  have hq6 : Q.coeff 6 = 0 := by linarith
  have h1 : a * Q.coeff 1 = 0 := by linarith
  have h2 : b * Q.coeff 2 = 0 := by linarith
  have h3 : c * Q.coeff 3 = 0 := by linarith
  have h4 : d * Q.coeff 4 = 0 := by linarith
  have h5 : e * Q.coeff 5 = 0 := by linarith
  exact ⟨hq6, h1, h2, h3, h4, h5⟩

/-- Normalized degree-six theorem in the binary-factor case: if the middle
coefficients of the sextic factor are already `0/1`, the cofactor is forced to
be `0/1` as well. -/
theorem binaryMonic_deg_six_of_binary
    (P Q : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 6)
    (hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  set a : ℝ := P.coeff 5
  set b : ℝ := P.coeff 4
  set c : ℝ := P.coeff 3
  set d : ℝ := P.coeff 2
  set e : ℝ := P.coeff 1
  have hPform : P = X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C 1 := by
    rw [eq_sextic_of_monic_natDegree_six P hP hPdeg, hP0]
  have hR' : ∀ i,
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 1 := by
    intro i
    have h := hR i
    rw [hPform] at h
    exact h
  exact sextic_binary_cofactor Q a b c d e
    (by simpa [a] using hP01 5) (by simpa [b] using hP01 4)
    (by simpa [c] using hP01 3) (by simpa [d] using hP01 2)
    (by simpa [e] using hP01 1) hQnn hQ0 hR'

/-- The low-end sextic exception `1 + s X + t X² + X⁶` with `0 < s,t < 1`
cannot occur, even before any monicity or high-end condition on the cofactor
is used.  The degree-six diagonal already kills `q₄, q₅`; the remaining two
possibilities for `q₃` contradict the fourth and third diagonals. -/
theorem no_sextic_exception_low
    (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ0 : Q.coeff 0 = 1) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i,
      ((X ^ 6 + C t * X ^ 2 + C s * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C t * X ^ 2 + C s * X + C 1) * Q).coeff i = 1) : False := by
  have hPform : (X ^ 6 + C t * X ^ 2 + C s * X + C 1 : Polynomial ℝ) =
      X ^ 6 + C (0 : ℝ) * X ^ 5 + C (0 : ℝ) * X ^ 4 +
        C (0 : ℝ) * X ^ 3 + C t * X ^ 2 + C s * X + C 1 := by
    simp
  have h1raw := hR 1
  have h2raw := hR 2
  have h3raw := hR 3
  have h4raw := hR 4
  have h5raw := hR 5
  have h6raw := hR 6
  have h1 : s + Q.coeff 1 = 0 ∨ s + Q.coeff 1 = 1 := by
    rw [hPform] at h1raw
    rw [coeff_sextic_one] at h1raw
    rw [hQ0] at h1raw
    simpa using h1raw
  have h2 : t + s * Q.coeff 1 + Q.coeff 2 = 0 ∨
      t + s * Q.coeff 1 + Q.coeff 2 = 1 := by
    rw [hPform] at h2raw
    rw [coeff_sextic_two] at h2raw
    rw [hQ0] at h2raw
    simpa using h2raw
  have h3 : s * Q.coeff 2 + t * Q.coeff 1 + Q.coeff 3 = 0 ∨
      s * Q.coeff 2 + t * Q.coeff 1 + Q.coeff 3 = 1 := by
    rw [hPform] at h3raw
    rw [coeff_sextic_three] at h3raw
    rw [hQ0] at h3raw
    simpa [add_comm, add_left_comm, add_assoc] using h3raw
  have h4 : t * Q.coeff 2 + s * Q.coeff 3 + Q.coeff 4 = 0 ∨
      t * Q.coeff 2 + s * Q.coeff 3 + Q.coeff 4 = 1 := by
    rw [hPform] at h4raw
    rw [coeff_sextic_four] at h4raw
    rw [hQ0] at h4raw
    simpa [add_comm, add_left_comm, add_assoc] using h4raw
  have h5 : t * Q.coeff 3 + s * Q.coeff 4 + Q.coeff 5 = 0 ∨
      t * Q.coeff 3 + s * Q.coeff 4 + Q.coeff 5 = 1 := by
    rw [hPform] at h5raw
    rw [coeff_sextic_five] at h5raw
    rw [hQ0] at h5raw
    simpa [add_comm, add_left_comm, add_assoc] using h5raw
  have h6 : 1 + t * Q.coeff 4 + s * Q.coeff 5 + Q.coeff 6 = 0 ∨
      1 + t * Q.coeff 4 + s * Q.coeff 5 + Q.coeff 6 = 1 := by
    rw [hPform] at h6raw
    rw [coeff_sextic_shift] at h6raw
    rw [hQ0] at h6raw
    simpa [add_comm, add_left_comm, add_assoc] using h6raw
  have hq4nn : 0 ≤ Q.coeff 4 := hQnn 4
  have hq5nn : 0 ≤ Q.coeff 5 := hQnn 5
  have hq6nn : 0 ≤ Q.coeff 6 := hQnn 6
  have htq4nn : 0 ≤ t * Q.coeff 4 := mul_nonneg ht0.le hq4nn
  have hsq5nn : 0 ≤ s * Q.coeff 5 := mul_nonneg hs0.le hq5nn
  have htot : t * Q.coeff 4 + s * Q.coeff 5 + Q.coeff 6 = 0 := by
    rcases h6 with h0 | h1 <;> linarith
  have htq4 : t * Q.coeff 4 = 0 := by linarith
  have hsq5 : s * Q.coeff 5 = 0 := by linarith
  have hq4 : Q.coeff 4 = 0 := (mul_eq_zero.mp htq4).resolve_left (ne_of_gt ht0)
  have hq5 : Q.coeff 5 = 0 := (mul_eq_zero.mp hsq5).resolve_left (ne_of_gt hs0)
  have hq1nn : 0 ≤ Q.coeff 1 := hQnn 1
  have hq1eq : Q.coeff 1 = 1 - s := by
    rcases h1 with h | h
    · exfalso; linarith
    · linarith
  have hq1pos : 0 < Q.coeff 1 := by linarith
  have hq1lt : Q.coeff 1 < 1 := by linarith
  have hq2eq : Q.coeff 2 = 1 - t - s * Q.coeff 1 := by
    rcases h2 with h | h
    · exfalso
      have hsq1nn : 0 ≤ s * Q.coeff 1 := mul_nonneg hs0.le hq1nn
      linarith [hQnn 2]
    · linarith
  have hq2nn : 0 ≤ Q.coeff 2 := hQnn 2
  have hq2lt1 : Q.coeff 2 < 1 := by
    have hsq1pos : 0 < s * Q.coeff 1 := mul_pos hs0 hq1pos
    linarith
  have h5' : t * Q.coeff 3 = 0 ∨ t * Q.coeff 3 = 1 := by
    simpa [hq4, hq5] using h5
  rcases h5' with htq3zero | htq3one
  · have hq3 : Q.coeff 3 = 0 :=
      (mul_eq_zero.mp htq3zero).resolve_left (ne_of_gt ht0)
    have h4' : t * Q.coeff 2 = 0 ∨ t * Q.coeff 2 = 1 := by
      simpa [hq4, hq3] using h4
    have hq2 : Q.coeff 2 = 0 := by
      rcases h4' with h0 | h1
      · exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt ht0)
      · have hgt : 1 < Q.coeff 2 := by nlinarith
        linarith
    have h3' : t * Q.coeff 1 = 0 ∨ t * Q.coeff 1 = 1 := by
      simpa [hq2, hq3] using h3
    have htq1pos : 0 < t * Q.coeff 1 := mul_pos ht0 hq1pos
    have htq1lt : t * Q.coeff 1 < 1 := by
      have := mul_lt_mul_of_pos_left hq1lt ht0
      linarith
    rcases h3' with h0 | h1 <;> linarith
  · have hq3gt : 1 < Q.coeff 3 := by
      have hmul : Q.coeff 3 * t = 1 := by linarith
      nlinarith [hQnn 3, ht0, ht1]
    have h3ge : 1 ≤ Q.coeff 3 := le_of_lt hq3gt
    have h3t : 0 < t * Q.coeff 1 := mul_pos ht0 hq1pos
    have hs2nn : 0 ≤ s * Q.coeff 2 := mul_nonneg hs0.le (hQnn 2)
    rcases h3 with h0 | h1 <;> linarith

/-- Reciprocal form of `no_low_sextic_exception`: the high-end sextic
exception `X⁶ + s X⁵ + t X⁴ + 1` is also impossible for a monic nonnegative
cofactor. -/
theorem no_sextic_exception_high
    (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (Q : Polynomial ℝ) (hQ : Q.Monic) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i,
      ((X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1) * Q).coeff i = 1) : False := by
  let P2 : Polynomial ℝ := X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1
  let Qr : Polynomial ℝ := Q.reverse
  have hP2rev : P2.reverse = X ^ 6 + C t * X ^ 2 + C s * X + C 1 := by
    dsimp [P2]
    ext n
    rw [Polynomial.coeff_reverse]
    have hdeg : (X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1 : Polynomial ℝ).natDegree = 6 := by
      compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 6
    · rw [Polynomial.revAt_le hn]
      interval_cases n <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_one]
    · have hgt : 6 < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 6 + C t * X ^ 2 + C s * X + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : (X ^ 6 + C t * X ^ 2 + C s * X + C 1 : Polynomial ℝ).natDegree = 6 := by
          compute_degree!
        omega
      rw [h1, h2]
  have hQr0 : Qr.coeff 0 = 1 := by
    dsimp [Qr]
    rw [Polynomial.coeff_zero_reverse]
    exact hQ.leadingCoeff
  have hQrnn : ∀ i, 0 ≤ Qr.coeff i := by
    intro i
    dsimp [Qr]
    rw [Polynomial.coeff_reverse]
    by_cases h : i ≤ Q.natDegree
    · rw [Polynomial.revAt_le h]
      exact hQnn _
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      exact hQnn _
  have hrevprod : (X ^ 6 + C t * X ^ 2 + C s * X + C 1) * Qr = (P2 * Q).reverse := by
    simp [Qr, hP2rev]
  apply no_sextic_exception_low s t hs0 hs1 ht0 ht1 Qr hQr0 hQrnn
  intro i
  rw [hrevprod, Polynomial.coeff_reverse]
  exact hR (Polynomial.revAt (P2 * Q).natDegree i)

/-- All five middle coefficients of a normalized monic sextic are at most one
as soon as the first five product coefficients are binary. -/
theorem sextic_middle_coeff_bounds
    (Q : Polynomial ℝ) (a b c d e : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i,
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
        C d * X ^ 2 + C e * X + C 1) * Q).coeff i = 1) :
    a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 := by
  have h1 := hR 1
  rw [coeff_sextic_one] at h1
  rw [hq0] at h1
  simp only [mul_one, one_mul] at h1
  have he1 : e ≤ 1 := by rcases h1 with h | h <;> linarith [hQnn 1]
  have h2 := hR 2
  rw [coeff_sextic_two] at h2
  rw [hq0] at h2
  simp only [mul_one, one_mul] at h2
  have hd1 : d ≤ 1 := by
    have heq1nn := mul_nonneg he (hQnn 1)
    rcases h2 with h | h <;> linarith [heq1nn, hQnn 2]
  have h3 := hR 3
  rw [coeff_sextic_three] at h3
  rw [hq0] at h3
  simp only [mul_one, one_mul] at h3
  have hc1 : c ≤ 1 := by
    have hdq1nn := mul_nonneg hd (hQnn 1)
    have heq2nn := mul_nonneg he (hQnn 2)
    rcases h3 with h | h <;> linarith [hdq1nn, heq2nn, hQnn 3]
  have h4 := hR 4
  rw [coeff_sextic_four] at h4
  rw [hq0] at h4
  simp only [mul_one, one_mul] at h4
  have hb1 : b ≤ 1 := by
    have hcq1nn := mul_nonneg hc (hQnn 1)
    have hdq2nn := mul_nonneg hd (hQnn 2)
    have heq3nn := mul_nonneg he (hQnn 3)
    rcases h4 with h | h <;> linarith [hcq1nn, hdq2nn, heq3nn, hQnn 4]
  have h5 := hR 5
  rw [coeff_sextic_five] at h5
  rw [hq0] at h5
  simp only [mul_one, one_mul] at h5
  have ha1 : a ≤ 1 := by
    have hbq1nn := mul_nonneg hb (hQnn 1)
    have hcq2nn := mul_nonneg hc (hQnn 2)
    have hdq3nn := mul_nonneg hd (hQnn 3)
    have heq4nn := mul_nonneg he (hQnn 4)
    rcases h5 with h | h <;> linarith [hbq1nn, hcq2nn, hdq3nn, heq4nn, hQnn 5]
  exact ⟨ha1, hb1, hc1, hd1, he1⟩

/-- Normalized degree-six theorem for the three classes that are currently
fully handled: binary sextics, the low-end shape `1 + sX + tX² + X⁶`, and its
reciprocal `X⁶ + sX⁵ + tX⁴ + 1`.  The last two classes are contradictory, so
this is a reduction theorem; arbitrary nonbinary sextics remain open here. -/
theorem binaryMonic_deg_six_handled_classes
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 6)
    (_hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hclass : (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∨
      (∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        P = X ^ 6 + C t * X ^ 2 + C s * X + C 1) ∨
      (∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        P = X ^ 6 + C s * X ^ 5 + C t * X ^ 4 + C 1)) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  rcases hclass with hP01 | hLow | hHigh
  · exact ⟨hP01, binaryMonic_deg_six_of_binary P Q hP hPdeg hP01 hQnn hP0 hQ0 hR⟩
  · rcases hLow with ⟨s, t, hs0, hs1, ht0, ht1, hPshape⟩
    exfalso
    apply no_sextic_exception_low s t hs0 hs1 ht0 ht1 Q hQ0 hQnn
    intro i
    have h := hR i
    rw [hPshape] at h
    exact h
  · rcases hHigh with ⟨s, t, hs0, hs1, ht0, ht1, hPshape⟩
    exfalso
    apply no_sextic_exception_high s t hs0 hs1 ht0 ht1 Q hQ hQnn
    intro i
    have h := hR i
    rw [hPshape] at h
    exact h

/-- A real number known to lie in the closed unit interval. -/
private def In01 (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

private lemma binary_of_add_binary {x c : ℝ} (hx : In01 x)
    (hc : c = 0 ∨ c = 1) (h : x + c = 0 ∨ x + c = 1) : x = 0 ∨ x = 1 := by
  rcases hc with rfl | rfl
  · simpa using h
  · rcases h with h0 | h1
    · exfalso; linarith [hx.1]
    · left; linarith

private lemma binary_of_add_mul_zero {x y : ℝ} (hx : In01 x) (hy : In01 y)
    (hsum : x + y = 0 ∨ x + y = 1) (hmul : x * y = 0) : x = 0 ∨ x = 1 := by
  by_contra h
  have hx0 : x ≠ 0 := fun h0 => h (Or.inl h0)
  have hx1 : x ≠ 1 := fun h1 => h (Or.inr h1)
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
  have hsum1 : x + y = 1 := by
    rcases hsum with h0 | h1
    · exfalso; linarith [hy.1]
    · exact h1
  have hypos : 0 < y := by linarith
  have hprodpos : 0 < x * y := mul_pos hxpos hypos
  linarith

private lemma mul_right_eq_zero_of_binary {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : In01 b) (h : a * b = 0 ∨ a * b = 1) : b = 0 := by
  rcases h with h0 | h1
  · exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt ha0)
  · exfalso
    have hbne : b ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at h1
      norm_num at h1
    have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hbne)
    have hlt : a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hbpos
    nlinarith [hlt, h1, hb.2]

private lemma mul_left_eq_zero_of_binary {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : In01 b) (h : b * a = 0 ∨ b * a = 1) : b = 0 := by
  apply mul_right_eq_zero_of_binary ha0 ha1 hb
  simpa [mul_comm] using h

private lemma not_binary_mul_of_pos_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : ¬ (a * b = 0 ∨ a * b = 1) := by
  rintro (h | h)
  · have hpos : 0 < a * b := mul_pos ha0 hb0
    linarith
  · have hlt : a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
    nlinarith

private lemma not_binary_sq_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ (t * (1 - t) = 0 ∨ t * (1 - t) = 1) := by
  have h1t : 0 < 1 - t := by linarith
  have hpos : 0 < t * (1 - t) := mul_pos ht0 h1t
  rintro (h | h)
  · linarith
  · have hlt : t * (1 - t) < 1 * (1 - t) :=
      mul_lt_mul_of_pos_right ht1 h1t
    linarith

private lemma not_binary_two_sub_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ (2 * t - t * t = 0 ∨ 2 * t - t * t = 1) := by
  have hsq : 0 < (1 - t) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hfac : 0 < t * (2 - t) := mul_pos ht0 (by linarith)
  rintro (h | h)
  · nlinarith
  · nlinarith

/--
End-diagonal classification for a normalized monic sextic, assuming the
coefficient of `X` is already binary.

`u1,...,u5` are the coefficients of `X, X^2, ..., X^5` of the sextic.
`q1,...,q5` are the first five coefficients of the cofactor, and
`w1,...,w5` are its last five coefficients (read from the top).
The hypotheses express the first six and last six diagonals being binary.
-/
private lemma sextic_end_of_first_binary
    (u1 u2 u3 u4 u5 q1 q2 q3 q4 q5 w1 w2 w3 w4 w5 : ℝ)
    (hu1 : In01 u1) (hu2 : In01 u2) (hu3 : In01 u3) (hu4 : In01 u4)
    (hu5 : In01 u5)
    (hq1 : In01 q1) (hq2 : In01 q2) (hq3 : In01 q3) (hq4 : In01 q4)
    (hq5 : In01 q5)
    (hw1 : In01 w1) (hw2 : In01 w2) (hw3 : In01 w3) (hw4 : In01 w4)
    (hw5 : In01 w5)
    (hL1 : u1 + q1 = 0 ∨ u1 + q1 = 1)
    (hL2 : u2 + u1 * q1 + q2 = 0 ∨ u2 + u1 * q1 + q2 = 1)
    (hL3 : u3 + u2 * q1 + u1 * q2 + q3 = 0 ∨
      u3 + u2 * q1 + u1 * q2 + q3 = 1)
    (hL4 : u4 + u3 * q1 + u2 * q2 + u1 * q3 + q4 = 0 ∨
      u4 + u3 * q1 + u2 * q2 + u1 * q3 + q4 = 1)
    (hL5 : u5 + u4 * q1 + u3 * q2 + u2 * q3 + u1 * q4 + q5 = 0 ∨
      u5 + u4 * q1 + u3 * q2 + u2 * q3 + u1 * q4 + q5 = 1)
    (hLz1 : u5 * q1 = 0) (hLz2 : u4 * q2 = 0) (hLz3 : u3 * q3 = 0)
    (hLz4 : u2 * q4 = 0) (hLz5 : u1 * q5 = 0)
    (hT1 : u5 + w1 = 0 ∨ u5 + w1 = 1)
    (hT2 : u4 + u5 * w1 + w2 = 0 ∨ u4 + u5 * w1 + w2 = 1)
    (hT3 : u3 + u4 * w1 + u5 * w2 + w3 = 0 ∨
      u3 + u4 * w1 + u5 * w2 + w3 = 1)
    (hT4 : u2 + u3 * w1 + u4 * w2 + u5 * w3 + w4 = 0 ∨
      u2 + u3 * w1 + u4 * w2 + u5 * w3 + w4 = 1)
    (hT5 : u1 + u2 * w1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 0 ∨
      u1 + u2 * w1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 1)
    (hTz1 : u5 * w5 = 0) (hTz2 : u4 * w4 = 0) (hTz3 : u3 * w3 = 0)
    (hTz4 : u2 * w2 = 0) (hTz5 : u1 * w1 = 0)
    (hfirst : u1 = 0 ∨ u1 = 1) :
    (u1 = 0 ∨ u1 = 1) ∧ (u2 = 0 ∨ u2 = 1) ∧ (u3 = 0 ∨ u3 = 1) ∧
      (u4 = 0 ∨ u4 = 1) ∧ (u5 = 0 ∨ u5 = 1) := by
  rcases hfirst with h1z | h1o
  · -- `u1 = 0`
    subst u1
    simp only [zero_add, zero_mul, mul_zero, add_zero] at hL1 hL2 hL3 hL4 hL5 hLz1 hLz2 hLz3 hLz4 hLz5 hT1 hT2 hT3 hT4 hT5 hTz1 hTz2 hTz3 hTz4 hTz5
    have hu2bin : u2 = 0 ∨ u2 = 1 := by
      by_contra h2
      have hu2ne0 : u2 ≠ 0 := fun h0 => h2 (Or.inl h0)
      have hu2ne1 : u2 ≠ 1 := fun h1 => h2 (Or.inr h1)
      have hu2pos : 0 < u2 := lt_of_le_of_ne hu2.1 (Ne.symm hu2ne0)
      have hu2lt : u2 < 1 := lt_of_le_of_ne hu2.2 hu2ne1
      have hL2one : u2 + q2 = 1 := by
        rcases hL2 with h0 | h1
        · exfalso; linarith [hq2.1]
        · exact h1
      have hq2eq : q2 = 1 - u2 := by linarith
      have hq2pos : 0 < q2 := by linarith
      have hu4z : u4 = 0 :=
        (mul_eq_zero.mp hLz2).resolve_right (ne_of_gt hq2pos)
      have hq4z : q4 = 0 :=
        (mul_eq_zero.mp hLz4).resolve_left (ne_of_gt hu2pos)
      rcases hL1 with hq1z | hq1o
      · have hL4' : u2 * q2 = 0 ∨ u2 * q2 = 1 := by
          simpa [hu4z, hq1z, hq4z] using hL4
        exact not_binary_sq_sub hu2pos hu2lt (by simpa [hq2eq] using hL4')
      · have hL4' : u3 + u2 * q2 = 0 ∨ u3 + u2 * q2 = 1 := by
          simpa [hu4z, hq1o, hq4z] using hL4
        have hprod : 0 < u2 * q2 := mul_pos hu2pos hq2pos
        have hL4one : u3 + u2 * q2 = 1 := by
          rcases hL4' with h0 | h1
          · exfalso; linarith [hu3.1]
          · exact h1
        have hu3eq : u3 = 1 - u2 * q2 := by linarith
        have hL3' : u3 + u2 + q3 = 0 ∨ u3 + u2 + q3 = 1 := by
          simpa [hq1o] using hL3
        have hL3one : u3 + u2 + q3 = 1 := by
          rcases hL3' with h0 | h1
          · exfalso; linarith [hu3.1, hq3.1]
          · exact h1
        have hq3neg : q3 < 0 := by
          rw [hu3eq, hq2eq] at hL3one
          have hsq : 0 < u2 ^ 2 := sq_pos_of_ne_zero (ne_of_gt hu2pos)
          nlinarith
        linarith [hq3.1]
    rcases hu2bin with hu2z | hu2o
    · -- `u2 = 0`
      have hq2bin : q2 = 0 ∨ q2 = 1 := by simpa [hu2z] using hL2
      have hu3bin : u3 = 0 ∨ u3 = 1 := by
        have hsum : u3 + q3 = 0 ∨ u3 + q3 = 1 := by simpa [hu2z] using hL3
        exact binary_of_add_mul_zero hu3 hq3 hsum hLz3
      rcases hL1 with hq1z | hq1o
      · -- `q1 = 0`
        rcases hq2bin with hq2z | hq2o
        · -- `q2 = 0`
          have hu45 : (u4 = 0 ∨ u4 = 1) ∧ (u5 = 0 ∨ u5 = 1) := by
            by_cases h5z : u5 = 0
            · have hu4bin : u4 = 0 ∨ u4 = 1 := by
                by_cases h4z : u4 = 0
                · exact Or.inl h4z
                · by_cases h4o : u4 = 1
                  · exact Or.inr h4o
                  · exfalso
                    have hu4pos : 0 < u4 := lt_of_le_of_ne hu4.1 (Ne.symm h4z)
                    have hu4lt : u4 < 1 := lt_of_le_of_ne hu4.2 h4o
                    have hw1bin : w1 = 0 ∨ w1 = 1 := by simpa [h5z] using hT1
                    have hT2' : u4 + w2 = 0 ∨ u4 + w2 = 1 := by
                      simpa [h5z] using hT2
                    have hT2one : u4 + w2 = 1 := by
                      rcases hT2' with h0 | h1
                      · exfalso; linarith [hw2.1]
                      · exact h1
                    have hw2eq : w2 = 1 - u4 := by linarith
                    have hw4z : w4 = 0 :=
                      (mul_eq_zero.mp hTz2).resolve_left (ne_of_gt hu4pos)
                    have hT4' : u3 * w1 + u4 * w2 + w4 = 0 ∨
                        u3 * w1 + u4 * w2 + w4 = 1 := by
                      simpa [hu2z, h5z] using hT4
                    rw [hw4z, hw2eq] at hT4'
                    have hApos : 0 < u4 * (1 - u4) :=
                      mul_pos hu4pos (by linarith)
                    rcases hu3bin with h3z | h3o <;>
                      rcases hw1bin with hw1z | hw1o
                    · have h' : u4 * (1 - u4) = 0 ∨ u4 * (1 - u4) = 1 := by
                        simpa [h3z, hw1z] using hT4'
                      exact not_binary_sq_sub hu4pos hu4lt h'
                    · have h' : u4 * (1 - u4) = 0 ∨ u4 * (1 - u4) = 1 := by
                        simpa [h3z, hw1o] using hT4'
                      exact not_binary_sq_sub hu4pos hu4lt h'
                    · have h' : u4 * (1 - u4) = 0 ∨ u4 * (1 - u4) = 1 := by
                        simpa [h3o, hw1z] using hT4'
                      exact not_binary_sq_sub hu4pos hu4lt h'
                    · exfalso
                      rw [h3o, hw1o] at hT4'
                      rcases hT4' with h0 | h1 <;> nlinarith [hApos]
              exact ⟨hu4bin, Or.inl h5z⟩
            · by_cases h5o : u5 = 1
              · have hu4bin : u4 = 0 ∨ u4 = 1 := by
                  by_cases h4z : u4 = 0
                  · exact Or.inl h4z
                  · by_cases h4o : u4 = 1
                    · exact Or.inr h4o
                    · exfalso
                      have hu4pos : 0 < u4 := lt_of_le_of_ne hu4.1 (Ne.symm h4z)
                      have hu4lt : u4 < 1 := lt_of_le_of_ne hu4.2 h4o
                      have hw1z : w1 = 0 := by
                        rcases hT1 with h0 | h1
                        · rw [h5o] at h0; linarith [hw1.1]
                        · rw [h5o] at h1; linarith
                      have hw5z : w5 = 0 := by
                        have : 1 * w5 = 0 := by simpa [h5o] using hTz1
                        simpa using this
                      have hT2' : u4 + w2 = 0 ∨ u4 + w2 = 1 := by
                        simpa [h5o, hw1z] using hT2
                      have hT2one : u4 + w2 = 1 := by
                        rcases hT2' with h0 | h1
                        · exfalso; linarith [hw2.1]
                        · exact h1
                      have hw2eq : w2 = 1 - u4 := by linarith
                      have hw2pos : 0 < w2 := by linarith
                      have hw4z : w4 = 0 :=
                        (mul_eq_zero.mp hTz2).resolve_left (ne_of_gt hu4pos)
                      rcases hu3bin with h3z | h3o
                      · have hT3' : w2 + w3 = 0 ∨ w2 + w3 = 1 := by
                          simpa [h3z, hw1z, h5o] using hT3
                        have hT3one : w2 + w3 = 1 := by
                          rcases hT3' with h0 | h1
                          · exfalso; linarith [hw2pos, hw3.1]
                          · exact h1
                        have hw3eq : w3 = u4 := by linarith
                        have hT4' : u4 * w2 + w3 = 0 ∨ u4 * w2 + w3 = 1 := by
                          simpa [hu2z, h3z, hw4z, h5o] using hT4
                        rw [hw2eq, hw3eq] at hT4'
                        have : u4 * (1 - u4) + u4 = 2 * u4 - u4 * u4 := by ring
                        rw [this] at hT4'
                        exact not_binary_two_sub_sq hu4pos hu4lt hT4'
                      · have hw3z : w3 = 0 := by
                          have : 1 * w3 = 0 := by simpa [h3o] using hTz3
                          simpa using this
                        have hT4' : u4 * w2 = 0 ∨ u4 * w2 = 1 := by
                          simpa [hu2z, h3o, hw1z, hw3z, hw4z, h5o] using hT4
                        rw [hw2eq] at hT4'
                        exact not_binary_sq_sub hu4pos hu4lt hT4'
                exact ⟨hu4bin, Or.inr h5o⟩
              · exfalso
                have hu5pos : 0 < u5 := lt_of_le_of_ne hu5.1 (Ne.symm h5z)
                have hu5lt : u5 < 1 := lt_of_le_of_ne hu5.2 h5o
                have hw1eq : w1 = 1 - u5 := by
                  rcases hT1 with h0 | h1
                  · exfalso; linarith [hw1.1]
                  · linarith
                have hw1pos : 0 < w1 := by linarith
                have hw1lt : w1 < 1 := by linarith
                have hw5z : w5 = 0 :=
                  (mul_eq_zero.mp hTz1).resolve_left (ne_of_gt hu5pos)
                have hApos : 0 < u5 * (1 - u5) :=
                  mul_pos hu5pos (by linarith)
                have hAlt : u5 * (1 - u5) < 1 := by
                  nlinarith [mul_pos hu5pos (by linarith : 0 < 1 - u5)]
                have hT2one : u4 + u5 * (1 - u5) + w2 = 1 := by
                  have h := hT2
                  rw [hw1eq] at h
                  rcases h with h0 | h1
                  · exfalso; linarith [hu4.1, hw2.1]
                  · exact h1
                by_cases h4z : u4 = 0
                · -- `u4 = 0`
                  rw [h4z] at hT2one
                  have hw2eq : w2 = 1 - u5 * (1 - u5) := by linarith
                  have hw2pos : 0 < w2 := by linarith
                  have hw2lt : w2 < 1 := by linarith
                  have hBpos : 0 < u5 * w2 := mul_pos hu5pos hw2pos
                  have hBlt : u5 * w2 < 1 := by
                    have := mul_lt_mul_of_pos_right hu5lt hw2pos
                    nlinarith
                  have hT3' : u3 + u5 * w2 + w3 = 0 ∨ u3 + u5 * w2 + w3 = 1 := by
                    simpa [hu2z, h4z, hw1eq, h5z] using hT3
                  rcases hu3bin with h3z | h3o
                  · rw [h3z, zero_add] at hT3'
                    have hT3one : u5 * w2 + w3 = 1 := by
                      rcases hT3' with h0 | h1
                      · exfalso; linarith [hBpos, hw3.1]
                      · exact h1
                    have hw3eq : w3 = 1 - u5 * w2 := by linarith
                    have h1Bpos : 0 < 1 - u5 * w2 := by linarith
                    have h1Blt : 1 - u5 * w2 < 1 := by linarith
                    have hT5' : u5 * w4 = 0 ∨ u5 * w4 = 1 := by
                      simpa [hu2z, h3z, h4z, hw5z] using hT5
                    have hw4z : w4 = 0 :=
                      mul_right_eq_zero_of_binary hu5pos hu5lt hw4 hT5'
                    have hT4' : u5 * w3 = 0 ∨ u5 * w3 = 1 := by
                      simpa [hu2z, h3z, h4z, hw4z] using hT4
                    rw [hw3eq] at hT4'
                    exact not_binary_mul_of_pos_lt_one hu5pos hu5lt h1Bpos h1Blt hT4'
                  · exfalso
                    rw [h3o] at hT3'
                    norm_num at hT3'
                    rcases hT3' with h0 | h1 <;> linarith [hBpos, hw3.1]
                · by_cases h4o : u4 = 1
                  · exfalso
                    rw [h4o] at hT2one
                    linarith [hApos, hw2.1]
                  · exfalso
                    have hu4pos : 0 < u4 := lt_of_le_of_ne hu4.1 (Ne.symm h4z)
                    have hu4lt : u4 < 1 := lt_of_le_of_ne hu4.2 h4o
                    have hT2one' : u4 + u5 * (1 - u5) + w2 = 1 := hT2one
                    have hw2lt : w2 < 1 := by linarith
                    have hw4z : w4 = 0 :=
                      (mul_eq_zero.mp hTz2).resolve_left (ne_of_gt hu4pos)
                    rcases eq_or_lt_of_le hw2.1 with hw2zero | hw2pos
                    · -- `w2 = 0`
                      have hw2z : w2 = 0 := hw2zero.symm
                      have hT5' : u3 * w2 + u4 * w3 + u5 * w4 + w5 = 0 ∨
                          u3 * w2 + u4 * w3 + u5 * w4 + w5 = 1 := by
                        simpa [hu2z] using hT5
                      rw [hw2z, hw4z, hw5z] at hT5'
                      have h' : u4 * w3 = 0 ∨ u4 * w3 = 1 := by
                        simpa using hT5'
                      have hw3z : w3 = 0 :=
                        mul_right_eq_zero_of_binary hu4pos hu4lt hw3 h'
                      have hT3' : u3 + u4 * w1 = 0 ∨ u3 + u4 * w1 = 1 := by
                        simpa [hw2z, hw3z, h5z] using hT3
                      have hprodpos : 0 < u4 * w1 := mul_pos hu4pos hw1pos
                      have hprodlt : u4 * w1 < 1 := by
                        have := mul_lt_mul_of_pos_right hu4lt hw1pos
                        nlinarith
                      rcases hu3bin with h3z | h3o
                      · rw [h3z, zero_add] at hT3'
                        exact not_binary_mul_of_pos_lt_one hu4pos hu4lt hw1pos hw1lt hT3'
                      · rw [h3o] at hT3'
                        rcases hT3' with h0 | h1 <;> linarith [hprodpos, hw3.1]
                    · -- `w2 > 0`
                      have hw2pos' : 0 < w2 := hw2pos
                      have hT5' : u3 * w2 + u4 * w3 + u5 * w4 + w5 = 0 ∨
                          u3 * w2 + u4 * w3 + u5 * w4 + w5 = 1 := by
                        simpa [hu2z] using hT5
                      rw [hw4z, hw5z] at hT5'
                      rcases hu3bin with h3z | h3o
                      · simp only [h3z, zero_mul, zero_add, mul_zero, add_zero] at hT5'
                        have hw3z : w3 = 0 :=
                          mul_right_eq_zero_of_binary hu4pos hu4lt hw3 hT5'
                        have hT4' : u4 * w2 = 0 ∨ u4 * w2 = 1 := by
                          simpa [hu2z, h3z, hw3z, hw4z] using hT4
                        exact not_binary_mul_of_pos_lt_one hu4pos hu4lt hw2pos' hw2lt hT4'
                      · have hw3z : w3 = 0 := by
                          have : 1 * w3 = 0 := by simpa [h3o] using hTz3
                          simpa using this
                        have hw2bin : w2 = 0 ∨ w2 = 1 := by
                          simpa [hu2z, h3o, hw3z, hw4z, hw5z] using hT5
                        rcases hw2bin with h0 | h1 <;> linarith [hw2pos', hw2lt]
          exact ⟨Or.inl rfl, Or.inl hu2z, hu3bin, hu45.1, hu45.2⟩
        · -- `q2 = 1`
          have hq2one : q2 = 1 := hq2o
          have hu4z : u4 = 0 := by
            have : u4 * 1 = 0 := by simpa [hq2one] using hLz2
            simpa using this
          have hu5bin : u5 = 0 ∨ u5 = 1 := by
            by_cases h5z : u5 = 0
            · exact Or.inl h5z
            · by_cases h5o : u5 = 1
              · exact Or.inr h5o
              · exfalso
                have hu5pos : 0 < u5 := lt_of_le_of_ne hu5.1 (Ne.symm h5z)
                have hu5lt : u5 < 1 := lt_of_le_of_ne hu5.2 h5o
                have hL5' : u5 + u3 + q5 = 0 ∨ u5 + u3 + q5 = 1 := by
                  simpa [hu2z, hu4z, hq1z, hq2one] using hL5
                have hL5one : u5 + u3 + q5 = 1 := by
                  rcases hL5' with h0 | h1
                  · exfalso; linarith [hu3.1, hq5.1]
                  · exact h1
                have hu3z : u3 = 0 := by
                  rcases hu3bin with h3z | h3o
                  · exact h3z
                  · exfalso; rw [h3o] at hL5one; linarith [hq5.1]
                have hq5eq : q5 = 1 - u5 := by rw [hu3z] at hL5one; linarith
                have hw1eq : w1 = 1 - u5 := by
                  rcases hT1 with h0 | h1
                  · exfalso; linarith [hw1.1]
                  · linarith
                have hw1pos : 0 < w1 := by linarith
                have hT2' : u5 * w1 + w2 = 0 ∨ u5 * w1 + w2 = 1 := by
                  simpa [hu4z] using hT2
                have hT2one : u5 * w1 + w2 = 1 := by
                  rcases hT2' with h0 | h1
                  · exfalso; have := mul_pos hu5pos hw1pos; linarith [hw2.1]
                  · exact h1
                have hw2eq : w2 = 1 - u5 + u5 ^ 2 := by
                  rw [hw1eq] at hT2one
                  nlinarith
                have hw2pos : 0 < w2 := by
                  rw [hw2eq]
                  nlinarith [sq_nonneg (u5 - 1 / 2)]
                have hw2lt : w2 < 1 := by
                  rw [hw2eq]
                  nlinarith [mul_pos hu5pos (by linarith : 0 < 1 - u5)]
                have hw5z : w5 = 0 :=
                  (mul_eq_zero.mp hTz1).resolve_left (ne_of_gt hu5pos)
                have hw4z : w4 = 0 := by
                  have hT5' : u5 * w4 + w5 = 0 ∨ u5 * w4 + w5 = 1 := by
                    simpa [hu2z, hu3z, hu4z] using hT5
                  have h' : u5 * w4 = 0 ∨ u5 * w4 = 1 := by
                    simpa [hw5z] using hT5'
                  exact mul_right_eq_zero_of_binary hu5pos hu5lt hw4 h'
                have hw3z : w3 = 0 := by
                  have hT4' : u5 * w3 + w4 = 0 ∨ u5 * w3 + w4 = 1 := by
                    simpa [hu2z, hu3z, hu4z] using hT4
                  have h' : u5 * w3 = 0 ∨ u5 * w3 = 1 := by
                    simpa [hw4z] using hT4'
                  exact mul_right_eq_zero_of_binary hu5pos hu5lt hw3 h'
                have hT3' : u5 * w2 + w3 = 0 ∨ u5 * w2 + w3 = 1 := by
                  simpa [hu3z, hu4z] using hT3
                rw [hw3z] at hT3'
                have hT3'' : u5 * w2 = 0 ∨ u5 * w2 = 1 := by simpa using hT3'
                exact not_binary_mul_of_pos_lt_one hu5pos hu5lt hw2pos hw2lt hT3''
          exact ⟨Or.inl rfl, Or.inl hu2z, hu3bin, Or.inl hu4z, hu5bin⟩
      · -- `q1 = 1`
        have hu5z : u5 = 0 := by simpa [hq1o] using hLz1
        have hu4bin : u4 = 0 ∨ u4 = 1 := by
          by_cases h4z : u4 = 0
          · exact Or.inl h4z
          · by_cases h4o : u4 = 1
            · exact Or.inr h4o
            · exfalso
              have hu4pos : 0 < u4 := lt_of_le_of_ne hu4.1 (Ne.symm h4z)
              have hu4lt : u4 < 1 := lt_of_le_of_ne hu4.2 h4o
              have hq2z : q2 = 0 :=
                (mul_eq_zero.mp hLz2).resolve_left (ne_of_gt hu4pos)
              rcases hu3bin with h3z | h3o
              · have hL4' : u4 + q4 = 0 ∨ u4 + q4 = 1 := by
                  simpa [hq1o, hu2z, hq2z, h3z] using hL4
                have hq4pos : 0 < q4 := by
                  rcases hL4' with h0 | h1
                  · linarith [hu4.1, hq4.1]
                  · linarith [hu4lt]
                have hT2' : u4 + w2 = 0 ∨ u4 + w2 = 1 := by
                  simpa [hu5z] using hT2
                rcases hT2' with h20 | h21
                · exfalso; linarith [hw2.1]
                · have hw2eq : w2 = 1 - u4 := by linarith
                  have hw4z : w4 = 0 :=
                    (mul_eq_zero.mp hTz2).resolve_left (ne_of_gt hu4pos)
                  have hT4' : u4 * w2 + w4 = 0 ∨ u4 * w2 + w4 = 1 := by
                    simpa [hu2z, h3z, hu5z] using hT4
                  rw [hw4z, hw2eq] at hT4'
                  have hT4'' : u4 * (1 - u4) = 0 ∨ u4 * (1 - u4) = 1 := by
                    simpa using hT4'
                  exact not_binary_sq_sub hu4pos hu4lt hT4''
              · exfalso
                have hL4' : u4 + 1 + q4 = 0 ∨ u4 + 1 + q4 = 1 := by
                  simpa [hq1o, hu2z, hq2z, h3o] using hL4
                rcases hL4' with h0 | h1 <;> linarith [hu4pos, hq4.1]
        exact ⟨Or.inl rfl, Or.inl hu2z, hu3bin, hu4bin, Or.inl hu5z⟩
    · -- `u2 = 1`
      have hq2z : q2 = 0 := by
        have h : 1 + q2 = 0 ∨ 1 + q2 = 1 := by simpa [hu2o] using hL2
        rcases h with h0 | h1
        · exfalso; linarith [hq2.1]
        · linarith
      have hq4z : q4 = 0 := by
        have : 1 * q4 = 0 := by simpa [hu2o] using hLz4
        simpa using this
      have hu3bin : u3 = 0 ∨ u3 = 1 := by
        rcases hL1 with hq1z | hq1o
        · have hsum : u3 + q3 = 0 ∨ u3 + q3 = 1 := by
            simpa [hu2o, hq2z, hq1z] using hL3
          exact binary_of_add_mul_zero hu3 hq3 hsum hLz3
        · have h : u3 + 1 + q3 = 0 ∨ u3 + 1 + q3 = 1 := by
            simpa [hu2o, hq1o] using hL3
          rcases h with h0 | h1
          · exfalso; linarith [hu3.1, hq3.1]
          · left; linarith [hu3.1, hq3.1]
      have hu4bin : u4 = 0 ∨ u4 = 1 := by
        have hL4' : u4 + u3 * q1 = 0 ∨ u4 + u3 * q1 = 1 := by
          simpa [hu2o, hq2z, hq4z] using hL4
        rcases hL1 with hq1z | hq1o
        · simpa [hq1z] using hL4'
        · have h' : u4 + u3 = 0 ∨ u4 + u3 = 1 := by simpa [hq1o] using hL4'
          rcases hu3bin with h3z | h3o
          · simpa [h3z] using h'
          · rcases h' with h0 | h1
            · exfalso; linarith [hu4.1]
            · left; linarith [hu4.1]
      have hu5bin : u5 = 0 ∨ u5 = 1 := by
        by_cases h5z : u5 = 0
        · exact Or.inl h5z
        · by_cases h5o : u5 = 1
          · exact Or.inr h5o
          · exfalso
            have hu5pos : 0 < u5 := lt_of_le_of_ne hu5.1 (Ne.symm h5z)
            have hu5lt : u5 < 1 := lt_of_le_of_ne hu5.2 h5o
            have hw1eq : w1 = 1 - u5 := by
              rcases hT1 with h0 | h1
              · exfalso; linarith [hw1.1]
              · linarith
            have hw2z : w2 = 0 := by
              have : 1 * w2 = 0 := by simpa [hu2o] using hTz4
              simpa using this
            have hT2' : u4 + u5 * w1 + w2 = 0 ∨ u4 + u5 * w1 + w2 = 1 := hT2
            rw [hw2z, hw1eq] at hT2'
            rcases hu4bin with h4z | h4o
            · rw [h4z] at hT2'
              exact not_binary_sq_sub hu5pos hu5lt (by simpa using hT2')
            · rw [h4o] at hT2'
              have hprod : 0 < u5 * (1 - u5) := mul_pos hu5pos (by linarith)
              rcases hT2' with h0 | h1 <;> linarith [hprod]
      exact ⟨Or.inl rfl, Or.inr hu2o, hu3bin, hu4bin, hu5bin⟩
  · -- `u1 = 1`
    subst u1
    simp only [one_mul, mul_one, add_zero, zero_add, mul_zero, zero_mul] at hL1 hL2 hL3 hL4 hL5 hLz1 hLz2 hLz3 hLz4 hLz5 hT1 hT2 hT3 hT4 hT5 hTz1 hTz2 hTz3 hTz4 hTz5
    have hq1z : q1 = 0 := by
      rcases hL1 with h0 | h1
      · linarith [hq1.1]
      · linarith
    have hq5z : q5 = 0 := by simpa using hLz5
    have hw1z : w1 = 0 := by simpa using hTz5
    simp only [hq1z, hq5z, hw1z, mul_zero, zero_mul, zero_add, add_zero] at hT1 hL2 hL3 hL4 hL5 hT2 hT3 hT4 hT5
    have hu5bin : u5 = 0 ∨ u5 = 1 := by
      rcases hT1 with h0 | h1
      · left; simpa [hw1z] using h0
      · right; simpa [hw1z] using h1
    have hu2bin : u2 = 0 ∨ u2 = 1 := by
      by_contra h2
      have hu2ne0 : u2 ≠ 0 := fun h0 => h2 (Or.inl h0)
      have hu2ne1 : u2 ≠ 1 := fun h1 => h2 (Or.inr h1)
      have hu2pos : 0 < u2 := lt_of_le_of_ne hu2.1 (Ne.symm hu2ne0)
      have hu2lt : u2 < 1 := lt_of_le_of_ne hu2.2 hu2ne1
      have hL2one : u2 + q2 = 1 := by
        rcases hL2 with h0 | h1
        · exfalso; linarith [hq2.1]
        · exact h1
      have hq2eq : q2 = 1 - u2 := by linarith
      have hq2pos : 0 < q2 := by linarith
      have hu4z : u4 = 0 :=
        (mul_eq_zero.mp hLz2).resolve_right (ne_of_gt hq2pos)
      have hq4z : q4 = 0 :=
        (mul_eq_zero.mp hLz4).resolve_left (ne_of_gt hu2pos)
      have hL3one : u3 + q2 + q3 = 1 := by
        rcases hL3 with h0 | h1
        · exfalso; linarith [hu3.1, hq3.1]
        · exact h1
      have hq3cases : q3 = 0 ∨ q3 = u2 := by
        rcases mul_eq_zero.mp hLz3 with h3z | h3qz
        · right; rw [h3z] at hL3one; linarith
        · left; exact h3qz
      have hL4' : u2 * q2 + q3 = 0 ∨ u2 * q2 + q3 = 1 := by
        simpa [hu4z, hq4z] using hL4
      rcases hq3cases with hq3z | hq3u
      · rw [hq3z] at hL4'
        exact not_binary_sq_sub hu2pos hu2lt (by simpa [hq2eq] using hL4')
      · rw [hq3u, hq2eq] at hL4'
        have h' : 2 * u2 - u2 * u2 = 0 ∨ 2 * u2 - u2 * u2 = 1 := by
          have hr : u2 * (1 - u2) + u2 = 2 * u2 - u2 * u2 := by ring
          rwa [hr] at hL4'
        exact not_binary_two_sub_sq hu2pos hu2lt h'
    rcases hu2bin with hu2z | hu2o
    · -- `u2 = 0`
      have hq2bin : q2 = 0 ∨ q2 = 1 := by simpa [hu2z] using hL2
      have hu3bin : u3 = 0 ∨ u3 = 1 := by
        by_cases h3z : u3 = 0
        · exact Or.inl h3z
        · by_cases h3o : u3 = 1
          · exact Or.inr h3o
          · exfalso
            have hu3pos : 0 < u3 := lt_of_le_of_ne hu3.1 (Ne.symm h3z)
            have hu3lt : u3 < 1 := lt_of_le_of_ne hu3.2 h3o
            have hq3z : q3 = 0 :=
              (mul_eq_zero.mp hLz3).resolve_left (ne_of_gt hu3pos)
            have hL3' : u3 + q2 = 0 ∨ u3 + q2 = 1 := by
              simpa [hu2z, hq3z] using hL3
            rcases hq2bin with hq2z | hq2o
            · rw [hq2z] at hL3'
              rcases hL3' with h0 | h1 <;> linarith [hu3pos, hu3lt]
            · rw [hq2o] at hL3'
              rcases hL3' with h0 | h1 <;> linarith [hu3pos, hu3lt]
      have hu4bin : u4 = 0 ∨ u4 = 1 := by
        by_cases h4z : u4 = 0
        · exact Or.inl h4z
        · by_cases h4o : u4 = 1
          · exact Or.inr h4o
          · exfalso
            have hu4pos : 0 < u4 := lt_of_le_of_ne hu4.1 (Ne.symm h4z)
            have hu4lt : u4 < 1 := lt_of_le_of_ne hu4.2 h4o
            have hT2' : u4 + w2 = 0 ∨ u4 + w2 = 1 := by
              simpa [hu2z, hw1z] using hT2
            have hT2one : u4 + w2 = 1 := by
              rcases hT2' with h0 | h1
              · exfalso; linarith [hw2.1]
              · exact h1
            have hw2eq : w2 = 1 - u4 := by linarith
            have hw2pos : 0 < w2 := by linarith
            have hT5' : 1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 0 ∨
                1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 1 := by
              simpa [hu2z] using hT5
            rcases hT5' with h0 | h1
            · exfalso
              linarith [mul_nonneg hu3.1 hw2pos.le, mul_nonneg hu4pos.le hw3.1,
                mul_nonneg hu5.1 hw4.1, hw5.1]
            · have hsumzero : u3 * w2 = 0 := by
                have hnn1 : 0 ≤ u3 * w2 := mul_nonneg hu3.1 hw2pos.le
                have hnn2 : 0 ≤ u4 * w3 := mul_nonneg hu4pos.le hw3.1
                have hnn3 : 0 ≤ u5 * w4 := mul_nonneg hu5.1 hw4.1
                have hnn4 : 0 ≤ w5 := hw5.1
                linarith
              have hu3z : u3 = 0 := (mul_eq_zero.mp hsumzero).resolve_right (ne_of_gt hw2pos)
              have hw3z : w3 = 0 := by
                have hzero : u4 * w3 = 0 := by
                  simp only [hu3z, zero_mul, add_zero] at h1
                  linarith [mul_nonneg hu4pos.le hw3.1, mul_nonneg hu5.1 hw4.1, hw5.1]
                exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hu4pos)
              have hw4z : w4 = 0 :=
                (mul_eq_zero.mp hTz2).resolve_left (ne_of_gt hu4pos)
              have hT4'' : u4 * (1 - u4) = 0 ∨ u4 * (1 - u4) = 1 := by
                simpa [hu2z, hw3z, hw4z, hw2eq] using hT4
              exact not_binary_sq_sub hu4pos hu4lt hT4''
      exact ⟨Or.inr rfl, Or.inl hu2z, hu3bin, hu4bin, hu5bin⟩
    · -- `u2 = 1`
      have hq2z : q2 = 0 := by
        have h : 1 + q2 = 0 ∨ 1 + q2 = 1 := by simpa [hu2o] using hL2
        rcases h with h0 | h1
        · exfalso; linarith [hq2.1]
        · linarith
      have hq4z : q4 = 0 := by
        have : 1 * q4 = 0 := by simpa [hu2o] using hLz4
        simpa using this
      have hu3bin : u3 = 0 ∨ u3 = 1 := by
        have hsum : u3 + q3 = 0 ∨ u3 + q3 = 1 := by
          simpa [hu2o, hq2z, hq1z] using hL3
        exact binary_of_add_mul_zero hu3 hq3 hsum hLz3
      have hq3bin : q3 = 0 ∨ q3 = 1 := by
        rcases hu3bin with h3z | h3o
        · simpa [h3z, hq2z] using hL3
        · left
          have : 1 * q3 = 0 := by simpa [h3o] using hLz3
          simpa using this
      have hu4bin : u4 = 0 ∨ u4 = 1 := by
        have hL4' : u4 + q3 = 0 ∨ u4 + q3 = 1 := by
          simpa [hu2o, hq2z, hq4z, hq1z] using hL4
        exact binary_of_add_binary hu4 hq3bin hL4'
      have hu5bin : u5 = 0 ∨ u5 = 1 := by
        have hL5' : u5 + q3 = 0 ∨ u5 + q3 = 1 := by
          simpa [hu2o, hq2z, hq4z, hq1z, hq5z] using hL5
        exact binary_of_add_binary hu5 hq3bin hL5'
      exact ⟨Or.inr rfl, Or.inr hu2o, hu3bin, hu4bin, hu5bin⟩

/-- Both end diagonals (low and high) force all five middle coefficients of a
normalized monic sextic to be binary. -/
private lemma sextic_end_diagonals
    (u1 u2 u3 u4 u5 q1 q2 q3 q4 q5 w1 w2 w3 w4 w5 : ℝ)
    (hu1 : In01 u1) (hu2 : In01 u2) (hu3 : In01 u3) (hu4 : In01 u4)
    (hu5 : In01 u5)
    (hq1 : In01 q1) (hq2 : In01 q2) (hq3 : In01 q3) (hq4 : In01 q4)
    (hq5 : In01 q5)
    (hw1 : In01 w1) (hw2 : In01 w2) (hw3 : In01 w3) (hw4 : In01 w4)
    (hw5 : In01 w5)
    (hL1 : u1 + q1 = 0 ∨ u1 + q1 = 1)
    (hL2 : u2 + u1 * q1 + q2 = 0 ∨ u2 + u1 * q1 + q2 = 1)
    (hL3 : u3 + u2 * q1 + u1 * q2 + q3 = 0 ∨
      u3 + u2 * q1 + u1 * q2 + q3 = 1)
    (hL4 : u4 + u3 * q1 + u2 * q2 + u1 * q3 + q4 = 0 ∨
      u4 + u3 * q1 + u2 * q2 + u1 * q3 + q4 = 1)
    (hL5 : u5 + u4 * q1 + u3 * q2 + u2 * q3 + u1 * q4 + q5 = 0 ∨
      u5 + u4 * q1 + u3 * q2 + u2 * q3 + u1 * q4 + q5 = 1)
    (hLz1 : u5 * q1 = 0) (hLz2 : u4 * q2 = 0) (hLz3 : u3 * q3 = 0)
    (hLz4 : u2 * q4 = 0) (hLz5 : u1 * q5 = 0)
    (hT1 : u5 + w1 = 0 ∨ u5 + w1 = 1)
    (hT2 : u4 + u5 * w1 + w2 = 0 ∨ u4 + u5 * w1 + w2 = 1)
    (hT3 : u3 + u4 * w1 + u5 * w2 + w3 = 0 ∨
      u3 + u4 * w1 + u5 * w2 + w3 = 1)
    (hT4 : u2 + u3 * w1 + u4 * w2 + u5 * w3 + w4 = 0 ∨
      u2 + u3 * w1 + u4 * w2 + u5 * w3 + w4 = 1)
    (hT5 : u1 + u2 * w1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 0 ∨
      u1 + u2 * w1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 1)
    (hTz1 : u5 * w5 = 0) (hTz2 : u4 * w4 = 0) (hTz3 : u3 * w3 = 0)
    (hTz4 : u2 * w2 = 0) (hTz5 : u1 * w1 = 0) :
    (u1 = 0 ∨ u1 = 1) ∧ (u2 = 0 ∨ u2 = 1) ∧ (u3 = 0 ∨ u3 = 1) ∧
      (u4 = 0 ∨ u4 = 1) ∧ (u5 = 0 ∨ u5 = 1) := by
  by_cases hfirst : u1 = 0 ∨ u1 = 1
  · exact sextic_end_of_first_binary u1 u2 u3 u4 u5 q1 q2 q3 q4 q5 w1 w2 w3 w4 w5
      hu1 hu2 hu3 hu4 hu5 hq1 hq2 hq3 hq4 hq5 hw1 hw2 hw3 hw4 hw5
      hL1 hL2 hL3 hL4 hL5 hLz1 hLz2 hLz3 hLz4 hLz5
      hT1 hT2 hT3 hT4 hT5 hTz1 hTz2 hTz3 hTz4 hTz5 hfirst
  · have hu1ne0 : u1 ≠ 0 := fun h0 => hfirst (Or.inl h0)
    have hu1ne1 : u1 ≠ 1 := fun h1 => hfirst (Or.inr h1)
    have hu1pos : 0 < u1 := lt_of_le_of_ne hu1.1 (Ne.symm hu1ne0)
    have hu1lt : u1 < 1 := lt_of_le_of_ne hu1.2 hu1ne1
    have hL1one : u1 + q1 = 1 := by
      rcases hL1 with h0 | h1
      · exfalso; linarith [hq1.1]
      · exact h1
    have hq1pos : 0 < q1 := by linarith
    have hu5z : u5 = 0 := (mul_eq_zero.mp hLz1).resolve_right (ne_of_gt hq1pos)
    have hres := sextic_end_of_first_binary u5 u4 u3 u2 u1 w1 w2 w3 w4 w5
      q1 q2 q3 q4 q5 hu5 hu4 hu3 hu2 hu1 hw1 hw2 hw3 hw4 hw5 hq1 hq2 hq3 hq4 hq5
      hT1 hT2 hT3 hT4 hT5 hTz5 hTz4 hTz3 hTz2 hTz1
      hL1 hL2 hL3 hL4 hL5 hLz5 hLz4 hLz3 hLz2 hLz1 (Or.inl hu5z)
    rcases hres with ⟨hv1, hv2, hv3, hv4, hv5⟩
    exact ⟨hv5, hv4, hv3, hv2, hv1⟩

/-- Full normalized degree-six theorem for an arbitrary monic cofactor:
if a monic sextic `P` with nonnegative coefficients, constant term `1`,
and a monic cofactor `Q` with nonnegative coefficients and constant term `1`
have binary product, then both are binary. -/
theorem binaryMonic_deg_six_normalized
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 6)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set u1 : ℝ := P.coeff 1 with hu1_def
  set u2 : ℝ := P.coeff 2 with hu2_def
  set u3 : ℝ := P.coeff 3 with hu3_def
  set u4 : ℝ := P.coeff 4 with hu4_def
  set u5 : ℝ := P.coeff 5 with hu5_def
  set q1 : ℝ := Q.coeff 1 with hq1_def
  set q2 : ℝ := Q.coeff 2 with hq2_def
  set q3 : ℝ := Q.coeff 3 with hq3_def
  set q4 : ℝ := Q.coeff 4 with hq4_def
  set q5 : ℝ := Q.coeff 5 with hq5_def
  set w1 : ℝ := Q.reverse.coeff 1 with hw1_def
  set w2 : ℝ := Q.reverse.coeff 2 with hw2_def
  set w3 : ℝ := Q.reverse.coeff 3 with hw3_def
  set w4 : ℝ := Q.reverse.coeff 4 with hw4_def
  set w5 : ℝ := Q.reverse.coeff 5 with hw5_def
  have hPform : P = X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 + C u3 * X ^ 3 +
      C u2 * X ^ 2 + C u1 * X + C 1 := by
    rw [eq_sextic_of_monic_natDegree_six P hP hPdeg, hP0]
  -- bounds on the middle coefficients of `P`
  have hbounds := sextic_middle_coeff_bounds Q u5 u4 u3 u2 u1
    (by simpa [u5] using hPnn 5) (by simpa [u4] using hPnn 4)
    (by simpa [u3] using hPnn 3) (by simpa [u2] using hPnn 2)
    (by simpa [u1] using hPnn 1) hQnn hQ0 (by
      intro i
      have h := hR i
      rw [hPform] at h
      exact h)
  have hu1I : In01 u1 := ⟨by simpa [u1] using hPnn 1, by simpa [u1] using hbounds.2.2.2.2⟩
  have hu2I : In01 u2 := ⟨by simpa [u2] using hPnn 2, by simpa [u2] using hbounds.2.2.2.1⟩
  have hu3I : In01 u3 := ⟨by simpa [u3] using hPnn 3, by simpa [u3] using hbounds.2.2.1⟩
  have hu4I : In01 u4 := ⟨by simpa [u4] using hPnn 4, by simpa [u4] using hbounds.2.1⟩
  have hu5I : In01 u5 := ⟨by simpa [u5] using hPnn 5, by simpa [u5] using hbounds.1⟩
  -- low-end diagonals
  have hL1 : u1 + q1 = 0 ∨ u1 + q1 = 1 := by
    have h := hR 1
    rw [hPform, coeff_sextic_one Q u5 u4 u3 u2 u1 1] at h
    simpa [q1, hQ0] using h
  have hL2 : u2 + u1 * q1 + q2 = 0 ∨ u2 + u1 * q1 + q2 = 1 := by
    have h := hR 2
    rw [hPform, coeff_sextic_two Q u5 u4 u3 u2 u1 1] at h
    simpa [q1, q2, hQ0] using h
  have hL3 : u3 + u2 * q1 + u1 * q2 + q3 = 0 ∨
      u3 + u2 * q1 + u1 * q2 + q3 = 1 := by
    have h := hR 3
    rw [hPform, coeff_sextic_three Q u5 u4 u3 u2 u1 1] at h
    simpa [q1, q2, q3, hQ0] using h
  have hL4 : u4 + u3 * q1 + u2 * q2 + u1 * q3 + q4 = 0 ∨
      u4 + u3 * q1 + u2 * q2 + u1 * q3 + q4 = 1 := by
    have h := hR 4
    rw [hPform, coeff_sextic_four Q u5 u4 u3 u2 u1 1] at h
    simpa [q1, q2, q3, q4, hQ0] using h
  have hL5 : u5 + u4 * q1 + u3 * q2 + u2 * q3 + u1 * q4 + q5 = 0 ∨
      u5 + u4 * q1 + u3 * q2 + u2 * q3 + u1 * q4 + q5 = 1 := by
    have h := hR 5
    rw [hPform, coeff_sextic_five Q u5 u4 u3 u2 u1 1] at h
    simpa [q1, q2, q3, q4, q5, hQ0] using h
  have h6 : 1 + (u5 * q1 + u4 * q2 + u3 * q3 + u2 * q4 + u1 * q5) +
      Q.coeff 6 = 0 ∨
      1 + (u5 * q1 + u4 * q2 + u3 * q3 + u2 * q4 + u1 * q5) +
        Q.coeff 6 = 1 := by
    have h := hR 6
    rw [hPform, coeff_sextic_shift Q u5 u4 u3 u2 u1 1 0] at h
    rw [hQ0] at h
    simp only [one_mul] at h
    simpa [q1, q2, q3, q4, q5, add_assoc] using h
  have hq6nn : 0 ≤ Q.coeff 6 := hQnn 6
  have hLz1 : u5 * q1 = 0 := by
    have hnn1 : 0 ≤ u5 * q1 := mul_nonneg hu5I.1 (by simpa [q1] using hQnn 1)
    have hnn2 : 0 ≤ u4 * q2 := mul_nonneg hu4I.1 (by simpa [q2] using hQnn 2)
    have hnn3 : 0 ≤ u3 * q3 := mul_nonneg hu3I.1 (by simpa [q3] using hQnn 3)
    have hnn4 : 0 ≤ u2 * q4 := mul_nonneg hu2I.1 (by simpa [q4] using hQnn 4)
    have hnn5 : 0 ≤ u1 * q5 := mul_nonneg hu1I.1 (by simpa [q5] using hQnn 5)
    rcases h6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hLz2 : u4 * q2 = 0 := by
    have hnn1 : 0 ≤ u5 * q1 := mul_nonneg hu5I.1 (by simpa [q1] using hQnn 1)
    have hnn2 : 0 ≤ u4 * q2 := mul_nonneg hu4I.1 (by simpa [q2] using hQnn 2)
    have hnn3 : 0 ≤ u3 * q3 := mul_nonneg hu3I.1 (by simpa [q3] using hQnn 3)
    have hnn4 : 0 ≤ u2 * q4 := mul_nonneg hu2I.1 (by simpa [q4] using hQnn 4)
    have hnn5 : 0 ≤ u1 * q5 := mul_nonneg hu1I.1 (by simpa [q5] using hQnn 5)
    rcases h6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hLz3 : u3 * q3 = 0 := by
    have hnn1 : 0 ≤ u5 * q1 := mul_nonneg hu5I.1 (by simpa [q1] using hQnn 1)
    have hnn2 : 0 ≤ u4 * q2 := mul_nonneg hu4I.1 (by simpa [q2] using hQnn 2)
    have hnn3 : 0 ≤ u3 * q3 := mul_nonneg hu3I.1 (by simpa [q3] using hQnn 3)
    have hnn4 : 0 ≤ u2 * q4 := mul_nonneg hu2I.1 (by simpa [q4] using hQnn 4)
    have hnn5 : 0 ≤ u1 * q5 := mul_nonneg hu1I.1 (by simpa [q5] using hQnn 5)
    rcases h6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hLz4 : u2 * q4 = 0 := by
    have hnn1 : 0 ≤ u5 * q1 := mul_nonneg hu5I.1 (by simpa [q1] using hQnn 1)
    have hnn2 : 0 ≤ u4 * q2 := mul_nonneg hu4I.1 (by simpa [q2] using hQnn 2)
    have hnn3 : 0 ≤ u3 * q3 := mul_nonneg hu3I.1 (by simpa [q3] using hQnn 3)
    have hnn4 : 0 ≤ u2 * q4 := mul_nonneg hu2I.1 (by simpa [q4] using hQnn 4)
    have hnn5 : 0 ≤ u1 * q5 := mul_nonneg hu1I.1 (by simpa [q5] using hQnn 5)
    rcases h6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hLz5 : u1 * q5 = 0 := by
    have hnn1 : 0 ≤ u5 * q1 := mul_nonneg hu5I.1 (by simpa [q1] using hQnn 1)
    have hnn2 : 0 ≤ u4 * q2 := mul_nonneg hu4I.1 (by simpa [q2] using hQnn 2)
    have hnn3 : 0 ≤ u3 * q3 := mul_nonneg hu3I.1 (by simpa [q3] using hQnn 3)
    have hnn4 : 0 ≤ u2 * q4 := mul_nonneg hu2I.1 (by simpa [q4] using hQnn 4)
    have hnn5 : 0 ≤ u1 * q5 := mul_nonneg hu1I.1 (by simpa [q5] using hQnn 5)
    rcases h6 with h0 | h1
    · exfalso; linarith
    · linarith
  -- bounds on the reverse coefficients of `Q`
  have hw1nn : 0 ≤ w1 := by
    rw [show w1 = Q.reverse.coeff 1 from hw1_def.symm, Polynomial.coeff_reverse]
    by_cases hm : 1 ≤ Q.natDegree
    · rw [Polynomial.revAt_le hm]; exact hQnn (Q.natDegree - 1)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; exact hQnn 1
  have hw2nn : 0 ≤ w2 := by
    rw [show w2 = Q.reverse.coeff 2 from hw2_def.symm, Polynomial.coeff_reverse]
    by_cases hm : 2 ≤ Q.natDegree
    · rw [Polynomial.revAt_le hm]; exact hQnn (Q.natDegree - 2)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; exact hQnn 2
  have hw3nn : 0 ≤ w3 := by
    rw [show w3 = Q.reverse.coeff 3 from hw3_def.symm, Polynomial.coeff_reverse]
    by_cases hm : 3 ≤ Q.natDegree
    · rw [Polynomial.revAt_le hm]; exact hQnn (Q.natDegree - 3)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; exact hQnn 3
  have hw4nn : 0 ≤ w4 := by
    rw [show w4 = Q.reverse.coeff 4 from hw4_def.symm, Polynomial.coeff_reverse]
    by_cases hm : 4 ≤ Q.natDegree
    · rw [Polynomial.revAt_le hm]; exact hQnn (Q.natDegree - 4)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; exact hQnn 4
  have hw5nn : 0 ≤ w5 := by
    rw [show w5 = Q.reverse.coeff 5 from hw5_def.symm, Polynomial.coeff_reverse]
    by_cases hm : 5 ≤ Q.natDegree
    · rw [Polynomial.revAt_le hm]; exact hQnn (Q.natDegree - 5)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; exact hQnn 5
  have hw6nn : 0 ≤ Q.reverse.coeff 6 := by
    rw [Polynomial.coeff_reverse]
    by_cases hm : 6 ≤ Q.natDegree
    · rw [Polynomial.revAt_le hm]; exact hQnn (Q.natDegree - 6)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; exact hQnn 6
  -- the reversed factor has the opposite middle coefficients
  have hPrevform : P.reverse = X ^ 6 + C u1 * X ^ 5 + C u2 * X ^ 4 + C u3 * X ^ 3 +
      C u4 * X ^ 2 + C u5 * X + C 1 := by
    ext n
    rw [Polynomial.coeff_reverse, hPdeg]
    by_cases hn : n ≤ 6
    · rw [Polynomial.revAt_le hn]
      interval_cases n <;> simp [hPform, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · have hgt : 6 < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt]
      have h1 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (X ^ 6 + C u1 * X ^ 5 + C u2 * X ^ 4 + C u3 * X ^ 3 +
          C u4 * X ^ 2 + C u5 * X + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        compute_degree!
      rw [h1, h2]
  have hrevprod : P.reverse * Q.reverse = (P * Q).reverse := by
    rw [Polynomial.reverse_mul_of_domain]
  have hRrev : ∀ i, (P.reverse * Q.reverse).coeff i = 0 ∨
      (P.reverse * Q.reverse).coeff i = 1 := by
    intro i
    rw [hrevprod, Polynomial.coeff_reverse]
    exact hR _
  have hQrev0 : Q.reverse.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_reverse]
    exact hQ.leadingCoeff
  have hT1 : u5 + w1 = 0 ∨ u5 + w1 = 1 := by
    have h := hRrev 1
    rw [hPrevform, coeff_sextic_one Q.reverse u1 u2 u3 u4 u5 1] at h
    simpa [w1, hQrev0] using h
  have hT2 : u4 + u5 * w1 + w2 = 0 ∨ u4 + u5 * w1 + w2 = 1 := by
    have h := hRrev 2
    rw [hPrevform, coeff_sextic_two Q.reverse u1 u2 u3 u4 u5 1] at h
    simpa [w1, w2, hQrev0] using h
  have hT3 : u3 + u4 * w1 + u5 * w2 + w3 = 0 ∨
      u3 + u4 * w1 + u5 * w2 + w3 = 1 := by
    have h := hRrev 3
    rw [hPrevform, coeff_sextic_three Q.reverse u1 u2 u3 u4 u5 1] at h
    simpa [w1, w2, w3, hQrev0] using h
  have hT4 : u2 + u3 * w1 + u4 * w2 + u5 * w3 + w4 = 0 ∨
      u2 + u3 * w1 + u4 * w2 + u5 * w3 + w4 = 1 := by
    have h := hRrev 4
    rw [hPrevform, coeff_sextic_four Q.reverse u1 u2 u3 u4 u5 1] at h
    simpa [w1, w2, w3, w4, hQrev0] using h
  have hT5 : u1 + u2 * w1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 0 ∨
      u1 + u2 * w1 + u3 * w2 + u4 * w3 + u5 * w4 + w5 = 1 := by
    have h := hRrev 5
    rw [hPrevform, coeff_sextic_five Q.reverse u1 u2 u3 u4 u5 1] at h
    simpa [w1, w2, w3, w4, w5, hQrev0] using h
  have hT6 : 1 + (u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5) +
      Q.reverse.coeff 6 = 0 ∨
      1 + (u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5) +
        Q.reverse.coeff 6 = 1 := by
    have h := hRrev 6
    rw [hPrevform, coeff_sextic_shift Q.reverse u1 u2 u3 u4 u5 1 0] at h
    rw [hQrev0] at h
    simp only [one_mul] at h
    simpa [w1, w2, w3, w4, w5, add_assoc] using h
  have hTz1 : u5 * w5 = 0 := by
    have hnn1 : 0 ≤ u1 * w1 := mul_nonneg hu1I.1 hw1nn
    have hnn2 : 0 ≤ u2 * w2 := mul_nonneg hu2I.1 hw2nn
    have hnn3 : 0 ≤ u3 * w3 := mul_nonneg hu3I.1 hw3nn
    have hnn4 : 0 ≤ u4 * w4 := mul_nonneg hu4I.1 hw4nn
    have hnn5 : 0 ≤ u5 * w5 := mul_nonneg hu5I.1 hw5nn
    rcases hT6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hTz2 : u4 * w4 = 0 := by
    have hnn1 : 0 ≤ u1 * w1 := mul_nonneg hu1I.1 hw1nn
    have hnn2 : 0 ≤ u2 * w2 := mul_nonneg hu2I.1 hw2nn
    have hnn3 : 0 ≤ u3 * w3 := mul_nonneg hu3I.1 hw3nn
    have hnn4 : 0 ≤ u4 * w4 := mul_nonneg hu4I.1 hw4nn
    have hnn5 : 0 ≤ u5 * w5 := mul_nonneg hu5I.1 hw5nn
    rcases hT6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hTz3 : u3 * w3 = 0 := by
    have hnn1 : 0 ≤ u1 * w1 := mul_nonneg hu1I.1 hw1nn
    have hnn2 : 0 ≤ u2 * w2 := mul_nonneg hu2I.1 hw2nn
    have hnn3 : 0 ≤ u3 * w3 := mul_nonneg hu3I.1 hw3nn
    have hnn4 : 0 ≤ u4 * w4 := mul_nonneg hu4I.1 hw4nn
    have hnn5 : 0 ≤ u5 * w5 := mul_nonneg hu5I.1 hw5nn
    rcases hT6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hTz4 : u2 * w2 = 0 := by
    have hnn1 : 0 ≤ u1 * w1 := mul_nonneg hu1I.1 hw1nn
    have hnn2 : 0 ≤ u2 * w2 := mul_nonneg hu2I.1 hw2nn
    have hnn3 : 0 ≤ u3 * w3 := mul_nonneg hu3I.1 hw3nn
    have hnn4 : 0 ≤ u4 * w4 := mul_nonneg hu4I.1 hw4nn
    have hnn5 : 0 ≤ u5 * w5 := mul_nonneg hu5I.1 hw5nn
    rcases hT6 with h0 | h1
    · exfalso; linarith
    · linarith
  have hTz5 : u1 * w1 = 0 := by
    have hnn1 : 0 ≤ u1 * w1 := mul_nonneg hu1I.1 hw1nn
    have hnn2 : 0 ≤ u2 * w2 := mul_nonneg hu2I.1 hw2nn
    have hnn3 : 0 ≤ u3 * w3 := mul_nonneg hu3I.1 hw3nn
    have hnn4 : 0 ≤ u4 * w4 := mul_nonneg hu4I.1 hw4nn
    have hnn5 : 0 ≤ u5 * w5 := mul_nonneg hu5I.1 hw5nn
    rcases hT6 with h0 | h1
    · exfalso; linarith
    · linarith
  -- `In01` bounds for the low and high coefficients of `Q`
  have hq1I : In01 q1 := by
    have hnn : 0 ≤ q1 := by simpa [q1] using hQnn 1
    have hle : q1 ≤ 1 := by rcases hL1 with h0 | h1 <;> linarith [hu1I.1, hnn]
    exact ⟨hnn, hle⟩
  have hq2I : In01 q2 := by
    have hnn : 0 ≤ q2 := by simpa [q2] using hQnn 2
    have hle : q2 ≤ 1 := by
      rcases hL2 with h0 | h1 <;>
        linarith [hu2I.1, mul_nonneg hu1I.1 hq1I.1, hnn]
    exact ⟨hnn, hle⟩
  have hq3I : In01 q3 := by
    have hnn : 0 ≤ q3 := by simpa [q3] using hQnn 3
    have hle : q3 ≤ 1 := by
      rcases hL3 with h0 | h1 <;>
        linarith [hu3I.1, mul_nonneg hu2I.1 hq1I.1,
          mul_nonneg hu1I.1 hq2I.1, hnn]
    exact ⟨hnn, hle⟩
  have hq4I : In01 q4 := by
    have hnn : 0 ≤ q4 := by simpa [q4] using hQnn 4
    have hle : q4 ≤ 1 := by
      rcases hL4 with h0 | h1 <;>
        linarith [hu4I.1, mul_nonneg hu3I.1 hq1I.1,
          mul_nonneg hu2I.1 hq2I.1, mul_nonneg hu1I.1 hq3I.1, hnn]
    exact ⟨hnn, hle⟩
  have hq5I : In01 q5 := by
    have hnn : 0 ≤ q5 := by simpa [q5] using hQnn 5
    have hle : q5 ≤ 1 := by
      rcases hL5 with h0 | h1 <;>
        linarith [hu5I.1, mul_nonneg hu4I.1 hq1I.1,
          mul_nonneg hu3I.1 hq2I.1, mul_nonneg hu2I.1 hq3I.1,
          mul_nonneg hu1I.1 hq4I.1, hnn]
    exact ⟨hnn, hle⟩
  have hw1I : In01 w1 := by
    have hle : w1 ≤ 1 := by rcases hT1 with h0 | h1 <;> linarith [hu5I.1, hw1nn]
    exact ⟨hw1nn, hle⟩
  have hw2I : In01 w2 := by
    have hle : w2 ≤ 1 := by
      rcases hT2 with h0 | h1 <;>
        linarith [hu4I.1, mul_nonneg hu5I.1 hw1I.1, hw2nn]
    exact ⟨hw2nn, hle⟩
  have hw3I : In01 w3 := by
    have hle : w3 ≤ 1 := by
      rcases hT3 with h0 | h1 <;>
        linarith [hu3I.1, mul_nonneg hu4I.1 hw1I.1,
          mul_nonneg hu5I.1 hw2I.1, hw3nn]
    exact ⟨hw3nn, hle⟩
  have hw4I : In01 w4 := by
    have hle : w4 ≤ 1 := by
      rcases hT4 with h0 | h1 <;>
        linarith [hu2I.1, mul_nonneg hu3I.1 hw1I.1,
          mul_nonneg hu4I.1 hw2I.1, mul_nonneg hu5I.1 hw3I.1, hw4nn]
    exact ⟨hw4nn, hle⟩
  have hw5I : In01 w5 := by
    have hle : w5 ≤ 1 := by
      rcases hT5 with h0 | h1 <;>
        linarith [hu1I.1, mul_nonneg hu2I.1 hw1I.1,
          mul_nonneg hu3I.1 hw2I.1, mul_nonneg hu4I.1 hw3I.1,
          mul_nonneg hu5I.1 hw4I.1, hw5nn]
    exact ⟨hw5nn, hle⟩
  have hend := sextic_end_diagonals u1 u2 u3 u4 u5 q1 q2 q3 q4 q5 w1 w2 w3 w4 w5
    hu1I hu2I hu3I hu4I hu5I hq1I hq2I hq3I hq4I hq5I hw1I hw2I hw3I hw4I hw5I
    hL1 hL2 hL3 hL4 hL5 hLz1 hLz2 hLz3 hLz4 hLz5
    hT1 hT2 hT3 hT4 hT5 hTz1 hTz2 hTz3 hTz4 hTz5
  rcases hend with ⟨hu1bin, hu2bin, hu3bin, hu4bin, hu5bin⟩
  have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
    intro i
    match i with
    | 0 => right; exact hP0
    | 1 => simpa [u1] using hu1bin
    | 2 => simpa [u2] using hu2bin
    | 3 => simpa [u3] using hu3bin
    | 4 => simpa [u4] using hu4bin
    | 5 => simpa [u5] using hu5bin
    | 6 =>
        right
        rw [← hPdeg]
        exact hP.coeff_natDegree
    | (k + 7) =>
        left
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' : ∀ i,
      ((X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 + C u3 * X ^ 3 +
        C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 + C u3 * X ^ 3 +
        C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff i = 1 := by
    intro i
    have h := hR i
    rw [hPform] at h
    exact h
  exact ⟨hP01, sextic_binary_cofactor Q u5 u4 u3 u2 u1 hu5bin hu4bin hu3bin hu2bin hu1bin
    hQnn hQ0 hR'⟩

/-- Degree-six theorem with positive constant terms (no normalization assumed). -/
theorem binaryMonic_deg_six_pos
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 6)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0pos : 0 < P.coeff 0) (hQ0pos : 0 < Q.coeff 0)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set u1 : ℝ := P.coeff 1 with hu1_def
  set u2 : ℝ := P.coeff 2 with hu2_def
  set u3 : ℝ := P.coeff 3 with hu3_def
  set u4 : ℝ := P.coeff 4 with hu4_def
  set u5 : ℝ := P.coeff 5 with hu5_def
  set d : ℝ := P.coeff 0 with hd_def
  set e : ℝ := Q.coeff 0 with he_def
  have hu1nn : 0 ≤ u1 := by simpa [u1] using hPnn 1
  have hu2nn : 0 ≤ u2 := by simpa [u2] using hPnn 2
  have hu3nn : 0 ≤ u3 := by simpa [u3] using hPnn 3
  have hu4nn : 0 ≤ u4 := by simpa [u4] using hPnn 4
  have hu5nn : 0 ≤ u5 := by simpa [u5] using hPnn 5
  have hdpos : 0 < d := by simpa [d] using hP0pos
  have hepos : 0 < e := by simpa [e] using hQ0pos
  have hdenn : 0 ≤ d := hdpos.le
  have heenn : 0 ≤ e := hepos.le
  have hPform : P = X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 + C u3 * X ^ 3 +
      C u2 * X ^ 2 + C u1 * X + C d := by
    simpa [u1, u2, u3, u4, u5, d] using
      eq_sextic_of_monic_natDegree_six P hP hPdeg
  have hR0 : d * e = 0 ∨ d * e = 1 := by
    have h := hR 0
    rw [hPform] at h
    simpa [d, e] using h
  have hde : d * e = 1 := by
    rcases hR0 with h0 | h1
    · exfalso; have := mul_pos hdpos hepos; linarith
    · exact h1
  -- `e ≤ 1` from the degree-six diagonal
  have he_le : e ≤ 1 := by
    have h := hR 6
    rw [hPform, coeff_sextic_shift Q u5 u4 u3 u2 u1 d 0] at h
    simp only [zero_add] at h
    have h1 : 0 ≤ u5 * Q.coeff 1 := mul_nonneg hu5nn (hQnn 1)
    have h2 : 0 ≤ u4 * Q.coeff 2 := mul_nonneg hu4nn (hQnn 2)
    have h3 : 0 ≤ u3 * Q.coeff 3 := mul_nonneg hu3nn (hQnn 3)
    have h4 : 0 ≤ u2 * Q.coeff 4 := mul_nonneg hu2nn (hQnn 4)
    have h5 : 0 ≤ u1 * Q.coeff 5 := mul_nonneg hu1nn (hQnn 5)
    have h6 : 0 ≤ d * Q.coeff 6 := mul_nonneg hdenn (hQnn 6)
    have heeq : Q.coeff 0 = e := he_def.symm
    rw [heeq] at h
    rcases h with h0 | h1
    · exfalso; linarith
    · linarith
  -- `d ≤ 1` from the diagonal at degree `Q.natDegree`
  set m : ℕ := Q.natDegree with hm_def
  have hmcoeff : Q.coeff m = 1 := hQ.coeff_natDegree
  have hd_le : d ≤ 1 := by
    by_cases hm0 : m = 0
    · have hem : e = 1 := by simpa [e, m, hm0] using hmcoeff
      have : d = 1 := by simpa [hem] using hde
      linarith
    · by_cases hm5 : m ≤ 5
      · have hmpos : 1 ≤ m := by omega
        interval_cases m
        · have h := hR 1
          rw [hPform, coeff_sextic_one Q u5 u4 u3 u2 u1 d] at h
          have hm1 : Q.coeff 1 = 1 := hmcoeff
          have hc0 : Q.coeff 0 = e := he_def.symm
          simp only [hm1, mul_one, hc0] at h
          have h1 : 0 ≤ u1 * e := mul_nonneg hu1nn heenn
          rcases h with h0 | h1' <;> linarith
        · have h := hR 2
          rw [hPform, coeff_sextic_two Q u5 u4 u3 u2 u1 d] at h
          have hm1 : Q.coeff 2 = 1 := hmcoeff
          simp only [hm1, mul_one] at h
          have h1 : 0 ≤ u2 * Q.coeff 0 := mul_nonneg hu2nn (hQnn 0)
          have h2 : 0 ≤ u1 * Q.coeff 1 := mul_nonneg hu1nn (hQnn 1)
          rcases h with h0 | h1' <;> linarith
        · have h := hR 3
          rw [hPform, coeff_sextic_three Q u5 u4 u3 u2 u1 d] at h
          have hm1 : Q.coeff 3 = 1 := hmcoeff
          simp only [hm1, mul_one] at h
          have h1 : 0 ≤ u3 * Q.coeff 0 := mul_nonneg hu3nn (hQnn 0)
          have h2 : 0 ≤ u2 * Q.coeff 1 := mul_nonneg hu2nn (hQnn 1)
          have h3 : 0 ≤ u1 * Q.coeff 2 := mul_nonneg hu1nn (hQnn 2)
          rcases h with h0 | h1' <;> linarith
        · have h := hR 4
          rw [hPform, coeff_sextic_four Q u5 u4 u3 u2 u1 d] at h
          have hm1 : Q.coeff 4 = 1 := hmcoeff
          simp only [hm1, mul_one] at h
          have h1 : 0 ≤ u4 * Q.coeff 0 := mul_nonneg hu4nn (hQnn 0)
          have h2 : 0 ≤ u3 * Q.coeff 1 := mul_nonneg hu3nn (hQnn 1)
          have h3 : 0 ≤ u2 * Q.coeff 2 := mul_nonneg hu2nn (hQnn 2)
          have h4 : 0 ≤ u1 * Q.coeff 3 := mul_nonneg hu1nn (hQnn 3)
          rcases h with h0 | h1' <;> linarith
        · have h := hR 5
          rw [hPform, coeff_sextic_five Q u5 u4 u3 u2 u1 d] at h
          have hm1 : Q.coeff 5 = 1 := hmcoeff
          simp only [hm1, mul_one] at h
          have h1 : 0 ≤ u5 * Q.coeff 0 := mul_nonneg hu5nn (hQnn 0)
          have h2 : 0 ≤ u4 * Q.coeff 1 := mul_nonneg hu4nn (hQnn 1)
          have h3 : 0 ≤ u3 * Q.coeff 2 := mul_nonneg hu3nn (hQnn 2)
          have h4 : 0 ≤ u2 * Q.coeff 3 := mul_nonneg hu2nn (hQnn 3)
          have h5 : 0 ≤ u1 * Q.coeff 4 := mul_nonneg hu1nn (hQnn 4)
          rcases h with h0 | h1' <;> linarith
      · have hm6 : 6 ≤ m := by omega
        have h := hR m
        rw [hPform] at h
        have hcoef := coeff_sextic_shift Q u5 u4 u3 u2 u1 d (m - 6)
        rw [show m - 6 + 6 = m by omega, show m - 6 + 1 = m - 5 by omega,
          show m - 6 + 2 = m - 4 by omega, show m - 6 + 3 = m - 3 by omega,
          show m - 6 + 4 = m - 2 by omega, show m - 6 + 5 = m - 1 by omega] at hcoef
        rw [hcoef, hmcoeff, mul_one] at h
        have h1 : 0 ≤ Q.coeff (m - 6) := hQnn (m - 6)
        have h2 : 0 ≤ u5 * Q.coeff (m - 5) := mul_nonneg hu5nn (hQnn (m - 5))
        have h3 : 0 ≤ u4 * Q.coeff (m - 4) := mul_nonneg hu4nn (hQnn (m - 4))
        have h4 : 0 ≤ u3 * Q.coeff (m - 3) := mul_nonneg hu3nn (hQnn (m - 3))
        have h5 : 0 ≤ u2 * Q.coeff (m - 2) := mul_nonneg hu2nn (hQnn (m - 2))
        have h6 : 0 ≤ u1 * Q.coeff (m - 1) := mul_nonneg hu1nn (hQnn (m - 1))
        rcases h with h0 | h1' <;> linarith
  have hd1 : d = 1 := by
    by_contra hne
    have hdlt : d < 1 := lt_of_le_of_ne hd_le hne
    have hlt : d * e < 1 * e := mul_lt_mul_of_pos_right hdlt hepos
    rw [one_mul] at hlt
    linarith
  have he1 : e = 1 := by
    rw [hd1, one_mul] at hde
    exact hde
  have hP0 : P.coeff 0 = 1 := by simpa [d] using hd1
  have hQ0 : Q.coeff 0 = 1 := by simpa [e] using he1
  exact binaryMonic_deg_six_normalized P Q hP hQ hPdeg hPnn hQnn hP0 hQ0 hR

/-- The unconditional monic degree-six case of the unfair 0–1 polynomial
conjecture: if monic real `P, Q` have nonnegative coefficients,
`P.natDegree = 6`, and `P * Q` has only coefficients in `{0, 1}`, then both
`P` and `Q` have only coefficients in `{0, 1}`. -/
theorem binaryMonic_deg_six
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 6)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 5 with ha_def
  set b : ℝ := P.coeff 4 with hb_def
  set c : ℝ := P.coeff 3 with hc_def
  set dd : ℝ := P.coeff 2 with hd_def
  set e : ℝ := P.coeff 1 with he_def
  set f : ℝ := P.coeff 0 with hf_def
  have hPform : P = X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C dd * X ^ 2 + C e * X + C f := by
    simpa [a, b, c, dd, e, f] using eq_sextic_of_monic_natDegree_six P hP hPdeg
  have hfnn : 0 ≤ f := by simpa [f] using hPnn 0
  by_cases hf0 : f = 0
  · -- `P` has zero constant term: factor `X` and apply the degree-five theorem.
    let S : Polynomial ℝ := X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 +
      C dd * X + C e
    have hPfac : P = X * S := by
      rw [hPform, hf0]
      simp [S]
      ring
    have hSX : (S * X).Monic := by
      rw [mul_comm, ← hPfac]
      exact hP
    have hSmonic : S.Monic := monic_X.of_mul_monic_right hSX
    have hSdeg : S.natDegree = 5 := by
      have hcomm : P = S * X := by rw [hPfac, mul_comm]
      have hSne : S ≠ 0 := hSmonic.ne_zero
      have hn := congrArg Polynomial.natDegree hcomm
      simp only [Polynomial.natDegree_mul_X hSne, hPdeg] at hn
      omega
    have hR' : ∀ i, (S * Q).coeff i = 0 ∨ (S * Q).coeff i = 1 := by
      intro i
      have h := hR (i + 1)
      have hprod : P * Q = X * (S * Q) := by rw [hPfac]; ring
      have hcoeff : (P * Q).coeff (i + 1) = (S * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at h
      exact h
    have hSnn : ∀ i, 0 ≤ S.coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := PaperScan.binaryMonic_deg_le_five S Q hSmonic hQ (by omega) hSnn hQnn hR'
    rcases hres with ⟨hS01, hQ01⟩
    have hP01 : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        left
        rw [hPfac]
        simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [hPfac, Polynomial.coeff_X_mul]
        exact hS01 j
    exact ⟨hP01, hQ01⟩
  · have hP0pos : 0 < P.coeff 0 := lt_of_le_of_ne (by simpa [f] using hfnn) (Ne.symm hf0)
    by_cases hQ0 : Q.coeff 0 = 0
    · -- `Q` has zero constant term: strip its initial power of `X`.
      have hex : ∃ j, Q.coeff j ≠ 0 :=
        ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
      let t := Nat.find hex
      have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
      have hq_below : ∀ i < t, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have htpos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := by omega
        apply hqt_ne
        rw [ht0]
        exact hQ0
      let Q1 : Polynomial ℝ := divX^[t] Q
      have iterate_coeff : ∀ (r k : ℕ), (divX^[r] Q).coeff k = Q.coeff (k + r) := by
        intro r
        induction r with
        | zero =>
            intro k
            simp
        | succ r ih =>
            intro k
            rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
            congr 1
            omega
      have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := by
        intro k
        exact iterate_coeff t k
      have hQ1q0 : Q1.coeff 0 ≠ 0 := by
        rw [hQ1coeff 0]
        simpa using hqt_ne
      have hQfactor : Q = X ^ t * Q1 := by
        ext i
        by_cases hi : i < t
        · rw [Polynomial.coeff_X_pow_mul']
          rw [if_neg (by omega : ¬ t ≤ i)]
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
          rw [hk, Nat.add_comm t k, Polynomial.coeff_X_pow_mul, hQ1coeff k]
      have hQ1monic : Q1.Monic := by
        have hmul : (X ^ t * Q1).Monic := by
          rw [← hQfactor]
          exact hQ
        exact (monic_X_pow t).of_mul_monic_left hmul
      have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
        intro i
        have h := hR (i + t)
        have hprod : P * Q = X ^ t * (P * Q1) := by
          rw [hQfactor]
          ring
        have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
          rw [hprod, Polynomial.coeff_X_pow_mul]
        rw [hcoeff] at h
        exact h
      have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
        intro i
        rw [hQ1coeff i]
        exact hQnn (i + t)
      have hQ1q0pos : 0 < Q1.coeff 0 :=
        lt_of_le_of_ne (hQ1nn 0) (Ne.symm hQ1q0)
      have hres := binaryMonic_deg_six_pos P Q1 hP hQ1monic hPdeg hPnn hQ1nn
        hP0pos hQ1q0pos hR1
      rcases hres with ⟨hP01, hQ101⟩
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i < t
        · left
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
          rw [hk]
          have htemp : Q.coeff (t + k) = Q1.coeff k := by
            rw [hQfactor, Nat.add_comm t k, Polynomial.coeff_X_pow_mul]
          rw [htemp]
          exact hQ101 k
      exact ⟨hP01, hQ01⟩
    · have hQ0pos : 0 < Q.coeff 0 := lt_of_le_of_ne (hQnn 0) (Ne.symm hQ0)
      exact binaryMonic_deg_six_pos P Q hP hQ hPdeg hPnn hQnn hP0pos hQ0pos hR


end PaperScanDeg6

namespace PaperScanDeg7

set_option maxHeartbeats 1000000
set_option linter.unusedTactic false

/-- A monic polynomial of degree seven is determined by its six middle
coefficients and its constant term. -/
private lemma eq_septic_of_monic_natDegree_seven
    (P : Polynomial ℝ) (hP : P.Monic) (hPdeg : P.natDegree = 7) :
    P = X ^ 7 + C (P.coeff 6) * X ^ 6 + C (P.coeff 5) * X ^ 5 +
      C (P.coeff 4) * X ^ 4 + C (P.coeff 3) * X ^ 3 +
      C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp
  | 6 => simp
  | 7 =>
      have h7 : P.coeff 7 = 1 := by
        rw [← hPdeg]
        exact hP.coeff_natDegree
      simp [h7, Polynomial.coeff_X_pow]
  | (k + 8) =>
      have hlt : P.natDegree < k + 8 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]

/-- Coefficient formula for a normalized monic septic at the first diagonal. -/
private lemma coeff_septic_one
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff 1 =
      u1 * Q.coeff 0 + Q.coeff 1 := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  have h7 : (X ^ 7 * Q).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h6 : (X ^ 6 * (C u6 * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C u5 * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C u4 * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C u3 * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C u2 * Q)).coeff 1 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have hx : (X * (C u1 * Q)).coeff 1 = u1 * Q.coeff 0 := by simp
  have hc : (C 1 * Q).coeff 1 = Q.coeff 1 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h7, h6, h5, h4, h3, h2, hx, hc]
  ring

/-- Coefficient formula for a normalized monic septic at the second diagonal. -/
private lemma coeff_septic_two
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff 2 =
      u2 * Q.coeff 0 + u1 * Q.coeff 1 + Q.coeff 2 := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  have h7 : (X ^ 7 * Q).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h6 : (X ^ 6 * (C u6 * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C u5 * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C u4 * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C u3 * Q)).coeff 2 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h2 : (X ^ 2 * (C u2 * Q)).coeff 2 = u2 * Q.coeff 0 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C u1 * Q)).coeff 2 = u1 * Q.coeff 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hc : (C 1 * Q).coeff 2 = Q.coeff 2 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h7, h6, h5, h4, h3, h2, hx, hc]
  ring

/-- Coefficient formula for a normalized monic septic at the third diagonal. -/
private lemma coeff_septic_three
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff 3 =
      u3 * Q.coeff 0 + u2 * Q.coeff 1 + u1 * Q.coeff 2 + Q.coeff 3 := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  have h7 : (X ^ 7 * Q).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h6 : (X ^ 6 * (C u6 * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C u5 * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C u4 * Q)).coeff 3 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h3 : (X ^ 3 * (C u3 * Q)).coeff 3 = u3 * Q.coeff 0 := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C u2 * Q)).coeff 3 = u2 * Q.coeff 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C u1 * Q)).coeff 3 = u1 * Q.coeff 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hc : (C 1 * Q).coeff 3 = Q.coeff 3 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h7, h6, h5, h4, h3, h2, hx, hc]
  ring

/-- Coefficient formula for a normalized monic septic at the fourth diagonal. -/
private lemma coeff_septic_four
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff 4 =
      u4 * Q.coeff 0 + u3 * Q.coeff 1 + u2 * Q.coeff 2 +
        u1 * Q.coeff 3 + Q.coeff 4 := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  have h7 : (X ^ 7 * Q).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h6 : (X ^ 6 * (C u6 * Q)).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C u5 * Q)).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h4 : (X ^ 4 * (C u4 * Q)).coeff 4 = u4 * Q.coeff 0 := by
    rw [show (4 : ℕ) = 0 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C u3 * Q)).coeff 4 = u3 * Q.coeff 1 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C u2 * Q)).coeff 4 = u2 * Q.coeff 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C u1 * Q)).coeff 4 = u1 * Q.coeff 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hc : (C 1 * Q).coeff 4 = Q.coeff 4 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h7, h6, h5, h4, h3, h2, hx, hc]
  ring

/-- Coefficient formula for a normalized monic septic at the fifth diagonal. -/
private lemma coeff_septic_five
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff 5 =
      u5 * Q.coeff 0 + u4 * Q.coeff 1 + u3 * Q.coeff 2 +
        u2 * Q.coeff 3 + u1 * Q.coeff 4 + Q.coeff 5 := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  have h7 : (X ^ 7 * Q).coeff 5 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h6 : (X ^ 6 * (C u6 * Q)).coeff 5 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h5 : (X ^ 5 * (C u5 * Q)).coeff 5 = u5 * Q.coeff 0 := by
    rw [show (5 : ℕ) = 0 + 5 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h4 : (X ^ 4 * (C u4 * Q)).coeff 5 = u4 * Q.coeff 1 := by
    rw [show (5 : ℕ) = 1 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C u3 * Q)).coeff 5 = u3 * Q.coeff 2 := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C u2 * Q)).coeff 5 = u2 * Q.coeff 3 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C u1 * Q)).coeff 5 = u1 * Q.coeff 4 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hc : (C 1 * Q).coeff 5 = Q.coeff 5 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h7, h6, h5, h4, h3, h2, hx, hc]
  ring

/-- Coefficient formula for a normalized monic septic at the sixth diagonal. -/
private lemma coeff_septic_six
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff 6 =
      u6 * Q.coeff 0 + u5 * Q.coeff 1 + u4 * Q.coeff 2 +
        u3 * Q.coeff 3 + u2 * Q.coeff 4 + u1 * Q.coeff 5 + Q.coeff 6 := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  have h7 : (X ^ 7 * Q).coeff 6 = 0 := by simp [Polynomial.coeff_X_pow_mul']
  have h6 : (X ^ 6 * (C u6 * Q)).coeff 6 = u6 * Q.coeff 0 := by
    rw [show (6 : ℕ) = 0 + 6 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h5 : (X ^ 5 * (C u5 * Q)).coeff 6 = u5 * Q.coeff 1 := by
    rw [show (6 : ℕ) = 1 + 5 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h4 : (X ^ 4 * (C u4 * Q)).coeff 6 = u4 * Q.coeff 2 := by
    rw [show (6 : ℕ) = 2 + 4 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h3 : (X ^ 3 * (C u3 * Q)).coeff 6 = u3 * Q.coeff 3 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have h2 : (X ^ 2 * (C u2 * Q)).coeff 6 = u2 * Q.coeff 4 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, Polynomial.coeff_X_pow_mul]
    simp
  have hx : (X * (C u1 * Q)).coeff 6 = u1 * Q.coeff 5 := by
    rw [show (6 : ℕ) = 5 + 1 by rfl, Polynomial.coeff_X_mul]
    simp
  have hc : (C 1 * Q).coeff 6 = Q.coeff 6 := by simp
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, h7, h6, h5, h4, h3, h2, hx, hc]
  ring

/-- The general coefficient formula from degree seven onward. -/
private lemma coeff_septic_shift
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ) (k : ℕ) :
    ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff (k + 7) =
      Q.coeff k + u6 * Q.coeff (k + 1) + u5 * Q.coeff (k + 2) +
        u4 * Q.coeff (k + 3) + u3 * Q.coeff (k + 4) +
        u2 * Q.coeff (k + 5) + u1 * Q.coeff (k + 6) +
        Q.coeff (k + 7) := by
  have hform : (X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X ^ 6 * (C u6 * Q) + X ^ 5 * (C u5 * Q) +
        X ^ 4 * (C u4 * Q) + X ^ 3 * (C u3 * Q) +
        X ^ 2 * (C u2 * Q) + X * (C u1 * Q) + C 1 * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul]
  simp only [show k + 7 - 6 = k + 1 by omega,
    show k + 7 - 5 = k + 2 by omega, show k + 7 - 4 = k + 3 by omega,
    show k + 7 - 3 = k + 4 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 1 = k + 6 by omega, one_mul]

private lemma mul_binary7 {x y : ℝ} (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) : x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma add_three_binary7 {x y z w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hw : 0 ≤ w) (h : x + y + z + w = 0 ∨ x + y + z + w = 1) :
    w = 0 ∨ w = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl
  all_goals
    rcases h with h | h
    · left; linarith
    · first | (left; linarith) | (right; linarith)

private lemma add_four_binary7 {x y z t w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + w = 0 ∨ x + y + z + t + w = 1) :
    w = 0 ∨ w = 1 := by
  have htnn : 0 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have htw_nn : 0 ≤ t + w := by linarith
  have h3 : x + y + z + (t + w) = 0 ∨ x + y + z + (t + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have htw : t + w = 0 ∨ t + w = 1 := add_three_binary7 hx hy hz htw_nn h3
  rcases ht with rfl | rfl
  · simpa using htw
  · rcases htw with h0 | h1
    · exfalso; linarith
    · left; linarith

private lemma add_five_binary7 {x y z t u w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + u + w = 0 ∨ x + y + z + t + u + w = 1) :
    w = 0 ∨ w = 1 := by
  have hunn : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have huw_nn : 0 ≤ u + w := by linarith
  have h4 : x + y + z + t + (u + w) = 0 ∨ x + y + z + t + (u + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have huw : u + w = 0 ∨ u + w = 1 := add_four_binary7 hx hy hz ht huw_nn h4
  rcases hu with rfl | rfl
  · simpa using huw
  · rcases huw with h0 | h1
    · exfalso; linarith
    · left; linarith

private lemma add_six_binary7 {x y z t u v w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : 0 ≤ w)
    (h : x + y + z + t + u + v + w = 0 ∨
      x + y + z + t + u + v + w = 1) :
    w = 0 ∨ w = 1 := by
  have hvnn : 0 ≤ v := by rcases hv with rfl | rfl <;> norm_num
  have hvw_nn : 0 ≤ v + w := by linarith
  have h5 : x + y + z + t + u + (v + w) = 0 ∨
      x + y + z + t + u + (v + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have hvw : v + w = 0 ∨ v + w = 1 :=
    add_five_binary7 hx hy hz ht hu hvw_nn h5
  rcases hv with rfl | rfl
  · simpa using hvw
  · rcases hvw with h0 | h1
    · exfalso; linarith
    · left; linarith

private lemma add_seven_binary7 {x y z t u v r w : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hr : r = 0 ∨ r = 1) (hw : 0 ≤ w)
    (h : x + y + z + t + u + v + r + w = 0 ∨
      x + y + z + t + u + v + r + w = 1) :
    w = 0 ∨ w = 1 := by
  have hrnn : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hrw_nn : 0 ≤ r + w := by linarith
  have h6 : x + y + z + t + u + v + (r + w) = 0 ∨
      x + y + z + t + u + v + (r + w) = 1 := by
    rcases h with h | h
    · left; linarith
    · right; linarith
  have hrw : r + w = 0 ∨ r + w = 1 :=
    add_six_binary7 hx hy hz ht hu hv hrw_nn h6
  rcases hr with rfl | rfl
  · simpa using hrw
  · rcases hrw with h0 | h1
    · exfalso; linarith
    · left; linarith

/-- If the six middle coefficients of a normalized monic septic are `0/1`,
then every coefficient of its constant-one nonnegative cofactor is `0/1`. -/
private lemma septic_binary_cofactor
    (Q : Polynomial ℝ) (u6 u5 u4 u3 u2 u1 : ℝ)
    (hu6 : u6 = 0 ∨ u6 = 1) (hu5 : u5 = 0 ∨ u5 = 1)
    (hu4 : u4 = 0 ∨ u4 = 1) (hu3 : u3 = 0 ∨ u3 = 1)
    (hu2 : u2 = 0 ∨ u2 = 1) (hu1 : u1 = 0 ∨ u1 = 1)
    (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i,
      ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
        C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
        C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff i = 1) :
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact Or.inr hq0
    | 1 =>
        have h := hR 1
        rw [coeff_septic_one] at h
        rw [hq0] at h
        simp only [mul_one] at h
        have h' : u1 + (0 : ℝ) + 0 + Q.coeff 1 = 0 ∨
            u1 + (0 : ℝ) + 0 + Q.coeff 1 = 1 := by
          simpa using h
        exact add_three_binary7 hu1 (Or.inl rfl) (Or.inl rfl) (hQnn 1) h'
    | 2 =>
        have h := hR 2
        rw [coeff_septic_two] at h
        rw [hq0] at h
        simp only [mul_one] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have h' : u2 + u1 * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 0 ∨
            u2 + u1 * Q.coeff 1 + (0 : ℝ) + Q.coeff 2 = 1 := by
          simpa using h
        exact add_three_binary7 hu2 (mul_binary7 hu1 hq1) (Or.inl rfl)
          (hQnn 2) h'
    | 3 =>
        have h := hR 3
        rw [coeff_septic_three] at h
        rw [hq0] at h
        simp only [mul_one] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have h' : u3 + u2 * Q.coeff 1 + u1 * Q.coeff 2 + Q.coeff 3 = 0 ∨
            u3 + u2 * Q.coeff 1 + u1 * Q.coeff 2 + Q.coeff 3 = 1 := by
          simpa using h
        exact add_three_binary7 hu3 (mul_binary7 hu2 hq1) (mul_binary7 hu1 hq2)
          (hQnn 3) h'
    | 4 =>
        have h := hR 4
        rw [coeff_septic_four] at h
        rw [hq0] at h
        simp only [mul_one] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have h' : u4 + u3 * Q.coeff 1 + u2 * Q.coeff 2 + u1 * Q.coeff 3 +
            Q.coeff 4 = 0 ∨
            u4 + u3 * Q.coeff 1 + u2 * Q.coeff 2 + u1 * Q.coeff 3 +
              Q.coeff 4 = 1 := by
          simpa using h
        exact add_four_binary7 hu4 (mul_binary7 hu3 hq1) (mul_binary7 hu2 hq2)
          (mul_binary7 hu1 hq3) (hQnn 4) h'
    | 5 =>
        have h := hR 5
        rw [coeff_septic_five] at h
        rw [hq0] at h
        simp only [mul_one] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have hq4 : Q.coeff 4 = 0 ∨ Q.coeff 4 = 1 := ih 4 (by omega)
        have h' : u5 + u4 * Q.coeff 1 + u3 * Q.coeff 2 + u2 * Q.coeff 3 +
            u1 * Q.coeff 4 + Q.coeff 5 = 0 ∨
            u5 + u4 * Q.coeff 1 + u3 * Q.coeff 2 + u2 * Q.coeff 3 +
              u1 * Q.coeff 4 + Q.coeff 5 = 1 := by
          simpa using h
        exact add_five_binary7 hu5 (mul_binary7 hu4 hq1) (mul_binary7 hu3 hq2)
          (mul_binary7 hu2 hq3) (mul_binary7 hu1 hq4) (hQnn 5) h'
    | 6 =>
        have h := hR 6
        rw [coeff_septic_six] at h
        rw [hq0] at h
        simp only [mul_one] at h
        have hq1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := ih 1 (by omega)
        have hq2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := ih 2 (by omega)
        have hq3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := ih 3 (by omega)
        have hq4 : Q.coeff 4 = 0 ∨ Q.coeff 4 = 1 := ih 4 (by omega)
        have hq5 : Q.coeff 5 = 0 ∨ Q.coeff 5 = 1 := ih 5 (by omega)
        have h' : u6 + u5 * Q.coeff 1 + u4 * Q.coeff 2 + u3 * Q.coeff 3 +
            u2 * Q.coeff 4 + u1 * Q.coeff 5 + Q.coeff 6 = 0 ∨
            u6 + u5 * Q.coeff 1 + u4 * Q.coeff 2 + u3 * Q.coeff 3 +
              u2 * Q.coeff 4 + u1 * Q.coeff 5 + Q.coeff 6 = 1 := by
          simpa using h
        exact add_six_binary7 hu6 (mul_binary7 hu5 hq1) (mul_binary7 hu4 hq2)
          (mul_binary7 hu3 hq3) (mul_binary7 hu2 hq4) (mul_binary7 hu1 hq5)
          (hQnn 6) h'
    | (k + 7) =>
        have hk0 : Q.coeff k = 0 ∨ Q.coeff k = 1 := ih k (by omega)
        have hk1 : Q.coeff (k + 1) = 0 ∨ Q.coeff (k + 1) = 1 :=
          ih (k + 1) (by omega)
        have hk2 : Q.coeff (k + 2) = 0 ∨ Q.coeff (k + 2) = 1 :=
          ih (k + 2) (by omega)
        have hk3 : Q.coeff (k + 3) = 0 ∨ Q.coeff (k + 3) = 1 :=
          ih (k + 3) (by omega)
        have hk4 : Q.coeff (k + 4) = 0 ∨ Q.coeff (k + 4) = 1 :=
          ih (k + 4) (by omega)
        have hk5 : Q.coeff (k + 5) = 0 ∨ Q.coeff (k + 5) = 1 :=
          ih (k + 5) (by omega)
        have hk6 : Q.coeff (k + 6) = 0 ∨ Q.coeff (k + 6) = 1 :=
          ih (k + 6) (by omega)
        have h := hR (k + 7)
        rw [coeff_septic_shift Q u6 u5 u4 u3 u2 u1 k] at h
        exact add_seven_binary7 hk0 (mul_binary7 hu6 hk1) (mul_binary7 hu5 hk2)
          (mul_binary7 hu4 hk3) (mul_binary7 hu3 hk4) (mul_binary7 hu2 hk5)
          (mul_binary7 hu1 hk6) (hQnn (k + 7)) h

/-- Normalized degree-seven theorem in the binary-factor case: if a monic
septic `P` with constant term `1` and binary coefficients has a monic
nonnegative cofactor `Q` with constant term `1`, and `P * Q` is binary, then
`Q` is binary. -/
theorem binaryMonic_deg_seven_of_binary_normalized
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 7)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hPbin : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set u6 : ℝ := P.coeff 6 with hu6_def
  set u5 : ℝ := P.coeff 5 with hu5_def
  set u4 : ℝ := P.coeff 4 with hu4_def
  set u3 : ℝ := P.coeff 3 with hu3_def
  set u2 : ℝ := P.coeff 2 with hu2_def
  set u1 : ℝ := P.coeff 1 with hu1_def
  have hPform : P = X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
      C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1 := by
    rw [eq_septic_of_monic_natDegree_seven P hP hPdeg, hP0]
  refine ⟨hPbin, ?_⟩
  have hR' : ∀ i,
      ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
        C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C u6 * X ^ 6 + C u5 * X ^ 5 + C u4 * X ^ 4 +
        C u3 * X ^ 3 + C u2 * X ^ 2 + C u1 * X + C 1) * Q).coeff i = 1 := by
    intro i
    have h := hR i
    rw [hPform] at h
    exact h
  exact septic_binary_cofactor Q u6 u5 u4 u3 u2 u1
    (by simpa [u6] using hPbin 6) (by simpa [u5] using hPbin 5)
    (by simpa [u4] using hPbin 4) (by simpa [u3] using hPbin 3)
    (by simpa [u2] using hPbin 2) (by simpa [u1] using hPbin 1)
    hQnn hQ0 hR'

/-- Unconditional degree-seven theorem in the binary-factor case: if monic
real `P, Q` have nonnegative coefficients, `P.natDegree = 7`, `P` is binary,
and `P * Q` is binary, then both `P` and `Q` are binary. -/
theorem binaryMonic_deg_seven_of_binary
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 7)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hPbin : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 6 with ha_def
  set b : ℝ := P.coeff 5 with hb_def
  set c : ℝ := P.coeff 4 with hc_def
  set d : ℝ := P.coeff 3 with hd_def
  set e : ℝ := P.coeff 2 with he_def
  set f : ℝ := P.coeff 1 with hf_def
  set g : ℝ := P.coeff 0 with hg_def
  have hPform : P = X ^ 7 + C a * X ^ 6 + C b * X ^ 5 + C c * X ^ 4 +
      C d * X ^ 3 + C e * X ^ 2 + C f * X + C g := by
    simpa [a, b, c, d, e, f, g] using eq_septic_of_monic_natDegree_seven P hP hPdeg
  have hgcases : g = 0 ∨ g = 1 := by simpa [g] using hPbin 0
  refine ⟨hPbin, ?_⟩
  rcases hgcases with hg0 | hg1
  · -- `P` has zero constant term: factor `X` and apply the degree-six theorem.
    let S : Polynomial ℝ := X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f
    have hPfac : P = X * S := by
      rw [hPform, hg0]
      simp [S]
      ring
    have hSX : (S * X).Monic := by
      rw [mul_comm, ← hPfac]
      exact hP
    have hSmonic : S.Monic := monic_X.of_mul_monic_right hSX
    have hSdeg : S.natDegree = 6 := by
      have hcomm : P = S * X := by rw [hPfac, mul_comm]
      have hSne : S ≠ 0 := hSmonic.ne_zero
      have hn := congrArg Polynomial.natDegree hcomm
      simp only [Polynomial.natDegree_mul_X hSne, hPdeg] at hn
      omega
    have hR' : ∀ i, (S * Q).coeff i = 0 ∨ (S * Q).coeff i = 1 := by
      intro i
      have h := hR (i + 1)
      have hprod : P * Q = X * (S * Q) := by rw [hPfac]; ring
      have hcoeff : (P * Q).coeff (i + 1) = (S * Q).coeff i := by
        rw [hprod, Polynomial.coeff_X_mul]
      rw [hcoeff] at h
      exact h
    have hSnn : ∀ i, 0 ≤ S.coeff i := by
      intro i
      have hcoef : P.coeff (i + 1) = S.coeff i := by
        rw [hPfac, Polynomial.coeff_X_mul]
      rw [← hcoef]
      exact hPnn (i + 1)
    have hres := PaperScanDeg6.binaryMonic_deg_six S Q hSmonic hQ hSdeg hSnn hQnn hR'
    exact hres.2
  · -- `P.coeff 0 = 1`.
    have hP0 : P.coeff 0 = 1 := by simpa [g] using hg1
    have hR0 : Q.coeff 0 = 0 ∨ Q.coeff 0 = 1 := by
      have h := hR 0
      simp only [Polynomial.mul_coeff_zero] at h
      rw [hP0] at h
      simpa using h
    rcases hR0 with hQ00 | hQ01
    · -- `Q` has zero constant term: strip its initial power of `X`.
      have hex : ∃ j, Q.coeff j ≠ 0 :=
        ⟨Q.natDegree, by rw [hQ.coeff_natDegree]; norm_num⟩
      let t := Nat.find hex
      have hqt_ne : Q.coeff t ≠ 0 := Nat.find_spec hex
      have hq_below : ∀ i < t, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      have htpos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := by omega
        apply hqt_ne
        rw [ht0]
        exact hQ00
      let Q1 : Polynomial ℝ := divX^[t] Q
      have iterate_coeff : ∀ (r k : ℕ), (divX^[r] Q).coeff k = Q.coeff (k + r) := by
        intro r
        induction r with
        | zero =>
            intro k
            simp
        | succ r ih =>
            intro k
            rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih (k + 1)]
            congr 1
            omega
      have hQ1coeff : ∀ k, Q1.coeff k = Q.coeff (k + t) := by
        intro k
        exact iterate_coeff t k
      have hQ1q0 : Q1.coeff 0 ≠ 0 := by
        rw [hQ1coeff 0]
        simpa using hqt_ne
      have hQfactor : Q = X ^ t * Q1 := by
        ext i
        by_cases hi : i < t
        · rw [Polynomial.coeff_X_pow_mul']
          rw [if_neg (by omega : ¬ t ≤ i)]
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
          rw [hk, Nat.add_comm t k, Polynomial.coeff_X_pow_mul, hQ1coeff k]
      have hQ1monic : Q1.Monic := by
        have hmul : (X ^ t * Q1).Monic := by
          rw [← hQfactor]
          exact hQ
        exact (monic_X_pow t).of_mul_monic_left hmul
      have hR1 : ∀ i, (P * Q1).coeff i = 0 ∨ (P * Q1).coeff i = 1 := by
        intro i
        have h := hR (i + t)
        have hprod : P * Q = X ^ t * (P * Q1) := by
          rw [hQfactor]
          ring
        have hcoeff : (P * Q).coeff (i + t) = (P * Q1).coeff i := by
          rw [hprod, Polynomial.coeff_X_pow_mul]
        rw [hcoeff] at h
        exact h
      have hQ1nn : ∀ i, 0 ≤ Q1.coeff i := by
        intro i
        rw [hQ1coeff i]
        exact hQnn (i + t)
      have hQ1q0pos : 0 < Q1.coeff 0 :=
        lt_of_le_of_ne (hQ1nn 0) (Ne.symm hQ1q0)
      have hQ1const : Q1.coeff 0 = 1 := by
        have h := hR1 0
        simp only [Polynomial.mul_coeff_zero] at h
        rw [hP0] at h
        simp only [one_mul] at h
        rcases h with h0 | h1
        · exfalso; linarith [hQ1q0pos]
        · exact h1
      have hres := binaryMonic_deg_seven_of_binary_normalized P Q1 hP hQ1monic hPdeg
        hPnn hQ1nn hP0 hQ1const hPbin hR1
      have hQ101 : ∀ i, Q1.coeff i = 0 ∨ Q1.coeff i = 1 := hres.2
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
        intro i
        by_cases hi : i < t
        · left
          exact hq_below i hi
        · have hge : t ≤ i := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
          rw [hk]
          have htemp : Q.coeff (t + k) = Q1.coeff k := by
            rw [hQfactor, Nat.add_comm t k, Polynomial.coeff_X_pow_mul]
          rw [htemp]
          exact hQ101 k
      exact hQ01
    · exact (binaryMonic_deg_seven_of_binary_normalized P Q hP hQ hPdeg
        hPnn hQnn hP0 hQ01 hPbin hR).2

/-! ### Elimination of the X-term shape X^7 + t X + 1 (not among the eight survivors; a complete unconditional local elimination illustrating the method). -/

private lemma k1_coeff_low (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
    ((X ^ 7 + C t * X + C 1) * Q).coeff n = t * Q.coeff (n - 1) + Q.coeff n := by
  have hform : (X ^ 7 + C t * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X * (C t * Q) + C 1 * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add]
  have h7 : (X ^ 7 * Q).coeff n = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬ (7 ≤ n) by omega]
  have hx : (X * (C t * Q)).coeff n = t * Q.coeff (n - 1) := by
    rw [show n = (n - 1) + 1 by omega, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hc : (C 1 * Q).coeff n = Q.coeff n := by simp
  rw [h7, hx, hc]
  ring

private lemma k1_coeff_seven (Q : Polynomial ℝ) (t : ℝ) :
    ((X ^ 7 + C t * X + C 1) * Q).coeff 7 = Q.coeff 0 + t * Q.coeff 6 + Q.coeff 7 := by
  have hform : (X ^ 7 + C t * X + C 1 : Polynomial ℝ) * Q =
      X ^ 7 * Q + X * (C t * Q) + C 1 * Q := by ring
  rw [hform, Polynomial.coeff_add, Polynomial.coeff_add]
  have h7 : (X ^ 7 * Q).coeff 7 = Q.coeff 0 := by
    rw [show (7 : ℕ) = 0 + 7 by rfl, Polynomial.coeff_X_pow_mul]
  have hx : (X * (C t * Q)).coeff 7 = t * Q.coeff 6 := by
    rw [show (7 : ℕ) = 1 + 6 by rfl, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C_mul]
  have hc : (C 1 * Q).coeff 7 = Q.coeff 7 := by simp
  rw [h7, hx, hc]

private lemma k1_alt_mul (t : ℝ) (m : ℕ) :
    (1 + t) * (∑ i ∈ Finset.range (m + 1), (-t) ^ i) = 1 - (-t) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

private lemma k1_alt_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) (hn : n ≤ 6) :
    0 < ∑ i ∈ Finset.range (n + 1), (-t) ^ i := by
  have hden : 0 < 1 + t := by linarith
  have hpow : ∀ k : ℕ, 0 < k → t ^ k < 1 :=
    fun k hk => pow_lt_one₀ ht0.le ht1 (Nat.pos_iff_ne_zero.mp hk)
  have hnum : 0 < 1 - (-t) ^ (n + 1) := by
    interval_cases n
    · norm_num; linarith
    · rw [show (-t) ^ (1 + 1) = t ^ 2 by ring]; linarith [hpow 2 (by norm_num)]
    · rw [show (-t) ^ (2 + 1) = - t ^ 3 by ring]; linarith [pow_pos ht0 3]
    · rw [show (-t) ^ (3 + 1) = t ^ 4 by ring]; linarith [hpow 4 (by norm_num)]
    · rw [show (-t) ^ (4 + 1) = - t ^ 5 by ring]; linarith [pow_pos ht0 5]
    · rw [show (-t) ^ (5 + 1) = t ^ 6 by ring]; linarith [hpow 6 (by norm_num)]
    · rw [show (-t) ^ (6 + 1) = - t ^ 7 by ring]; linarith [pow_pos ht0 7]
  have hprod : 0 < (1 + t) * (∑ i ∈ Finset.range (n + 1), (-t) ^ i) := by
    rw [k1_alt_mul]; exact hnum
  exact pos_of_mul_pos_right hprod (by linarith)

theorem no_binary_shape_k1 (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X + C 1) * Q).coeff i = 1) : False := by
  have hPpos : ∀ n ≤ 6, 0 < ∑ i ∈ Finset.range (n + 1), (-t) ^ i :=
    fun n hn => k1_alt_pos t ht0 ht1 n hn
  have hstep : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 2), (-t) ^ i) =
      1 - t * (∑ i ∈ Finset.range (n + 1), (-t) ^ i) := by
    intro n
    have hg := k1_alt_mul t n
    rw [Finset.sum_range_succ]
    linarith [hg]
  have hq : ∀ n ≤ 6, Q.coeff n = ∑ i ∈ Finset.range (n + 1), (-t) ^ i := by
    intro n hn
    induction n with
    | zero => simp [hQ0]
    | succ n ih =>
        have hn6 : n ≤ 6 := by omega
        have hprev : Q.coeff n = ∑ i ∈ Finset.range (n + 1), (-t) ^ i := ih hn6
        have hpos : 0 < Q.coeff n := by rw [hprev]; exact hPpos n hn6
        have h := hR (n + 1)
        have hlow : ((X ^ 7 + C t * X + C 1) * Q).coeff (n + 1) =
            t * Q.coeff n + Q.coeff (n + 1) := by
          rw [k1_coeff_low Q t (n + 1) (by omega) (by omega)]
          congr 2
        rw [hlow] at h
        have hgt : 0 < t * Q.coeff n + Q.coeff (n + 1) := by
          have : 0 < t * Q.coeff n := mul_pos ht0 hpos
          linarith [hQnn (n + 1)]
        rcases h with h0 | h1
        · linarith
        · have hrec : Q.coeff (n + 1) = 1 - t * Q.coeff n := by linarith
          rw [hrec, hprev]
          exact (hstep n).symm
  have h := hR 7
  rw [k1_coeff_seven] at h
  have h6 : 0 < Q.coeff 6 := by
    rw [hq 6 (by norm_num)]
    exact hPpos 6 (by norm_num)
  have : 1 < Q.coeff 0 + t * Q.coeff 6 + Q.coeff 7 := by
    have : 0 < t * Q.coeff 6 := mul_pos ht0 h6
    linarith [hQnn 7, hQ0]
  rcases h with h0 | h1 <;> linarith

#print axioms PaperScanDeg7.no_binary_shape_k1

end PaperScanDeg7

#print axioms PaperScanDeg7.binaryMonic_deg_seven_of_binary_normalized
#print axioms PaperScanDeg7.binaryMonic_deg_seven_of_binary

namespace PaperScanDeg7C

set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

private def K3P (n : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 0 => ((1 : ℝ) : ℝ)
  | 1 => (0 : ℝ)
  | 2 => (0 : ℝ)
  | 3 => ((1 : ℝ) - t : ℝ)
  | 4 => (0 : ℝ)
  | 5 => (0 : ℝ)
  | 6 => ((1 : ℝ) - t + t ^ 2 : ℝ)
  | 7 => (0 : ℝ)
  | 8 => (0 : ℝ)
  | 9 => ((1 : ℝ) - t + t ^ 2 - t ^ 3 : ℝ)
  | 10 => (t : ℝ)
  | 11 => (0 : ℝ)
  | 12 => ((1 : ℝ) - t + t ^ 2 - t ^ 3 + t ^ 4 : ℝ)
  | 13 => (t - (2 : ℝ) * t ^ 2 : ℝ)
  | 14 => (0 : ℝ)
  | 15 => ((1 : ℝ) - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 : ℝ)
  | 16 => (t - (2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 : ℝ)
  | 17 => ((1 : ℝ) - t : ℝ)
  | 18 => ((1 : ℝ) - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6 : ℝ)
  | 19 => (t - (2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 : ℝ)
  | 20 => ((1 : ℝ) - (2 : ℝ) * t + (3 : ℝ) * t ^ 2 : ℝ)
  | 21 => ((1 : ℝ) - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6 - t ^ 7 : ℝ)
  | 22 => (t - (2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 : ℝ)
  | 23 => ((1 : ℝ) - (2 : ℝ) * t + (4 : ℝ) * t ^ 2 - (6 : ℝ) * t ^ 3 : ℝ)
  | 24 => (t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6 - t ^ 7 + t ^ 8 : ℝ)
  | 25 => (t - (2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 : ℝ)
  | 26 => ((1 : ℝ) - (2 : ℝ) * t + (4 : ℝ) * t ^ 2 - (7 : ℝ) * t ^ 3 + (10 : ℝ) * t ^ 4 : ℝ)
  | 27 => ((2 : ℝ) * t - (3 : ℝ) * t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6 - t ^ 7 + t ^ 8 - t ^ 9 : ℝ)
  | 28 => (t - (2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 : ℝ)
  | 29 => ((1 : ℝ) - (2 : ℝ) * t + (4 : ℝ) * t ^ 2 - (7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 - (15 : ℝ) * t ^ 5 : ℝ)
  | 30 => ((2 : ℝ) * t - (6 : ℝ) * t ^ 2 + (9 : ℝ) * t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6 - t ^ 7 + t ^ 8 - t ^ 9 + t ^ 10 : ℝ)
  | 31 => ((1 : ℝ) - (2 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 : ℝ)
  | 32 => ((1 : ℝ) - (2 : ℝ) * t + (4 : ℝ) * t ^ 2 - (7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 - (16 : ℝ) * t ^ 5 + (21 : ℝ) * t ^ 6 : ℝ)
  | 33 => ((2 : ℝ) * t - (6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 - (19 : ℝ) * t ^ 4 - t ^ 5 + t ^ 6 - t ^ 7 + t ^ 8 - t ^ 9 + t ^ 10 - t ^ 11 : ℝ)
  | 34 => ((1 : ℝ) - (3 : ℝ) * t + (3 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 : ℝ)
  | 35 => ((1 : ℝ) - (2 : ℝ) * t + (4 : ℝ) * t ^ 2 - (7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 - (16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 - (28 : ℝ) * t ^ 7 : ℝ)
  | 36 => ((2 : ℝ) * t - (6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 - (24 : ℝ) * t ^ 4 + (34 : ℝ) * t ^ 5 + t ^ 6 - t ^ 7 + t ^ 8 - t ^ 9 + t ^ 10 - t ^ 11 + t ^ 12 : ℝ)
  | 37 => ((1 : ℝ) - (3 : ℝ) * t + (9 : ℝ) * t ^ 2 - (12 : ℝ) * t ^ 3 - (4 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 - (10 : ℝ) * t ^ 10 : ℝ)
  | 38 => (- t + (4 : ℝ) * t ^ 2 - (7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 - (16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 - (29 : ℝ) * t ^ 7 + (36 : ℝ) * t ^ 8 : ℝ)
  | 39 => ((2 : ℝ) * t - (6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 - (24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 - (55 : ℝ) * t ^ 6 - t ^ 7 + t ^ 8 - t ^ 9 + t ^ 10 - t ^ 11 + t ^ 12 - t ^ 13 : ℝ)
  | 40 => ((1 : ℝ) - (3 : ℝ) * t + (9 : ℝ) * t ^ 2 - (22 : ℝ) * t ^ 3 + (31 : ℝ) * t ^ 4 + (5 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 - (10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 : ℝ)
  | 41 => ((3 : ℝ) * t - (2 : ℝ) * t ^ 2 - (7 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 - (16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 - (29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 - (45 : ℝ) * t ^ 9 : ℝ)
  | 42 => ((2 : ℝ) * t - (6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 - (24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 - (62 : ℝ) * t ^ 6 + (83 : ℝ) * t ^ 7 + t ^ 8 - t ^ 9 + t ^ 10 - t ^ 11 + t ^ 12 - t ^ 13 + t ^ 14 : ℝ)
  | 43 => ((1 : ℝ) - (3 : ℝ) * t + (9 : ℝ) * t ^ 2 - (22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 - (65 : ℝ) * t ^ 5 - (6 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 - (10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 - (12 : ℝ) * t ^ 12 : ℝ)
  | 44 => ((3 : ℝ) * t - (12 : ℝ) * t ^ 2 + (14 : ℝ) * t ^ 3 + (11 : ℝ) * t ^ 4 - (16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 - (29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 - (46 : ℝ) * t ^ 9 + (55 : ℝ) * t ^ 10 : ℝ)
  | 45 => ((1 : ℝ) + t - (6 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 3 - (24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 - (62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 - (119 : ℝ) * t ^ 8 - t ^ 9 + t ^ 10 - t ^ 11 + t ^ 12 - t ^ 13 + t ^ 14 - t ^ 15 : ℝ)
  | 46 => ((1 : ℝ) - (3 : ℝ) * t + (9 : ℝ) * t ^ 2 - (22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 - (86 : ℝ) * t ^ 5 + (120 : ℝ) * t ^ 6 + (7 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 - (10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 - (12 : ℝ) * t ^ 12 + (13 : ℝ) * t ^ 13 : ℝ)
  | 47 => ((3 : ℝ) * t - (12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 - (45 : ℝ) * t ^ 4 - (16 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 - (29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 - (46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 - (66 : ℝ) * t ^ 11 : ℝ)
  | 48 => ((1 : ℝ) - (4 : ℝ) * t + t ^ 2 + (13 : ℝ) * t ^ 3 - (24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 - (62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 - (128 : ℝ) * t ^ 8 + (164 : ℝ) * t ^ 9 + t ^ 10 - t ^ 11 + t ^ 12 - t ^ 13 + t ^ 14 - t ^ 15 + t ^ 16 : ℝ)
  | 49 => ((1 : ℝ) - (3 : ℝ) * t + (9 : ℝ) * t ^ 2 - (22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 - (86 : ℝ) * t ^ 5 + (148 : ℝ) * t ^ 6 - (203 : ℝ) * t ^ 7 - (8 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 - (10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 - (12 : ℝ) * t ^ 12 + (13 : ℝ) * t ^ 13 - (14 : ℝ) * t ^ 14 : ℝ)
  | 50 => ((3 : ℝ) * t - (12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 - (80 : ℝ) * t ^ 4 + (110 : ℝ) * t ^ 5 + (22 : ℝ) * t ^ 6 - (29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 - (46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 - (67 : ℝ) * t ^ 11 + (78 : ℝ) * t ^ 12 : ℝ)
  | 51 => ((1 : ℝ) - (4 : ℝ) * t + (16 : ℝ) * t ^ 2 - (15 : ℝ) * t ^ 3 - (24 : ℝ) * t ^ 4 + (40 : ℝ) * t ^ 5 - (62 : ℝ) * t ^ 6 + (91 : ℝ) * t ^ 7 - (128 : ℝ) * t ^ 8 + (174 : ℝ) * t ^ 9 - (219 : ℝ) * t ^ 10 - t ^ 11 + t ^ 12 - t ^ 13 + t ^ 14 - t ^ 15 + t ^ 16 - t ^ 17 : ℝ)
  | 52 => (- (2 : ℝ) * t + (9 : ℝ) * t ^ 2 - (22 : ℝ) * t ^ 3 + (46 : ℝ) * t ^ 4 - (86 : ℝ) * t ^ 5 + (148 : ℝ) * t ^ 6 - (239 : ℝ) * t ^ 7 + (322 : ℝ) * t ^ 8 + (9 : ℝ) * t ^ 9 - (10 : ℝ) * t ^ 10 + (11 : ℝ) * t ^ 11 - (12 : ℝ) * t ^ 12 + (13 : ℝ) * t ^ 13 - (14 : ℝ) * t ^ 14 + (15 : ℝ) * t ^ 15 : ℝ)
  | 53 => ((3 : ℝ) * t - (12 : ℝ) * t ^ 2 + (34 : ℝ) * t ^ 3 - (80 : ℝ) * t ^ 4 + (166 : ℝ) * t ^ 5 - (230 : ℝ) * t ^ 6 - (29 : ℝ) * t ^ 7 + (37 : ℝ) * t ^ 8 - (46 : ℝ) * t ^ 9 + (56 : ℝ) * t ^ 10 - (67 : ℝ) * t ^ 11 + (79 : ℝ) * t ^ 12 - (91 : ℝ) * t ^ 13 : ℝ)
  | _ => 0

private def K3S (n : ℕ) (t : ℝ) : ℝ :=
  t * K3P (n - 3) t + K3P (n - 7) t

private lemma K3P_rec (n : ℕ) (hn15 : 15 ≤ n) (hn53 : n ≤ 53) (t : ℝ) :
    K3P n t = 1 - t * K3P (n - 3) t - K3P (n - 7) t := by
  interval_cases n <;> simp [K3P] <;> ring

private lemma k3_S15_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 15 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 15 t = ((1 : ℝ) / 2) * u * (1 - u) ^ 4 + ((7 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 3 + ((19 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 2 + ((23 : ℝ) / 16) * u ^ 4 * (1 - u) + ((11 : ℝ) / 32) * u ^ 5 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S16_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 16 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 16 t = (1 : ℝ) * (1 - u) ^ 3 + ((5 : ℝ) / 2) * u * (1 - u) ^ 2 + ((5 : ℝ) / 2) * u ^ 2 * (1 - u) + ((5 : ℝ) / 8) * u ^ 3 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S17_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 17 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 17 t = ((1 : ℝ) / 2) * u := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S18_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 18 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 18 t = ((1 : ℝ) / 2) * u * (1 - u) ^ 5 + ((9 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 4 + ((33 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 3 + ((61 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 2 + ((57 : ℝ) / 32) * u ^ 5 * (1 - u) + ((21 : ℝ) / 64) * u ^ 6 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S19_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 19 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 19 t = (1 : ℝ) * (1 - u) ^ 4 + ((7 : ℝ) / 2) * u * (1 - u) ^ 3 + (5 : ℝ) * u ^ 2 * (1 - u) ^ 2 + ((25 : ℝ) / 8) * u ^ 3 * (1 - u) + ((7 : ℝ) / 8) * u ^ 4 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S20_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 20 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 20 t = (1 : ℝ) * u * (1 - u) + ((1 : ℝ) / 4) * u ^ 2 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S21_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 21 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 21 t = ((1 : ℝ) / 2) * u * (1 - u) ^ 6 + ((11 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 5 + ((51 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 4 + ((127 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 3 + ((179 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 2 + ((135 : ℝ) / 64) * u ^ 6 * (1 - u) + ((43 : ℝ) / 128) * u ^ 7 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S22_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 22 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 22 t = (1 : ℝ) * (1 - u) ^ 5 + ((9 : ℝ) / 2) * u * (1 - u) ^ 4 + ((17 : ℝ) / 2) * u ^ 2 * (1 - u) ^ 3 + ((65 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 2 + (4 : ℝ) * u ^ 4 * (1 - u) + ((23 : ℝ) / 32) * u ^ 5 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S23_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 23 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 23 t = (1 : ℝ) * u * (1 - u) ^ 2 + (1 : ℝ) * u ^ 2 * (1 - u) + ((3 : ℝ) / 4) * u ^ 3 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S24_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 24 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 24 t = (1 : ℝ) * (1 - u) ^ 8 + (8 : ℝ) * u * (1 - u) ^ 7 + ((111 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 6 + ((437 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 5 + ((1069 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 4 + ((1665 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 3 + ((1613 : ℝ) / 64) * u ^ 6 * (1 - u) ^ 2 + ((889 : ℝ) / 128) * u ^ 7 * (1 - u) + ((213 : ℝ) / 256) * u ^ 8 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S25_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 25 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 25 t = (1 : ℝ) * (1 - u) ^ 6 + ((11 : ℝ) / 2) * u * (1 - u) ^ 5 + (13 : ℝ) * u ^ 2 * (1 - u) ^ 4 + ((133 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 3 + ((97 : ℝ) / 8) * u ^ 4 * (1 - u) ^ 2 + ((151 : ℝ) / 32) * u ^ 5 * (1 - u) + ((13 : ℝ) / 16) * u ^ 6 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S26_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 26 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 26 t = (1 : ℝ) * u * (1 - u) ^ 3 + (2 : ℝ) * u ^ 2 * (1 - u) ^ 2 + ((15 : ℝ) / 8) * u ^ 3 * (1 - u) + ((1 : ℝ) / 4) * u ^ 4 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S27_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 27 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 27 t = (1 : ℝ) * (1 - u) ^ 9 + (8 : ℝ) * u * (1 - u) ^ 8 + ((115 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 7 + ((491 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 6 + ((1383 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 5 + ((2683 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 4 + ((3599 : ℝ) / 64) * u ^ 6 * (1 - u) ^ 3 + ((3219 : ℝ) / 128) * u ^ 7 * (1 - u) ^ 2 + ((1735 : ℝ) / 256) * u ^ 8 * (1 - u) + ((427 : ℝ) / 512) * u ^ 9 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S28_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 28 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 28 t = (1 : ℝ) * (1 - u) ^ 7 + ((13 : ℝ) / 2) * u * (1 - u) ^ 6 + ((37 : ℝ) / 2) * u ^ 2 * (1 - u) ^ 5 + ((237 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 4 + ((115 : ℝ) / 4) * u ^ 4 * (1 - u) ^ 3 + ((539 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 2 + ((177 : ℝ) / 32) * u ^ 6 * (1 - u) + ((97 : ℝ) / 128) * u ^ 7 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S29_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 29 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 29 t = (1 : ℝ) * u * (1 - u) ^ 4 + (3 : ℝ) * u ^ 2 * (1 - u) ^ 3 + ((31 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 2 + ((33 : ℝ) / 16) * u ^ 4 * (1 - u) + ((21 : ℝ) / 32) * u ^ 5 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S30_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 30 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 30 t = (1 : ℝ) * (1 - u) ^ 10 + (9 : ℝ) * u * (1 - u) ^ 9 + ((75 : ℝ) / 2) * u ^ 2 * (1 - u) ^ 8 + ((759 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 7 + ((2561 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 6 + ((5953 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 5 + ((9525 : ℝ) / 64) * u ^ 6 * (1 - u) ^ 4 + ((10193 : ℝ) / 128) * u ^ 7 * (1 - u) ^ 3 + ((6829 : ℝ) / 256) * u ^ 8 * (1 - u) ^ 2 + ((2489 : ℝ) / 512) * u ^ 9 * (1 - u) + ((341 : ℝ) / 1024) * u ^ 10 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S31_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 31 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 31 t = ((1 : ℝ) / 2) * u ^ 2 * (1 - u) ^ 6 + ((21 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 5 + ((47 : ℝ) / 8) * u ^ 4 * (1 - u) ^ 4 + ((227 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 3 + ((39 : ℝ) / 8) * u ^ 6 * (1 - u) ^ 2 + ((229 : ℝ) / 128) * u ^ 7 * (1 - u) + ((37 : ℝ) / 128) * u ^ 8 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S32_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 32 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 32 t = (1 : ℝ) * u * (1 - u) ^ 5 + (4 : ℝ) * u ^ 2 * (1 - u) ^ 4 + ((55 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 3 + ((95 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 2 + ((11 : ℝ) / 4) * u ^ 5 * (1 - u) + ((23 : ℝ) / 64) * u ^ 6 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S33_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 33 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 33 t = (1 : ℝ) * (1 - u) ^ 11 + (10 : ℝ) * u * (1 - u) ^ 10 + ((93 : ℝ) / 2) * u ^ 2 * (1 - u) ^ 9 + ((1055 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 8 + ((4035 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 7 + ((10907 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 6 + ((21319 : ℝ) / 64) * u ^ 6 * (1 - u) ^ 5 + ((30363 : ℝ) / 128) * u ^ 7 * (1 - u) ^ 4 + ((31247 : ℝ) / 256) * u ^ 8 * (1 - u) ^ 3 + ((22419 : ℝ) / 512) * u ^ 9 * (1 - u) ^ 2 + ((10183 : ℝ) / 1024) * u ^ 10 * (1 - u) + ((2219 : ℝ) / 2048) * u ^ 11 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S34_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 34 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 34 t = ((3 : ℝ) / 2) * u * (1 - u) ^ 8 + ((45 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 7 + ((291 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 6 + ((265 : ℝ) / 4) * u ^ 4 * (1 - u) ^ 5 + ((2375 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 4 + ((1671 : ℝ) / 32) * u ^ 6 * (1 - u) ^ 3 + ((2869 : ℝ) / 128) * u ^ 7 * (1 - u) ^ 2 + ((341 : ℝ) / 64) * u ^ 8 * (1 - u) + ((267 : ℝ) / 512) * u ^ 9 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S35_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 35 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 35 t = (1 : ℝ) * u * (1 - u) ^ 6 + (5 : ℝ) * u ^ 2 * (1 - u) ^ 5 + ((87 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 4 + ((205 : ℝ) / 16) * u ^ 4 * (1 - u) ^ 3 + ((139 : ℝ) / 16) * u ^ 5 * (1 - u) ^ 2 + ((99 : ℝ) / 32) * u ^ 6 * (1 - u) + ((9 : ℝ) / 16) * u ^ 7 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S36_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 36 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 36 t = (1 : ℝ) * (1 - u) ^ 12 + (11 : ℝ) * u * (1 - u) ^ 11 + ((113 : ℝ) / 2) * u ^ 2 * (1 - u) ^ 10 + ((1427 : ℝ) / 8) * u ^ 3 * (1 - u) ^ 9 + ((3075 : ℝ) / 8) * u ^ 4 * (1 - u) ^ 8 + ((9511 : ℝ) / 16) * u ^ 5 * (1 - u) ^ 7 + ((43203 : ℝ) / 64) * u ^ 6 * (1 - u) ^ 6 + ((72301 : ℝ) / 128) * u ^ 7 * (1 - u) ^ 5 + ((87773 : ℝ) / 256) * u ^ 8 * (1 - u) ^ 4 + ((74273 : ℝ) / 512) * u ^ 9 * (1 - u) ^ 3 + ((40461 : ℝ) / 1024) * u ^ 10 * (1 - u) ^ 2 + ((12025 : ℝ) / 2048) * u ^ 11 * (1 - u) + ((1237 : ℝ) / 4096) * u ^ 12 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S37_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < K3S 37 t := by
  set u : ℝ := 2 * t with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 37 t = ((3 : ℝ) / 2) * u * (1 - u) ^ 9 + ((45 : ℝ) / 4) * u ^ 2 * (1 - u) ^ 8 + ((75 : ℝ) / 2) * u ^ 3 * (1 - u) ^ 7 + ((295 : ℝ) / 4) * u ^ 4 * (1 - u) ^ 6 + ((3067 : ℝ) / 32) * u ^ 5 * (1 - u) ^ 5 + ((1393 : ℝ) / 16) * u ^ 6 * (1 - u) ^ 4 + ((7201 : ℝ) / 128) * u ^ 7 * (1 - u) ^ 3 + ((3215 : ℝ) / 128) * u ^ 8 * (1 - u) ^ 2 + ((3571 : ℝ) / 512) * u ^ 9 * (1 - u) + ((29 : ℝ) / 32) * u ^ 10 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S38_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 12 / 25) : 0 < K3S 38 t := by
  set u : ℝ := 25 * t / 12 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; positivity
  have h : K3S 38 t = (1 : ℝ) * (1 - u) ^ 8 + ((212 : ℝ) / 25) * u * (1 - u) ^ 7 + ((19024 : ℝ) / 625) * u ^ 2 * (1 - u) ^ 6 + ((958196 : ℝ) / 15625) * u ^ 3 * (1 - u) ^ 5 + ((29790154 : ℝ) / 390625) * u ^ 4 * (1 - u) ^ 4 + ((587709212 : ℝ) / 9765625) * u ^ 5 * (1 - u) ^ 3 + ((7189421752 : ℝ) / 244140625) * u ^ 6 * (1 - u) ^ 2 + ((50174437532 : ℝ) / 6103515625) * u ^ 7 * (1 - u) + ((145879517869 : ℝ) / 152587890625) * u ^ 8 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S39_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 12 / 25) : 0 < K3S 39 t := by
  set u : ℝ := 25 * t / 12 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; positivity
  have h : K3S 39 t = (1 : ℝ) * (1 - u) ^ 13 + ((301 : ℝ) / 25) * u * (1 - u) ^ 12 + ((42414 : ℝ) / 625) * u ^ 2 * (1 - u) ^ 11 + ((3693886 : ℝ) / 15625) * u ^ 3 * (1 - u) ^ 10 + ((221378539 : ℝ) / 390625) * u ^ 4 * (1 - u) ^ 9 + ((1925091099 : ℝ) / 1953125) * u ^ 5 * (1 - u) ^ 8 + ((62389265124 : ℝ) / 48828125) * u ^ 6 * (1 - u) ^ 7 + ((7622722840308 : ℝ) / 6103515625) * u ^ 7 * (1 - u) ^ 6 + ((140481347223879 : ℝ) / 152587890625) * u ^ 8 * (1 - u) ^ 5 + ((1933580164565227 : ℝ) / 3814697265625) * u ^ 9 * (1 - u) ^ 4 + ((19450372689289726 : ℝ) / 95367431640625) * u ^ 10 * (1 - u) ^ 3 + ((137078862910342638 : ℝ) / 2384185791015625) * u ^ 11 * (1 - u) ^ 2 + ((617250188362244269 : ℝ) / 59604644775390625) * u ^ 12 * (1 - u) + ((1365215195147743297 : ℝ) / 1490116119384765625) * u ^ 13 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S40_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 12 / 25) : 0 < K3S 40 t := by
  set u : ℝ := 25 * t / 12 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; positivity
  have h : K3S 40 t = ((36 : ℝ) / 25) * u * (1 - u) ^ 10 + ((7704 : ℝ) / 625) * u ^ 2 * (1 - u) ^ 9 + ((758916 : ℝ) / 15625) * u ^ 3 * (1 - u) ^ 8 + ((45300384 : ℝ) / 390625) * u ^ 4 * (1 - u) ^ 7 + ((360733608 : ℝ) / 1953125) * u ^ 5 * (1 - u) ^ 6 + ((49464581904 : ℝ) / 244140625) * u ^ 6 * (1 - u) ^ 5 + ((929300290344 : ℝ) / 6103515625) * u ^ 7 * (1 - u) ^ 4 + ((11492094487968 : ℝ) / 152587890625) * u ^ 8 * (1 - u) ^ 3 + ((85254583846932 : ℝ) / 3814697265625) * u ^ 9 * (1 - u) ^ 2 + ((60471188259768 : ℝ) / 19073486328125) * u ^ 10 * (1 - u) + ((171986229310932 : ℝ) / 2384185791015625) * u ^ 11 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S41_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 12 / 25) : 0 < K3S 41 t := by
  set u : ℝ := 25 * t / 12 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; positivity
  have h : K3S 41 t = (1 : ℝ) * (1 - u) ^ 9 + ((189 : ℝ) / 25) * u * (1 - u) ^ 8 + ((15588 : ℝ) / 625) * u ^ 2 * (1 - u) ^ 7 + ((744996 : ℝ) / 15625) * u ^ 3 * (1 - u) ^ 6 + ((23085054 : ℝ) / 390625) * u ^ 4 * (1 - u) ^ 5 + ((492463062 : ℝ) / 9765625) * u ^ 5 * (1 - u) ^ 4 + ((7444652052 : ℝ) / 244140625) * u ^ 6 * (1 - u) ^ 3 + ((78972481332 : ℝ) / 6103515625) * u ^ 7 * (1 - u) ^ 2 + ((532622974473 : ℝ) / 152587890625) * u ^ 8 * (1 - u) + ((363529454033 : ℝ) / 762939453125) * u ^ 9 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S42_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 12 / 25) : 0 < K3S 42 t := by
  set u : ℝ := 25 * t / 12 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; positivity
  have h : K3S 42 t = (1 : ℝ) * (1 - u) ^ 14 + ((326 : ℝ) / 25) * u * (1 - u) ^ 13 + ((49939 : ℝ) / 625) * u ^ 2 * (1 - u) ^ 12 + ((4754236 : ℝ) / 15625) * u ^ 3 * (1 - u) ^ 11 + ((313725689 : ℝ) / 390625) * u ^ 4 * (1 - u) ^ 10 + ((3031983794 : ℝ) / 1953125) * u ^ 5 * (1 - u) ^ 9 + ((552603614883 : ℝ) / 244140625) * u ^ 6 * (1 - u) ^ 8 + ((15422551486536 : ℝ) / 6103515625) * u ^ 7 * (1 - u) ^ 7 + ((330888473693979 : ℝ) / 152587890625) * u ^ 8 * (1 - u) ^ 6 + ((5424398428842202 : ℝ) / 3814697265625) * u ^ 9 * (1 - u) ^ 5 + ((66715389123420401 : ℝ) / 95367431640625) * u ^ 10 * (1 - u) ^ 4 + ((593618308142585788 : ℝ) / 2384185791015625) * u ^ 11 * (1 - u) ^ 3 + ((3569846881120810219 : ℝ) / 59604644775390625) * u ^ 12 * (1 - u) ^ 2 + ((12673245904203850022 : ℝ) / 1490116119384765625) * u ^ 13 * (1 - u) + ((18947670960229033561 : ℝ) / 37252902984619140625) * u ^ 14 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S43_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 12 / 25) : 0 < K3S 43 t := by
  set u : ℝ := (25 * t - 10) / 2 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 43 t = ((164252762 : ℝ) / 244140625) * (1 - u) ^ 12 + ((10162126254 : ℝ) / 1220703125) * u * (1 - u) ^ 11 + ((288534447002 : ℝ) / 6103515625) * u ^ 2 * (1 - u) ^ 10 + ((994327339938 : ℝ) / 6103515625) * u ^ 3 * (1 - u) ^ 9 + ((11580225859368 : ℝ) / 30517578125) * u ^ 4 * (1 - u) ^ 8 + ((480176083449804 : ℝ) / 762939453125) * u ^ 5 * (1 - u) ^ 7 + ((2907582139517908 : ℝ) / 3814697265625) * u ^ 6 * (1 - u) ^ 6 + ((12952703137626324 : ℝ) / 19073486328125) * u ^ 7 * (1 - u) ^ 5 + ((8426207370432898 : ℝ) / 19073486328125) * u ^ 8 * (1 - u) ^ 4 + ((19515988035654958 : ℝ) / 95367431640625) * u ^ 9 * (1 - u) ^ 3 + ((152753607784801842 : ℝ) / 2384185791015625) * u ^ 10 * (1 - u) ^ 2 + ((145108826844456354 : ℝ) / 11920928955078125) * u ^ 11 * (1 - u) + ((63258211438152372 : ℝ) / 59604644775390625) * u ^ 12 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S44_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 12 / 25) : 0 < K3S 44 t := by
  set u : ℝ := (25 * t - 10) / 2 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 44 t = ((1261103 : ℝ) / 1953125) * (1 - u) ^ 10 + ((61675448 : ℝ) / 9765625) * u * (1 - u) ^ 9 + ((1353377997 : ℝ) / 48828125) * u ^ 2 * (1 - u) ^ 8 + ((17540714208 : ℝ) / 244140625) * u ^ 3 * (1 - u) ^ 7 + ((148631779542 : ℝ) / 1220703125) * u ^ 4 * (1 - u) ^ 6 + ((859900178224 : ℝ) / 6103515625) * u ^ 5 * (1 - u) ^ 5 + ((3437636610298 : ℝ) / 30517578125) * u ^ 6 * (1 - u) ^ 4 + ((9368977015072 : ℝ) / 152587890625) * u ^ 7 * (1 - u) ^ 3 + ((16642320453483 : ℝ) / 762939453125) * u ^ 8 * (1 - u) ^ 2 + ((17374845645592 : ℝ) / 3814697265625) * u ^ 9 * (1 - u) + ((8081381746121 : ℝ) / 19073486328125) * u ^ 10 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S45_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 12 / 25) : 0 < K3S 45 t := by
  set u : ℝ := (25 * t - 10) / 2 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 45 t = ((3534942398 : ℝ) / 30517578125) * (1 - u) ^ 15 + ((56315093328 : ℝ) / 30517578125) * u * (1 - u) ^ 14 + ((2091843287674 : ℝ) / 152587890625) * u ^ 2 * (1 - u) ^ 13 + ((48073760074532 : ℝ) / 762939453125) * u ^ 3 * (1 - u) ^ 12 + ((30581379443862 : ℝ) / 152587890625) * u ^ 4 * (1 - u) ^ 11 + ((44568096798403064 : ℝ) / 95367431640625) * u ^ 5 * (1 - u) ^ 10 + ((78714585246708266 : ℝ) / 95367431640625) * u ^ 6 * (1 - u) ^ 9 + ((536188676370622908 : ℝ) / 476837158203125) * u ^ 7 * (1 - u) ^ 8 + ((2840828346240113954 : ℝ) / 2384185791015625) * u ^ 8 * (1 - u) ^ 7 + ((2341572216539077088 : ℝ) / 2384185791015625) * u ^ 9 * (1 - u) ^ 6 + ((186149733121303502934 : ℝ) / 298023223876953125) * u ^ 10 * (1 - u) ^ 5 + ((89712607039641927388 : ℝ) / 298023223876953125) * u ^ 11 * (1 - u) ^ 4 + ((158586587837501890834 : ℝ) / 1490116119384765625) * u ^ 12 * (1 - u) ^ 3 + ((194158428449098281272 : ℝ) / 7450580596923828125) * u ^ 13 * (1 - u) ^ 2 + ((29444338284481119718 : ℝ) / 7450580596923828125) * u ^ 14 * (1 - u) + ((260607442227251597268 : ℝ) / 931322574615478515625) * u ^ 15 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S46_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 12 / 25) : 0 < K3S 46 t := by
  set u : ℝ := (25 * t - 10) / 2 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 46 t = ((453657314 : ℝ) / 1220703125) * (1 - u) ^ 13 + ((28553643632 : ℝ) / 6103515625) * u * (1 - u) ^ 12 + ((824926350592 : ℝ) / 30517578125) * u ^ 2 * (1 - u) ^ 11 + ((14470115776604 : ℝ) / 152587890625) * u ^ 3 * (1 - u) ^ 10 + ((34344761104602 : ℝ) / 152587890625) * u ^ 4 * (1 - u) ^ 9 + ((1453563788372868 : ℝ) / 3814697265625) * u ^ 5 * (1 - u) ^ 8 + ((9008383953457424 : ℝ) / 19073486328125) * u ^ 6 * (1 - u) ^ 7 + ((41258671123816024 : ℝ) / 95367431640625) * u ^ 7 * (1 - u) ^ 6 + ((139022046003795718 : ℝ) / 476837158203125) * u ^ 8 * (1 - u) ^ 5 + ((67607541307307352 : ℝ) / 476837158203125) * u ^ 9 * (1 - u) ^ 4 + ((570036935799400304 : ℝ) / 11920928955078125) * u ^ 10 * (1 - u) ^ 3 + ((618368561890817292 : ℝ) / 59604644775390625) * u ^ 11 * (1 - u) ^ 2 + ((369961211350660182 : ℝ) / 298023223876953125) * u ^ 12 * (1 - u) + ((81058124283881364 : ℝ) / 1490116119384765625) * u ^ 13 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S47_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 9 / 20) : 0 < K3S 47 t := by
  set u : ℝ := 20 * t - 8 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 47 t = ((39157623 : ℝ) / 48828125) * (1 - u) ^ 11 + ((1752656961 : ℝ) / 195312500) * u * (1 - u) ^ 10 + ((446087742 : ℝ) / 9765625) * u ^ 2 * (1 - u) ^ 9 + ((43634455911 : ℝ) / 312500000) * u ^ 3 * (1 - u) ^ 8 + ((711935531333 : ℝ) / 2500000000) * u ^ 4 * (1 - u) ^ 7 + ((2543024024829 : ℝ) / 6250000000) * u ^ 5 * (1 - u) ^ 6 + ((10389617656173 : ℝ) / 25000000000) * u ^ 6 * (1 - u) ^ 5 + ((48549405388249 : ℝ) / 160000000000) * u ^ 7 * (1 - u) ^ 4 + ((99331000259279 : ℝ) / 640000000000) * u ^ 8 * (1 - u) ^ 3 + ((67794960575513 : ℝ) / 1280000000000) * u ^ 9 * (1 - u) ^ 2 + ((138917851483093 : ℝ) / 12800000000000) * u ^ 10 * (1 - u) + ((103587182373337 : ℝ) / 102400000000000) * u ^ 11 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S48_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 9 / 20) : 0 < K3S 48 t := by
  set u : ℝ := 20 * t - 8 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 48 t = ((146251990204 : ℝ) / 152587890625) * (1 - u) ^ 16 + ((2339213317217 : ℝ) / 152587890625) * u * (1 - u) ^ 15 + ((56109349065069 : ℝ) / 488281250000) * u ^ 2 * (1 - u) ^ 14 + ((1046549272868779 : ℝ) / 1953125000000) * u ^ 3 * (1 - u) ^ 13 + ((3397828338292549 : ℝ) / 1953125000000) * u ^ 4 * (1 - u) ^ 12 + ((162891620902911901 : ℝ) / 39062500000000) * u ^ 5 * (1 - u) ^ 11 + ((1192753336773616047 : ℝ) / 156250000000000) * u ^ 6 * (1 - u) ^ 10 + ((5443069625433703621 : ℝ) / 500000000000000) * u ^ 7 * (1 - u) ^ 9 + ((190974219559709927 : ℝ) / 15625000000000) * u ^ 8 * (1 - u) ^ 8 + ((21679204672139207281 : ℝ) / 2000000000000000) * u ^ 9 * (1 - u) ^ 7 + ((1210935135914206280493 : ℝ) / 160000000000000000) * u ^ 10 * (1 - u) ^ 6 + ((2634525736401679826461 : ℝ) / 640000000000000000) * u ^ 11 * (1 - u) ^ 5 + ((875411915084515941741 : ℝ) / 512000000000000000) * u ^ 12 * (1 - u) ^ 4 + ((1073699943125736305121 : ℝ) / 2048000000000000000) * u ^ 13 * (1 - u) ^ 3 + ((916824983218268021989 : ℝ) / 8192000000000000000) * u ^ 14 * (1 - u) ^ 2 + ((2434755137970811046077 : ℝ) / 163840000000000000000) * u ^ 15 * (1 - u) + ((605951778229265528739 : ℝ) / 655360000000000000000) * u ^ 16 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S49_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 9 / 20) : 0 < K3S 49 t := by
  set u : ℝ := 20 * t - 8 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 49 t = ((3668515946 : ℝ) / 6103515625) * (1 - u) ^ 14 + ((208353294163 : ℝ) / 24414062500) * u * (1 - u) ^ 13 + ((5496841666119 : ℝ) / 97656250000) * u ^ 2 * (1 - u) ^ 12 + ((44644601358751 : ℝ) / 195312500000) * u ^ 3 * (1 - u) ^ 11 + ((498840938842343 : ℝ) / 781250000000) * u ^ 4 * (1 - u) ^ 10 + ((4055977514104397 : ℝ) / 3125000000000) * u ^ 5 * (1 - u) ^ 9 + ((24748068746238291 : ℝ) / 12500000000000) * u ^ 6 * (1 - u) ^ 8 + ((230237785897532991 : ℝ) / 100000000000000) * u ^ 7 * (1 - u) ^ 7 + ((410236472414412889 : ℝ) / 200000000000000) * u ^ 8 * (1 - u) ^ 6 + ((2229081539015264279 : ℝ) / 1600000000000000) * u ^ 9 * (1 - u) ^ 5 + ((1136236962980981551 : ℝ) / 1600000000000000) * u ^ 10 * (1 - u) ^ 4 + ((6743965735697367337 : ℝ) / 25600000000000000) * u ^ 11 * (1 - u) ^ 3 + ((3442202540729050803 : ℝ) / 51200000000000000) * u ^ 12 * (1 - u) ^ 2 + ((4327740355414433223 : ℝ) / 409600000000000000) * u ^ 13 * (1 - u) + ((631994058389460357 : ℝ) / 819200000000000000) * u ^ 14 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S50_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 9 / 20) : 0 < K3S 50 t := by
  set u : ℝ := 20 * t - 8 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 50 t = ((99228867 : ℝ) / 244140625) * (1 - u) ^ 12 + ((4559732753 : ℝ) / 976562500) * u * (1 - u) ^ 11 + ((23893824407 : ℝ) / 976562500) * u ^ 2 * (1 - u) ^ 10 + ((120739845607 : ℝ) / 1562500000) * u ^ 3 * (1 - u) ^ 9 + ((511427938427 : ℝ) / 3125000000) * u ^ 4 * (1 - u) ^ 8 + ((30569912254299 : ℝ) / 125000000000) * u ^ 5 * (1 - u) ^ 7 + ((64445755352 : ℝ) / 244140625) * u ^ 6 * (1 - u) ^ 6 + ((827606012876177 : ℝ) / 4000000000000) * u ^ 7 * (1 - u) ^ 5 + ((372862228565383 : ℝ) / 3200000000000) * u ^ 8 * (1 - u) ^ 4 + ((292966216594593 : ℝ) / 6400000000000) * u ^ 9 * (1 - u) ^ 3 + ((1513934978407389 : ℝ) / 128000000000000) * u ^ 10 * (1 - u) ^ 2 + ((1827459129227247 : ℝ) / 1024000000000000) * u ^ 11 * (1 - u) + ((238659346140071 : ℝ) / 2048000000000000) * u ^ 12 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S51_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 9 / 20) : 0 < K3S 51 t := by
  set u : ℝ := 20 * t - 8 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 51 t = ((282992894592 : ℝ) / 762939453125) * (1 - u) ^ 17 + ((4881468496982 : ℝ) / 762939453125) * u * (1 - u) ^ 16 + ((317153939964749 : ℝ) / 6103515625000) * u ^ 2 * (1 - u) ^ 15 + ((2576982673145571 : ℝ) / 9765625000000) * u ^ 3 * (1 - u) ^ 14 + ((2291292798492967 : ℝ) / 2441406250000) * u ^ 4 * (1 - u) ^ 13 + ((484520593489761493 : ℝ) / 195312500000000) * u ^ 5 * (1 - u) ^ 12 + ((3942532051414842047 : ℝ) / 781250000000000) * u ^ 6 * (1 - u) ^ 11 + ((100870636691610832973 : ℝ) / 12500000000000000) * u ^ 7 * (1 - u) ^ 10 + ((6418279093043109639 : ℝ) / 625000000000000) * u ^ 8 * (1 - u) ^ 9 + ((209188673965156581049 : ℝ) / 20000000000000000) * u ^ 9 * (1 - u) ^ 8 + ((6821034051162534425309 : ℝ) / 800000000000000000) * u ^ 10 * (1 - u) ^ 7 + ((17699732505127654135141 : ℝ) / 3200000000000000000) * u ^ 11 * (1 - u) ^ 6 + ((36102176551022965894441 : ℝ) / 12800000000000000000) * u ^ 12 * (1 - u) ^ 5 + ((11333620244124448914089 : ℝ) / 10240000000000000000) * u ^ 13 * (1 - u) ^ 4 + ((13220793219633457209933 : ℝ) / 40960000000000000000) * u ^ 14 * (1 - u) ^ 3 + ((53999405335674316918341 : ℝ) / 819200000000000000000) * u ^ 15 * (1 - u) ^ 2 + ((27580445619373769527829 : ℝ) / 3276800000000000000000) * u ^ 16 * (1 - u) + ((6631651883904610241349 : ℝ) / 13107200000000000000000) * u ^ 17 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_S52_pos (t : ℝ) (htlo : 2 / 5 < t) (hthi : t ≤ 9 / 20) : 0 < K3S 52 t := by
  set u : ℝ := 20 * t - 8 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; linarith
  have h : K3S 52 t = ((6370527017 : ℝ) / 6103515625) * (1 - u) ^ 15 + ((189953290901 : ℝ) / 12207031250) * u * (1 - u) ^ 14 + ((10568760198891 : ℝ) / 97656250000) * u ^ 2 * (1 - u) ^ 13 + ((90968794881909 : ℝ) / 195312500000) * u ^ 3 * (1 - u) ^ 12 + ((1083687818417267 : ℝ) / 781250000000) * u ^ 4 * (1 - u) ^ 11 + ((9462753447708977 : ℝ) / 3125000000000) * u ^ 5 * (1 - u) ^ 10 + ((62566489304419939 : ℝ) / 12500000000000) * u ^ 6 * (1 - u) ^ 9 + ((637910775739816299 : ℝ) / 100000000000000) * u ^ 7 * (1 - u) ^ 8 + ((631965801513585413 : ℝ) / 100000000000000) * u ^ 8 * (1 - u) ^ 7 + ((7786328472813082951 : ℝ) / 1600000000000000) * u ^ 9 * (1 - u) ^ 6 + ((2311137152398885979 : ℝ) / 800000000000000) * u ^ 10 * (1 - u) ^ 5 + ((33236006347057490473 : ℝ) / 25600000000000000) * u ^ 11 * (1 - u) ^ 4 + ((21889255397674599217 : ℝ) / 51200000000000000) * u ^ 12 * (1 - u) ^ 3 + ((39887852923423145107 : ℝ) / 409600000000000000) * u ^ 13 * (1 - u) ^ 2 + ((5619276605098926779 : ℝ) / 409600000000000000) * u ^ 14 * (1 - u) + ((5904824649719398909 : ℝ) / 6553600000000000000) * u ^ 15 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [h]
  positivity

private lemma k3_leaf_I1 (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 43 / 100) : 1 < K3S 38 t := by
  set u : ℝ := 100 * t / 43 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have hup : 0 < u := by rw [hu_def]; positivity
  have h : K3S 38 t - 1 = ((43 : ℝ) / 100) * u * (1 - u) ^ 7 + ((1419 : ℝ) / 625) * u ^ 2 * (1 - u) ^ 6 + ((5148949 : ℝ) / 1000000) * u ^ 3 * (1 - u) ^ 5 + ((636267689 : ℝ) / 100000000) * u ^ 4 * (1 - u) ^ 4 + ((1423259709 : ℝ) / 312500000) * u ^ 5 * (1 - u) ^ 3 + ((905825939661 : ℝ) / 500000000000) * u ^ 6 * (1 - u) ^ 2 + ((35720050946503 : ℝ) / 100000000000000) * u ^ 7 * (1 - u) + ((4717859929583 : ℝ) / 1250000000000000) * u ^ 8 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [← sub_pos]
  rw [h]
  positivity

private lemma k3_leaf_I2 (t : ℝ) (htlo : 43 / 100 ≤ t) (hthi : t ≤ 9 / 20) : 1 < K3S 53 t := by
  set u : ℝ := 50 * t - 43 / 2 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have h : K3S 53 t - 1 = ((2540711129213223177579213 : ℝ) / 100000000000000000000000000) * (1 - u) ^ 13 + ((9251089693657789841861467 : ℝ) / 20000000000000000000000000) * u * (1 - u) ^ 12 + ((7176361174875409067281843 : ℝ) / 2000000000000000000000000) * u ^ 2 * (1 - u) ^ 11 + ((6483714070572308276818513 : ℝ) / 400000000000000000000000) * u ^ 3 * (1 - u) ^ 10 + ((1546844393295711273591859 : ℝ) / 32000000000000000000000) * u ^ 4 * (1 - u) ^ 9 + ((3245325875463623688660033 : ℝ) / 32000000000000000000000) * u ^ 5 * (1 - u) ^ 8 + ((247825124233223453387073 : ℝ) / 1600000000000000000000) * u ^ 6 * (1 - u) ^ 7 + ((56009316277640511483939 : ℝ) / 320000000000000000000) * u ^ 7 * (1 - u) ^ 6 + ((37564170445929761038331 : ℝ) / 256000000000000000000) * u ^ 8 * (1 - u) ^ 5 + ((924813963207082102537 : ℝ) / 10240000000000000000) * u ^ 9 * (1 - u) ^ 4 + ((203399412683062075291 : ℝ) / 5120000000000000000) * u ^ 10 * (1 - u) ^ 3 + ((12123836806688037849 : ℝ) / 1024000000000000000) * u ^ 11 * (1 - u) ^ 2 + ((878488518068514969 : ℝ) / 409600000000000000) * u ^ 12 * (1 - u) + ((14620997605251159 : ℝ) / 81920000000000000) * u ^ 13 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [← sub_pos]
  rw [h]
  have hpos : 0 < ((2540711129213223177579213 : ℝ) / 100000000000000000000000000) * (1 - u) ^ 13 + ((9251089693657789841861467 : ℝ) / 20000000000000000000000000) * u * (1 - u) ^ 12 + ((7176361174875409067281843 : ℝ) / 2000000000000000000000000) * u ^ 2 * (1 - u) ^ 11 + ((6483714070572308276818513 : ℝ) / 400000000000000000000000) * u ^ 3 * (1 - u) ^ 10 + ((1546844393295711273591859 : ℝ) / 32000000000000000000000) * u ^ 4 * (1 - u) ^ 9 + ((3245325875463623688660033 : ℝ) / 32000000000000000000000) * u ^ 5 * (1 - u) ^ 8 + ((247825124233223453387073 : ℝ) / 1600000000000000000000) * u ^ 6 * (1 - u) ^ 7 + ((56009316277640511483939 : ℝ) / 320000000000000000000) * u ^ 7 * (1 - u) ^ 6 + ((37564170445929761038331 : ℝ) / 256000000000000000000) * u ^ 8 * (1 - u) ^ 5 + ((924813963207082102537 : ℝ) / 10240000000000000000) * u ^ 9 * (1 - u) ^ 4 + ((203399412683062075291 : ℝ) / 5120000000000000000) * u ^ 10 * (1 - u) ^ 3 + ((12123836806688037849 : ℝ) / 1024000000000000000) * u ^ 11 * (1 - u) ^ 2 + ((878488518068514969 : ℝ) / 409600000000000000) * u ^ 12 * (1 - u) + ((14620997605251159 : ℝ) / 81920000000000000) * u ^ 13 := by
    by_cases hu0eq : u = 0
    · rw [hu0eq]
      norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0eq)
      by_cases hu1eq : u = 1
      · rw [hu1eq]
        norm_num
      · have h1up : 0 < 1 - u := lt_of_le_of_ne hu1 (by intro hz; apply hu1eq; linarith)
        positivity
  exact hpos

private lemma k3_leaf_I3 (t : ℝ) (htlo : 9 / 20 ≤ t) (hthi : t ≤ 17 / 36) : 1 < K3S 47 t := by
  set u : ℝ := 45 * t - 81 / 4 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have h : K3S 47 t - 1 = ((1187182373337 : ℝ) / 102400000000000) * (1 - u) ^ 11 + ((15333055461881 : ℝ) / 61440000000000) * u * (1 - u) ^ 10 + ((207068633695429 : ℝ) / 110592000000000) * u ^ 2 * (1 - u) ^ 9 + ((4499704499638613 : ℝ) / 597196800000000) * u ^ 3 * (1 - u) ^ 8 + ((1134317906314069 : ℝ) / 59719680000000) * u ^ 4 * (1 - u) ^ 7 + ((31165159005971879 : ℝ) / 967458816000000) * u ^ 5 * (1 - u) ^ 6 + ((66112666857153247 : ℝ) / 1741425868800000) * u ^ 6 * (1 - u) ^ 5 + ((98173796804091253 : ℝ) / 3134566563840000) * u ^ 7 * (1 - u) ^ 4 + ((200961922730149661 : ℝ) / 11284439629824000) * u ^ 8 * (1 - u) ^ 3 + ((27091209515659691 : ℝ) / 4062398266736640) * u ^ 9 * (1 - u) ^ 2 + ((10848239754648935 : ℝ) / 7312316880125952) * u ^ 10 * (1 - u) + ((3264048718568635 : ℝ) / 21936950640377856) * u ^ 11 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [← sub_pos]
  rw [h]
  have hpos : 0 < ((1187182373337 : ℝ) / 102400000000000) * (1 - u) ^ 11 + ((15333055461881 : ℝ) / 61440000000000) * u * (1 - u) ^ 10 + ((207068633695429 : ℝ) / 110592000000000) * u ^ 2 * (1 - u) ^ 9 + ((4499704499638613 : ℝ) / 597196800000000) * u ^ 3 * (1 - u) ^ 8 + ((1134317906314069 : ℝ) / 59719680000000) * u ^ 4 * (1 - u) ^ 7 + ((31165159005971879 : ℝ) / 967458816000000) * u ^ 5 * (1 - u) ^ 6 + ((66112666857153247 : ℝ) / 1741425868800000) * u ^ 6 * (1 - u) ^ 5 + ((98173796804091253 : ℝ) / 3134566563840000) * u ^ 7 * (1 - u) ^ 4 + ((200961922730149661 : ℝ) / 11284439629824000) * u ^ 8 * (1 - u) ^ 3 + ((27091209515659691 : ℝ) / 4062398266736640) * u ^ 9 * (1 - u) ^ 2 + ((10848239754648935 : ℝ) / 7312316880125952) * u ^ 10 * (1 - u) + ((3264048718568635 : ℝ) / 21936950640377856) * u ^ 11 := by
    by_cases hu0eq : u = 0
    · rw [hu0eq]
      norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0eq)
      by_cases hu1eq : u = 1
      · rw [hu1eq]
        norm_num
      · have h1up : 0 < 1 - u := lt_of_le_of_ne hu1 (by intro hz; apply hu1eq; linarith)
        positivity
  exact hpos

private lemma k3_leaf_I4 (t : ℝ) (htlo : 17 / 36 ≤ t) (hthi : t ≤ 12 / 25) : 1 < K3S 43 t := by
  set u : ℝ := (900 * t - 425) / 7 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have h : K3S 43 t - 1 = ((422905933707311 : ℝ) / 49358138940850176) * (1 - u) ^ 12 + ((505379075770875533 : ℝ) / 3290542596056678400) * u * (1 - u) ^ 11 + ((1286353475039658569 : ℝ) / 1142549512519680000) * u ^ 2 * (1 - u) ^ 10 + ((2484228199602533381 : ℝ) / 528958107648000000) * u ^ 3 * (1 - u) ^ 9 + ((875030305121259551 : ℝ) / 68874753600000000) * u ^ 4 * (1 - u) ^ 8 + ((18191464096255129681 : ℝ) / 765275040000000000) * u ^ 5 * (1 - u) ^ 7 + ((2814706614906349961 : ℝ) / 88573500000000000) * u ^ 6 * (1 - u) ^ 6 + ((11340932021980617289 : ℝ) / 369056250000000000) * u ^ 7 * (1 - u) ^ 5 + ((2742658624080051403 : ℝ) / 128144531250000000) * u ^ 8 * (1 - u) ^ 4 + ((933983349360728071 : ℝ) / 88989257812500000) * u ^ 9 * (1 - u) ^ 3 + ((15772625760243577 : ℝ) / 4577636718750000) * u ^ 10 * (1 - u) ^ 2 + ((19478671835848817 : ℝ) / 28610229492187500) * u ^ 11 * (1 - u) + ((3653566662761747 : ℝ) / 59604644775390625) * u ^ 12 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [← sub_pos]
  rw [h]
  have hpos : 0 < ((422905933707311 : ℝ) / 49358138940850176) * (1 - u) ^ 12 + ((505379075770875533 : ℝ) / 3290542596056678400) * u * (1 - u) ^ 11 + ((1286353475039658569 : ℝ) / 1142549512519680000) * u ^ 2 * (1 - u) ^ 10 + ((2484228199602533381 : ℝ) / 528958107648000000) * u ^ 3 * (1 - u) ^ 9 + ((875030305121259551 : ℝ) / 68874753600000000) * u ^ 4 * (1 - u) ^ 8 + ((18191464096255129681 : ℝ) / 765275040000000000) * u ^ 5 * (1 - u) ^ 7 + ((2814706614906349961 : ℝ) / 88573500000000000) * u ^ 6 * (1 - u) ^ 6 + ((11340932021980617289 : ℝ) / 369056250000000000) * u ^ 7 * (1 - u) ^ 5 + ((2742658624080051403 : ℝ) / 128144531250000000) * u ^ 8 * (1 - u) ^ 4 + ((933983349360728071 : ℝ) / 88989257812500000) * u ^ 9 * (1 - u) ^ 3 + ((15772625760243577 : ℝ) / 4577636718750000) * u ^ 10 * (1 - u) ^ 2 + ((19478671835848817 : ℝ) / 28610229492187500) * u ^ 11 * (1 - u) + ((3653566662761747 : ℝ) / 59604644775390625) * u ^ 12 := by
    by_cases hu0eq : u = 0
    · rw [hu0eq]
      norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0eq)
      by_cases hu1eq : u = 1
      · rw [hu1eq]
        norm_num
      · have h1up : 0 < 1 - u := lt_of_le_of_ne hu1 (by intro hz; apply hu1eq; linarith)
        positivity
  exact hpos

private lemma k3_leaf_I5 (t : ℝ) (htlo : 12 / 25 ≤ t) (hthi : t ≤ 1 / 2) : 1 < K3S 33 t := by
  set u : ℝ := 50 * t - 24 with hu_def
  have hu0 : 0 ≤ u := by rw [hu_def]; linarith
  have hu1 : 0 ≤ 1 - u := by rw [hu_def]; linarith
  have h : K3S 33 t - 1 = ((25321476110088 : ℝ) / 2384185791015625) * (1 - u) ^ 11 + ((17530220811983 : ℝ) / 95367431640625) * u * (1 - u) ^ 10 + ((9610952629789 : ℝ) / 7629394531250) * u ^ 2 * (1 - u) ^ 9 + ((5881765001063 : ℝ) / 1220703125000) * u ^ 3 * (1 - u) ^ 8 + ((1147451157063 : ℝ) / 97656250000) * u ^ 4 * (1 - u) ^ 7 + ((152013883331 : ℝ) / 7812500000) * u ^ 5 * (1 - u) ^ 6 + ((14072298979 : ℝ) / 625000000) * u ^ 6 * (1 - u) ^ 5 + ((915147771 : ℝ) / 50000000) * u ^ 7 * (1 - u) ^ 4 + ((41119619 : ℝ) / 4000000) * u ^ 8 * (1 - u) ^ 3 + ((1218859 : ℝ) / 320000) * u ^ 9 * (1 - u) ^ 2 + ((21491 : ℝ) / 25600) * u ^ 10 * (1 - u) + ((171 : ℝ) / 2048) * u ^ 11 := by
    simp [K3S, K3P, hu_def] <;> ring
  rw [← sub_pos]
  rw [h]
  have hpos : 0 < ((25321476110088 : ℝ) / 2384185791015625) * (1 - u) ^ 11 + ((17530220811983 : ℝ) / 95367431640625) * u * (1 - u) ^ 10 + ((9610952629789 : ℝ) / 7629394531250) * u ^ 2 * (1 - u) ^ 9 + ((5881765001063 : ℝ) / 1220703125000) * u ^ 3 * (1 - u) ^ 8 + ((1147451157063 : ℝ) / 97656250000) * u ^ 4 * (1 - u) ^ 7 + ((152013883331 : ℝ) / 7812500000) * u ^ 5 * (1 - u) ^ 6 + ((14072298979 : ℝ) / 625000000) * u ^ 6 * (1 - u) ^ 5 + ((915147771 : ℝ) / 50000000) * u ^ 7 * (1 - u) ^ 4 + ((41119619 : ℝ) / 4000000) * u ^ 8 * (1 - u) ^ 3 + ((1218859 : ℝ) / 320000) * u ^ 9 * (1 - u) ^ 2 + ((21491 : ℝ) / 25600) * u ^ 10 * (1 - u) + ((171 : ℝ) / 2048) * u ^ 11 := by
    by_cases hu0eq : u = 0
    · rw [hu0eq]
      norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0eq)
      by_cases hu1eq : u = 1
      · rw [hu1eq]
        norm_num
      · have h1up : 0 < 1 - u := lt_of_le_of_ne hu1 (by intro hz; apply hu1eq; linarith)
        positivity
  exact hpos

open Polynomial

private def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then q (n - d) else 0

private lemma k3_coeff (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 3 n + prev Q.coeff 7 n := by
  simp only [prev, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', one_mul]
  ring

private lemma eq_one_sub_of_binary {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    (h : q + s = 0 ∨ q + s = 1) : q = 1 - s := by
  rcases h with h | h
  · linarith
  · linarith

private lemma false_of_binary_of_gt_one {q s : ℝ} (hq : 0 ≤ q) (hs : 1 < s)
    (h : q + s = 0 ∨ q + s = 1) : False := by
  rcases h with h | h <;> linarith

private lemma k3_early (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1) :
    Q.coeff 1 = 0 ∧ Q.coeff 3 = 1 - t ∧ Q.coeff 4 = 0 ∧ Q.coeff 7 = 0 ∧
      Q.coeff 6 = 1 - t + t ^ 2 ∧ (Q.coeff 2 = 0 ∨ Q.coeff 2 = 1) ∧
      (Q.coeff 5 + t * Q.coeff 2 = 0 ∨ Q.coeff 5 + t * Q.coeff 2 = 1) := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  have hq1mem : q 1 = 0 ∨ q 1 = 1 := by
    have h := hrec 1
    have hp3 : prev q 3 1 = 0 := by simp [prev]
    have hp7 : prev q 7 1 = 0 := by simp [prev]
    simpa [hp3, hp7] using h
  have hq2mem : q 2 = 0 ∨ q 2 = 1 := by
    have h := hrec 2
    have hp3 : prev q 3 2 = 0 := by simp [prev]
    have hp7 : prev q 7 2 = 0 := by simp [prev]
    simpa [hp3, hp7] using h
  have hq3 : q 3 = 1 - t := by
    have h := hrec 3
    have hp3 : prev q 3 3 = q 0 := by simp [prev]
    have hp7 : prev q 7 3 = 0 := by simp [prev]
    rw [hp3, hp7, hq0] at h
    have h' : q 3 + t = 0 ∨ q 3 + t = 1 := by simpa using h
    simpa using eq_one_sub_of_binary (hqnn 3) ht0 h'
  have hq6 : q 6 = 1 - t + t ^ 2 := by
    have h := hrec 6
    have hp3 : prev q 3 6 = q 3 := by simp [prev]
    have hp7 : prev q 7 6 = 0 := by simp [prev]
    rw [hp3, hp7, hq3] at h
    have h' : q 6 + t * (1 - t) = 0 ∨ q 6 + t * (1 - t) = 1 := by
      simpa [add_assoc] using h
    have htpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have heq : q 6 = 1 - t * (1 - t) :=
      eq_one_sub_of_binary (hqnn 6) htpos h'
    rw [heq]
    ring
  have hq4 : q 4 = 0 := by
    have h := hrec 4
    have hp3 : prev q 3 4 = q 1 := by simp [prev]
    have hp7 : prev q 7 4 = 0 := by simp [prev]
    rw [hp3, hp7] at h
    have h7 := hrec 7
    have hp37 : prev q 3 7 = q 4 := by simp [prev]
    have hp77 : prev q 7 7 = q 0 := by simp [prev]
    rw [hp37, hp77, hq0] at h7
    have hq7z : q 7 = 0 ∧ q 4 = 0 := by
      have hq7nn := hqnn 7
      have hq4nn := hqnn 4
      have htq4 : 0 ≤ t * q 4 := mul_nonneg ht0.le hq4nn
      constructor
      · rcases h7 with h7 | h7
        · exfalso; linarith
        · linarith
      · rcases h7 with h7 | h7
        · exfalso; linarith
        · have htq40 : t * q 4 = 0 := by linarith
          exact (mul_eq_zero.mp htq40).resolve_left (ne_of_gt ht0)
    exact hq7z.2
  have hq7 : q 7 = 0 := by
    have h7 := hrec 7
    have hp37 : prev q 3 7 = q 4 := by simp [prev]
    have hp77 : prev q 7 7 = q 0 := by simp [prev]
    rw [hp37, hp77, hq0, hq4] at h7
    have h7' : q 7 + 1 = 0 ∨ q 7 + 1 = 1 := by simpa using h7
    rcases h7' with h | h
    · linarith [hqnn 7]
    · linarith
  have hq1 : q 1 = 0 := by
    rcases hq1mem with h | h
    · exact h
    · exfalso
      have hq1case : q 1 = 1 := h
      have h := hrec 4
      have hp3 : prev q 3 4 = q 1 := by simp [prev]
      have hp7 : prev q 7 4 = 0 := by simp [prev]
      rw [hp3, hp7, hq4, hq1case] at h
      norm_num at h
      rcases h with h0 | h1
      · linarith
      · linarith
  have hq5rel : q 5 + t * q 2 = 0 ∨ q 5 + t * q 2 = 1 := by
    have h := hrec 5
    have hp3 : prev q 3 5 = q 2 := by simp [prev]
    have hp7 : prev q 7 5 = 0 := by simp [prev]
    simpa [hp3, hp7] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [q] using hq1
  · simpa [q] using hq3
  · simpa [q] using hq4
  · simpa [q] using hq7
  · simpa [q] using hq6
  · simpa [q] using hq2mem
  · simpa [q] using hq5rel

private lemma k3_q10 (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1) :
    Q.coeff 10 = t := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq7, hq6, hq2mem, hq5rel⟩ :=
    k3_early Q hQnn hQ0 t ht0 ht1 hR
  have hq3q : q 3 = 1 - t := hq3
  have hq7q : q 7 = 0 := hq7
  have h := hrec 10
  have hp3 : prev q 3 10 = q 7 := by simp [prev]
  have hp7 : prev q 7 10 = q 3 := by simp [prev]
  rw [hp3, hp7, hq7q, hq3q] at h
  have h' : q 10 + (1 - t) = 0 ∨ q 10 + (1 - t) = 1 := by
    simpa [add_assoc] using h
  have heq := eq_one_sub_of_binary (hqnn 10) (by linarith : 0 < 1 - t) h'
  have : q 10 = t := by linarith
  exact this

lemma k3_high (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (ht : 1 / 2 < t) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq7, hq6, hq2mem, hq5rel⟩ :=
    k3_early Q hQnn hQ0 t ht0 ht1 hR
  have hq6q : q 6 = 1 - t + t ^ 2 := hq6
  have hq10q : q 10 = t := k3_q10 Q hQnn hQ0 t ht0 ht1 hR
  have h13 := hrec 13
  have hp3 : prev q 3 13 = q 10 := by simp [prev]
  have hp7 : prev q 7 13 = q 6 := by simp [prev]
  rw [hp3, hp7, hq10q, hq6q] at h13
  have h13' : q 13 + (t * t + (1 - t + t ^ 2)) = 0 ∨
      q 13 + (t * t + (1 - t + t ^ 2)) = 1 := by
    simpa [add_assoc] using h13
  have hs : 1 < t * t + (1 - t + t ^ 2) := by
    have hpos : 0 < t * (2 * t - 1) := mul_pos ht0 (by linarith)
    nlinarith
  exact false_of_binary_of_gt_one (hqnn 13) hs h13'

private lemma k3_tail_kill
    (q : ℕ → ℝ) (hqnn : ∀ n, 0 ≤ q n) (t : ℝ)
    (hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1)
    (N : ℕ) (hN15 : 15 ≤ N) (hN53 : N ≤ 53)
    (hinit : ∀ n < 15, q n = K3P n t)
    (hpos : ∀ j, 15 ≤ j → j < N → 0 < K3S j t)
    (hleaf : 1 < K3S N t) : False := by
  have hrecg : ∀ n, q n + (t * prev q 3 n + prev q 7 n) = 0 ∨
      q n + (t * prev q 3 n + prev q 7 n) = 1 := by
    intro n
    simpa [add_assoc] using hrec n
  have hqP : ∀ n, n < N → q n = K3P n t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      by_cases hn15 : n < 15
      · exact hinit n hn15
      · have hn15' : 15 ≤ n := by omega
        have hp3 : prev q 3 n = q (n - 3) := by
          have h3 : 3 ≤ n := by omega
          simp [prev, h3]
        have hp7 : prev q 7 n = q (n - 7) := by
          have h7 : 7 ≤ n := by omega
          simp [prev, h7]
        have hq3 : q (n - 3) = K3P (n - 3) t :=
          ih (n - 3) (by omega) (by omega)
        have hq7 : q (n - 7) = K3P (n - 7) t :=
          ih (n - 7) (by omega) (by omega)
        have hs : t * prev q 3 n + prev q 7 n = K3S n t := by
          rw [hp3, hp7, hq3, hq7]
          simp [K3S]
        have hbin := hrecg n
        rw [hs] at hbin
        have hposn : 0 < K3S n t := hpos n hn15' hnN
        have hqn := eq_one_sub_of_binary (hqnn n) hposn hbin
        rw [hqn]
        simp only [K3S]
        rw [K3P_rec n hn15' (by omega) t]
        ring
  have hleafbin := hrecg N
  have hp3 : prev q 3 N = q (N - 3) := by
    have h3 : 3 ≤ N := by omega
    simp [prev, h3]
  have hp7 : prev q 7 N = q (N - 7) := by
    have h7 : 7 ≤ N := by omega
    simp [prev, h7]
  have hq3 : q (N - 3) = K3P (N - 3) t := hqP (N - 3) (by omega)
  have hq7 : q (N - 7) = K3P (N - 7) t := hqP (N - 7) (by omega)
  have hs : t * prev q 3 N + prev q 7 N = K3S N t := by
    rw [hp3, hp7, hq3, hq7]
    simp [K3S]
  rw [hs] at hleafbin
  exact false_of_binary_of_gt_one (hqnn N) hleaf hleafbin

private lemma k3_tail_init (Q : Polynomial ℝ)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (ht12 : t ≤ 1 / 2)
    (hq2 : Q.coeff 2 = 0) (hq5 : Q.coeff 5 = 0)
    (hq8 : Q.coeff 8 = 0) (hq11 : Q.coeff 11 = 0)
    (hq14 : Q.coeff 14 = 0) :
    ∀ n < 15, Q.coeff n = K3P n t := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq7, hq6, hq2mem, hq5rel⟩ :=
    k3_early Q hQnn hQ0 t ht0 ht1 hR
  have hq1q : q 1 = 0 := hq1
  have hq2q : q 2 = 0 := hq2
  have hq3q : q 3 = 1 - t := hq3
  have hq4q : q 4 = 0 := hq4
  have hq5q : q 5 = 0 := hq5
  have hq6q : q 6 = 1 - t + t ^ 2 := hq6
  have hq7q : q 7 = 0 := hq7
  have hq8q : q 8 = 0 := hq8
  have hq11q : q 11 = 0 := hq11
  have hq14q : q 14 = 0 := hq14
  have hq6pos : 0 < q 6 := by
    rw [hq6q]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hq9 : q 9 = 1 - t + t ^ 2 - t ^ 3 := by
    have h9 := hrec 9
    have hp3 : prev q 3 9 = q 6 := by simp [prev]
    have hp7 : prev q 7 9 = q 2 := by simp [prev]
    rw [hp3, hp7, hq6q, hq2q] at h9
    have h9' : q 9 + t * (1 - t + t ^ 2) = 0 ∨
        q 9 + t * (1 - t + t ^ 2) = 1 := by simpa [add_assoc] using h9
    have hs : 0 < t * (1 - t + t ^ 2) := by
      rw [← hq6q]
      exact mul_pos ht0 hq6pos
    have heq := eq_one_sub_of_binary (hqnn 9) hs h9'
    rw [heq]
    ring
  have hq9pos : 0 < q 9 := by
    rw [hq9]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    positivity
  have hq10q : q 10 = t := k3_q10 Q hQnn hQ0 t ht0 ht1 hR
  have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
    have h12 := hrec 12
    have hp3 : prev q 3 12 = q 9 := by simp [prev]
    have hp7 : prev q 7 12 = q 5 := by simp [prev]
    rw [hp3, hp7, hq9, hq5q] at h12
    have h12' : q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 0 ∨
        q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 1 := by
      simpa [add_assoc] using h12
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3) := by
      rw [← hq9]
      exact mul_pos ht0 hq9pos
    have heq := eq_one_sub_of_binary (hqnn 12) hs h12'
    rw [heq]
    ring
  have hq13 : q 13 = t - 2 * t ^ 2 := by
    have h13 := hrec 13
    have hp3 : prev q 3 13 = q 10 := by simp [prev]
    have hp7 : prev q 7 13 = q 6 := by simp [prev]
    rw [hp3, hp7, hq10q, hq6q] at h13
    have h13' : q 13 + (t * t + (1 - t + t ^ 2)) = 0 ∨
        q 13 + (t * t + (1 - t + t ^ 2)) = 1 := by
      simpa [add_assoc] using h13
    have hs : 0 < t * t + (1 - t + t ^ 2) := by
      nlinarith [sq_nonneg (t - 1 / 4)]
    have heq := eq_one_sub_of_binary (hqnn 13) hs h13'
    rw [heq]
    ring
  intro n hn
  change q n = K3P n t
  interval_cases n <;>
    simp [K3P, hq0, hq1q, hq2q, hq3q, hq4q, hq5q, hq6q, hq7q,
      hq8q, hq9, hq10q, hq11q, hq12, hq13, hq14q]

lemma k3_tail_zero (Q : Polynomial ℝ)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 0) (hq5 : Q.coeff 5 = 0)
    (hq8 : Q.coeff 8 = 0) (hq11 : Q.coeff 11 = 0)
    (hq14 : Q.coeff 14 = 0) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  have ht12 : t ≤ 1 / 2 := by
    by_contra hnot
    have hgt : 1 / 2 < t := by linarith
    exact k3_high Q hQnn hQ0 t ht0 ht1 hR hgt
  have hinit : ∀ n < 15, q n = K3P n t :=
    k3_tail_init Q hQnn hQ0 t ht0 ht1 hR ht12 hq2 hq5 hq8 hq11 hq14
  by_cases hI1 : t ≤ 43 / 100
  · have hpos : ∀ j, 15 ≤ j → j < 38 → 0 < K3S j t := by
      intro j hj15 hjN
      interval_cases j
      exact k3_S15_pos t ht0 ht12
      exact k3_S16_pos t ht0 ht12
      exact k3_S17_pos t ht0 ht12
      exact k3_S18_pos t ht0 ht12
      exact k3_S19_pos t ht0 ht12
      exact k3_S20_pos t ht0 ht12
      exact k3_S21_pos t ht0 ht12
      exact k3_S22_pos t ht0 ht12
      exact k3_S23_pos t ht0 ht12
      exact k3_S24_pos t ht0 ht12
      exact k3_S25_pos t ht0 ht12
      exact k3_S26_pos t ht0 ht12
      exact k3_S27_pos t ht0 ht12
      exact k3_S28_pos t ht0 ht12
      exact k3_S29_pos t ht0 ht12
      exact k3_S30_pos t ht0 ht12
      exact k3_S31_pos t ht0 ht12
      exact k3_S32_pos t ht0 ht12
      exact k3_S33_pos t ht0 ht12
      exact k3_S34_pos t ht0 ht12
      exact k3_S35_pos t ht0 ht12
      exact k3_S36_pos t ht0 ht12
      exact k3_S37_pos t ht0 ht12
    exact k3_tail_kill q hqnn t hrec 38 (by norm_num) (by norm_num) hinit hpos
      (k3_leaf_I1 t ht0 hI1)
  · have ht43 : 43 / 100 < t := lt_of_not_ge hI1
    by_cases hI2 : t ≤ 9 / 20
    · have ht9 : t ≤ 9 / 20 := hI2
      have hpos : ∀ j, 15 ≤ j → j < 53 → 0 < K3S j t := by
        intro j hj15 hjN
        interval_cases j
        exact k3_S15_pos t ht0 ht12
        exact k3_S16_pos t ht0 ht12
        exact k3_S17_pos t ht0 ht12
        exact k3_S18_pos t ht0 ht12
        exact k3_S19_pos t ht0 ht12
        exact k3_S20_pos t ht0 ht12
        exact k3_S21_pos t ht0 ht12
        exact k3_S22_pos t ht0 ht12
        exact k3_S23_pos t ht0 ht12
        exact k3_S24_pos t ht0 ht12
        exact k3_S25_pos t ht0 ht12
        exact k3_S26_pos t ht0 ht12
        exact k3_S27_pos t ht0 ht12
        exact k3_S28_pos t ht0 ht12
        exact k3_S29_pos t ht0 ht12
        exact k3_S30_pos t ht0 ht12
        exact k3_S31_pos t ht0 ht12
        exact k3_S32_pos t ht0 ht12
        exact k3_S33_pos t ht0 ht12
        exact k3_S34_pos t ht0 ht12
        exact k3_S35_pos t ht0 ht12
        exact k3_S36_pos t ht0 ht12
        exact k3_S37_pos t ht0 ht12
        exact k3_S38_pos t ht0 (by linarith)
        exact k3_S39_pos t ht0 (by linarith)
        exact k3_S40_pos t ht0 (by linarith)
        exact k3_S41_pos t ht0 (by linarith)
        exact k3_S42_pos t ht0 (by linarith)
        exact k3_S43_pos t (by linarith) (by linarith)
        exact k3_S44_pos t (by linarith) (by linarith)
        exact k3_S45_pos t (by linarith) (by linarith)
        exact k3_S46_pos t (by linarith) (by linarith)
        exact k3_S47_pos t (by linarith) ht9
        exact k3_S48_pos t (by linarith) ht9
        exact k3_S49_pos t (by linarith) ht9
        exact k3_S50_pos t (by linarith) ht9
        exact k3_S51_pos t (by linarith) ht9
        exact k3_S52_pos t (by linarith) ht9
      exact k3_tail_kill q hqnn t hrec 53 (by norm_num) (by norm_num) hinit hpos
        (k3_leaf_I2 t (le_of_lt ht43) hI2)
    · have ht45 : 9 / 20 < t := lt_of_not_ge hI2
      by_cases hI3 : t ≤ 17 / 36
      · have hpos : ∀ j, 15 ≤ j → j < 47 → 0 < K3S j t := by
          intro j hj15 hjN
          interval_cases j
          exact k3_S15_pos t ht0 ht12
          exact k3_S16_pos t ht0 ht12
          exact k3_S17_pos t ht0 ht12
          exact k3_S18_pos t ht0 ht12
          exact k3_S19_pos t ht0 ht12
          exact k3_S20_pos t ht0 ht12
          exact k3_S21_pos t ht0 ht12
          exact k3_S22_pos t ht0 ht12
          exact k3_S23_pos t ht0 ht12
          exact k3_S24_pos t ht0 ht12
          exact k3_S25_pos t ht0 ht12
          exact k3_S26_pos t ht0 ht12
          exact k3_S27_pos t ht0 ht12
          exact k3_S28_pos t ht0 ht12
          exact k3_S29_pos t ht0 ht12
          exact k3_S30_pos t ht0 ht12
          exact k3_S31_pos t ht0 ht12
          exact k3_S32_pos t ht0 ht12
          exact k3_S33_pos t ht0 ht12
          exact k3_S34_pos t ht0 ht12
          exact k3_S35_pos t ht0 ht12
          exact k3_S36_pos t ht0 ht12
          exact k3_S37_pos t ht0 ht12
          exact k3_S38_pos t ht0 (by linarith)
          exact k3_S39_pos t ht0 (by linarith)
          exact k3_S40_pos t ht0 (by linarith)
          exact k3_S41_pos t ht0 (by linarith)
          exact k3_S42_pos t ht0 (by linarith)
          exact k3_S43_pos t (by linarith) (by linarith)
          exact k3_S44_pos t (by linarith) (by linarith)
          exact k3_S45_pos t (by linarith) (by linarith)
          exact k3_S46_pos t (by linarith) (by linarith)
        exact k3_tail_kill q hqnn t hrec 47 (by norm_num) (by norm_num) hinit hpos
          (k3_leaf_I3 t (le_of_lt ht45) hI3)
      · have ht1736 : 17 / 36 < t := lt_of_not_ge hI3
        by_cases hI4 : t ≤ 12 / 25
        · have hpos : ∀ j, 15 ≤ j → j < 43 → 0 < K3S j t := by
            intro j hj15 hjN
            interval_cases j
            exact k3_S15_pos t ht0 ht12
            exact k3_S16_pos t ht0 ht12
            exact k3_S17_pos t ht0 ht12
            exact k3_S18_pos t ht0 ht12
            exact k3_S19_pos t ht0 ht12
            exact k3_S20_pos t ht0 ht12
            exact k3_S21_pos t ht0 ht12
            exact k3_S22_pos t ht0 ht12
            exact k3_S23_pos t ht0 ht12
            exact k3_S24_pos t ht0 ht12
            exact k3_S25_pos t ht0 ht12
            exact k3_S26_pos t ht0 ht12
            exact k3_S27_pos t ht0 ht12
            exact k3_S28_pos t ht0 ht12
            exact k3_S29_pos t ht0 ht12
            exact k3_S30_pos t ht0 ht12
            exact k3_S31_pos t ht0 ht12
            exact k3_S32_pos t ht0 ht12
            exact k3_S33_pos t ht0 ht12
            exact k3_S34_pos t ht0 ht12
            exact k3_S35_pos t ht0 ht12
            exact k3_S36_pos t ht0 ht12
            exact k3_S37_pos t ht0 ht12
            exact k3_S38_pos t ht0 hI4
            exact k3_S39_pos t ht0 hI4
            exact k3_S40_pos t ht0 hI4
            exact k3_S41_pos t ht0 hI4
            exact k3_S42_pos t ht0 hI4
          exact k3_tail_kill q hqnn t hrec 43 (by norm_num) (by norm_num) hinit hpos
            (k3_leaf_I4 t (le_of_lt ht1736) hI4)
        · have ht1225 : 12 / 25 < t := lt_of_not_ge hI4
          have hpos : ∀ j, 15 ≤ j → j < 33 → 0 < K3S j t := by
            intro j hj15 hjN
            interval_cases j
            exact k3_S15_pos t ht0 ht12
            exact k3_S16_pos t ht0 ht12
            exact k3_S17_pos t ht0 ht12
            exact k3_S18_pos t ht0 ht12
            exact k3_S19_pos t ht0 ht12
            exact k3_S20_pos t ht0 ht12
            exact k3_S21_pos t ht0 ht12
            exact k3_S22_pos t ht0 ht12
            exact k3_S23_pos t ht0 ht12
            exact k3_S24_pos t ht0 ht12
            exact k3_S25_pos t ht0 ht12
            exact k3_S26_pos t ht0 ht12
            exact k3_S27_pos t ht0 ht12
            exact k3_S28_pos t ht0 ht12
            exact k3_S29_pos t ht0 ht12
            exact k3_S30_pos t ht0 ht12
            exact k3_S31_pos t ht0 ht12
            exact k3_S32_pos t ht0 ht12
          exact k3_tail_kill q hqnn t hrec 33 (by norm_num) (by norm_num) hinit hpos
            (k3_leaf_I5 t (le_of_lt ht1225) ht12)

private lemma k3_q2_zero_info (Q : Polynomial ℝ)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 0) :
    Q.coeff 1 = 0 ∧ Q.coeff 3 = 1 - t ∧ Q.coeff 4 = 0 ∧
      Q.coeff 6 = 1 - t + t ^ 2 ∧ Q.coeff 7 = 0 ∧
      Q.coeff 9 = 1 - t + t ^ 2 - t ^ 3 ∧ Q.coeff 10 = t ∧
      (Q.coeff 5 = 0 ∨ Q.coeff 5 = 1) := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq7, hq6, hq2mem, hq5rel⟩ :=
    k3_early Q hQnn hQ0 t ht0 ht1 hR
  have hq1q : q 1 = 0 := hq1
  have hq2q : q 2 = 0 := hq2
  have hq3q : q 3 = 1 - t := hq3
  have hq4q : q 4 = 0 := hq4
  have hq6q : q 6 = 1 - t + t ^ 2 := hq6
  have hq7q : q 7 = 0 := hq7
  have hq6pos : 0 < q 6 := by
    rw [hq6q]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hq9 : q 9 = 1 - t + t ^ 2 - t ^ 3 := by
    have h9 := hrec 9
    have hp3 : prev q 3 9 = q 6 := by simp [prev]
    have hp7 : prev q 7 9 = q 2 := by simp [prev]
    rw [hp3, hp7, hq6q, hq2q] at h9
    have h9' : q 9 + t * (1 - t + t ^ 2) = 0 ∨
        q 9 + t * (1 - t + t ^ 2) = 1 := by simpa [add_assoc] using h9
    have hs : 0 < t * (1 - t + t ^ 2) := by
      rw [← hq6q]
      exact mul_pos ht0 hq6pos
    have heq := eq_one_sub_of_binary (hqnn 9) hs h9'
    rw [heq]
    ring
  have hq10q : q 10 = t := k3_q10 Q hQnn hQ0 t ht0 ht1 hR
  have hq5mem : q 5 = 0 ∨ q 5 = 1 := by
    have hrel : q 5 + t * q 2 = 0 ∨ q 5 + t * q 2 = 1 := hq5rel
    simpa [hq2q] using hrel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [q] using hq1q
  · simpa [q] using hq3q
  · simpa [q] using hq4q
  · simpa [q] using hq6q
  · simpa [q] using hq7q
  · simpa [q] using hq9
  · simpa [q] using hq10q
  · simpa [q] using hq5mem

lemma k3_no_q2_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq7, hq6, hq2mem, hq5rel⟩ :=
    k3_early Q hQnn hQ0 t ht0 ht1 hR
  have hq1' : q 1 = 0 := hq1
  have hq6' : q 6 = 1 - t + t ^ 2 := hq6
  have hq5relq : q 5 + t * q 2 = 0 ∨ q 5 + t * q 2 = 1 := hq5rel
  have hq2' : q 2 = 1 := by simpa [q] using hq2
  have h9 := hrec 9
  have hp3 : prev q 3 9 = q 6 := by simp [prev]
  have hp7 : prev q 7 9 = q 2 := by simp [prev]
  rw [hp3, hp7, hq6', hq2'] at h9
  have hq6pos : 0 < q 6 := by
    rw [hq6']
    nlinarith [sq_nonneg (t - 1 / 2)]
  have htq : 0 < t * (1 - t + t ^ 2) := by
    rw [← hq6']
    exact mul_pos ht0 hq6pos
  have h9' : q 9 + (t * (1 - t + t ^ 2) + 1) = 0 ∨
      q 9 + (t * (1 - t + t ^ 2) + 1) = 1 := by simpa [add_assoc] using h9
  exact false_of_binary_of_gt_one (hqnn 9) (by linarith) h9'

lemma k3_no_q5_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 0) (hq5 : Q.coeff 5 = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq6, hq7, hq9, hq10, hq5mem⟩ :=
    k3_q2_zero_info Q hQnn hQ0 t ht0 ht1 hR hq2
  have hq5q : q 5 = 1 := by simpa [q] using hq5
  have hq9q : q 9 = 1 - t + t ^ 2 - t ^ 3 := hq9
  have hq9pos : 0 < q 9 := by
    rw [hq9q]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    positivity
  have h12 := hrec 12
  have hp3 : prev q 3 12 = q 9 := by simp [prev]
  have hp7 : prev q 7 12 = q 5 := by simp [prev]
  rw [hp3, hp7, hq9q, hq5q] at h12
  have h12' : q 12 + (t * (1 - t + t ^ 2 - t ^ 3) + 1) = 0 ∨
      q 12 + (t * (1 - t + t ^ 2 - t ^ 3) + 1) = 1 := by
    simpa [add_assoc] using h12
  have hs : 1 < t * (1 - t + t ^ 2 - t ^ 3) + 1 := by
    have htq : 0 < t * (1 - t + t ^ 2 - t ^ 3) := by
      rw [← hq9q]
      exact mul_pos ht0 hq9pos
    linarith
  exact false_of_binary_of_gt_one (hqnn 12) hs h12'

lemma k3_no_q8_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 0) (hq5 : Q.coeff 5 = 0) (hq8 : Q.coeff 8 = 1) :
    False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq6, hq7, hq9, hq10, hq5mem⟩ :=
    k3_q2_zero_info Q hQnn hQ0 t ht0 ht1 hR hq2
  have hq1q : q 1 = 0 := hq1
  have hq4q : q 4 = 0 := hq4
  have hq5q : q 5 = 0 := hq5
  have hq7q : q 7 = 0 := hq7
  have hq8q : q 8 = 1 := by simpa [q] using hq8
  have hq9q : q 9 = 1 - t + t ^ 2 - t ^ 3 := hq9
  have hq11 : q 11 = 1 - t := by
    have h11 := hrec 11
    have hp3 : prev q 3 11 = q 8 := by simp [prev]
    have hp7 : prev q 7 11 = q 4 := by simp [prev]
    rw [hp3, hp7, hq8q, hq4q] at h11
    have h11' : q 11 + t = 0 ∨ q 11 + t = 1 := by simpa using h11
    exact eq_one_sub_of_binary (hqnn 11) ht0 h11'
  have hq9pos : 0 < q 9 := by
    rw [hq9q]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    positivity
  have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
    have h12 := hrec 12
    have hp3 : prev q 3 12 = q 9 := by simp [prev]
    have hp7 : prev q 7 12 = q 5 := by simp [prev]
    rw [hp3, hp7, hq9q, hq5q] at h12
    have h12' : q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 0 ∨
        q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 1 := by
      simpa [add_assoc] using h12
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3) := by
      rw [← hq9q]
      exact mul_pos ht0 hq9pos
    have heq := eq_one_sub_of_binary (hqnn 12) hs h12'
    rw [heq]
    ring
  have hq14 : q 14 = 1 - t + t ^ 2 := by
    have h14 := hrec 14
    have hp3 : prev q 3 14 = q 11 := by simp [prev]
    have hp7 : prev q 7 14 = q 7 := by simp [prev]
    rw [hp3, hp7, hq11, hq7q] at h14
    have h14' : q 14 + t * (1 - t) = 0 ∨ q 14 + t * (1 - t) = 1 := by
      simpa [add_assoc] using h14
    have hs : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have heq := eq_one_sub_of_binary (hqnn 14) hs h14'
    rw [heq]
    ring
  have hq12pos : 0 < q 12 := by
    rw [hq12]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 = (1 - t) * (1 + t ^ 2) + t ^ 4 := by ring
    rw [hfac]
    have h1 : 0 < (1 - t) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
    have h2 : 0 < t ^ 4 := pow_pos ht0 4
    linarith
  have h15 := hrec 15
  have hp3 : prev q 3 15 = q 12 := by simp [prev]
  have hp7 : prev q 7 15 = q 8 := by simp [prev]
  rw [hp3, hp7, hq12, hq8q] at h15
  have h15' : q 15 + (t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) + 1) = 0 ∨
      q 15 + (t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) + 1) = 1 := by
    simpa [add_assoc] using h15
  have hs : 1 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) + 1 := by
    have htq : 0 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) := by
      rw [← hq12]
      exact mul_pos ht0 hq12pos
    linarith
  exact false_of_binary_of_gt_one (hqnn 15) hs h15'

lemma k3_no_q11_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 0) (hq5 : Q.coeff 5 = 0)
    (hq8 : Q.coeff 8 = 0) (hq11 : Q.coeff 11 = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq6, hq7, hq9, hq10, hq5mem⟩ :=
    k3_q2_zero_info Q hQnn hQ0 t ht0 ht1 hR hq2
  have hq5q : q 5 = 0 := hq5
  have hq8q : q 8 = 0 := hq8
  have hq11q : q 11 = 1 := by simpa [q] using hq11
  have hq9q : q 9 = 1 - t + t ^ 2 - t ^ 3 := hq9
  have hq9pos : 0 < q 9 := by
    rw [hq9q]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    positivity
  have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
    have h12 := hrec 12
    have hp3 : prev q 3 12 = q 9 := by simp [prev]
    have hp7 : prev q 7 12 = q 5 := by simp [prev]
    rw [hp3, hp7, hq9q, hq5q] at h12
    have h12' : q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 0 ∨
        q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 1 := by
      simpa [add_assoc] using h12
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3) := by
      rw [← hq9q]
      exact mul_pos ht0 hq9pos
    have heq := eq_one_sub_of_binary (hqnn 12) hs h12'
    rw [heq]
    ring
  have hq12pos : 0 < q 12 := by
    rw [hq12]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 = (1 - t) * (1 + t ^ 2) + t ^ 4 := by ring
    rw [hfac]
    have h1 : 0 < (1 - t) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
    have h2 : 0 < t ^ 4 := pow_pos ht0 4
    linarith
  have hq15 : q 15 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 := by
    have h15 := hrec 15
    have hp3 : prev q 3 15 = q 12 := by simp [prev]
    have hp7 : prev q 7 15 = q 8 := by simp [prev]
    rw [hp3, hp7, hq12, hq8q] at h15
    have h15' : q 15 + t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) = 0 ∨
        q 15 + t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) = 1 := by
      simpa [add_assoc] using h15
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) := by
      rw [← hq12]
      exact mul_pos ht0 hq12pos
    have heq := eq_one_sub_of_binary (hqnn 15) hs h15'
    rw [heq]
    ring
  have hq15pos : 0 < q 15 := by
    rw [hq15]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 = (1 - t) * (1 + t ^ 2 + t ^ 4) := by ring
    rw [hfac]
    positivity
  have h18 := hrec 18
  have hp3 : prev q 3 18 = q 15 := by simp [prev]
  have hp7 : prev q 7 18 = q 11 := by simp [prev]
  rw [hp3, hp7, hq15, hq11q] at h18
  have h18' : q 18 + (t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) + 1) = 0 ∨
      q 18 + (t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) + 1) = 1 := by
    simpa [add_assoc] using h18
  have hs : 1 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) + 1 := by
    have htq : 0 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) := by
      rw [← hq15]
      exact mul_pos ht0 hq15pos
    linarith
  exact false_of_binary_of_gt_one (hqnn 18) hs h18'

lemma k3_no_q14_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 0) (hq5 : Q.coeff 5 = 0)
    (hq8 : Q.coeff 8 = 0) (hq11 : Q.coeff 11 = 0)
    (hq14 : Q.coeff 14 = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq6, hq7, hq9, hq10, hq5mem⟩ :=
    k3_q2_zero_info Q hQnn hQ0 t ht0 ht1 hR hq2
  have hq5q : q 5 = 0 := hq5
  have hq8q : q 8 = 0 := hq8
  have hq11q : q 11 = 0 := by simpa [q] using hq11
  have hq14q : q 14 = 1 := by simpa [q] using hq14
  have hq9q : q 9 = 1 - t + t ^ 2 - t ^ 3 := hq9
  have hq9pos : 0 < q 9 := by
    rw [hq9q]
    have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
    rw [hfac]
    positivity
  have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
    have h12 := hrec 12
    have hp3 : prev q 3 12 = q 9 := by simp [prev]
    have hp7 : prev q 7 12 = q 5 := by simp [prev]
    rw [hp3, hp7, hq9q, hq5q] at h12
    have h12' : q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 0 ∨
        q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 1 := by
      simpa [add_assoc] using h12
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3) := by
      rw [← hq9q]
      exact mul_pos ht0 hq9pos
    have heq := eq_one_sub_of_binary (hqnn 12) hs h12'
    rw [heq]
    ring
  have hq12pos : 0 < q 12 := by
    rw [hq12]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 = (1 - t) * (1 + t ^ 2) + t ^ 4 := by ring
    rw [hfac]
    have h1 : 0 < (1 - t) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
    have h2 : 0 < t ^ 4 := pow_pos ht0 4
    linarith
  have hq15 : q 15 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 := by
    have h15 := hrec 15
    have hp3 : prev q 3 15 = q 12 := by simp [prev]
    have hp7 : prev q 7 15 = q 8 := by simp [prev]
    rw [hp3, hp7, hq12, hq8q] at h15
    have h15' : q 15 + t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) = 0 ∨
        q 15 + t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) = 1 := by
      simpa [add_assoc] using h15
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) := by
      rw [← hq12]
      exact mul_pos ht0 hq12pos
    have heq := eq_one_sub_of_binary (hqnn 15) hs h15'
    rw [heq]
    ring
  have hq15pos : 0 < q 15 := by
    rw [hq15]
    have hfac : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 = (1 - t) * (1 + t ^ 2 + t ^ 4) := by ring
    rw [hfac]
    positivity
  have hq18 : q 18 = 1 - t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) := by
    have h18 := hrec 18
    have hp3 : prev q 3 18 = q 15 := by simp [prev]
    have hp7 : prev q 7 18 = q 11 := by simp [prev]
    rw [hp3, hp7, hq15, hq11q] at h18
    have h18' : q 18 + t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) = 0 ∨
        q 18 + t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) = 1 := by
      simpa [add_assoc] using h18
    have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) := by
      rw [← hq15]
      exact mul_pos ht0 hq15pos
    exact eq_one_sub_of_binary (hqnn 18) hs h18'
  have hq18pos : 0 < q 18 := by
    rw [hq18]
    have hrew : 1 - t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) =
        1 - t + t ^ 2 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) := by ring
    rw [hrew]
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 ≤ t ^ 2 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4) := by
      rw [← hq12]
      exact mul_nonneg (sq_nonneg t) hq12pos.le
    linarith
  have h21 := hrec 21
  have hp3 : prev q 3 21 = q 18 := by simp [prev]
  have hp7 : prev q 7 21 = q 14 := by simp [prev]
  rw [hp3, hp7, hq18, hq14q] at h21
  have h21' : q 21 + (t * (1 - t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5)) + 1) = 0 ∨
      q 21 + (t * (1 - t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5)) + 1) = 1 := by
    simpa [add_assoc] using h21
  have hs : 1 < t * (1 - t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5)) + 1 := by
    have htq : 0 < t * (1 - t * (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5)) := by
      rw [← hq18]
      exact mul_pos ht0 hq18pos
    linarith
  exact false_of_binary_of_gt_one (hqnn 21) hs h21'

theorem no_binary_shape_k3 (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + C 1) * Q).coeff i = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [k3_coeff Q t n] at h
    exact h
  obtain ⟨hq1, hq3, hq4, hq7, hq6, hq2mem, hq5rel⟩ :=
    k3_early Q hQnn hQ0 t ht0 ht1 hR
  have hq2memQ : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := hq2mem
  rcases hq2memQ with hq2zero | hq2one
  · have hq5memQ : Q.coeff 5 = 0 ∨ Q.coeff 5 = 1 := by
      have hrel : Q.coeff 5 + t * (0 : ℝ) = 0 ∨ Q.coeff 5 + t * (0 : ℝ) = 1 := by
        simpa [hq2zero] using hq5rel
      simpa using hrel
    rcases hq5memQ with hq5zero | hq5one
    · have hq8mem : q 8 = 0 ∨ q 8 = 1 := by
        have h := hrec 8
        have hp3 : prev q 3 8 = q 5 := by simp [prev]
        have hp7 : prev q 7 8 = q 1 := by simp [prev]
        rw [hp3, hp7] at h
        have hq1q : q 1 = 0 := hq1
        have hq5q : q 5 = 0 := hq5zero
        simpa [hq1q, hq5q] using h
      rcases hq8mem with hq8zero | hq8one
      · have hq11mem : q 11 = 0 ∨ q 11 = 1 := by
          have h := hrec 11
          have hp3 : prev q 3 11 = q 8 := by simp [prev]
          have hp7 : prev q 7 11 = q 4 := by simp [prev]
          rw [hp3, hp7] at h
          have hq4q : q 4 = 0 := hq4
          have hq8q : q 8 = 0 := hq8zero
          simpa [hq4q, hq8q] using h
        rcases hq11mem with hq11zero | hq11one
        · have hq14mem : q 14 = 0 ∨ q 14 = 1 := by
            have h := hrec 14
            have hp3 : prev q 3 14 = q 11 := by simp [prev]
            have hp7 : prev q 7 14 = q 7 := by simp [prev]
            rw [hp3, hp7] at h
            have hq7q : q 7 = 0 := hq7
            have hq11q : q 11 = 0 := hq11zero
            simpa [hq7q, hq11q] using h
          rcases hq14mem with hq14zero | hq14one
          · have h14q : Q.coeff 14 = 0 := hq14zero
            exact k3_tail_zero Q hQnn hQ0 t ht0 ht1 hR hq2zero hq5zero
              (by simpa [q] using hq8zero) (by simpa [q] using hq11zero) h14q
          · exact k3_no_q14_one Q hQnn hQ0 t ht0 ht1 hR hq2zero hq5zero
              (by simpa [q] using hq8zero) (by simpa [q] using hq11zero)
              (by simpa [q] using hq14one)
        · exact k3_no_q11_one Q hQnn hQ0 t ht0 ht1 hR hq2zero hq5zero
            (by simpa [q] using hq8zero) (by simpa [q] using hq11one)
      · exact k3_no_q8_one Q hQnn hQ0 t ht0 ht1 hR hq2zero hq5zero
          (by simpa [q] using hq8one)
    · exact k3_no_q5_one Q hQnn hQ0 t ht0 ht1 hR hq2zero hq5one
  · exact k3_no_q2_one Q hQnn hQ0 t ht0 ht1 hR hq2one

/-- Reversal eliminates the fourth-power binary shape from the third-power
elimination, for a monic cofactor. -/
theorem no_binary_shape_k4 (Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 4 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 4 + C 1) * Q).coeff i = 1) : False := by
  let P4 : Polynomial ℝ := X ^ 7 + C t * X ^ 4 + C 1
  let Qr : Polynomial ℝ := Q.reverse
  have hP4rev : P4.reverse = X ^ 7 + C t * X ^ 3 + C 1 := by
    dsimp [P4]
    ext n
    rw [coeff_reverse]
    have hdeg : (X ^ 7 + C t * X ^ 4 + C 1 : Polynomial ℝ).natDegree = 7 := by
      compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 7
    · rw [revAt_le hn]
      interval_cases n <;> simp [coeff_C_mul, coeff_one]
    · have hgt : 7 < n := by omega
      rw [revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 7 + C t * X ^ 4 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 7 + C t * X ^ 3 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have : (X ^ 7 + C t * X ^ 3 + C 1 : Polynomial ℝ).natDegree = 7 := by
          compute_degree!
        omega
      rw [h1, h2]
  have hQr0 : Qr.coeff 0 = 1 := by
    dsimp [Qr]
    rw [coeff_zero_reverse]
    exact hQ.leadingCoeff
  have hQrnn : ∀ i, 0 ≤ Qr.coeff i := by
    intro i
    dsimp [Qr]
    rw [coeff_reverse]
    by_cases h : i ≤ Q.natDegree
    · rw [revAt_le h]
      exact hQnn _
    · rw [revAt_eq_self_of_lt (by omega)]
      exact hQnn _
  have hrevprod : (X ^ 7 + C t * X ^ 3 + C 1) * Qr = (P4 * Q).reverse := by
    simp [Qr, hP4rev]
  apply no_binary_shape_k3 Qr hQrnn hQr0 t ht0 ht1
  intro i
  rw [hrevprod, coeff_reverse]
  exact hR (revAt (P4 * Q).natDegree i)

end PaperScanDeg7C

#print axioms PaperScanDeg7C.k3_high
#print axioms PaperScanDeg7C.k3_no_q2_one
#print axioms PaperScanDeg7C.k3_no_q5_one
#print axioms PaperScanDeg7C.k3_no_q8_one
#print axioms PaperScanDeg7C.k3_no_q11_one
#print axioms PaperScanDeg7C.k3_no_q14_one
#print axioms PaperScanDeg7C.k3_tail_zero
#print axioms PaperScanDeg7C.no_binary_shape_k3
#print axioms PaperScanDeg7C.no_binary_shape_k4

namespace PaperScanDeg7D

open Polynomial

private def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then q (n - d) else 0

private lemma c3_coeff (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 3 n + prev Q.coeff 5 n + prev Q.coeff 7 n := by
  simp only [prev, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', one_mul]
  ring

private lemma eq_one_sub_of_binary {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    (h : q + s = 0 ∨ q + s = 1) : q = 1 - s := by
  rcases h with h | h <;> linarith

private lemma false_of_binary_of_gt_one {q s : ℝ} (hq : 0 ≤ q) (hs : 1 < s)
    (h : q + s = 0 ∨ q + s = 1) : False := by
  rcases h with h | h <;> linarith

private lemma c3_case_q2_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 1)
    (hq2 : Q.coeff 2 = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hq2q : q 2 = 1 := hq2
  have h5 := hR 5
  rw [c3_coeff Q t 5] at h5
  have hp3 : prev q 3 5 = q 2 := by simp [prev]
  have hp5 : prev q 5 5 = q 0 := by simp [prev]
  have hp7 : prev q 7 5 = 0 := by simp [prev]
  change q 5 + t * prev q 3 5 + prev q 5 5 + prev q 7 5 = 0 ∨
    q 5 + t * prev q 3 5 + prev q 5 5 + prev q 7 5 = 1 at h5
  rw [hp3, hp5, hp7, hq2q, hq0] at h5
  rcases h5 with h5 | h5 <;> linarith [hqnn 5]

private lemma c3_case_q1_one (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 1)
    (hq1 : Q.coeff 1 = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hq1q : q 1 = 1 := hq1
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 5 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 5 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [c3_coeff Q t n] at h
    exact h
  have hq3 : q 3 = 1 - t := by
    have h := hrec 3
    have hp3 : prev q 3 3 = q 0 := by simp [prev]
    have hp5 : prev q 5 3 = 0 := by simp [prev]
    have hp7 : prev q 7 3 = 0 := by simp [prev]
    rw [hp3, hp5, hp7, hq0] at h
    have h' : q 3 + t = 0 ∨ q 3 + t = 1 := by simpa using h
    simpa using eq_one_sub_of_binary (hqnn 3) ht0 h'
  have h6 := hrec 6
  have hp3 : prev q 3 6 = q 3 := by simp [prev]
  have hp5 : prev q 5 6 = q 1 := by simp [prev]
  have hp7 : prev q 7 6 = 0 := by simp [prev]
  rw [hp3, hp5, hp7, hq3, hq1q] at h6
  have htpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  rcases h6 with h6 | h6 <;> nlinarith [hqnn 6, htpos]

private lemma c3_case00 (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 1)
    (hq1 : Q.coeff 1 = 0) (hq2 : Q.coeff 2 = 0) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hq1q : q 1 = 0 := hq1
  have hq2q : q 2 = 0 := hq2
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 5 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 5 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [c3_coeff Q t n] at h
    exact h
  have hq3 : q 3 = 1 - t := by
    have h := hrec 3
    have hp3 : prev q 3 3 = q 0 := by simp [prev]
    have hp5 : prev q 5 3 = 0 := by simp [prev]
    have hp7 : prev q 7 3 = 0 := by simp [prev]
    rw [hp3, hp5, hp7, hq0] at h
    have h' : q 3 + t = 0 ∨ q 3 + t = 1 := by simpa using h
    simpa using eq_one_sub_of_binary (hqnn 3) ht0 h'
  have hq4mem : q 4 = 0 ∨ q 4 = 1 := by
    have h := hrec 4
    have hp3 : prev q 3 4 = q 1 := by simp [prev]
    have hp5 : prev q 5 4 = 0 := by simp [prev]
    have hp7 : prev q 7 4 = 0 := by simp [prev]
    rw [hp3, hp5, hp7, hq1q] at h
    simpa using h
  rcases (Or.symm hq4mem) with hq4 | hq4
  · have h7 := hrec 7
    have hp3 : prev q 3 7 = q 4 := by simp [prev]
    have hp5 : prev q 5 7 = q 2 := by simp [prev]
    have hp7 : prev q 7 7 = q 0 := by simp [prev]
    rw [hp3, hp5, hp7, hq4, hq2q, hq0] at h7
    rcases h7 with h7 | h7 <;> linarith [hqnn 7]
  · have hq5 : q 5 = 0 := by
      have h := hrec 5
      have hp3 : prev q 3 5 = q 2 := by simp [prev]
      have hp5 : prev q 5 5 = q 0 := by simp [prev]
      have hp7 : prev q 7 5 = 0 := by simp [prev]
      rw [hp3, hp5, hp7, hq2q, hq0] at h
      rcases h with h | h <;> linarith [hqnn 5]
    have hq6 : q 6 = 1 - t + t ^ 2 := by
      have h := hrec 6
      have hp3 : prev q 3 6 = q 3 := by simp [prev]
      have hp5 : prev q 5 6 = q 1 := by simp [prev]
      have hp7 : prev q 7 6 = 0 := by simp [prev]
      rw [hp3, hp5, hp7, hq3, hq1q] at h
      have h' : q 6 + t * (1 - t) = 0 ∨ q 6 + t * (1 - t) = 1 := by
        simpa [add_assoc] using h
      have hs : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
      have heq := eq_one_sub_of_binary (hqnn 6) hs h'
      rw [heq]
      ring
    have hq7 : q 7 = 0 := by
      have h := hrec 7
      have hp3 : prev q 3 7 = q 4 := by simp [prev]
      have hp5 : prev q 5 7 = q 2 := by simp [prev]
      have hp7 : prev q 7 7 = q 0 := by simp [prev]
      rw [hp3, hp5, hp7, hq4, hq2q, hq0] at h
      rcases h with h | h <;> linarith [hqnn 7]
    have hq8 : q 8 = t := by
      have h := hrec 8
      have hp3 : prev q 3 8 = q 5 := by simp [prev]
      have hp5 : prev q 5 8 = q 3 := by simp [prev]
      have hp7 : prev q 7 8 = q 1 := by simp [prev]
      rw [hp3, hp5, hp7, hq5, hq3, hq1q] at h
      have h' : q 8 + (1 - t) = 0 ∨ q 8 + (1 - t) = 1 := by
        simpa [add_assoc] using h
      have heq := eq_one_sub_of_binary (hqnn 8) (by linarith : 0 < 1 - t) h'
      rw [heq]
      ring
    have hq6pos : 0 < q 6 := by
      rw [hq6]
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hq9 : q 9 = 1 - t + t ^ 2 - t ^ 3 := by
      have h := hrec 9
      have hp3 : prev q 3 9 = q 6 := by simp [prev]
      have hp5 : prev q 5 9 = q 4 := by simp [prev]
      have hp7 : prev q 7 9 = q 2 := by simp [prev]
      rw [hp3, hp5, hp7, hq6, hq4, hq2q] at h
      have h' : q 9 + t * (1 - t + t ^ 2) = 0 ∨
          q 9 + t * (1 - t + t ^ 2) = 1 := by
        simpa [add_assoc] using h
      have hs : 0 < t * (1 - t + t ^ 2) := by
        rw [← hq6]
        exact mul_pos ht0 hq6pos
      have heq := eq_one_sub_of_binary (hqnn 9) hs h'
      rw [heq]
      ring
    have hq9pos : 0 < q 9 := by
      rw [hq9]
      have hfac : 1 - t + t ^ 2 - t ^ 3 = (1 - t) * (1 + t ^ 2) := by ring
      rw [hfac]
      positivity
    have hq10 : q 10 = t := by
      have h := hrec 10
      have hp3 : prev q 3 10 = q 7 := by simp [prev]
      have hp5 : prev q 5 10 = q 5 := by simp [prev]
      have hp7 : prev q 7 10 = q 3 := by simp [prev]
      rw [hp3, hp5, hp7, hq7, hq5, hq3] at h
      have h' : q 10 + (1 - t) = 0 ∨ q 10 + (1 - t) = 1 := by
        simpa [add_assoc] using h
      have heq := eq_one_sub_of_binary (hqnn 10) (by linarith : 0 < 1 - t) h'
      rw [heq]
      ring
    have hq11 : q 11 = t - 2 * t ^ 2 := by
      have h := hrec 11
      have hp3 : prev q 3 11 = q 8 := by simp [prev]
      have hp5 : prev q 5 11 = q 6 := by simp [prev]
      have hp7 : prev q 7 11 = q 4 := by simp [prev]
      rw [hp3, hp5, hp7, hq8, hq6, hq4] at h
      have h' : q 11 + (t * t + (1 - t + t ^ 2)) = 0 ∨
          q 11 + (t * t + (1 - t + t ^ 2)) = 1 := by
        simpa [add_assoc] using h
      have hpos : 0 < t * t + (1 - t + t ^ 2) := by
        nlinarith [sq_nonneg (4 * t - 1)]
      have heq := eq_one_sub_of_binary (hqnn 11) hpos h'
      rw [heq]
      ring
    have hq12 : q 12 = 1 - t + t ^ 2 - t ^ 3 + t ^ 4 := by
      have h := hrec 12
      have hp3 : prev q 3 12 = q 9 := by simp [prev]
      have hp5 : prev q 5 12 = q 7 := by simp [prev]
      have hp7 : prev q 7 12 = q 5 := by simp [prev]
      rw [hp3, hp5, hp7, hq9, hq7, hq5] at h
      have h' : q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 0 ∨
          q 12 + t * (1 - t + t ^ 2 - t ^ 3) = 1 := by
        simpa [add_assoc] using h
      have hs : 0 < t * (1 - t + t ^ 2 - t ^ 3) := by
        rw [← hq9]
        exact mul_pos ht0 hq9pos
      have heq := eq_one_sub_of_binary (hqnn 12) hs h'
      rw [heq]
      ring
    have h13 := hrec 13
    have hp3 : prev q 3 13 = q 10 := by simp [prev]
    have hp5 : prev q 5 13 = q 8 := by simp [prev]
    have hp7 : prev q 7 13 = q 6 := by simp [prev]
    rw [hp3, hp5, hp7, hq10, hq8, hq6] at h13
    have ht2 : 0 < t * t := mul_pos ht0 ht0
    have ht2' : 0 < t ^ 2 := pow_pos ht0 2
    rcases h13 with h13 | h13 <;> nlinarith [hqnn 13, ht2, ht2']

theorem no_binary_shape_c3 (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hrec : ∀ n, q n + t * prev q 3 n + prev q 5 n + prev q 7 n = 0 ∨
      q n + t * prev q 3 n + prev q 5 n + prev q 7 n = 1 := by
    intro n
    have h := hR n
    rw [c3_coeff Q t n] at h
    exact h
  have hq2mem : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := by
    have h := hrec 2
    have hp3 : prev q 3 2 = 0 := by simp [prev]
    have hp5 : prev q 5 2 = 0 := by simp [prev]
    have hp7 : prev q 7 2 = 0 := by simp [prev]
    rw [hp3, hp5, hp7] at h
    simpa [q] using h
  rcases hq2mem with hq2 | hq2
  · have hq1mem : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := by
      have h := hrec 1
      have hp3 : prev q 3 1 = 0 := by simp [prev]
      have hp5 : prev q 5 1 = 0 := by simp [prev]
      have hp7 : prev q 7 1 = 0 := by simp [prev]
      rw [hp3, hp5, hp7] at h
      simpa [q] using h
    rcases hq1mem with hq1 | hq1
    · exact c3_case00 Q hQnn hQ0 t ht0 ht1 hR hq1 hq2
    · exact c3_case_q1_one Q hQnn hQ0 t ht0 ht1 hR hq1
  · exact c3_case_q2_one Q hQnn hQ0 t ht0 ht1 hR hq2

/-- Reversal eliminates the fixed-one binary shape `1 + X^2 + t X^4 + X^7`
from the `t X^3 + X^5` elimination, for a monic cofactor. -/
theorem no_binary_shape_c2 (Q : Polynomial ℝ) (hQ : Q.Monic)
    (hQnn : ∀ i, 0 ≤ Q.coeff i) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hR : ∀ i, ((X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1) * Q).coeff i = 1) : False := by
  let P2 : Polynomial ℝ := X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1
  let Qr : Polynomial ℝ := Q.reverse
  have hP2rev : P2.reverse = X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1 := by
    dsimp [P2]
    ext n
    rw [coeff_reverse]
    have hdeg : (X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1 : Polynomial ℝ).natDegree = 7 := by
      compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 7
    · rw [revAt_le hn]
      interval_cases n <;> simp [coeff_C_mul, coeff_one]
    · have hgt : 7 < n := by omega
      rw [revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 7 + X ^ 2 + C t * X ^ 4 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have : (X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1 : Polynomial ℝ).natDegree = 7 := by
          compute_degree!
        omega
      rw [h1, h2]
  have hQr0 : Qr.coeff 0 = 1 := by
    dsimp [Qr]
    rw [coeff_zero_reverse]
    exact hQ.leadingCoeff
  have hQrnn : ∀ i, 0 ≤ Qr.coeff i := by
    intro i
    dsimp [Qr]
    rw [coeff_reverse]
    by_cases h : i ≤ Q.natDegree
    · rw [revAt_le h]
      exact hQnn _
    · rw [revAt_eq_self_of_lt (by omega)]
      exact hQnn _
  have hrevprod : (X ^ 7 + C t * X ^ 3 + X ^ 5 + C 1) * Qr = (P2 * Q).reverse := by
    simp [Qr, hP2rev]
  apply no_binary_shape_c3 Qr hQrnn hQr0 t ht0 ht1
  intro i
  rw [hrevprod, coeff_reverse]
  exact hR (revAt (P2 * Q).natDegree i)

end PaperScanDeg7D

#print axioms PaperScanDeg7D.no_binary_shape_c3
#print axioms PaperScanDeg7D.no_binary_shape_c2
