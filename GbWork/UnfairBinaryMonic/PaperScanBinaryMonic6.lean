import Mathlib

/-!
# `PaperScan`: the unfair 0-1 polynomial conjecture in small degrees

MathOverflow 339137 asks whether monic real polynomials `P, Q` with
nonnegative coefficients must themselves have `0/1` coefficients when `P * Q`
does.

This file inlines the degree `≤ 4` development from
`PaperScanBinaryMonic3.lean` (no olean is available for imports) and adds the
quintic partial development.  The main new result is
`binaryMonic_deg_five_not_exceptional`: the degree-five case holds unless the
normalized factor is one of the two exceptional trinomials
`1 + t X^2 + X^5` or `1 + t X^3 + X^5` with `0 < t < 1`.  The reduction is
proved unconditionally in Lean; eliminating those two last shapes is the
remaining obstacle (see `notes_paper_scan_deg5.md`).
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
