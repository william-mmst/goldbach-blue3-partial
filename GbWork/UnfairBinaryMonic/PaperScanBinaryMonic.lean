import Mathlib

/-!
# `PaperScan`: the unfair 0-1 polynomial conjecture for a linear factor

MathOverflow 339137 (`L-mathoverflow-binary-monic-factors`) asks: if `P` and `Q`
are monic polynomials with nonnegative real coefficients and `P * Q` has all
coefficients in `{0, 1}`, must `P` and `Q` themselves have coefficients in
`{0, 1}`?

This file proves the case `P.natDegree = 1` from scratch (no axioms beyond
Lean/Mathlib).  Write `P = X + a`.  Coefficient comparison gives, for `k ≥ 1`,
`[X^k](P Q) = q_{k-1} + a q_k`, and the leading comparisons force `0 ≤ a ≤ 1`.
The constant coefficient `a q_0` and the first nonzero coefficient `q_j` then
force `a = 1` and a `0/1` tail of `Q`; the case `a = 0` is immediate.

This is only a special case of the open conjecture, recorded as a verified
partial result for the paper-problems scan.
-/

open Polynomial

namespace PaperScan

theorem binaryMonic_deg_one
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 1)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  set a : ℝ := P.coeff 0 with ha_def
  have ha_nonneg : 0 ≤ a := hPnn 0
  -- `P = X + C a`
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
  -- coefficient formula for the product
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
  -- degree zero case: `Q = 1`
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
  · -- now `m = Q.natDegree ≥ 1`
    set m : ℕ := Q.natDegree with hm_def
    have hqm : Q.coeff m = 1 := hQ.coeff_natDegree
    have hqtop : Q.coeff (m + 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    -- leading coefficient comparison: `Q.coeff (m - 1) + a ∈ {0, 1}`
    have hled : Q.coeff (m - 1) + a = 0 ∨ Q.coeff (m - 1) + a = 1 := by
      have h := hR' m
      have hmne : m ≠ 0 := by omega
      simp only [if_neg hmne] at h
      rwa [hqm, mul_one] at h
    have ha_le_one : a ≤ 1 := by
      have hqnn : 0 ≤ Q.coeff (m - 1) := hQnn (m - 1)
      rcases hled with h | h <;> linarith
    -- main split on `a`
    by_cases ha0 : a = 0
    · -- `P = X`, read off `Q` from the shifted coefficients
      have hQ01 : ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1 := by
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
    · -- `a > 0`: find the first nonzero coefficient of `Q`
      have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
      have hex : ∃ j, Q.coeff j ≠ 0 := ⟨m, by rw [hqm]; norm_num⟩
      let j := Nat.find hex
      have hqj_ne : Q.coeff j ≠ 0 := Nat.find_spec hex
      have hqj_pos : 0 < Q.coeff j := lt_of_le_of_ne (hQnn j) (Ne.symm hqj_ne)
      have hq_below : ∀ i < j, Q.coeff i = 0 := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi hne
      -- `r_j = a * q_j ∈ {0,1}`, hence `a * q_j = 1`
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
      -- `r_{j+1} = q_j + a * q_{j+1} ∈ {0,1}` forces `q_j ≤ 1`, `a = 1`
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
      -- upward induction: all later coefficients of `Q` are `0` or `1`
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

end PaperScan

#print axioms PaperScan.binaryMonic_deg_one
