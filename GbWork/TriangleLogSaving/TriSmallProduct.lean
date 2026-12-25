import Mathlib

/-!
# Positivity and convergence of the random-matrix invertibility constant

The statements `PV17`, `PV20`, `PV22`, `PV23`, `PV24`, `PV25`, `PF02`,
`PF03`, `PF18` etc. all feature the constant

  `C = prod_{j >= 1} (1 - 2^{-j})`

(the limiting invertibility probability of a uniform random binary matrix).
This file formalizes the elementary analytic part: the finite products are
nonnegative, antitone, bounded below by `exp (-2)`, and converge to a
positive real number `C`.  The arithmetic assertion that particular prime
matrices have invertibility density equal to this `C` is not addressed here.
-/

namespace TriSmallProduct
open Filter
open scoped Topology

/-- The `j`-th factor `1 - 2^{-(j+1)}`. -/
noncomputable def term (j : ℕ) : ℝ := 1 - (1 : ℝ) / (2 : ℝ) ^ (j + 1)

/-- The `k`-th partial Euler product `prod_{j<k} (1 - 2^{-(j+1)})`. -/
noncomputable def prod (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, term j

lemma term_nonneg (j : ℕ) : 0 ≤ term j := by
  unfold term
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) :=
    one_le_pow₀ (a := (2 : ℝ)) (n := j + 1) (by norm_num)
  have h1 : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hpow
  linarith

lemma term_le_one (j : ℕ) : term j ≤ 1 := by
  unfold term
  have h : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by positivity
  linarith

lemma prod_nonneg (k : ℕ) : 0 ≤ prod k :=
  Finset.prod_nonneg (fun j _ => term_nonneg j)

lemma prod_succ (k : ℕ) : prod (k + 1) = prod k * term k :=
  Finset.prod_range_succ term k

lemma prod_antitone : Antitone prod := by
  apply antitone_nat_of_succ_le
  intro k
  rw [prod_succ]
  have hP := prod_nonneg k
  have ht := term_le_one k
  nlinarith

lemma sum_inv_two_pow (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1) =
      1 - (1 : ℝ) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      rw [h2]
      have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hk]
      ring

/-- Elementary inequality `1 - x >= exp (-2x)` for `0 <= x <= 1/2`. -/
lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have hlog : -2 * x ≤ Real.log (1 - x) := by
    have hinvpos : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
    have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinvpos
    rw [Real.log_inv] at h1
    have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [ne_of_gt hpos]
      ring
    have hxdiv : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith
  exact (Real.le_log_iff_exp_le hpos).mp hlog

lemma exp_neg_two_mul_le_term (j : ℕ) :
    Real.exp (-2 * ((1 : ℝ) / (2 : ℝ) ^ (j + 1))) ≤ term j := by
  apply one_sub_ge_exp_neg_two_mul
  · positivity
  · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
    have hdiv : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    linarith

lemma exp_lower_prod (k : ℕ) : Real.exp (-2) ≤ prod k := by
  have hprod_ge :
      (∏ j ∈ Finset.range k, Real.exp (-2 * ((1 : ℝ) / (2 : ℝ) ^ (j + 1)))) ≤
        prod k :=
    Finset.prod_le_prod₀
      (fun j _ => (Real.exp_pos (-2 * ((1 : ℝ) / (2 : ℝ) ^ (j + 1)))).le)
      (fun j _ => exp_neg_two_mul_le_term j)
  have hexp_eq :
      (∏ j ∈ Finset.range k, Real.exp (-2 * ((1 : ℝ) / (2 : ℝ) ^ (j + 1)))) =
        Real.exp (-2 * ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  have hsum_le : (-2 : ℝ) ≤
      -2 * ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
    have hs := sum_inv_two_pow k
    have hpowpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ k := by positivity
    have hle1 : ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := by
      rw [hs]
      linarith
    nlinarith
  have hexp_le : Real.exp (-2 : ℝ) ≤
      Real.exp (-2 * ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) :=
    Real.exp_le_exp.mpr hsum_le
  rw [hexp_eq] at hprod_ge
  exact le_trans hexp_le hprod_ge

/-- The partial products converge to a strictly positive limit `C`. -/
theorem exists_pos_limit :
    ∃ C : ℝ, 0 < C ∧ Tendsto prod atTop (𝓝 C) := by
  have hanti : Antitone prod := prod_antitone
  have hbdd : BddBelow (Set.range prod) := by
    refine ⟨Real.exp (-2), ?_⟩
    rintro y ⟨k, rfl⟩
    exact exp_lower_prod k
  have ht := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ k, prod k, ?_, ht⟩
  have hle : Real.exp (-2) ≤ ⨅ k, prod k := le_ciInf (fun k => exp_lower_prod k)
  exact lt_of_lt_of_le (Real.exp_pos (-2)) hle

end TriSmallProduct
