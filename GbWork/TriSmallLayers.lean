import Mathlib

/-!
# Generic finite-sum bounds for small `triangle-log-saving` targets

The dyadic-layer targets `BW01`, `BW02`, `JT01`, `JT02`, `JT03`, `JT04`
all ask for quantitative bounds on sums indexed by the finite set

  `I = {i : h = 2^i, 4h <= N, L <= h, h L^2 <= N}`,   `L = log N`.

This file isolates the elementary combinatorial content: if a real family
`a : iota -> R` on a finite index type with `card iota <= L` satisfies a
uniform sup bound `|a i| <= A * L`, then the matching bound (BW01, JT01),
the signed-residual bound (JT02), and the disjoint-segment quadratic
variation bound (BW02, JT03) follow formally.  The analytic sup bound on
the arithmetic layers is *not* proved here; the file records the exact
conditional reduction.
-/

namespace TriSmallLayers
open scoped BigOperators

/-- A finite sum of terms bounded in absolute value by `M` has absolute value
at most `card iota * M`. -/
lemma sum_abs_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℝ) {M : ℝ}
    (hf : ∀ i, |f i| ≤ M) :
    |∑ i : ι, f i| ≤ (Fintype.card ι : ℝ) * M := by
  calc
    |∑ i : ι, f i| ≤ ∑ i : ι, |f i| := Finset.abs_sum_le_sum_abs f Finset.univ
    _ ≤ ∑ _i : ι, M := Finset.sum_le_sum (fun i _ => hf i)
    _ = (Fintype.card ι : ℝ) * M := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If `card iota <= L` and `|f i| <= A * L`, then `|sum f| <= A * L^2`. -/
lemma abs_sum_le_of_bounds {ι : Type*} [Fintype ι] (f : ι → ℝ) {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hcard : (Fintype.card ι : ℝ) ≤ L)
    (hf : ∀ i, |f i| ≤ A * L) :
    |∑ i : ι, f i| ≤ A * L ^ 2 := by
  have h1 := sum_abs_le_card_mul f hf
  have h2 : (Fintype.card ι : ℝ) * (A * L) ≤ L * (A * L) :=
    mul_le_mul_of_nonneg_right hcard (mul_nonneg hA hL)
  calc
    |∑ i : ι, f i| ≤ (Fintype.card ι : ℝ) * (A * L) := h1
    _ ≤ L * (A * L) := h2
    _ = A * L ^ 2 := by ring

/-- Matching bound: any bijection `sigma` of the index set gives total
`L1` matching error at most `(A + B) * L^2`.  This is the form of `JT01`
(where the matching is an arbitrary permutation of the dyadic scales). -/
lemma matching_bound {ι : Type*} [Fintype ι] (a b : ι → ℝ) (σ : ι ≃ ι)
    {A B L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hcard : (Fintype.card ι : ℝ) ≤ L)
    (ha : ∀ i, |a i| ≤ A * L) (hb : ∀ i, |b i| ≤ B * L) :
    ∑ i : ι, |a i - b (σ i)| ≤ (A + B) * L ^ 2 := by
  have hsum : ∑ i : ι, |a i - b (σ i)| ≤
      ∑ _i : ι, (A * L + B * L) := by
    apply Finset.sum_le_sum
    intro i _
    have htri : |a i - b (σ i)| ≤ |a i| + |b (σ i)| := by
      have := abs_add_le (a i) (-(b (σ i)))
      simpa [sub_eq_add_neg, abs_neg] using this
    have h1 := ha i
    have h2 := hb (σ i)
    linarith
  have hconst : ∑ _i : ι, (A * L + B * L) =
      (Fintype.card ι : ℝ) * (A * L + B * L) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAB : 0 ≤ A * L + B * L := by positivity
  have hcard2 : (Fintype.card ι : ℝ) * (A * L + B * L) ≤
      L * (A * L + B * L) :=
    mul_le_mul_of_nonneg_right hcard hAB
  calc
    ∑ i : ι, |a i - b (σ i)| ≤ (Fintype.card ι : ℝ) * (A * L + B * L) := by
      rw [← hconst]; exact hsum
    _ ≤ L * (A * L + B * L) := hcard2
    _ = (A + B) * L ^ 2 := by ring

/-- Self-matching form behind `BW01`: with `sigma = id`, the total
`sum |a i + a i|` is at most `2 A L^2`. -/
lemma self_pair_bound {ι : Type*} [Fintype ι] (a : ι → ℝ) {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hcard : (Fintype.card ι : ℝ) ≤ L)
    (ha : ∀ i, |a i| ≤ A * L) :
    ∑ i : ι, |a i + a i| ≤ 2 * A * L ^ 2 := by
  have hsum : ∑ i : ι, |a i + a i| ≤ ∑ _i : ι, (2 * (A * L)) := by
    apply Finset.sum_le_sum
    intro i _
    have h := abs_add_le (a i) (a i)
    have h1 := ha i
    linarith
  have hconst : ∑ _i : ι, (2 * (A * L)) =
      (Fintype.card ι : ℝ) * (2 * (A * L)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card ι : ℝ) * (2 * (A * L)) ≤ L * (2 * (A * L)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    ∑ i : ι, |a i + a i| ≤ (Fintype.card ι : ℝ) * (2 * (A * L)) := by
      rw [← hconst]; exact hsum
    _ ≤ L * (2 * (A * L)) := h2
    _ = 2 * A * L ^ 2 := by ring

/-- Key finite combinatorial inequality: for a pairwise disjoint family `F` of
subsets of a finite type, the sum of squared cardinalities is at most the
square of the total cardinality. -/
lemma sum_card_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (hdisj : (F : Set (Finset ι)).PairwiseDisjoint id) :
    ∑ J ∈ F, (J.card : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
  have h1 : ∑ J ∈ F, (J.card : ℝ) ^ 2 ≤ (∑ J ∈ F, (J.card : ℝ)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun J _ => by positivity)
  have hcard : ∑ J ∈ F, (J.card : ℝ) = ((F.biUnion id).card : ℝ) := by
    rw [Finset.card_biUnion hdisj]
    norm_cast
  have hle : (F.biUnion id).card ≤ Fintype.card ι :=
    Finset.card_le_univ (F.biUnion id)
  have hle' : ((F.biUnion id).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast hle
  have hnonneg : 0 ≤ ((F.biUnion id).card : ℝ) := by positivity
  have h2 : ((F.biUnion id).card : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 :=
    pow_le_pow_left₀ hnonneg hle' 2
  calc
    ∑ J ∈ F, (J.card : ℝ) ^ 2 ≤ (∑ J ∈ F, (J.card : ℝ)) ^ 2 := h1
    _ = ((F.biUnion id).card : ℝ) ^ 2 := by rw [hcard]
    _ ≤ (Fintype.card ι : ℝ) ^ 2 := h2

/-- Disjoint-segment quadratic variation bound behind `BW02` and `JT03`:
if `|a i| <= C L` and `card iota <= L`, then for every family `F` of pairwise
disjoint subsets (in particular, pairwise disjoint integer intervals),
`sum_{J in F} (sum_{i in J} a i)^2 <= C^2 L^4`. -/
lemma segment_quad_var_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcard : (Fintype.card ι : ℝ) ≤ L) (ha : ∀ i, |a i| ≤ C * L)
    (F : Finset (Finset ι))
    (hdisj : (F : Set (Finset ι)).PairwiseDisjoint id) :
    ∑ J ∈ F, (∑ i ∈ J, a i) ^ 2 ≤ C ^ 2 * L ^ 4 := by
  have hCL : 0 ≤ C * L := mul_nonneg hC hL
  have hterm : ∀ J ∈ F, (∑ i ∈ J, a i) ^ 2 ≤ (C * L * (J.card : ℝ)) ^ 2 := by
    intro J _
    have hsum : |∑ i ∈ J, a i| ≤ C * L * (J.card : ℝ) := by
      calc
        |∑ i ∈ J, a i| ≤ ∑ i ∈ J, |a i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ J, (C * L) := Finset.sum_le_sum (fun i _ => ha i)
        _ = (J.card : ℝ) * (C * L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = C * L * (J.card : ℝ) := by ring
    have hcardJ : 0 ≤ (J.card : ℝ) := by positivity
    have hbound : 0 ≤ C * L * (J.card : ℝ) := mul_nonneg hCL hcardJ
    have hsquare : (|∑ i ∈ J, a i|) ^ 2 ≤ (C * L * (J.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsum 2
    simpa [sq_abs] using hsquare
  have hstep1 : ∑ J ∈ F, (∑ i ∈ J, a i) ^ 2 ≤
      ∑ J ∈ F, (C * L * (J.card : ℝ)) ^ 2 :=
    Finset.sum_le_sum hterm
  have hfactor : ∑ J ∈ F, (C * L * (J.card : ℝ)) ^ 2 =
      (C * L) ^ 2 * ∑ J ∈ F, (J.card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    ring
  have hstep2 : (C * L) ^ 2 * ∑ J ∈ F, (J.card : ℝ) ^ 2 ≤
      (C * L) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_card_sq_le F hdisj
  have hstep3 : (C * L) ^ 2 * (Fintype.card ι : ℝ) ^ 2 ≤
      (C * L) ^ 2 * L ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hnn : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    exact pow_le_pow_left₀ hnn hcard 2
  calc
    ∑ J ∈ F, (∑ i ∈ J, a i) ^ 2 ≤ (C * L) ^ 2 * ∑ J ∈ F, (J.card : ℝ) ^ 2 := by
      rw [← hfactor]; exact hstep1
    _ ≤ (C * L) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := hstep2
    _ ≤ (C * L) ^ 2 * L ^ 2 := hstep3
    _ = C ^ 2 * L ^ 4 := by ring

/-- Signed residual estimate behind `JT02`: if a replacement `c i` satisfies
`|a i - c i| <= |a i|` pointwise (as for
`c i = sign(a i) * min(|a i|, |b i|)` when `a i * b i > 0`, and `0` otherwise),
then `|sum (a i - c i)| <= A L^2`. -/
lemma signed_residual_bound {ι : Type*} [Fintype ι] (a c : ι → ℝ) {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hcard : (Fintype.card ι : ℝ) ≤ L)
    (ha : ∀ i, |a i| ≤ A * L) (hc : ∀ i, |a i - c i| ≤ |a i|) :
    |∑ i : ι, (a i - c i)| ≤ A * L ^ 2 := by
  have hpoint : ∀ i, |a i - c i| ≤ A * L := fun i =>
    le_trans (hc i) (ha i)
  exact abs_sum_le_of_bounds (fun i => a i - c i) hA hL hcard hpoint

/-- Trivial conditional form behind `JT04`: nonnegative weights on
nonnegative pair energies can only increase the right-hand side. -/
lemma jt04_rhs_enlargement {k : Type*} [Fintype k] (L C E : ℝ)
    (w B : k → ℝ) (hC : 1 ≤ C) (hE : E ≤ C * L)
    (hw : ∀ j, 0 ≤ w j) (hB : ∀ j, 0 ≤ B j) :
    E ≤ C * (L + ∑ j : k, w j * B j) := by
  have hsum : 0 ≤ ∑ j : k, w j * B j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (hB j))
  have hL' : L ≤ L + ∑ j : k, w j * B j := le_add_of_nonneg_right hsum
  have hCL : C * L ≤ C * (L + ∑ j : k, w j * B j) :=
    mul_le_mul_of_nonneg_left hL' (by linarith)
  exact le_trans hE hCL

end TriSmallLayers
