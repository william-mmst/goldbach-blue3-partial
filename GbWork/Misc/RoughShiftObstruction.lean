import Mathlib

/-!
# Obstruction for `L-goldbach-rough-shift-search`

This file formalizes the elementary converse direction: the desired sparse shift
family together with the verified uniform-subtraction sieve lower bound forces
the number of Goldbach prime pairs to be at least `Y / 50` for every sufficiently
large even `N`.

The uniform-subtraction bound itself is kept as an explicit hypothesis
(`SourceUniform`), so this file only depends on Mathlib and can be checked
independently of the large imported proof modules.
-/

open Finset

namespace RoughShiftObstruction

open scoped Classical

/-- The Goldbach singular-series prediction `Y` from the task statement. -/
noncomputable def gbY (N : ℕ) : ℝ :=
  let L := Real.log (N : ℝ)
  2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
    (N : ℝ) / L ^ 2

/-- The number of ordered prime pairs summing to `N`. -/
noncomputable def gbG (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime)).card : ℝ)

/-- The rough integers in `[2, N)`. -/
noncomputable def roughSet (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter
    (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → (N : ℝ) ^ (50 / 309 : ℝ) ≤ (p : ℝ))

/-- The set `B` of composite rough reflections in the task statement. -/
noncomputable def roughCompositeSet (N : ℕ) : Finset ℕ :=
  (roughSet N).filter (fun n => ¬ n.Prime ∧ (N - n).Prime)

/-- The ordered off-diagonal overlap sum `F A`. -/
noncomputable def overlap (B A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a,
    (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)

/-- The desired shift-family conclusion at a fixed `N`. -/
noncomputable def TargetAt (N : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
    10 * (N : ℝ) ≤ (A.card : ℝ) * gbY N ∧
    (N : ℝ) * overlap (roughCompositeSet N) A ≤ 10 * ((A.card : ℝ) * gbY N) ^ 2

/-- The exact conclusion of the verified
`Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction`
at a fixed `N` and error `ε`. -/
noncomputable def SourceBoundAt (N : ℕ) (ε : ℝ) : Prop :=
  let L := Real.log (N : ℝ)
  let Y := gbY N
  let z := (N : ℝ) ^ (50 / 309 : ℝ)
  let R := roughSet N
  let D : Finset ℕ := R.filter (fun d : ℕ => (d : ℝ) * z ≤ (N : ℝ))
  let G := gbG N
  0 < Y ∧ ∀ c : ℝ, 0 ≤ c →
    ((3266958 / 1000000 - ε) * Y - G) * L ≤
      (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
          ((if (N - n).Prime then (1 : ℝ) else 0) - c)) +
        (1 + ε) * c * (N : ℝ) * (∑ d ∈ D, 1 / (d : ℝ))

/-- The uniform form of the verified source theorem. -/
def SourceUniform : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧
    ∀ N ≥ N₀, Even N → SourceBoundAt N ε

/-- The target statement, isolated as a proposition. -/
def TargetUniform : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → TargetAt N

/-- Cauchy--Schwarz lower bound for the diagonal-plus-off-diagonal energy of
translates of `B` by shifts in `A`. -/
theorem energy (N : ℕ) (B A : Finset ℕ)
    (hB : ∀ u ∈ B, u < N) (hA : ∀ a ∈ A, 100 * a ≤ N) :
    ((A.card : ℝ) * B.card) ^ 2 ≤ (101 / 100 * (N : ℝ)) *
      (overlap B A + (A.card : ℝ) * B.card) := by
  let S := range (N + N / 100)
  let T (a j : ℕ) := ∑ u ∈ B, if u + a = j then (1 : ℝ) else 0
  let K (a b : ℕ) :=
    (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
  have mem (a : ℕ) (ha : a ∈ A) (u : ℕ) (hu : u ∈ B) : u + a ∈ S := by
    apply mem_range.mpr
    have := hA a ha
    have := hB u hu
    omega
  have mass : (∑ j ∈ S, ∑ a ∈ A, T a j) = (A.card : ℝ) * B.card := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    unfold T
    rw [sum_comm]
    simp [sum_ite_eq, filter_eq_self.mpr (mem a ha)]
  have dot (a : ℕ) (ha : a ∈ A) (b : ℕ) :
      ∑ j ∈ S, T a j * T b j = K a b := by
    unfold T K
    rw [card_filter, sum_product]
    push_cast
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single_of_mem (u + a) (mem a ha u hu)]
    · simp [eq_comm]
    · intro j _ hj
      simp [Ne.symm hj]
  have diag (a : ℕ) : K a a = (B.card : ℝ) := by
    unfold K
    rw [card_filter, sum_product]
    simp
  have sq : (∑ j ∈ S, (∑ a ∈ A, T a j) ^ 2) =
      overlap B A + (A.card : ℝ) * B.card := by
    unfold overlap
    simp_rw [pow_two, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm, ← diag a, sum_erase_add _ _ ha]
    exact sum_congr rfl fun b _ => dot a ha b
  have c := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun j => ∑ a ∈ A, T a j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, mass] at c
  have cap : (S.card : ℝ) ≤ 101 / 100 * (N : ℝ) := by
    have e : 100 * S.card ≤ 101 * N := by simp only [S, card_range]; omega
    have er : 100 * (S.card : ℝ) ≤ 101 * N := by exact_mod_cast e
    linarith
  exact c.trans ((mul_le_mul_of_nonneg_right cap
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (congrArg (fun x : ℝ => 101 / 100 * (N : ℝ) * x) sq))

/-- The arithmetic contradiction from the energy bound. -/
theorem excess (n x t f : ℝ) (hn : 0 < n) (hx : 10 * n ≤ x)
    (ht : 324 / 100 * x ≤ t) (hf : n * f ≤ 10 * x ^ 2)
    (he : t ^ 2 ≤ 101 / 100 * n * (f + t)) : False := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  have u := mul_le_mul_of_nonneg_right hx tp.le
  have v := mul_le_mul_of_nonneg_right ht xp.le
  have w := mul_le_mul_of_nonneg_right ht tp.le
  nlinarith only [he, hf, u, v, w, sq_pos_of_pos xp]

/-- At a fixed `N`, the source bound and the target shift family force
`G > Y / 50`. -/
theorem lower_goldbach_of_target
    (N : ℕ) (hN : 4 ≤ N)
    (hsrc : ((326 / 100 : ℝ) * gbY N - gbG N) * Real.log (N : ℝ) ≤
      ∑ n ∈ roughSet N, (Real.log n - ArithmeticFunction.vonMangoldt n) *
        (if (N - n).Prime then (1 : ℝ) else 0))
    (htarget : TargetAt N) : gbY N / 50 < gbG N := by
  obtain ⟨A, hA, hx, hf⟩ := htarget
  let L := Real.log (N : ℝ)
  let Y := gbY N
  let G := gbG N
  let B := roughCompositeSet N
  have hr (u : ℕ) (hu : u ∈ roughSet N) : 2 ≤ u ∧ u < N :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
  have hb (u : ℕ) (hu : u ∈ B) : u < N := (hr u (Finset.mem_filter.mp hu).1).2
  have lp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsum : (326 / 100 * Y - G) * L ≤ (B.card : ℝ) * L := by
    apply hsrc.trans
    change _ ≤ (((roughSet N).filter (fun n => ¬ n.Prime ∧ (N - n).Prime)).card : ℝ) * L
    rw [← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter (fun u : ℕ => ¬ u.Prime ∧ (N - u).Prime)]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hp : u.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases hq : (N - u).Prime
    · simp only [hp, hq, not_false_eq_true, and_self, ite_true, mul_one]
      have hh := hr u hu
      exact (sub_le_self (Real.log u)
        (ArithmeticFunction.vonMangoldt_nonneg (n := u))).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < u by omega))
          (by exact_mod_cast hh.2.le))
    · simp [hq]
  by_contra hcon
  push Not at hcon
  have hG : G ≤ Y / 50 := hcon
  have hB324 : 324 / 100 * Y ≤ (B.card : ℝ) := by
    have : 326 / 100 * Y - G ≤ (B.card : ℝ) := le_of_mul_le_mul_right hsum lp
    linarith
  let x : ℝ := (A.card : ℝ) * Y
  let t : ℝ := (A.card : ℝ) * (B.card : ℝ)
  let f : ℝ := overlap B A
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx10 : 10 * (N : ℝ) ≤ x := hx
  have ht : 324 / 100 * x ≤ t := by
    dsimp [x, t]
    calc
      324 / 100 * ((A.card : ℝ) * Y) = (A.card : ℝ) * (324 / 100 * Y) := by ring
      _ ≤ (A.card : ℝ) * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_left hB324 (Nat.cast_nonneg _)
  have hf10 : (N : ℝ) * f ≤ 10 * x ^ 2 := hf
  have he := energy N B A hb hA
  change t ^ 2 ≤ 101 / 100 * (N : ℝ) * (f + t) at he
  exact excess (N : ℝ) x t f hNpos hx10 ht hf10 he

/-- Main machine-checked reduction: the target together with the verified
uniform-subtraction theorem implies `G > Y / 50` for all sufficiently large
even `N`. In particular it implies the strong Goldbach conjecture for all
sufficiently large even integers. -/
theorem target_implies_lower_goldbach
    (hSource : SourceUniform) (hTarget : TargetUniform) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → gbY N / 50 < gbG N := by
  obtain ⟨T₀, hT₀, hT⟩ := hTarget
  obtain ⟨S₀, hS₀, hS⟩ := hSource (6958 / 1000000) (by norm_num)
  refine ⟨max T₀ S₀, hT₀.trans (le_max_left _ _), ?_⟩
  intro N hN hev
  have hTarg : TargetAt N := hT N ((le_max_left _ _).trans hN) hev
  have hsrc := hS N ((le_max_right _ _).trans hN) hev
  have hsrc0 := hsrc.2 0 (le_refl (0 : ℝ))
  simp only [sub_zero, mul_zero, zero_mul, add_zero] at hsrc0
  have hcoef : (3266958 / 1000000 : ℝ) - 6958 / 1000000 = 326 / 100 := by norm_num
  rw [hcoef] at hsrc0
  exact lower_goldbach_of_target N (hS₀.trans ((le_max_right _ _).trans hN)) hsrc0 hTarg

/-- Explicit corollary: the target implies the strong Goldbach conjecture for
all sufficiently large even integers. -/
theorem target_implies_goldbach
    (hSource : SourceUniform) (hTarget : TargetUniform) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∃ p : ℕ, p.Prime ∧ (N - p).Prime := by
  obtain ⟨N₀, hN₀, hlower⟩ := target_implies_lower_goldbach hSource hTarget
  obtain ⟨S₀, _, hS⟩ := hSource (6958 / 1000000) (by norm_num)
  refine ⟨max N₀ S₀, hN₀.trans (le_max_left _ _), ?_⟩
  intro N hN hev
  have hY : 0 < gbY N :=
    (hS N ((le_max_right _ _).trans hN) hev).1
  have hGpos : 0 < gbG N :=
    lt_trans (by positivity : 0 < gbY N / 50)
      (hlower N ((le_max_left _ _).trans hN) hev)
  have hcard : 0 < ((Finset.range N).filter
      (fun p => p.Prime ∧ (N - p).Prime)).card := by
    have hreal : (0 : ℝ) <
        (((Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime)).card : ℝ) := by
      simpa [gbG] using hGpos
    exact_mod_cast hreal
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

end RoughShiftObstruction
