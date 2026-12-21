import Mathlib

/-!
# Partial results for `L-twin-primes-oddmark-discriminant-range`

The frozen task asks, for an odd finite field `F` of cardinality `q`, a squarefree monic
polynomial `g` of degree `m` (`2 ≤ m ≤ N`), and `a` coprime to `g`, for the bound
`|fiber - bulk / phi| ≤ 2 A q^((N-m)/2)` under the hypothesis `A < q^((N-m)/2)`, where
`D(Y) = χ(disc Y)` and `A = C(N+m-2, 2m-2) + √q C(N+m-2, 2m-3)`.

We prove here:

* `abs_D_le_one`: `|D Y| ≤ 1`.
* `phi_pos`, `card_coprime_cast`: the unit-fibre count from the verified module
  `Conjectures.TwinPrimes.OddmarkUnitFibers` (adapted self-contained).
* `abs_fiber_le`, `abs_bulk_le`: the two trivial counting bounds.
* `oddmark_discriminant_trivial_range`: the **complementary range**
  `q^((N-m)/2) ≤ A`, where the task's inequality holds by trivial lift counts.
* `bulk_eq_sum_fibers`: exact decomposition of `bulk` into unit-class fibre sums.
* `oddmark_discriminant_of_fiber_bound`: **reduction of the remaining range** to a uniform
  single-fibre character-sum bound `|∑_X D(b + g M_X)| ≤ B` for all unit classes `b`.
  Specializing `B = A q^((N-m)/2)` reduces the whole task to the geometric estimate
  `|∑_X χ(disc(b + g M_X))| ≤ A q^((N-m)/2)`.

The file contains no unfinished proofs and no axioms beyond Mathlib's kernel axioms.
-/

open Polynomial Finset

namespace TwinOddmarkAux
attribute [local instance] Classical.propDecidable
noncomputable section

variable {F : Type} [Field F] {n i : ℕ}

/-- `V n x` is the polynomial of degree `< n` encoded by `x : Fin n → F`. -/
def V (x : Fin n → F) : Polynomial F := ∑ j, C (x j) * X ^ (j : ℕ)
/-- `read n P` extracts the first `n` coefficients of `P`. -/
def read (n : ℕ) (P : Polynomial F) (i : Fin n) := P.coeff i

lemma low (x : Fin n → F) (i : Fin n) : (V x).coeff i = x i := by
  simp [V, Fin.val_inj]

lemma high (x : Fin n → F) (h : n ≤ i) : (V x).coeff i = 0 := by
  rw [V, finsetSum_coeff]
  exact sum_eq_zero fun j _ => by
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

lemma inj : Function.Injective (V : (Fin n → F) → Polynomial F) := by
  intro x y e
  funext i
  rw [← low x i, ← low y i, e]

/-- `M n x = X^n + V n x` is the monic polynomial of degree `n` encoded by `x`. -/
def M (x : Fin n → F) : Polynomial F := X ^ n + V x

lemma minj : Function.Injective (M : (Fin n → F) → Polynomial F) :=
  fun _ _ h => inj (add_left_cancel h)

lemma spec (x : Fin n → F) : (M x).Monic ∧ (M x).natDegree = n := by
  have hl : (M x).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [M, coeff_add, high x hi.le, coeff_X_pow, ite_eq_right hi.ne', add_zero]
  have ht : (M x).coeff n = 1 := by
    rw [M, coeff_add, high x le_rfl, coeff_X_pow, ite_eq_left rfl, add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hl ht,
    natDegree_eq_of_le_of_coeff_ne_zero hl (ht.symm ▸ one_ne_zero)⟩

lemma recover {P : Polynomial F} (hp : P.Monic) (hn : P.natDegree = n) : M (read n P) = P := by
  ext i
  rw [M, coeff_add, coeff_X_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [ite_eq_right h.ne, zero_add]
    exact low _ ⟨i, h⟩
  · rw [ite_eq_left rfl, high _ le_rfl, add_zero, ← hn, hp.coeff_natDegree]
  rw [ite_eq_right h.ne', high _ h.le, zero_add, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma lo (x : Fin n → F) (hn : 0 < n) : (V x).natDegree < n := by
  by_cases he : V x = 0
  · simpa [he]
  exact (natDegree_lt_iff_degree_lt he).mpr ((degree_lt_iff_coeff_zero _ _).mpr fun _ => high _)

lemma recV {P : Polynomial F} (h : P.natDegree < n) : V (read n P) = P := by
  ext i
  by_cases hi : i < n
  · exact low _ ⟨i, hi⟩
  rw [high _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Unit-fibre counting lemma (same argument as `Conjectures.TwinPrimes.OddmarkUnitFibers`). -/
lemma count [Fintype F] {m : ℕ} {g : Polynomial F} (hm : 1 ≤ m) (hn : m ≤ n)
    (hg : g.Monic) (hd : g.natDegree = m) (P : Polynomial F → Prop) [DecidablePred P]
    (hp : ∀ a b, P (a + g * b) ↔ P a) :
    ((univ : Finset (Fin n → F)).filter fun x => P (M x)).card =
      ((univ : Finset (Fin m → F)).filter fun x => P (V x)).card * Fintype.card F ^ (n - m) := by
  classical
  let D := (Fin m → F) × (Fin (n - m) → F)
  let H := fun u : D => V u.1 + g * M u.2
  let f := fun u : D => read n (H u)
  have he (u : D) : M (f u) = H u := by
    have hs := hg.mul (spec u.2).1
    have ht : (g * M u.2).natDegree = n := by
      rw [Monic.natDegree_mul hg (spec u.2).1, hd, (spec _).2]; omega
    have hr := degree_lt_degree (show (V u.1).natDegree < (g * M u.2).natDegree by
      rw [ht]; exact (lo _ hm).trans_le hn)
    exact recover (hs.add_of_right hr) ((natDegree_add_eq_right_of_degree_lt hr).trans ht)
  have hdiv (u : D) : H u /ₘ g = M u.2 ∧ H u %ₘ g = V u.1 :=
    div_modByMonic_unique _ _ hg ⟨rfl, degree_lt_degree (by rw [hd]; exact lo _ hm)⟩
  have hi : Function.Injective f := by
    intro u v e
    have eq : H u = H v := by rw [← he, ← he, e]
    apply Prod.ext
    · exact inj (by rw [← (hdiv u).2, ← (hdiv v).2, eq])
    exact minj (by rw [← (hdiv u).1, ← (hdiv v).1, eq])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by simp [D, ← pow_add, Nat.add_sub_of_le hn]⟩
  let E := Equiv.ofBijective f hb
  rw [card_filter, ← E.sum_comp, card_filter]
  change (∑ u : (Fin m → F) × (Fin (n - m) → F), if P (M (f u)) then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [he, H, hp, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← sum_mul, mul_comm (Fintype.card F ^ (n - m))]

variable [Fintype F]

/-- The discriminant sign function `D : F[X] → ℝ`. -/
noncomputable def D (Y : Polynomial F) : ℝ := by
  classical
  exact if Y.discr = 0 then 0 else if IsSquare Y.discr then 1 else -1

lemma abs_D_le_one (Y : Polynomial F) : |D Y| ≤ 1 := by
  classical
  unfold D
  split_ifs <;> norm_num

/-- Number of unit residue classes modulo `g`. -/
noncomputable def phi (m : ℕ) (g : Polynomial F) : ℕ := by
  classical
  exact ((univ : Finset (Fin m → F)).filter fun r => IsCoprime (V (n := m) r) g).card

lemma phi_pos {m : ℕ} {g : Polynomial F} (hm : 1 ≤ m) (hg : g.Monic)
    (hd : g.natDegree = m) : 0 < phi m g := by
  unfold phi
  have hp : (1 : Polynomial F).natDegree < m := by
    rw [natDegree_one]; omega
  apply card_pos.mpr
  refine ⟨read m (1 : Polynomial F), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  show IsCoprime (V (read m (1 : Polynomial F))) g
  rw [recV (n := m) hp]
  exact isCoprime_one_left

lemma card_coprime_cast {N m : ℕ} {g : Polynomial F} (hm : 1 ≤ m) (hN : m ≤ N)
    (hg : g.Monic) (hd : g.natDegree = m) :
    (((univ : Finset (Fin N → F)).filter fun x => IsCoprime (M x) g).card : ℝ) =
      (phi m g : ℝ) * (Fintype.card F : ℝ) ^ (N - m) := by
  classical
  have ht := count (n := N) (F := F) hm hN hg hd (fun x => IsCoprime x g) (by
    intro a b
    rw [IsCoprime.add_mul_left_left_iff])
  have he := congrArg (Nat.cast : ℕ → ℝ) ht
  rw [Nat.cast_mul, Nat.cast_pow] at he
  simpa [phi] using he

/-- The `bulk` sum in the task statement. -/
noncomputable def bulk (N m : ℕ) (g : Polynomial F) : ℝ := by
  classical
  exact ∑ Y : Fin N → F, if IsCoprime (M (n := N) Y) g then D (M Y) else 0

/-- The `fiber` sum in the task statement. -/
noncomputable def fiber (N m : ℕ) (g a : Polynomial F) : ℝ := by
  classical
  exact ∑ X : Fin (N - m) → F, D ((a %ₘ g) + g * M (n := N - m) X)

/-- The centred fibre sum over a unit residue class `b`. -/
noncomputable def fiberAt (N m : ℕ) (g : Polynomial F) (b : Fin m → F) : ℝ := by
  classical
  exact if IsCoprime (V (n := m) b) g then
    (∑ X : Fin (N - m) → F, D (V b + g * M (n := N - m) X)) else 0

lemma abs_bulk_le {N m : ℕ} {g : Polynomial F} (hm : 1 ≤ m) (hN : m ≤ N)
    (hg : g.Monic) (hd : g.natDegree = m) :
    |bulk N m g| ≤ (phi m g : ℝ) * (Fintype.card F : ℝ) ^ (N - m) := by
  classical
  have hterm : ∀ Y : Fin N → F,
      |(if IsCoprime (M (n := N) Y) g then D (M Y) else 0)| ≤
        if IsCoprime (M (n := N) Y) g then (1 : ℝ) else 0 := by
    intro Y
    split_ifs with h
    · simpa using abs_D_le_one (M Y)
    · simp
  unfold bulk
  calc |∑ Y : Fin N → F, (if IsCoprime (M (n := N) Y) g then D (M Y) else 0)|
      ≤ ∑ Y : Fin N → F, |(if IsCoprime (M (n := N) Y) g then D (M Y) else 0)| := by
        simpa using Finset.abs_sum_le_sum_abs
          (fun Y : Fin N → F => (if IsCoprime (M (n := N) Y) g then D (M Y) else 0)) Finset.univ
    _ ≤ ∑ Y : Fin N → F, (if IsCoprime (M (n := N) Y) g then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun Y _ => hterm Y)
    _ = (((univ : Finset (Fin N → F)).filter fun x => IsCoprime (M x) g).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
    _ = (phi m g : ℝ) * (Fintype.card F : ℝ) ^ (N - m) :=
        card_coprime_cast hm hN hg hd

lemma abs_fiber_le (N m : ℕ) (g a : Polynomial F) :
    |fiber N m g a| ≤ (Fintype.card F : ℝ) ^ (N - m) := by
  classical
  unfold fiber
  calc |∑ X : Fin (N - m) → F, D ((a %ₘ g) + g * M (n := N - m) X)|
      ≤ ∑ X : Fin (N - m) → F, |D ((a %ₘ g) + g * M (n := N - m) X)| := by
        simpa using Finset.abs_sum_le_sum_abs
          (fun X : Fin (N - m) → F => D ((a %ₘ g) + g * M (n := N - m) X)) Finset.univ
    _ ≤ ∑ _X : Fin (N - m) → F, (1 : ℝ) :=
        Finset.sum_le_sum (fun X _ => abs_D_le_one _)
    _ = (Fintype.card F : ℝ) ^ (N - m) := by
        simp

/-- **Complementary range** (`q^((N-m)/2) ≤ A`): the task's inequality holds by trivial
`|D| ≤ 1` and the exact unit-fibre count. -/
theorem oddmark_discriminant_trivial_range
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    (N m : ℕ) (hm2 : 2 ≤ m) (hmN : m ≤ N) (g a : Polynomial F)
    (hg : g.Monic) (hgs : Squarefree g) (hdeg : g.natDegree = m) (hcop : IsCoprime a g)
    (hA : (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2) ≤
      ((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) :
    |fiber N m g a - bulk N m g / (phi m g : ℝ)| ≤
      2 * (((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
        (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hphi_pos_nat : 0 < phi m g := phi_pos hm1 hg hdeg
  have hphi_pos : (0 : ℝ) < (phi m g : ℝ) := by exact_mod_cast hphi_pos_nat
  set q : ℝ := (Fintype.card F : ℝ) with hq_def
  set d : ℕ := N - m with hd_def
  set A : ℝ := ((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt q with hA_def
  have hfib : |fiber N m g a| ≤ q ^ d := by
    simpa [q, d] using abs_fiber_le (F := F) N m g a
  have hbulk : |bulk N m g| ≤ (phi m g : ℝ) * q ^ d := by
    simpa [q, d] using abs_bulk_le (F := F) (N := N) (m := m) (g := g) hm1 hmN hg hdeg
  have hquot : |bulk N m g / (phi m g : ℝ)| ≤ q ^ d := by
    rw [abs_div, abs_of_pos hphi_pos, div_le_iff₀ hphi_pos]
    calc |bulk N m g| ≤ (phi m g : ℝ) * q ^ d := hbulk
      _ = q ^ d * (phi m g : ℝ) := mul_comm _ _
  have htri : |fiber N m g a - bulk N m g / (phi m g : ℝ)| ≤ 2 * q ^ d := by
    calc |fiber N m g a - bulk N m g / (phi m g : ℝ)|
        ≤ |fiber N m g a| + |bulk N m g / (phi m g : ℝ)| := abs_sub _ _
      _ ≤ q ^ d + q ^ d := add_le_add hfib hquot
      _ = 2 * q ^ d := by ring
  have hqd : q ^ d = q ^ ((d : ℝ) / 2) * q ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hq_pos]
    · rw [← Real.rpow_natCast]
      congr 1
      push_cast
      ring
  have hA' : q ^ ((d : ℝ) / 2) ≤ A := by simpa [q, d, A] using hA
  have hqd_le : q ^ d ≤ A * q ^ ((d : ℝ) / 2) := by
    rw [hqd]
    exact mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg hq_pos.le _)
  calc |fiber N m g a - bulk N m g / (phi m g : ℝ)|
      ≤ 2 * q ^ d := htri
    _ ≤ 2 * (A * q ^ ((d : ℝ) / 2)) := by gcongr
    _ = 2 * A * q ^ ((d : ℝ) / 2) := by ring
    _ = _ := by simp [A, q, d]

/-- The `bulk` sum decomposes exactly into the sum of single-fibre sums over unit residue
classes. -/
lemma bulk_eq_sum_fibers {N m : ℕ} {g : Polynomial F} (hm : 1 ≤ m) (hN : m ≤ N)
    (hg : g.Monic) (hd : g.natDegree = m) :
    bulk N m g = ∑ b : Fin m → F, fiberAt N m g b := by
  classical
  let H := fun u : (Fin m → F) × (Fin (N - m) → F) => V u.1 + g * M u.2
  let f := fun u : (Fin m → F) × (Fin (N - m) → F) => read N (H u)
  have he (u : (Fin m → F) × (Fin (N - m) → F)) : M (n := N) (f u) = H u := by
    have hs := hg.mul (spec (n := N - m) u.2).1
    have ht : (g * M u.2).natDegree = N := by
      rw [Monic.natDegree_mul hg (spec u.2).1, hd, (spec _).2]; omega
    have hr := degree_lt_degree (show (V u.1).natDegree < (g * M u.2).natDegree by
      rw [ht]; exact (lo _ hm).trans_le hN)
    exact recover (hs.add_of_right hr) ((natDegree_add_eq_right_of_degree_lt hr).trans ht)
  have hdiv (u : (Fin m → F) × (Fin (N - m) → F)) :
      H u /ₘ g = M u.2 ∧ H u %ₘ g = V u.1 :=
    div_modByMonic_unique _ _ hg ⟨rfl, degree_lt_degree (by rw [hd]; exact lo _ hm)⟩
  have hi : Function.Injective f := by
    intro u v e
    have eq : H u = H v := by rw [← he, ← he, e]
    apply Prod.ext
    · exact inj (by rw [← (hdiv u).2, ← (hdiv v).2, eq])
    exact minj (by rw [← (hdiv u).1, ← (hdiv v).1, eq])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by simp [← pow_add, Nat.add_sub_of_le hN]⟩
  let e : (Fin m → F) × (Fin (N - m) → F) ≃ (Fin N → F) := Equiv.ofBijective f hb
  have hcop : ∀ (b : Fin m → F) (X : Fin (N - m) → F),
      IsCoprime (H (b, X)) g ↔ IsCoprime (V (n := m) b) g := by
    intro b X
    rw [show H (b, X) = V b + g * M (n := N - m) X from rfl,
      IsCoprime.add_mul_left_left_iff]
  unfold bulk
  rw [← Equiv.sum_comp e]
  change (∑ u : (Fin m → F) × (Fin (N - m) → F),
      if IsCoprime (M (n := N) (f u)) g then D (M (n := N) (f u)) else 0) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : IsCoprime (V (n := m) b) g
  · unfold fiberAt
    rw [if_pos hb]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [he, if_pos ((hcop b X).mpr hb)]
  · unfold fiberAt
    rw [if_neg hb]
    refine Finset.sum_eq_zero fun X _ => ?_
    rw [he, if_neg (mt (hcop b X).mp hb)]

/-- **Reduction of the task to a uniform single-fibre bound.**  If every unit residue class
`b` satisfies `|∑_X D(b + g M_X)| ≤ B`, then the task's discrepancy is at most `2 B`. -/
theorem oddmark_discriminant_of_fiber_bound
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    (N m : ℕ) (hm2 : 2 ≤ m) (hmN : m ≤ N) (g a : Polynomial F)
    (hg : g.Monic) (hgs : Squarefree g) (hdeg : g.natDegree = m) (hcop : IsCoprime a g)
    (B : ℝ) (hB : 0 ≤ B)
    (hfib : ∀ b : Fin m → F, IsCoprime (V (n := m) b) g →
      |∑ X : Fin (N - m) → F, D (V b + g * M (n := N - m) X)| ≤ B) :
    |fiber N m g a - bulk N m g / (phi m g : ℝ)| ≤ 2 * B := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hphi_pos_nat : 0 < phi m g := phi_pos hm1 hg hdeg
  have hphi_pos : (0 : ℝ) < (phi m g : ℝ) := by exact_mod_cast hphi_pos_nat
  -- the fibre over `a` is the fibre over the unit class `b₀ = read m (a %ₘ g)`
  have hd_lt : (a %ₘ g).natDegree < m := by
    rw [← hdeg]
    exact natDegree_modByMonic_lt a hg (hg.natDegree_pos.mp (by omega))
  let b0 : Fin m → F := read m (a %ₘ g)
  have hb0 : V (n := m) b0 = a %ₘ g := recV hd_lt
  have hb0_cop : IsCoprime (V (n := m) b0) g := by
    rw [hb0]
    have hdecomp : a = a %ₘ g + g * (a /ₘ g) := by
      rw [modByMonic_eq_sub_mul_div]; ring
    have h2 : IsCoprime (a %ₘ g + g * (a /ₘ g)) g := by
      rw [← hdecomp]; exact hcop
    exact (IsCoprime.add_mul_left_left_iff (x := a %ₘ g) (y := g) (z := a /ₘ g)).mp h2
  have hfiber_bound : |fiber N m g a| ≤ B := by
    unfold fiber
    rw [← hb0]
    exact hfib b0 hb0_cop
  -- decompose `bulk` into unit-class fibres and bound it by `phi * B`
  have hbulk_bound : |bulk N m g| ≤ (phi m g : ℝ) * B := by
    rw [bulk_eq_sum_fibers (F := F) hm1 hmN hg hdeg]
    calc |∑ b : Fin m → F, fiberAt N m g b|
        ≤ ∑ b : Fin m → F, |fiberAt N m g b| := by
          simpa using Finset.abs_sum_le_sum_abs (fun b : Fin m → F => fiberAt N m g b) Finset.univ
      _ ≤ ∑ b : Fin m → F, if IsCoprime (V (n := m) b) g then B else 0 := by
          refine Finset.sum_le_sum fun b _ => ?_
          classical
          unfold fiberAt
          split_ifs with hb
          · simpa using hfib b hb
          · simp
      _ = (phi m g : ℝ) * B := by
          rw [← Finset.sum_filter]
          simp [phi, Finset.sum_const, nsmul_eq_mul]
  have hquot : |bulk N m g / (phi m g : ℝ)| ≤ B := by
    rw [abs_div, abs_of_pos hphi_pos, div_le_iff₀ hphi_pos]
    calc |bulk N m g| ≤ (phi m g : ℝ) * B := hbulk_bound
      _ = B * (phi m g : ℝ) := mul_comm _ _
  calc |fiber N m g a - bulk N m g / (phi m g : ℝ)|
      ≤ |fiber N m g a| + |bulk N m g / (phi m g : ℝ)| := abs_sub _ _
    _ ≤ B + B := add_le_add hfiber_bound hquot
    _ = 2 * B := by ring

/-- Explicit specialization of `oddmark_discriminant_of_fiber_bound` to the constant
`A q^((N-m)/2)` appearing in the task. -/
theorem oddmark_discriminant_of_fiber_bound_A
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    (N m : ℕ) (hm2 : 2 ≤ m) (hmN : m ≤ N) (g a : Polynomial F)
    (hg : g.Monic) (hgs : Squarefree g) (hdeg : g.natDegree = m) (hcop : IsCoprime a g)
    (hfib : ∀ b : Fin m → F, IsCoprime (V (n := m) b) g →
      |∑ X : Fin (N - m) → F, D (V b + g * M (n := N - m) X)| ≤
        (((N + m - 2).choose (2 * m - 2) : ℝ) +
          ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
          (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2)) :
    |fiber N m g a - bulk N m g / (phi m g : ℝ)| ≤
      2 * (((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
        (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2) := by
  have hB : 0 ≤ (((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
        (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2) := by positivity
  have h := oddmark_discriminant_of_fiber_bound F hodd N m hm2 hmN g a hg hgs hdeg hcop
    _ hB hfib
  calc |fiber N m g a - bulk N m g / (phi m g : ℝ)|
      ≤ 2 * ((((N + m - 2).choose (2 * m - 2) : ℝ) +
          ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
          (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2)) := h
    _ = _ := by ring

/-- The full frozen task follows from the nontrivial-range statement alone: the complementary
range `q^((N-m)/2) ≤ A` is `oddmark_discriminant_trivial_range`. -/
theorem oddmark_discriminant_full_of_nontrivial
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    (N m : ℕ) (hm2 : 2 ≤ m) (hmN : m ≤ N) (g a : Polynomial F)
    (hg : g.Monic) (hgs : Squarefree g) (hdeg : g.natDegree = m) (hcop : IsCoprime a g)
    (hmain : (((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) <
        (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2) →
      |fiber N m g a - bulk N m g / (phi m g : ℝ)| ≤
        2 * (((N + m - 2).choose (2 * m - 2) : ℝ) +
          ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
          (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2)) :
    |fiber N m g a - bulk N m g / (phi m g : ℝ)| ≤
      2 * (((N + m - 2).choose (2 * m - 2) : ℝ) +
        ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F)) *
        (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2) := by
  rcases lt_or_ge (((N + m - 2).choose (2 * m - 2) : ℝ) +
      ((N + m - 2).choose (2 * m - 3) : ℝ) * Real.sqrt (Fintype.card F))
      ((Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2)) with hlt | hge
  · exact hmain hlt
  · exact oddmark_discriminant_trivial_range F hodd N m hm2 hmN g a hg hgs hdeg hcop hge

end
end TwinOddmarkAux
