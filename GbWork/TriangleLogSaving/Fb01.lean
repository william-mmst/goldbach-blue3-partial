import Mathlib

/-!
# Structural reduction for `FB01`

We mirror the definitions of `FB01` from the desk statement and record the
elementary decomposition of the rough rows into four disjoint classes:

* `P`: hit rows whose reflection `n - q` is prime;
* `H`: hit rows whose reflection is composite;
* `U`: non-hit rows whose reflection is composite;
* `G`: non-hit rows whose reflection is prime.

Then `A = P ⊔ H`, `D = H ⊔ U`, and the target inequality `3 * D ≤ 10 * A`
is equivalent to `3 * U.card ≤ 7 * H.card + 10 * P.card`.

The analytic content (an unconditional lower bound for `A` or an upper bound
for `U`) is not proved here; the file isolates the exact finite-set reduction.
-/

open scoped Classical

namespace Fb01

noncomputable section

def win (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n

def rough (n x : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x

def R (n : ℕ) : Finset ℕ :=
  (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)

def hit (n q : ℕ) : Prop :=
  ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q

def A (n : ℕ) : Finset ℕ := (R n).filter (hit n)

def D (n : ℕ) : Finset ℕ := (R n).filter fun q => ¬ Nat.Prime (n-q)

/-- Hit and reflection composite. -/
def H (n : ℕ) : Finset ℕ :=
  (R n).filter fun q => hit n q ∧ ¬ Nat.Prime (n-q)

/-- Hit and reflection prime. -/
def P (n : ℕ) : Finset ℕ :=
  (R n).filter fun q => hit n q ∧ Nat.Prime (n-q)

/-- Not hit and reflection composite. -/
def U (n : ℕ) : Finset ℕ :=
  (R n).filter fun q => ¬ hit n q ∧ ¬ Nat.Prime (n-q)

/-- Not hit and reflection prime. -/
def G (n : ℕ) : Finset ℕ :=
  (R n).filter fun q => ¬ hit n q ∧ Nat.Prime (n-q)

lemma le_cube_of_two_le {p : ℕ} (hp : 2 ≤ p) : p ≤ p^3 := by
  have h : p^1 ≤ p^3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  simpa using h

lemma pow_le_of_five_le_sq {p n : ℕ} (hp : 2 ≤ p) (h : p^5 ≤ n^2) : p ≤ n := by
  by_contra hlt
  have hpn : n < p := Nat.lt_of_not_le hlt
  have h2 : n^2 < p^2 := Nat.pow_lt_pow_left hpn (by norm_num)
  have h3 : p^2 ≤ p^5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- Membership in the interval `[2, n]` is automatic in the definition of `hit`. -/
lemma hit_iff (n q : ℕ) :
    hit n q ↔ ∃ p : ℕ, Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q := by
  constructor
  · rintro ⟨p, _hpI, hpp, hp3, hp5, hdvd⟩
    exact ⟨p, hpp, hp3, hp5, hdvd⟩
  · rintro ⟨p, hpp, hp3, hp5, hdvd⟩
    refine ⟨p, ?_, hpp, hp3, hp5, hdvd⟩
    simp only [Finset.mem_Icc]
    exact ⟨hpp.two_le, pow_le_of_five_le_sq hpp.two_le hp5⟩

/-- Membership in `[2, n]` is also automatic in the definition of `rough`. -/
lemma rough_iff (n x : ℕ) :
    rough n x ↔ ∀ p : ℕ, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x := by
  constructor
  · intro h p hpp hp3
    refine h p ?_ hpp hp3
    simp only [Finset.mem_Icc]
    exact ⟨hpp.two_le, le_trans (le_cube_of_two_le hpp.two_le) hp3⟩
  · intro h p _ hpp hp3
    exact h p hpp hp3

lemma card_A (n : ℕ) : (A n).card = (P n).card + (H n).card := by
  have h := Finset.card_filter_add_card_filter_not (s := A n)
    (p := fun q => Nat.Prime (n-q))
  have hP : (A n).filter (fun q => Nat.Prime (n-q)) = P n := by
    ext q
    simp only [A, P, Finset.mem_filter]
    tauto
  have hH : (A n).filter (fun q => ¬ Nat.Prime (n-q)) = H n := by
    ext q
    simp only [A, H, Finset.mem_filter]
    tauto
  rw [hP, hH] at h
  omega

lemma card_D (n : ℕ) : (D n).card = (H n).card + (U n).card := by
  have h := Finset.card_filter_add_card_filter_not (s := D n) (p := fun q => hit n q)
  have hH : (D n).filter (fun q => hit n q) = H n := by
    ext q
    simp only [D, H, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hcomp⟩, hhit⟩
      exact ⟨hq, hhit, hcomp⟩
    · rintro ⟨hq, hhit, hcomp⟩
      exact ⟨⟨hq, hcomp⟩, hhit⟩
  have hU : (D n).filter (fun q => ¬ hit n q) = U n := by
    ext q
    simp only [D, U, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hcomp⟩, hnhit⟩
      exact ⟨hq, hnhit, hcomp⟩
    · rintro ⟨hq, hnhit, hcomp⟩
      exact ⟨⟨hq, hcomp⟩, hnhit⟩
  rw [hH, hU] at h
  omega

/-- The `FB01` inequality rewritten on the four disjoint row classes. -/
theorem fb01_ineq_iff (n : ℕ) :
    3 * (D n).card ≤ 10 * (A n).card ↔
      3 * (U n).card ≤ 7 * (H n).card + 10 * (P n).card := by
  have hA := card_A n
  have hD := card_D n
  omega

/-- All rows are accounted for: `R = G ⊔ P ⊔ H ⊔ U`. -/
lemma card_R (n : ℕ) :
    (R n).card = (G n).card + (P n).card + (H n).card + (U n).card := by
  let Q := (R n).filter fun q => Nat.Prime (n-q)
  have hQ : (R n).card = Q.card + (D n).card := by
    have h := Finset.card_filter_add_card_filter_not (s := R n)
      (p := fun q => Nat.Prime (n-q))
    have hD : (R n).filter (fun q => ¬ Nat.Prime (n-q)) = D n := by
      ext q
      simp only [D, Finset.mem_filter]
    rw [hD] at h
    change Q.card + (D n).card = (R n).card at h
    omega
  have hQcard : Q.card = (P n).card + (G n).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => hit n q)
    have hP : Q.filter (fun q => hit n q) = P n := by
      ext q
      simp only [Q, P, Finset.mem_filter]
      tauto
    have hG : Q.filter (fun q => ¬ hit n q) = G n := by
      ext q
      simp only [Q, G, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hq, hcomp⟩, hnhit⟩
        exact ⟨hq, hnhit, hcomp⟩
      · rintro ⟨hq, hnhit, hcomp⟩
        exact ⟨⟨hq, hcomp⟩, hnhit⟩
    rw [hP, hG] at h
    omega
  have hD := card_D n
  omega

end

end Fb01
