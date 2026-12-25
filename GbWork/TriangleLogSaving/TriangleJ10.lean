import Mathlib

/-!
# TriangleLogSaving J10: finite-field reduction

This file records the deterministic linear-algebraic core behind J10.

Work over `F₂ = ZMod 2`, in `V = Fin m → F₂`.  Let `c : Fin (m-1) → V` be the
first `m-1` prime columns, `x : V` the `m`-th column, and `one : V` the
all-ones column.

The J10 transition hypothesis `hit` says that
`finrank (span {one, c_i}) = m - 1` and `finrank (span {one, c_i, x}) = m`.
Under this hypothesis we prove:

* the ordinary matrix `[c_1 ... c_{m-1} x]` is singular iff
  `one ∉ span (range c)`;
* if `one ∉ span (range c)` (the singular branch), then
  `finrank span(range c) = m - 2`, `finrank span(range c ∪ {x}) = m - 1`,
  and `one ∉ span(range c ∪ {x})`;
* if `one ∈ span (range c)` (the nonsingular branch), then
  `finrank span(range c) = m - 1`, `finrank span(range c ∪ {x}) = m`,
  and `x ∉ span (range c)`.

In the iid uniform binary-column model the two branches are equinumerous
(hence the limiting/constant probability `1/2`); the counting proof is
recorded in `notes_triangle_j0711.md`.  The present file contains only
unconditional finite-dimensional statements.
-/

namespace TriangleJ10

open Submodule Module

abbrev F₂ := ZMod 2
abbrev V (m : ℕ) := Fin m → F₂

/-- The all-ones column. -/
def one (m : ℕ) : V m := fun _ => 1

variable {m : ℕ}

/-- Space spanned by the first `m-1` columns. -/
def K {m : ℕ} (c : Fin (m - 1) → V m) : Submodule F₂ (V m) :=
  Submodule.span F₂ (Set.range c)

/-- Augmented space before the last column. -/
def H {m : ℕ} (c : Fin (m - 1) → V m) : Submodule F₂ (V m) :=
  Submodule.span F₂ (insert (one m) (Set.range c))

/-- Space spanned by all `m` ordinary columns. -/
def A {m : ℕ} (c : Fin (m - 1) → V m) (x : V m) : Submodule F₂ (V m) :=
  Submodule.span F₂ (Set.range c ∪ {x})

/-- Augmented space after the last column. -/
def Hx {m : ℕ} (c : Fin (m - 1) → V m) (x : V m) : Submodule F₂ (V m) :=
  Submodule.span F₂ (insert (one m) (Set.range c ∪ {x}))

lemma one_ne_zero {m : ℕ} (hm : 0 < m) : one m ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hm⟩
  simp [one] at h0

lemma zmod2_eq_zero_or_one (a : F₂) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma H_eq_sup (c : Fin (m - 1) → V m) :
    H c = K c ⊔ Submodule.span F₂ ({one m} : Set (V m)) := by
  unfold H K
  rw [Set.insert_eq, Set.union_comm, Submodule.span_union, sup_comm]

lemma Hx_eq_sup (c : Fin (m - 1) → V m) (x : V m) :
    Hx c x = H c ⊔ Submodule.span F₂ ({x} : Set (V m)) := by
  unfold Hx H
  rw [← Submodule.span_union]
  congr 1
  ext y
  rw [Set.insert_eq, Set.insert_eq]
  simp only [Set.mem_union, Set.mem_singleton_iff]
  tauto

lemma A_eq_sup (c : Fin (m - 1) → V m) (x : V m) :
    A c x = K c ⊔ Submodule.span F₂ ({x} : Set (V m)) := by
  unfold A K
  rw [← Submodule.span_union]

/-- Under the J10 transition hypothesis, `x` lies outside the augmented span
`H c`. -/
lemma hit_x_notMem_H {m : ℕ} (hm : 2 ≤ m) {c : Fin (m - 1) → V m} {x : V m}
    (h1 : finrank F₂ (H c) = m - 1)
    (h2 : finrank F₂ (Hx c x) = m) :
    x ∉ H c := by
  intro hx
  have hsup : Hx c x = H c := by
    rw [Hx_eq_sup]
    exact sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hx))
  rw [hsup, h1] at h2
  omega

/-- Rank of `K c` when the all-ones vector is not in `K c`. -/
lemma finrank_K_of_one_notMem {m : ℕ} (hm : 2 ≤ m) (c : Fin (m - 1) → V m)
    (h1 : finrank F₂ (H c) = m - 1) (hone : one m ∉ K c) :
    finrank F₂ (K c) = m - 2 := by
  have h0 : 0 < m := by omega
  have hne : one m ≠ 0 := one_ne_zero h0
  have hsup : H c = K c ⊔ Submodule.span F₂ ({one m} : Set (V m)) := H_eq_sup c
  have hinf : K c ⊓ Submodule.span F₂ ({one m} : Set (V m)) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyK : y ∈ K c := (Submodule.mem_inf.mp hy).1
    have hyU : y ∈ Submodule.span F₂ ({one m} : Set (V m)) := (Submodule.mem_inf.mp hy).2
    rw [Submodule.mem_span_singleton] at hyU
    obtain ⟨a, rfl⟩ := hyU
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · simpa using hone hyK
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (K c)
    (Submodule.span F₂ ({one m} : Set (V m)))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne, ← hsup, h1] at hfr
  omega

/-- Rank of `K c` when the all-ones vector lies in `K c`. -/
lemma finrank_K_of_one_mem {m : ℕ} (c : Fin (m - 1) → V m)
    (h1 : finrank F₂ (H c) = m - 1) (hone : one m ∈ K c) :
    finrank F₂ (K c) = m - 1 := by
  have hsup : H c = K c := by
    rw [H_eq_sup]
    exact sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hone))
  rw [← hsup]
  exact h1

/-- Singular branch: all-three rank identities and `one` stays outside the
ordinary column space. -/
theorem hit_singular_branch {m : ℕ} (hm : 2 ≤ m) {c : Fin (m - 1) → V m} {x : V m}
    (h1 : finrank F₂ (H c) = m - 1)
    (h2 : finrank F₂ (Hx c x) = m)
    (hone : one m ∉ K c) :
    finrank F₂ (K c) = m - 2 ∧ finrank F₂ (A c x) = m - 1 ∧
      one m ∉ A c x := by
  have hxH : x ∉ H c := hit_x_notMem_H hm h1 h2
  have hxK : x ∉ K c := fun hxk => hxH (by
    rw [H_eq_sup]
    exact Submodule.mem_sup_left hxk)
  have hK : finrank F₂ (K c) = m - 2 := finrank_K_of_one_notMem hm c h1 hone
  have h0 : 0 < m := by omega
  have hne : x ≠ 0 := by
    intro hx0
    apply hxK
    rw [hx0]
    exact K c |>.zero_mem
  have hsup : A c x = K c ⊔ Submodule.span F₂ ({x} : Set (V m)) := A_eq_sup c x
  have hinf : K c ⊓ Submodule.span F₂ ({x} : Set (V m)) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyK : y ∈ K c := (Submodule.mem_inf.mp hy).1
    have hyU : y ∈ Submodule.span F₂ ({x} : Set (V m)) := (Submodule.mem_inf.mp hy).2
    rw [Submodule.mem_span_singleton] at hyU
    obtain ⟨a, rfl⟩ := hyU
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · exfalso
      exact hxK (by simpa using hyK)
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (K c)
    (Submodule.span F₂ ({x} : Set (V m)))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne, ← hsup, hK] at hfr
  have hA : finrank F₂ (A c x) = m - 1 := by
    rw [hfr]
    omega
  refine ⟨hK, hA, ?_⟩
  intro honeA
  -- `one ∈ A c x = K ⊔ <x>` contradicts `one ∉ K` and `x ∉ H = K ⊔ <one>`
  rw [A_eq_sup] at honeA
  -- If one = k + a*x, then either a=0 (one in K) or a=1 (x = one + k in H)
  have hmem := (Submodule.mem_sup.mp honeA)
  obtain ⟨k, hkK, z, hzU, hkz⟩ := hmem
  rw [Submodule.mem_span_singleton] at hzU
  obtain ⟨a, rfl⟩ := hzU
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp at hkz
    exact hone (hkz ▸ hkK)
  · simp at hkz
    -- hkz : k + x = one  => x = one + k
    apply hxH
    rw [H_eq_sup]
    have hkk : k + k = 0 := by
      have h2 : (2 : F₂) = 0 := by decide
      calc k + k = (1 : F₂) • k + (1 : F₂) • k := by simp
        _ = (1 + 1 : F₂) • k := by rw [add_smul]
        _ = (2 : F₂) • k := by norm_num
        _ = 0 := by rw [h2, zero_smul]
    have hxeq : x = one m + k := by
      calc x = 0 + x := (zero_add x).symm
        _ = (k + k) + x := by rw [hkk]
        _ = k + (k + x) := by abel
        _ = k + one m := by rw [hkz]
        _ = one m + k := by rw [add_comm]
    rw [hxeq]
    have hmem : k + one m ∈ K c ⊔ Submodule.span F₂ ({one m} : Set (V m)) :=
      Submodule.add_mem_sup hkK (Submodule.mem_span_singleton_self (one m))
    simpa [add_comm] using hmem

/-- Nonsingular branch: all-three rank identities. -/
theorem hit_nonsingular_branch {m : ℕ} (hm : 2 ≤ m) {c : Fin (m - 1) → V m} {x : V m}
    (h1 : finrank F₂ (H c) = m - 1)
    (h2 : finrank F₂ (Hx c x) = m)
    (hone : one m ∈ K c) :
    finrank F₂ (K c) = m - 1 ∧ finrank F₂ (A c x) = m ∧ x ∉ K c := by
  have hxH : x ∉ H c := hit_x_notMem_H hm h1 h2
  have hK : finrank F₂ (K c) = m - 1 := finrank_K_of_one_mem c h1 hone
  have hHK : H c = K c := by
    rw [H_eq_sup]
    exact sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hone))
  have hxK : x ∉ K c := by rwa [hHK] at hxH
  have h0 : 0 < m := by omega
  have hne : x ≠ 0 := by
    intro hx0
    apply hxK
    rw [hx0]
    exact (K c).zero_mem
  have hsup : A c x = K c ⊔ Submodule.span F₂ ({x} : Set (V m)) := A_eq_sup c x
  have hinf : K c ⊓ Submodule.span F₂ ({x} : Set (V m)) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyK : y ∈ K c := (Submodule.mem_inf.mp hy).1
    have hyU : y ∈ Submodule.span F₂ ({x} : Set (V m)) := (Submodule.mem_inf.mp hy).2
    rw [Submodule.mem_span_singleton] at hyU
    obtain ⟨a, rfl⟩ := hyU
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · exfalso
      exact hxK (by simpa using hyK)
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (K c)
    (Submodule.span F₂ ({x} : Set (V m)))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne, ← hsup, hK] at hfr
  refine ⟨hK, ?_, hxK⟩
  rw [hfr]
  omega

/-- Main J10 finite-field criterion: on the transition locus `hit`, the
ordinary `m × m` matrix `[c_1 ... c_{m-1} x]` is singular iff
`one ∉ span(range c)`. -/
theorem hit_singular_iff {m : ℕ} (hm : 2 ≤ m) {c : Fin (m - 1) → V m} {x : V m}
    (h1 : finrank F₂ (H c) = m - 1)
    (h2 : finrank F₂ (Hx c x) = m) :
    finrank F₂ (A c x) < m ↔ one m ∉ K c := by
  constructor
  · intro hsing hmem
    have hns := hit_nonsingular_branch hm h1 h2 hmem
    omega
  · intro hone
    have hs := hit_singular_branch hm h1 h2 hone
    omega

/-- The transition locus forces `x ∉ H c`, i.e. the augmented rank jumps by
exactly one at the last column. -/
theorem hit_rank_jump {m : ℕ} (hm : 2 ≤ m) {c : Fin (m - 1) → V m} {x : V m}
    (h1 : finrank F₂ (H c) = m - 1)
    (h2 : finrank F₂ (Hx c x) = m) :
    finrank F₂ (Hx c x) = finrank F₂ (H c) + 1 := by
  omega

end TriangleJ10
