import Mathlib

/-!
# Irving–Leather lower bound via XOR height vectors

This file sets up a self-contained finite-model formulation of the stable-marriage
maximum and proves the core stability lemma behind the Irving–Leather lower bound
`M (2^k) ≥ A k`.

The construction uses the XOR ("canonical dyadic") profile on `Fin (2^k)`:
men prefer women with smaller `x ^^^ y`, while women prefer men with larger
`x ^^^ y`.  Height vectors satisfying the dyadic invariance condition yield
distinct stable matchings `x ↦ x ^^^ T x`.

The counting recurrence `A (k+2) = 3 A (k+1)^2 - 2 A k^4` is not formalized
here; it is proved in the accompanying notes by a boundary-count recursion.
-/

namespace GbWork.IrvingLeather

open scoped Classical

/-- The Irving–Leather sequence: `A 0 = 1`, `A 1 = 2`,
`A (k+2) = 3 A (k+1)^2 - 2 A k^4`. -/
def A : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 3 * A (k + 1) ^ 2 - 2 * A k ^ 4

@[simp] theorem A_zero : A 0 = 1 := rfl
@[simp] theorem A_one : A 1 = 2 := rfl
theorem A_succ_succ (k : ℕ) :
    A (k + 2) = 3 * A (k + 1) ^ 2 - 2 * A k ^ 4 := rfl

theorem A_two : A 2 = 10 := by decide
theorem A_three : A 3 = 268 := by decide
theorem A_four : A 4 = 195472 := by decide

/-- A strict complete preference profile on `n` men and `n` women:
`p.1 a` maps a woman to her rank for man `a` (lower rank is better),
and `p.2 b` maps a man to his rank for woman `b`. -/
abbrev Profile (n : ℕ) := (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))

/-- `f` is a stable perfect matching for `p`. -/
def IsStable {n : ℕ} (p : Profile n) (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n,
    ¬ (f a ≠ b ∧ p.1 a b < p.1 a (f a) ∧ p.2 b a < p.2 b (f.symm b))

/-- Number of stable perfect matchings of a profile. -/
noncomputable def numStable {n : ℕ} (p : Profile n) : ℕ :=
  (Finset.univ.filter (fun f : Equiv.Perm (Fin n) => IsStable p f)).card

/-- Maximum number of stable matchings over all strict complete profiles. -/
noncomputable def M (n : ℕ) : ℕ :=
  Finset.univ.sup (fun p : Profile n => numStable p)

/-- XOR by `a` as a permutation of `Fin (2^k)`. -/
def xorPerm (k : ℕ) (a : Fin (2 ^ k)) : Equiv.Perm (Fin (2 ^ k)) where
  toFun x := a ^^^ x
  invFun x := a ^^^ x
  left_inv x := by simp
  right_inv x := by simp

/-- Order-reversing XOR by `b` as a permutation of `Fin (2^k)`. -/
def revXorPerm (k : ℕ) (b : Fin (2 ^ k)) : Equiv.Perm (Fin (2 ^ k)) where
  toFun x := (b ^^^ x).rev
  invFun y := b ^^^ y.rev
  left_inv x := by simp
  right_inv y := by simp

/-- The canonical XOR profile: men rank `b` by `a ^^^ b`, women rank `a` by
`rev (a ^^^ b)` (so women prefer later meetings). -/
def xorProfile (k : ℕ) : Profile (2 ^ k) :=
  (fun a => xorPerm k a, fun b => revXorPerm k b)

/-- Predecessor of a `Fin n` element, truncated to `0` at `0`. -/
def predFin {n : ℕ} (t : Fin n) : Fin n :=
  ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩

/-- The XOR mask `t ^^^ (t - 1)`; for `t ≥ 1` it is `2^(v₂ t + 1) - 1`. -/
def dMask {n : ℕ} (t : Fin n) : Fin n := t ^^^ predFin t

@[simp] theorem predFin_val {n : ℕ} (t : Fin n) : (predFin t).val = t.val - 1 := rfl

theorem xor_cancel_left_fin {k : ℕ} (a b : Fin (2 ^ k)) : a ^^^ (a ^^^ b) = b := by
  rw [← LawfulXor.xor_assoc, LawfulXor.xor_self, zero_xor]

theorem xor_cancel_right_fin {k : ℕ} (a b : Fin (2 ^ k)) : (a ^^^ b) ^^^ b = a := by
  rw [LawfulXor.xor_assoc, LawfulXor.xor_self, xor_zero]

theorem dMask_xor_self {k : ℕ} (t : Fin (2 ^ k)) : dMask t ^^^ dMask t = 0 := by
  simp [dMask]

theorem dMask_apply_self {k : ℕ} (t x : Fin (2 ^ k)) :
    (x ^^^ dMask t) ^^^ dMask t = x := by
  rw [LawfulXor.xor_assoc, dMask_xor_self, xor_zero]

theorem dMask_xor_pred {k : ℕ} (t : Fin (2 ^ k)) : dMask t ^^^ predFin t = t := by
  unfold dMask
  rw [LawfulXor.xor_assoc, LawfulXor.xor_self, xor_zero]

/-- A height vector `T : Fin (2^k) → Fin (2^k)` is valid when for every level
`t ≥ 1` the superlevel set `{x | T x ≥ t}` is invariant under `x ↦ x ^^^ dMask t`. -/
def Valid (k : ℕ) (T : Fin (2 ^ k) → Fin (2 ^ k)) : Prop :=
  ∀ (x t : Fin (2 ^ k)), 1 ≤ t.val → t.val ≤ (T x).val → t.val ≤ (T (x ^^^ dMask t)).val

theorem Valid.symm (k : ℕ) {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    {x t : Fin (2 ^ k)} (ht : 1 ≤ t.val) :
    t.val ≤ (T (x ^^^ dMask t)).val ↔ t.val ≤ (T x).val := by
  constructor
  · intro h
    have := hT (x ^^^ dMask t) t ht h
    simpa [dMask_apply_self] using this
  · intro h
    exact hT x t ht h

/-- Truncate `u : Fin n` at the natural number `t`. -/
def truncT {n : ℕ} (t : ℕ) (u : Fin n) : Fin n :=
  if h : t ≤ u.val then ⟨t, lt_of_le_of_lt h u.isLt⟩ else u

theorem truncT_val_le {n : ℕ} (t : ℕ) (u : Fin n) : (truncT t u).val = min t u.val := by
  unfold truncT
  split_ifs with h
  · simp [Nat.min_eq_left h]
  · have := Nat.lt_of_not_le h
    simp [Nat.min_eq_right (Nat.le_of_lt this)]

theorem truncT_zero {n : ℕ} [NeZero n] (u : Fin n) : truncT 0 u = 0 := by
  apply Fin.ext
  rw [truncT_val_le, Nat.zero_min]
  rfl

theorem truncT_of_le {n : ℕ} {t : ℕ} {u : Fin n} (h : t ≤ u.val) :
    truncT t u = ⟨t, lt_of_le_of_lt h u.isLt⟩ := by
  unfold truncT
  simp [h]

theorem truncT_top {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : truncT (n - 1) u = u := by
  apply Fin.ext
  rw [truncT_val_le]
  have := u.isLt
  omega

/-- The `t`-th intermediate matching `P t x = x ^^^ min (T x) t`. -/
def P {n : ℕ} (T : Fin n → Fin n) (t : ℕ) (x : Fin n) : Fin n :=
  x ^^^ truncT t (T x)

/-- One step of the swap description at level `t`. -/
def sigma {n : ℕ} (T : Fin n → Fin n) (t : Fin n) (x : Fin n) : Fin n :=
  if t.val ≤ (T x).val then x ^^^ dMask t else x

theorem truncT_of_val_le {n : ℕ} {t : ℕ} {u : Fin n} (h : u.val ≤ t) : truncT t u = u := by
  apply Fin.ext
  rw [truncT_val_le, Nat.min_eq_right h]

theorem one_le_two_pow (k : ℕ) : 1 ≤ 2 ^ k :=
  Nat.succ_le_of_lt (Nat.pow_pos (a := 2) (by norm_num))

theorem sub_one_lt_two_pow (k : ℕ) : 2 ^ k - 1 < 2 ^ k := by
  have h := one_le_two_pow k
  omega

theorem P_zero {k : ℕ} (T : Fin (2 ^ k) → Fin (2 ^ k)) (x : Fin (2 ^ k)) :
    P T 0 x = x := by
  unfold P
  rw [truncT_zero, Fin.xor_zero]

theorem P_succ_eq {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    (t : ℕ) (ht : t + 1 < 2 ^ k) (x : Fin (2 ^ k)) :
    P T (t + 1) x = P T t (sigma T (⟨t + 1, ht⟩ : Fin (2 ^ k)) x) := by
  have hn : 0 < 2 ^ k := lt_of_le_of_lt (Nat.zero_le _) (Nat.succ_le_of_lt ht)
  unfold P sigma
  by_cases h : t + 1 ≤ (T x).val
  · have h' : t + 1 ≤ (T (x ^^^ dMask (⟨t + 1, ht⟩ : Fin (2 ^ k)))).val :=
      hT x ⟨t + 1, ht⟩ (by simp) h
    have hif : (⟨t + 1, ht⟩ : Fin (2 ^ k)).val ≤ (T x).val := h
    simp only [hif, if_true]
    rw [truncT_of_le (t := t) (u := T (x ^^^ dMask (⟨t + 1, ht⟩ : Fin (2 ^ k)))) (by omega)]
    rw [truncT_of_le (t := t + 1) (u := T x) h]
    have hd : dMask (⟨t + 1, ht⟩ : Fin (2 ^ k)) ^^^ (⟨t, by omega⟩ : Fin (2 ^ k)) =
        (⟨t + 1, ht⟩ : Fin (2 ^ k)) := by
      have hpred : predFin (⟨t + 1, ht⟩ : Fin (2 ^ k)) = (⟨t, by omega⟩ : Fin (2 ^ k)) := by
        apply Fin.ext
        simp [predFin]
      rw [← hpred]
      exact dMask_xor_pred (⟨t + 1, ht⟩ : Fin (2 ^ k))
    rw [LawfulXor.xor_assoc, hd]
  · have hlt : (T x).val < t + 1 := Nat.lt_of_not_le h
    have hif : ¬ ((⟨t + 1, ht⟩ : Fin (2 ^ k)).val ≤ (T x).val) := h
    simp only [hif, if_false]
    rw [truncT_of_val_le (t := t + 1) (u := T x) (Nat.le_of_lt hlt)]
    rw [truncT_of_val_le (t := t) (u := T x) (Nat.lt_succ_iff.mp hlt)]

theorem sigma_involutive {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    (t : Fin (2 ^ k)) (ht : 1 ≤ t.val) : Function.Involutive (sigma T t) := by
  intro x
  unfold sigma
  by_cases h : t.val ≤ (T x).val
  · have h' : t.val ≤ (T (x ^^^ dMask t)).val := (Valid.symm k hT ht).mpr h
    simp only [h, if_true, h']
    exact dMask_apply_self t x
  · simp only [h, if_false]

theorem P_injective {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T) :
    ∀ (t : ℕ), t < 2 ^ k → Function.Injective (P T t) := by
  intro t
  induction t with
  | zero =>
      intro ht x y hxy
      rw [P_zero] at hxy
      rw [P_zero] at hxy
      exact hxy
  | succ t ih =>
      intro ht x y hxy
      have ht' : t < 2 ^ k := by omega
      rw [P_succ_eq hT t ht] at hxy
      rw [P_succ_eq hT t ht] at hxy
      have hsig : Function.Injective (sigma T (⟨t + 1, ht⟩ : Fin (2 ^ k))) :=
        (sigma_involutive hT ⟨t + 1, ht⟩ (by simp)).injective
      exact hsig (ih ht' hxy)

/-- The final matching `x ↦ x ^^^ T x` of a valid height vector, as a permutation. -/
noncomputable def finalPerm {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T) :
    Equiv.Perm (Fin (2 ^ k)) :=
  Equiv.ofBijective (P T (2 ^ k - 1))
    ⟨P_injective hT (2 ^ k - 1) (sub_one_lt_two_pow k),
      (Finite.injective_iff_surjective).mp
        (P_injective hT (2 ^ k - 1) (sub_one_lt_two_pow k))⟩

theorem finalPerm_apply {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    (x : Fin (2 ^ k)) : finalPerm hT x = x ^^^ T x := by
  change P T (2 ^ k - 1) x = x ^^^ T x
  unfold P
  rw [truncT_top (one_le_two_pow k)]

/-- At level `t`, the holder of `y = a ^^^ s` (when `s < T a`) always has height at least `s`. -/
theorem holder_ge {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    (a s : Fin (2 ^ k)) (hs : s.val < (T a).val) :
    s.val ≤ (T ((finalPerm hT).symm (a ^^^ s))).val := by
  let y : Fin (2 ^ k) := a ^^^ s
  have hkey : ∀ d : ℕ, s.val + d < 2 ^ k → ∀ z : Fin (2 ^ k),
      P T (s.val + d) z = y → s.val ≤ (T z).val := by
    intro d
    induction d with
    | zero =>
        intro ht z hz
        rw [Nat.add_zero] at hz
        have htr : truncT s.val (T a) = s := truncT_of_le (Nat.le_of_lt hs)
        have hPx : P T s.val a = y := by
          unfold P y
          rw [htr]
        have hza : z = a := P_injective hT s.val ht (by rw [hz, hPx])
        rw [hza]
        exact Nat.le_of_lt hs
    | succ d ih =>
        intro ht z hz
        have ht' : s.val + d < 2 ^ k := by omega
        have ht1 : s.val + d + 1 < 2 ^ k := by omega
        rw [← Nat.add_assoc] at hz
        rw [P_succ_eq hT (s.val + d) ht1] at hz
        set w : Fin (2 ^ k) := sigma T (⟨s.val + d + 1, ht1⟩ : Fin (2 ^ k)) z with hwdef
        have hTw : s.val ≤ (T w).val := ih ht' w hz
        by_cases hzT : (⟨s.val + d + 1, ht1⟩ : Fin (2 ^ k)).val ≤ (T z).val
        · have hwz : w = z ^^^ dMask (⟨s.val + d + 1, ht1⟩ : Fin (2 ^ k)) := by
            rw [hwdef]
            unfold sigma
            rw [if_pos hzT]
          have hle : s.val ≤ s.val + d + 1 := by omega
          exact le_trans hle (le_trans (by simp : (s.val + d + 1) ≤ (⟨s.val + d + 1, ht1⟩ : Fin (2 ^ k)).val) hzT)
        · have hwz : w = z := by
            rw [hwdef]
            unfold sigma
            rw [if_neg hzT]
          rw [hwz] at hTw
          exact hTw
  let x' : Fin (2 ^ k) := (finalPerm hT).symm y
  have hPz : P T (2 ^ k - 1) x' = y := by
    change finalPerm hT x' = y
    exact Equiv.apply_symm_apply (finalPerm hT) y
  have hst : s.val ≤ 2 ^ k - 1 := by
    have := s.isLt
    have h2 := (T a).isLt
    omega
  have hd : s.val + ((2 ^ k - 1) - s.val) = 2 ^ k - 1 := by omega
  have hbound : s.val + ((2 ^ k - 1) - s.val) < 2 ^ k := by omega
  have hk := hkey ((2 ^ k - 1) - s.val) hbound x' (by rw [hd]; exact hPz)
  exact hk

/-- Every valid height vector yields a stable matching of the XOR profile. -/
theorem finalPerm_isStable {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T) :
    IsStable (xorProfile k) (finalPerm hT) := by
  intro a b hblock
  rcases hblock with ⟨hne, hman, hwoman⟩
  let s : Fin (2 ^ k) := a ^^^ b
  have hs_lt : s.val < (T a).val := by
    have h := hman
    change (a ^^^ b) < (a ^^^ finalPerm hT a) at h
    rw [finalPerm_apply] at h
    have h2 : a ^^^ (a ^^^ T a) = T a := xor_cancel_left_fin a (T a)
    rw [h2] at h
    exact h
  let x' : Fin (2 ^ k) := (finalPerm hT).symm b
  have hxb : b = x' ^^^ T x' := by
    have h := Equiv.apply_symm_apply (finalPerm hT) b
    rw [← h]
    exact finalPerm_apply hT x'
  have hbx : b ^^^ x' = T x' := by
    calc b ^^^ x' = (x' ^^^ T x') ^^^ x' := by rw [hxb]
      _ = x' ^^^ (T x' ^^^ x') := LawfulXor.xor_assoc x' (T x') x'
      _ = x' ^^^ (x' ^^^ T x') := by rw [LawfulXor.xor_comm (T x') x']
      _ = T x' := xor_cancel_left_fin x' (T x')
  have hba : b ^^^ a = s := LawfulXor.xor_comm b a
  have hwlt : T x' < s := by
    have h := hwoman
    change (b ^^^ a).rev < (b ^^^ x').rev at h
    rw [hba, hbx] at h
    rwa [Fin.rev_lt_iff, Fin.rev_rev] at h
  have hhold := holder_ge hT a s hs_lt
  have has : a ^^^ s = b := xor_cancel_left_fin a b
  rw [has] at hhold
  exact absurd hhold (Nat.not_le.mpr hwlt)

/-- The map from valid height vectors to stable matchings is injective. -/
theorem validFinalPerm_injective (k : ℕ) :
    Function.Injective (fun T : {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} =>
      finalPerm T.2) := by
  intro T T' h
  apply Subtype.ext
  funext x
  have hval : finalPerm T.2 = finalPerm T'.2 := h
  have hx : finalPerm T.2 x = finalPerm T'.2 x := by rw [hval]
  rw [finalPerm_apply, finalPerm_apply] at hx
  calc T.1 x = x ^^^ (x ^^^ T.1 x) := (xor_cancel_left_fin x (T.1 x)).symm
    _ = x ^^^ (x ^^^ T'.1 x) := by rw [hx]
    _ = T'.1 x := xor_cancel_left_fin x (T'.1 x)

/-- Conditional form of the Irving–Leather lower bound: if the number of valid
height vectors at level `k` equals `A k`, then `A k ≤ M (2^k)`. -/
theorem lower_bound_of_card (k : ℕ)
    (hcard : Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} = A k) :
    A k ≤ M (2 ^ k) := by
  let p : Profile (2 ^ k) := xorProfile k
  let g : {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} →
      {f : Equiv.Perm (Fin (2 ^ k)) // IsStable p f} :=
    fun T => ⟨finalPerm T.2, finalPerm_isStable T.2⟩
  have hg : Function.Injective g := by
    intro T T' h
    apply validFinalPerm_injective k
    exact congrArg Subtype.val h
  have hcard_le : Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} ≤
      Fintype.card {f : Equiv.Perm (Fin (2 ^ k)) // IsStable p f} :=
    Fintype.card_le_of_injective g hg
  have hnum : numStable p = Fintype.card {f : Equiv.Perm (Fin (2 ^ k)) // IsStable p f} := by
    unfold numStable
    exact (Fintype.card_subtype (fun f : Equiv.Perm (Fin (2 ^ k)) => IsStable p f)).symm
  have hM : numStable p ≤ M (2 ^ k) := by
    unfold M
    exact Finset.le_sup (f := fun q : Profile (2 ^ k) => numStable q) (Finset.mem_univ p)
  rw [hcard] at hcard_le
  calc A k ≤ Fintype.card {f : Equiv.Perm (Fin (2 ^ k)) // IsStable p f} := hcard_le
    _ = numStable p := hnum.symm
    _ ≤ M (2 ^ k) := hM

end GbWork.IrvingLeather

#print axioms GbWork.IrvingLeather.finalPerm_isStable
#print axioms GbWork.IrvingLeather.validFinalPerm_injective
#print axioms GbWork.IrvingLeather.lower_bound_of_card
