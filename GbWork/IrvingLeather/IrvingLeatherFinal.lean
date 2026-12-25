import Mathlib

/-!
# Counting valid XOR height vectors

This file proves the counting identity behind the Irving–Leather lower bound:
the number of dyadic-invariant height vectors on `Fin (2^k)` is `A k`, where
`A 0 = 1`, `A 1 = 2`, `A (k+2) = 3 * A (k+1)^2 - 2 * A k^4`.

The proof follows the boundary-count recursion described in
`notes_irving_attempt.md`, §3.3.  It is self-contained: it does not import the
earlier `IrvingLeather.lean` file.
-/

namespace GbWork.IrvingLeatherCount

open scoped Classical

noncomputable section

/-- The Irving–Leather sequence. -/
def A : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 3 * A (k + 1) ^ 2 - 2 * A k ^ 4

@[simp] theorem A_zero : A 0 = 1 := rfl
@[simp] theorem A_one : A 1 = 2 := rfl
theorem A_succ_succ (k : ℕ) :
    A (k + 2) = 3 * A (k + 1) ^ 2 - 2 * A k ^ 4 := rfl

/-! ## XOR arithmetic on `Fin (2^k)` -/

/-- Predecessor of a `Fin n` element, truncated to `0` at `0`. -/
def predFin {n : ℕ} (t : Fin n) : Fin n :=
  ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩

/-- The XOR mask `t ^^^ (t - 1)`. -/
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

@[simp] theorem dMask_val {k : ℕ} (t : Fin (2 ^ k)) :
    (dMask t).val = t.val ^^^ (t.val - 1) := by
  simp [dMask, predFin, Fin.xor_val_of_two_pow]

/-- A height vector `T : Fin (2^k) → Fin (2^k)` is valid when every superlevel
set `{x | T x ≥ t}` is invariant under `x ↦ x ^^^ dMask t`. -/
def Valid (k : ℕ) (T : Fin (2 ^ k) → Fin (2 ^ k)) : Prop :=
  ∀ (x t : Fin (2 ^ k)), 1 ≤ t.val → t.val ≤ (T x).val →
    t.val ≤ (T (x ^^^ dMask t)).val

theorem Valid.symm {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    {x t : Fin (2 ^ k)} (ht : 1 ≤ t.val) :
    t.val ≤ (T (x ^^^ dMask t)).val ↔ t.val ≤ (T x).val := by
  constructor
  · intro h
    have := hT (x ^^^ dMask t) t ht h
    simpa [dMask_apply_self] using this
  · intro h
    exact hT x t ht h

theorem valid_xor_translate {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T)
    (c : Fin (2 ^ k)) : Valid k (fun x => T (x ^^^ c)) := by
  intro x t ht h
  have hcx : t.val ≤ (T ((x ^^^ c) ^^^ dMask t)).val := hT (x ^^^ c) t ht h
  have hgoal : (x ^^^ dMask t) ^^^ c = (x ^^^ c) ^^^ dMask t := by
    calc
      (x ^^^ dMask t) ^^^ c = x ^^^ (dMask t ^^^ c) :=
        LawfulXor.xor_assoc x (dMask t) c
      _ = x ^^^ (c ^^^ dMask t) := by rw [LawfulXor.xor_comm (dMask t) c]
      _ = (x ^^^ c) ^^^ dMask t := (LawfulXor.xor_assoc x c (dMask t)).symm
  convert hcx using 3

/-- The top height `2^k - 1`. -/
def top (k : ℕ) : Fin (2 ^ k) :=
  ⟨2 ^ k - 1, by
    have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega⟩

@[simp] theorem top_val (k : ℕ) : (top k).val = 2 ^ k - 1 := rfl

theorem top_lt {k : ℕ} (t : Fin (2 ^ k)) : t.val ≤ (top k).val := by
  rw [top_val]
  have := t.isLt
  omega

/-- The number of valid height vectors at level `k`. -/
def a (k : ℕ) : ℕ :=
  Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T}

/-- `E k S` counts valid height vectors which attain the maximal height on `S`. -/
def E (k : ℕ) (S : Fin (2 ^ k) → Bool) : ℕ :=
  Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) //
    Valid k T ∧ ∀ x, S x = true → T x = top k}

/-! ## Basic Nat bit identities -/

theorem two_pow_sub_one_sub_xor (k a : ℕ) (ha : a < 2 ^ k) :
    (2 ^ k - 1) - a = (2 ^ k - 1) ^^^ a := by
  have hsub : 2 ^ k - 1 - a = 2 ^ k - (a + 1) := by omega
  rw [hsub]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_two_pow_sub_succ ha, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hik : i < k
  · simp [hik]
  · have hb : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hik, hb]

theorem two_pow_add_xor (k a : ℕ) (ha : a < 2 ^ k) :
    2 ^ k + a = 2 ^ k ^^^ a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hik : i < k
  · rw [Nat.testBit_two_pow_add_gt hik, Nat.testBit_xor,
      Nat.testBit_two_pow_of_ne (by omega : k ≠ i)]
    simp
  · by_cases hik' : i = k
    · subst i
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_xor, Nat.testBit_two_pow_self,
        Nat.testBit_lt_two_pow ha]
      simp
    · have hki : k < i := by omega
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [pow_succ]
        ring
      have hlt : 2 ^ k + a < 2 ^ i := by
        have h1 : 2 ^ k + a < 2 ^ (k + 1) := by omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hb : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_xor,
        Nat.testBit_two_pow_of_ne (by omega : k ≠ i), hb]
      simp

theorem dMask_sub_top {k : ℕ} (t : Fin (2 ^ k)) (ht : 1 ≤ t.val) :
    dMask (⟨2 ^ k - t.val, by omega⟩ : Fin (2 ^ k)) = dMask t := by
  apply Fin.ext
  rw [dMask_val, dMask_val]
  change (2 ^ k - t.val) ^^^ (2 ^ k - t.val - 1) = t.val ^^^ (t.val - 1)
  have hN1 : 2 ^ k - t.val = (2 ^ k - 1) - (t.val - 1) := by omega
  have hN1x : (2 ^ k - 1) - (t.val - 1) = (2 ^ k - 1) ^^^ (t.val - 1) :=
    two_pow_sub_one_sub_xor k (t.val - 1) (by omega)
  have hN1' : 2 ^ k - t.val = (2 ^ k - 1) ^^^ (t.val - 1) := by
    rw [hN1, hN1x]
  have hN2 : 2 ^ k - t.val - 1 = (2 ^ k - 1) - t.val := by omega
  have hN2x : (2 ^ k - 1) - t.val = (2 ^ k - 1) ^^^ t.val :=
    two_pow_sub_one_sub_xor k t.val t.isLt
  have hN2' : 2 ^ k - t.val - 1 = (2 ^ k - 1) ^^^ t.val := by
    rw [hN2, hN2x]
  have hleft : (2 ^ k - t.val) ^^^ (2 ^ k - t.val - 1) =
      ((2 ^ k - 1) ^^^ (t.val - 1)) ^^^ ((2 ^ k - 1) ^^^ t.val) := by
    congr 1
  rw [hleft]
  set M := 2 ^ k - 1
  calc
    (M ^^^ (t.val - 1)) ^^^ (M ^^^ t.val)
        = (t.val - 1) ^^^ (M ^^^ (M ^^^ t.val)) := by
          rw [Nat.xor_comm M (t.val - 1), Nat.xor_assoc]
    _ = (t.val - 1) ^^^ t.val := by rw [Nat.xor_xor_cancel_left]
    _ = t.val ^^^ (t.val - 1) := Nat.xor_comm _ _

/-! ## Splitting a power-of-two `Fin` type into two halves -/

theorem two_pow_succ_eq_add (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [pow_succ]
  ring

/-- `Fin (2^k) ⊕ Fin (2^k)` as the two halves of `Fin (2^(k+1))`. -/
def splitEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  (finSumFinEquiv (m := 2 ^ k) (n := 2 ^ k)).trans
    (finCongr (two_pow_succ_eq_add k).symm)

/-- Embed a local index in the left (`false`) or right (`true`) half. -/
def emb (k : ℕ) (side : Bool) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  splitEquiv k (if side then Sum.inr i else Sum.inl i)

@[simp] theorem emb_false_val (k : ℕ) (i : Fin (2 ^ k)) :
    (emb k false i).val = i.val := by
  simp [emb, splitEquiv]

@[simp] theorem emb_true_val (k : ℕ) (i : Fin (2 ^ k)) :
    (emb k true i).val = 2 ^ k + i.val := by
  simp [emb, splitEquiv]
  omega

@[simp] theorem splitEquiv_symm_emb_false (k : ℕ) (i : Fin (2 ^ k)) :
    (splitEquiv k).symm (emb k false i) = Sum.inl i := by
  simp [emb]

@[simp] theorem splitEquiv_symm_emb_true (k : ℕ) (i : Fin (2 ^ k)) :
    (splitEquiv k).symm (emb k true i) = Sum.inr i := by
  simp [emb]

theorem emb_false_of_split_symm {k : ℕ} {y : Fin (2 ^ (k + 1))} {i : Fin (2 ^ k)}
    (h : (splitEquiv k).symm y = Sum.inl i) : y = emb k false i := by
  have h' := congrArg (splitEquiv k) h
  simpa [emb] using h'

theorem emb_true_of_split_symm {k : ℕ} {y : Fin (2 ^ (k + 1))} {i : Fin (2 ^ k)}
    (h : (splitEquiv k).symm y = Sum.inr i) : y = emb k true i := by
  have h' := congrArg (splitEquiv k) h
  simpa [emb] using h'

/-- A local index viewed in the larger dimension. -/
def castLow (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.val, by
    have hi := i.isLt
    rw [two_pow_succ_eq_add]
    omega⟩

@[simp] theorem castLow_val (k : ℕ) (i : Fin (2 ^ k)) :
    (castLow k i).val = i.val := rfl

/-- A local height viewed as a large height (`2^k + u`). -/
def liftVal (k : ℕ) (u : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + u.val, by
    have hu := u.isLt
    rw [two_pow_succ_eq_add]
    omega⟩

@[simp] theorem liftVal_val (k : ℕ) (u : Fin (2 ^ k)) :
    (liftVal k u).val = 2 ^ k + u.val := rfl

/-- The middle threshold `2^k` in dimension `k+1`. -/
def midT (k : ℕ) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k, by
    rw [two_pow_succ_eq_add]
    have h := Nat.pow_pos (a := 2) (n := k) (by norm_num)
    omega⟩

@[simp] theorem midT_val (k : ℕ) : (midT k).val = 2 ^ k := rfl

theorem dMask_castLow (k : ℕ) (t : Fin (2 ^ k)) :
    dMask (castLow k t) = castLow k (dMask t) := by
  apply Fin.ext
  simp [dMask, predFin]

theorem half_add_xor_val (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (2 ^ k + a) ^^^ b = 2 ^ k + (a ^^^ b) := by
  have hb' : a ^^^ b < 2 ^ k := by
    let A : Fin (2 ^ k) := ⟨a, ha⟩
    let B : Fin (2 ^ k) := ⟨b, hb⟩
    have h := (A ^^^ B).isLt
    simpa [Fin.xor_val_of_two_pow] using h
  rw [two_pow_add_xor k a ha, two_pow_add_xor k (a ^^^ b) hb', ← Nat.xor_assoc]

theorem half_add_xor_val_right (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k) ^^^ b = (a ^^^ b) + 2 ^ k := by
  rw [Nat.add_comm a (2 ^ k), half_add_xor_val k a b ha hb, Nat.add_comm]

theorem embed_xor_castLow (k : ℕ) (side : Bool) (i d : Fin (2 ^ k)) :
    emb k side i ^^^ castLow k d = emb k side (i ^^^ d) := by
  cases side
  · apply Fin.ext
    simp [emb, castLow, splitEquiv, Fin.xor_val_of_two_pow]
  · apply Fin.ext
    simp [emb, castLow, splitEquiv, Fin.xor_val_of_two_pow,
      half_add_xor_val_right k i.val d.val i.isLt d.isLt]

theorem dMask_liftVal (k : ℕ) (t : Fin (2 ^ k)) (ht : 1 ≤ t.val) :
    dMask (liftVal k t) = castLow k (dMask t) := by
  apply Fin.ext
  have h1 := two_pow_add_xor k t.val t.isLt
  have ht' : t.val - 1 < 2 ^ k := by
    have := t.isLt
    omega
  have h2 := two_pow_add_xor k (t.val - 1) ht'
  have hpred : 2 ^ k + t.val - 1 = 2 ^ k + (t.val - 1) := by omega
  rw [dMask_val, castLow_val, dMask_val, liftVal_val]
  rw [hpred, h1, h2]
  calc
    (2 ^ k ^^^ t.val) ^^^ (2 ^ k ^^^ (t.val - 1))
        = t.val ^^^ (2 ^ k ^^^ (2 ^ k ^^^ (t.val - 1))) := by
          rw [Nat.xor_comm (2 ^ k) t.val, Nat.xor_assoc]
    _ = t.val ^^^ (t.val - 1) := by rw [Nat.xor_xor_cancel_left]

theorem dMask_mid (k : ℕ) : dMask (midT k) = top (k + 1) := by
  apply Fin.ext
  rw [dMask_val, midT_val, top_val]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (a := 2) (n := k) (by norm_num)
  have h := two_pow_add_xor k (2 ^ k - 1) (by omega)
  have hp : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
    rw [two_pow_succ_eq_add]
    omega
  rw [← h, hp]

theorem emb_false_xor_top (k : ℕ) (i : Fin (2 ^ k)) :
    emb k false i ^^^ top (k + 1) = emb k true i.rev := by
  apply Fin.ext
  have hi : i.val < 2 ^ (k + 1) := by
    have := i.isLt
    rw [two_pow_succ_eq_add]
    omega
  have hcomp : i.val ^^^ (2 ^ (k + 1) - 1) = 2 ^ (k + 1) - 1 - i.val := by
    rw [Nat.xor_comm, two_pow_sub_one_sub_xor (k + 1) i.val hi]
  simp only [Fin.xor_val_of_two_pow, top_val, emb_false_val, emb_true_val, Fin.val_rev]
  rw [hcomp]
  have hp := two_pow_succ_eq_add k
  have := i.isLt
  omega

theorem emb_true_xor_top (k : ℕ) (i : Fin (2 ^ k)) :
    emb k true i ^^^ top (k + 1) = emb k false i.rev := by
  apply Fin.ext
  have hi : 2 ^ k + i.val < 2 ^ (k + 1) := by
    have := i.isLt
    rw [two_pow_succ_eq_add]
    omega
  have hcomp : (2 ^ k + i.val) ^^^ (2 ^ (k + 1) - 1) =
      2 ^ (k + 1) - 1 - (2 ^ k + i.val) := by
    rw [Nat.xor_comm, two_pow_sub_one_sub_xor (k + 1) (2 ^ k + i.val) hi]
  simp only [Fin.xor_val_of_two_pow, top_val, emb_false_val, emb_true_val, Fin.val_rev]
  rw [hcomp]
  have hp := two_pow_succ_eq_add k
  have := i.isLt
  omega

/-- Subtract the middle threshold when a height is high, otherwise return zero. -/
def clip (k : ℕ) (v : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  if h : 2 ^ k ≤ v.val then
    ⟨v.val - 2 ^ k, by
      have hv := v.isLt
      have hp := two_pow_succ_eq_add k
      omega⟩
  else
    ⟨0, Nat.pow_pos (a := 2) (n := k) (by norm_num)⟩

@[simp] theorem clip_val (k : ℕ) (v : Fin (2 ^ (k + 1))) :
    (clip k v).val = if 2 ^ k ≤ v.val then v.val - 2 ^ k else 0 := by
  unfold clip
  split_ifs <;> rfl

theorem clip_ge_iff (k : ℕ) (v : Fin (2 ^ (k + 1))) (t : Fin (2 ^ k))
    (ht : 1 ≤ t.val) :
    t.val ≤ (clip k v).val ↔ 2 ^ k + t.val ≤ v.val := by
  rw [clip_val]
  split_ifs with h
  · omega
  · have hv := v.isLt
    constructor
    · intro hle
      omega
    · intro hle
      omega

@[simp] theorem clip_top (k : ℕ) : clip k (top (k + 1)) = top k := by
  apply Fin.ext
  have hpos : 0 < 2 ^ k := Nat.pow_pos (a := 2) (n := k) (by norm_num)
  rw [clip_val, top_val, top_val]
  have hle : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
    rw [two_pow_succ_eq_add]
    omega
  simp [hle]
  rw [two_pow_succ_eq_add]
  omega

theorem liftVal_clip (k : ℕ) (v : Fin (2 ^ (k + 1))) (hv : 2 ^ k ≤ v.val) :
    liftVal k (clip k v) = v := by
  apply Fin.ext
  rw [liftVal_val, clip_val]
  simp [hv]

@[simp] theorem clip_liftVal (k : ℕ) (u : Fin (2 ^ k)) :
    clip k (liftVal k u) = u := by
  apply Fin.ext
  rw [clip_val, liftVal_val]
  simp

@[simp] theorem liftVal_top (k : ℕ) : liftVal k (top k) = top (k + 1) := by
  apply Fin.ext
  rw [liftVal_val, top_val, top_val, two_pow_succ_eq_add]
  have hp := Nat.pow_pos (a := 2) (n := k) (by norm_num)
  omega

/-! ## Slices of a large height vector -/

/-- The low part of a large height: values below the middle are kept, high
values are sent to the top local value. -/
def lowPart (k : ℕ) (v : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  if h : 2 ^ k ≤ v.val then top k else ⟨v.val, by omega⟩

@[simp] theorem lowPart_val (k : ℕ) (v : Fin (2 ^ (k + 1))) :
    (lowPart k v).val = if 2 ^ k ≤ v.val then 2 ^ k - 1 else v.val := by
  unfold lowPart
  split_ifs with h
  · rfl
  · rfl

theorem lowPart_le_self (k : ℕ) (v : Fin (2 ^ (k + 1))) :
    (lowPart k v).val ≤ v.val := by
  rw [lowPart_val]
  split_ifs <;> omega

theorem lowPart_ge_of_le (k : ℕ) (v : Fin (2 ^ (k + 1))) (t : Fin (2 ^ k))
    (h : t.val ≤ v.val) : t.val ≤ (lowPart k v).val := by
  have ht := t.isLt
  rw [lowPart_val]
  split_ifs <;> omega

theorem lowPart_eq_top_of_high (k : ℕ) (v : Fin (2 ^ (k + 1)))
    (h : 2 ^ k ≤ v.val) : lowPart k v = top k := by
  apply Fin.ext
  rw [lowPart_val, top_val]
  simp [h]

theorem lowPart_eq_val_of_low (k : ℕ) (v : Fin (2 ^ (k + 1)))
    (h : v.val < 2 ^ k) : lowPart k v = ⟨v.val, h⟩ := by
  apply Fin.ext
  rw [lowPart_val]
  simp [Nat.not_le.mpr h]

/-- The high slice, shifted down by `2^k` and truncated at zero. -/
def slice (k : ℕ) (T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))) (side : Bool) :
    Fin (2 ^ k) → Fin (2 ^ k) :=
  fun i => clip k (T (emb k side i))

/-- The low slice, with high values capped at `2^k - 1`. -/
def lowSlice (k : ℕ) (T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))) (side : Bool) :
    Fin (2 ^ k) → Fin (2 ^ k) :=
  fun i => lowPart k (T (emb k side i))

theorem slice_valid {k : ℕ} {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))}
    (hT : Valid (k + 1) T) (side : Bool) : Valid k (slice k T side) := by
  intro i t ht hle
  have hge : 2 ^ k + t.val ≤ (T (emb k side i)).val :=
    (clip_ge_iff k (T (emb k side i)) t ht).mp hle
  have hT' := hT (emb k side i) (liftVal k t) (by rw [liftVal_val]; omega) hge
  rw [dMask_liftVal k t ht, embed_xor_castLow] at hT'
  exact (clip_ge_iff k (T (emb k side (i ^^^ dMask t))) t ht).mpr hT'

theorem lowSlice_valid {k : ℕ} {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))}
    (hT : Valid (k + 1) T) (side : Bool) : Valid k (lowSlice k T side) := by
  intro i t ht hle
  have hleT : t.val ≤ (T (emb k side i)).val :=
    le_trans hle (lowPart_le_self k (T (emb k side i)))
  have hT' := hT (emb k side i) (castLow k t) (by simpa using ht) hleT
  rw [dMask_castLow, embed_xor_castLow] at hT'
  exact lowPart_ge_of_le k (T (emb k side (i ^^^ dMask t))) t hT'

/-- Lift a pair of local height vectors to one large height vector. -/
def liftFun (k : ℕ) (UL UR : Fin (2 ^ k) → Fin (2 ^ k)) :
    Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) :=
  fun y =>
    match (splitEquiv k).symm y with
    | Sum.inl i => liftVal k (UL i)
    | Sum.inr i => liftVal k (UR i)

@[simp] theorem liftFun_emb_false (k : ℕ) (UL UR : Fin (2 ^ k) → Fin (2 ^ k))
    (i : Fin (2 ^ k)) : liftFun k UL UR (emb k false i) = liftVal k (UL i) := by
  simp [liftFun, emb]

@[simp] theorem liftFun_emb_true (k : ℕ) (UL UR : Fin (2 ^ k) → Fin (2 ^ k))
    (i : Fin (2 ^ k)) : liftFun k UL UR (emb k true i) = liftVal k (UR i) := by
  simp [liftFun, emb]

@[simp] theorem slice_liftFun_false (k : ℕ) (UL UR : Fin (2 ^ k) → Fin (2 ^ k)) :
    slice k (liftFun k UL UR) false = UL := by
  funext i
  simp [slice]

@[simp] theorem slice_liftFun_true (k : ℕ) (UL UR : Fin (2 ^ k) → Fin (2 ^ k)) :
    slice k (liftFun k UL UR) true = UR := by
  funext i
  simp [slice]

theorem liftFun_slice {k : ℕ} {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))}
    (hhigh : ∀ y, 2 ^ k ≤ (T y).val) :
    liftFun k (slice k T false) (slice k T true) = T := by
  funext y
  rcases h : (splitEquiv k).symm y with i | i
  · have hy : y = emb k false i := emb_false_of_split_symm h
    rw [hy, liftFun_emb_false]
    simp only [slice]
    exact liftVal_clip k (T (emb k false i)) (hhigh _)
  · have hy : y = emb k true i := emb_true_of_split_symm h
    rw [hy, liftFun_emb_true]
    simp only [slice]
    exact liftVal_clip k (T (emb k true i)) (hhigh _)

theorem liftFun_valid {k : ℕ} {UL UR : Fin (2 ^ k) → Fin (2 ^ k)}
    (hL : Valid k UL) (hR : Valid k UR) : Valid (k + 1) (liftFun k UL UR) := by
  have hval : ∀ z, 2 ^ k ≤ (liftFun k UL UR z).val := by
    intro z
    unfold liftFun
    split <;> simp
  intro y t ht hle
  have htlt := t.isLt
  by_cases htm : t.val < 2 ^ k
  · exact le_trans (Nat.le_of_lt htm) (hval _)
  · by_cases hteq : t.val = 2 ^ k
    · exact le_trans (Nat.le_of_eq hteq) (hval _)
    · have hgt : 2 ^ k < t.val := by omega
      let t0 : Fin (2 ^ k) := ⟨t.val - 2 ^ k, by omega⟩
      have ht0 : 1 ≤ t0.val := by
        change 1 ≤ t.val - 2 ^ k
        omega
      have htlift : liftVal k t0 = t := by
        apply Fin.ext
        rw [liftVal_val]
        change 2 ^ k + (t.val - 2 ^ k) = t.val
        omega
      have hd : dMask t = castLow k (dMask t0) := by
        rw [← htlift]
        exact dMask_liftVal k t0 ht0
      rcases h : (splitEquiv k).symm y with i | i
      · have hy : y = emb k false i := emb_false_of_split_symm h
        rw [hy, liftFun_emb_false] at hle
        have hle0 : t0.val ≤ (UL i).val := by
          have hle' : 2 ^ k + t0.val ≤ 2 ^ k + (UL i).val := by
            have hh := hle
            rw [← htlift] at hh
            simpa [liftVal_val] using hh
          omega
        have hp := hL i t0 ht0 hle0
        rw [hy, hd, embed_xor_castLow, liftFun_emb_false]
        change t.val ≤ 2 ^ k + (UL (i ^^^ dMask t0)).val
        have htval : t.val = 2 ^ k + t0.val := by
          change t.val = 2 ^ k + (t.val - 2 ^ k)
          omega
        omega
      · have hy : y = emb k true i := emb_true_of_split_symm h
        rw [hy, liftFun_emb_true] at hle
        have hle0 : t0.val ≤ (UR i).val := by
          have hle' : 2 ^ k + t0.val ≤ 2 ^ k + (UR i).val := by
            have hh := hle
            rw [← htlift] at hh
            simpa [liftVal_val] using hh
          omega
        have hp := hR i t0 ht0 hle0
        rw [hy, hd, embed_xor_castLow, liftFun_emb_true]
        change t.val ≤ 2 ^ k + (UR (i ^^^ dMask t0)).val
        have htval : t.val = 2 ^ k + t0.val := by
          change t.val = 2 ^ k + (t.val - 2 ^ k)
          omega
        omega

/-! ## Maximum principle / spreading -/

theorem spread_succ (k : ℕ) {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))}
    (hT : Valid (k + 1) T) {x : Fin (2 ^ (k + 1))} (hx : T x = top (k + 1)) :
    ∀ y, 2 ^ k ≤ (T y).val := by
  induction k with
  | zero =>
      intro y
      have htop : dMask (top 1) = top 1 := by decide
      have htopval : 1 ≤ (top 1).val := by simp [top]
      have hxpos : 1 ≤ (T x).val := by rw [hx]; exact htopval
      by_cases hy : y = x
      · rw [hy]
        exact hxpos
      · have hyx : y = x ^^^ top 1 := by
          fin_cases x <;> fin_cases y <;> simp_all [top]
        rw [hyx, ← htop]
        exact hT x (top 1) htopval (by simpa [hx] using htopval)
  | succ k ih =>
      intro y
      have hposk : 0 < 2 ^ k := Nat.pow_pos (a := 2) (n := k) (by norm_num)
      have hleft_or_right :
          (∀ j : Fin (2 ^ (k + 1)), 2 ^ (k + 1) ≤ (T (emb (k + 1) false j)).val) ∨
          (∀ j : Fin (2 ^ (k + 1)), 2 ^ (k + 1) ≤ (T (emb (k + 1) true j)).val) := by
        rcases hxs : (splitEquiv (k + 1)).symm x with i | i
        · left
          have hx' : x = emb (k + 1) false i := emb_false_of_split_symm hxs
          have hTx : T (emb (k + 1) false i) = top (k + 2) := by
            rw [← hx']
            exact hx
          intro j
          let V : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) := slice (k + 1) T false
          have hV : Valid (k + 1) V := slice_valid hT false
          have hVi : V i = top (k + 1) := by
            simp [V, slice, hTx]
          have hVj : 2 ^ k ≤ (V j).val := ih hV hVi j
          have hcl : 2 ^ k ≤ (clip (k + 1) (T (emb (k + 1) false j))).val := hVj
          rw [clip_val] at hcl
          split_ifs at hcl with h
          · exact h
          · omega
        · right
          have hx' : x = emb (k + 1) true i := emb_true_of_split_symm hxs
          have hTx : T (emb (k + 1) true i) = top (k + 2) := by
            rw [← hx']
            exact hx
          intro j
          let V : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) := slice (k + 1) T true
          have hV : Valid (k + 1) V := slice_valid hT true
          have hVi : V i = top (k + 1) := by
            simp [V, slice, hTx]
          have hVj : 2 ^ k ≤ (V j).val := ih hV hVi j
          have hcl : 2 ^ k ≤ (clip (k + 1) (T (emb (k + 1) true j))).val := hVj
          rw [clip_val] at hcl
          split_ifs at hcl with h
          · exact h
          · omega
      rcases hleft_or_right with hleft | hright
      · rcases hys : (splitEquiv (k + 1)).symm y with j | j
        · have hy : y = emb (k + 1) false j := emb_false_of_split_symm hys
          rw [hy]
          exact hleft j
        · have hy : y = emb (k + 1) true j := emb_true_of_split_symm hys
          rw [hy]
          have hz : emb (k + 1) true j = emb (k + 1) false j.rev ^^^ top (k + 2) := by
            calc
              emb (k + 1) true j
                  = (emb (k + 1) true j ^^^ top (k + 2)) ^^^ top (k + 2) :=
                    (xor_cancel_right_fin _ _).symm
              _ = emb (k + 1) false j.rev ^^^ top (k + 2) := by
                    rw [emb_true_xor_top]
          have hm : (midT (k + 1)).val = 2 ^ (k + 1) := rfl
          have hstep := (Valid.symm hT (x := emb (k + 1) false j.rev)
            (t := midT (k + 1)) (by rw [hm]; exact Nat.one_le_two_pow)).mpr
            (by simpa [hm] using hleft j.rev)
          rw [dMask_mid, ← hz] at hstep
          exact hstep
      · rcases hys : (splitEquiv (k + 1)).symm y with j | j
        · have hy : y = emb (k + 1) false j := emb_false_of_split_symm hys
          rw [hy]
          have hz : emb (k + 1) false j = emb (k + 1) true j.rev ^^^ top (k + 2) := by
            calc
              emb (k + 1) false j
                  = (emb (k + 1) false j ^^^ top (k + 2)) ^^^ top (k + 2) :=
                    (xor_cancel_right_fin _ _).symm
              _ = emb (k + 1) true j.rev ^^^ top (k + 2) := by
                    rw [emb_false_xor_top]
          have hm : (midT (k + 1)).val = 2 ^ (k + 1) := rfl
          have hstep := (Valid.symm hT (x := emb (k + 1) true j.rev)
            (t := midT (k + 1)) (by rw [hm]; exact Nat.one_le_two_pow)).mpr
            (by simpa [hm] using hright j.rev)
          rw [dMask_mid, ← hz] at hstep
          exact hstep
        · have hy : y = emb (k + 1) true j := emb_true_of_split_symm hys
          rw [hy]
          exact hright j

/-! ## Complement and translation symmetries -/

/-- Zero in `Fin (2^k)`. -/
def zeroH (k : ℕ) : Fin (2 ^ k) :=
  ⟨0, Nat.pow_pos (a := 2) (n := k) (by norm_num)⟩

@[simp] theorem zeroH_val (k : ℕ) : (zeroH k).val = 0 := rfl

/-- Complement a height inside `{0, …, 2^k - 1}`. -/
def vcomp (k : ℕ) (v : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨(2 ^ k - 1) - v.val, by
    have hv := v.isLt
    omega⟩

@[simp] theorem vcomp_val (k : ℕ) (v : Fin (2 ^ k)) :
    (vcomp k v).val = (2 ^ k - 1) - v.val := rfl

theorem vcomp_zero (k : ℕ) : vcomp k (zeroH k) = top k := by
  apply Fin.ext
  simp [vcomp, zeroH, top]

theorem vcomp_top (k : ℕ) : vcomp k (top k) = zeroH k := by
  apply Fin.ext
  simp [vcomp, zeroH, top]

theorem vcomp_involutive (k : ℕ) : Function.Involutive (vcomp k) := by
  intro v
  apply Fin.ext
  rw [vcomp_val, vcomp_val]
  have hv := v.isLt
  omega

theorem valid_vcomp {k : ℕ} {T : Fin (2 ^ k) → Fin (2 ^ k)} (hT : Valid k T) :
    Valid k (fun x => vcomp k (T x)) := by
  intro x t ht hx
  have hNpos : 0 < 2 ^ k := Nat.pow_pos (a := 2) (n := k) (by norm_num)
  let s : Fin (2 ^ k) := ⟨2 ^ k - t.val, by
    have := t.isLt
    omega⟩
  have hsval : s.val = 2 ^ k - t.val := rfl
  have hsle : 1 ≤ s.val := by
    rw [hsval]
    have := t.isLt
    omega
  have hnot : ¬ s.val ≤ (T x).val := by
    change t.val ≤ (vcomp k (T x)).val at hx
    rw [vcomp_val] at hx
    rw [hsval]
    omega
  have hnot' : ¬ s.val ≤ (T (x ^^^ dMask s)).val := by
    intro h
    exact hnot ((Valid.symm hT hsle).mp h)
  have hd : dMask s = dMask t := dMask_sub_top t ht
  have hTp := (T (x ^^^ dMask s)).isLt
  rw [← hd, vcomp_val]
  rw [hsval] at hnot'
  omega

/-- `Z k S` counts valid height vectors which vanish on `S`. -/
def Z (k : ℕ) (S : Fin (2 ^ k) → Bool) : ℕ :=
  Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) //
    Valid k T ∧ ∀ x, S x = true → T x = zeroH k}

abbrev ZT (k : ℕ) (S : Fin (2 ^ k) → Bool) : Type :=
  {T : Fin (2 ^ k) → Fin (2 ^ k) //
    Valid k T ∧ ∀ x, S x = true → T x = zeroH k}

theorem card_ZT (k : ℕ) (S : Fin (2 ^ k) → Bool) :
    Fintype.card (ZT k S) = Z k S := rfl

theorem Z_eq_E (k : ℕ) (S : Fin (2 ^ k) → Bool) : Z k S = E k S := by
  unfold Z E
  apply Fintype.card_congr
  let e : {T : Fin (2 ^ k) → Fin (2 ^ k) //
        Valid k T ∧ ∀ x, S x = true → T x = zeroH k} ≃
      {T : Fin (2 ^ k) → Fin (2 ^ k) //
        Valid k T ∧ ∀ x, S x = true → T x = top k} :=
    { toFun := fun T =>
        ⟨fun x => vcomp k (T.1 x), valid_vcomp T.2.1, by
          intro x hS
          change vcomp k (T.1 x) = top k
          rw [T.2.2 x hS]
          exact vcomp_zero k⟩
      invFun := fun T =>
        ⟨fun x => vcomp k (T.1 x), valid_vcomp T.2.1, by
          intro x hS
          change vcomp k (T.1 x) = zeroH k
          rw [T.2.2 x hS]
          exact vcomp_top k⟩
      left_inv := fun T => by
        apply Subtype.ext
        funext x
        exact vcomp_involutive k (T.1 x)
      right_inv := fun T => by
        apply Subtype.ext
        funext x
        exact vcomp_involutive k (T.1 x) }
  exact e

theorem E_xor_translate (k : ℕ) (S : Fin (2 ^ k) → Bool) (c : Fin (2 ^ k)) :
    E k (fun y => S (y ^^^ c)) = E k S := by
  unfold E
  apply Fintype.card_congr
  let e : {T : Fin (2 ^ k) → Fin (2 ^ k) //
        Valid k T ∧ ∀ x, S (x ^^^ c) = true → T x = top k} ≃
      {T : Fin (2 ^ k) → Fin (2 ^ k) //
        Valid k T ∧ ∀ x, S x = true → T x = top k} :=
    { toFun := fun T =>
        ⟨fun y => T.1 (y ^^^ c), valid_xor_translate T.2.1 c, by
          intro y hy
          exact T.2.2 (y ^^^ c) (by simpa using hy)⟩
      invFun := fun T =>
        ⟨fun y => T.1 (y ^^^ c), valid_xor_translate T.2.1 c, by
          intro y hy
          exact T.2.2 (y ^^^ c) hy⟩
      left_inv := fun T => by
        apply Subtype.ext
        funext y
        exact congrArg T.1 (xor_cancel_right_fin y c)
      right_inv := fun T => by
        apply Subtype.ext
        funext y
        exact congrArg T.1 (xor_cancel_right_fin y c) }
  exact e

def rhoPred (k : ℕ) (R : Fin (2 ^ k) → Bool) : Fin (2 ^ k) → Bool :=
  fun i => R (i ^^^ top k)

theorem E_rhoPred (k : ℕ) (R : Fin (2 ^ k) → Bool) :
    E k (rhoPred k R) = E k R :=
  E_xor_translate k R (top k)

/-! ## Boundary counts and splitting at the middle -/

/-- The boundary subtype counted by `E`. -/
abbrev BT (k : ℕ) (S : Fin (2 ^ k) → Bool) : Type :=
  {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T ∧ ∀ x, S x = true → T x = top k}

theorem E_false (k : ℕ) : E k (fun _ => false) = a k := by
  unfold E a
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun T => by simp)

theorem valid_topVec (k : ℕ) : Valid k (fun _ => top k) := by
  intro x t ht h
  exact h

theorem E_true (k : ℕ) : E k (fun _ => true) = 1 := by
  unfold E
  let e : BT k (fun _ => true) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => top k, valid_topVec k, fun x _ => rfl⟩
      left_inv := fun T => by
        apply Subtype.ext
        funext x
        exact (T.2.2 x rfl).symm
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e]
  simp

/-- Predicate on `Fin (2^(k+1))` assembled from two predicates on the halves. -/
def pairPred (k : ℕ) (SL SR : Fin (2 ^ k) → Bool) :
    Fin (2 ^ (k + 1)) → Bool :=
  fun y =>
    match (splitEquiv k).symm y with
    | Sum.inl i => SL i
    | Sum.inr i => SR i

@[simp] theorem pairPred_emb_false (k : ℕ) (SL SR : Fin (2 ^ k) → Bool)
    (i : Fin (2 ^ k)) : pairPred k SL SR (emb k false i) = SL i := by
  simp [pairPred, emb]

@[simp] theorem pairPred_emb_true (k : ℕ) (SL SR : Fin (2 ^ k) → Bool)
    (i : Fin (2 ^ k)) : pairPred k SL SR (emb k true i) = SR i := by
  simp [pairPred, emb]

theorem E_pair_nonempty (k : ℕ) (SL SR : Fin (2 ^ k) → Bool)
    (hne : (∃ i, SL i = true) ∨ (∃ i, SR i = true)) :
    E (k + 1) (pairPred k SL SR) = E k SL * E k SR := by
  unfold E
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  have hspread : ∀ T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)),
      Valid (k + 1) T →
      (∀ x, pairPred k SL SR x = true → T x = top (k + 1)) →
      ∀ y, 2 ^ k ≤ (T y).val := by
    intro T hT hS y
    rcases hne with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact spread_succ k hT (x := emb k false i) (by
        have := hS (emb k false i) (by simpa using hi)
        exact this) y
    · exact spread_succ k hT (x := emb k true i) (by
        have := hS (emb k true i) (by simpa using hi)
        exact this) y
  let e : BT (k + 1) (pairPred k SL SR) ≃ BT k SL × BT k SR :=
    { toFun := fun T =>
        (⟨slice k T.1 false, slice_valid T.2.1 false, by
            intro i hi
            have hTtop : T.1 (emb k false i) = top (k + 1) :=
              T.2.2 (emb k false i) (by simpa using hi)
            simp [slice, hTtop]⟩,
         ⟨slice k T.1 true, slice_valid T.2.1 true, by
            intro i hi
            have hTtop : T.1 (emb k true i) = top (k + 1) :=
              T.2.2 (emb k true i) (by simpa using hi)
            simp [slice, hTtop]⟩)
      invFun := fun P =>
        ⟨liftFun k P.1.1 P.2.1, liftFun_valid P.1.2.1 P.2.2.1, by
          intro y hy
          rcases h : (splitEquiv k).symm y with i | i
          · have hyy : y = emb k false i := emb_false_of_split_symm h
            rw [hyy] at hy ⊢
            have hi : SL i = true := by simpa using hy
            have hUi := P.1.2.2 i hi
            simp [hUi]
          · have hyy : y = emb k true i := emb_true_of_split_symm h
            rw [hyy] at hy ⊢
            have hi : SR i = true := by simpa using hy
            have hUi := P.2.2.2 i hi
            simp [hUi]⟩
      left_inv := fun T => by
        apply Subtype.ext
        exact liftFun_slice (hspread T.1 T.2.1 T.2.2)
      right_inv := fun P => by
        rcases P with ⟨⟨UL, hULv, hULs⟩, ⟨UR, hURv, hURs⟩⟩
        apply Prod.ext
        · apply Subtype.ext
          simp
        · apply Subtype.ext
          simp }
  exact e

theorem E_pair_false_false (k : ℕ) :
    E (k + 1) (pairPred k (fun _ => false) (fun _ => false)) = a (k + 1) := by
  have hpred : pairPred k (fun _ => false) (fun _ => false) = fun _ => false := by
    funext y
    rcases h : (splitEquiv k).symm y with i | i <;> simp [pairPred, h]
  rw [hpred, E_false]

/-! ## The fibre decomposition over the middle level -/

def complPred (k : ℕ) (R : Fin (2 ^ k) → Bool) : Fin (2 ^ k) → Bool :=
  fun i => ! R i

def highAt (k : ℕ) (T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))) (side : Bool) :
    Fin (2 ^ k) → Bool :=
  fun i => decide (2 ^ k ≤ (T (emb k side i)).val)

def highLeft (k : ℕ) (T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))) :
    Fin (2 ^ k) → Bool :=
  highAt k T false

def highRight (k : ℕ) (T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))) :
    Fin (2 ^ k) → Bool :=
  highAt k T true

theorem rev_eq_xor_top (k : ℕ) (i : Fin (2 ^ k)) : i.rev = i ^^^ top k := by
  apply Fin.ext
  rw [Fin.val_rev, Fin.xor_val_of_two_pow, top_val, Nat.xor_comm,
    ← two_pow_sub_one_sub_xor k i.val i.isLt]
  omega

theorem highRight_eq_rhoPred {k : ℕ} {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1))}
    (hT : Valid (k + 1) T) :
    highRight k T = rhoPred k (highLeft k T) := by
  funext j
  have hmid := Valid.symm hT (x := emb k false j.rev) (t := midT k)
    (by simp [midT]; exact Nat.one_le_two_pow)
  rw [dMask_mid, emb_false_xor_top] at hmid
  simp only [Fin.rev_rev] at hmid
  rw [rhoPred, ← rev_eq_xor_top k j]
  simp only [highRight, highLeft, highAt]
  rw [decide_eq_decide]
  exact hmid

/-- Glue two local pieces on each half into a large height vector. -/
def glue (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k)) :
    Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) :=
  fun y =>
    match (splitEquiv k).symm y with
    | Sum.inl i => if R i then liftVal k (WL i) else castLow k (VL i)
    | Sum.inr j =>
        if rhoPred k R j then liftVal k (WR j) else castLow k (VR j)

@[simp] theorem glue_emb_false (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k)) (i : Fin (2 ^ k)) :
    glue k R VL WL VR WR (emb k false i) =
      if R i then liftVal k (WL i) else castLow k (VL i) := by
  simp [glue, emb]

@[simp] theorem glue_emb_true (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k)) (j : Fin (2 ^ k)) :
    glue k R VL WL VR WR (emb k true j) =
      if rhoPred k R j then liftVal k (WR j) else castLow k (VR j) := by
  simp [glue, emb]

theorem glue_valid (k : ℕ) (R : Fin (2 ^ k) → Bool)
    {VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k)}
    (hVL : Valid k VL) (hVLtop : ∀ i, R i = true → VL i = top k)
    (hWL : Valid k WL) (hWLzero : ∀ i, (!R i) = true → WL i = zeroH k)
    (hVR : Valid k VR) (hVRtop : ∀ j, rhoPred k R j = true → VR j = top k)
    (hWR : Valid k WR)
    (hWRzero : ∀ j, (!rhoPred k R j) = true → WR j = zeroH k) :
    Valid (k + 1) (glue k R VL WL VR WR) := by
  intro y t ht hle
  have hposk : 0 < 2 ^ k := Nat.pow_pos (a := 2) (n := k) (by norm_num)
  rcases hy : (splitEquiv k).symm y with i | i
  · have hyy : y = emb k false i := emb_false_of_split_symm hy
    rw [hyy] at hle ⊢
    rw [glue_emb_false] at hle
    by_cases hlt : t.val < 2 ^ k
    · let t0 : Fin (2 ^ k) := ⟨t.val, hlt⟩
      have ht0 : 1 ≤ t0.val := ht
      have htcast : castLow k t0 = t := by
        apply Fin.ext
        rfl
      have hleVL : t0.val ≤ (VL i).val := by
        by_cases hRi : R i = true
        · have htop := hVLtop i hRi
          rw [htop, top_val]
          omega
        · rw [if_neg hRi] at hle
          simpa [t0] using hle
      have hp := hVL i t0 ht0 hleVL
      have hd : dMask t = castLow k (dMask t0) := by
        rw [← htcast]
        exact dMask_castLow k t0
      rw [hd, embed_xor_castLow]
      simp only [glue_emb_false]
      by_cases hRp : R (i ^^^ dMask t0) = true
      · rw [if_pos hRp]
        simp only [liftVal_val]
        omega
      · rw [if_neg hRp]
        simpa [t0] using hp
    · by_cases hmeq : t.val = 2 ^ k
      · have htmid : t = midT k := by
          apply Fin.ext
          rw [hmeq]
          rfl
        have hd : dMask t = top (k + 1) := by
          rw [htmid]
          exact dMask_mid k
        rw [hd, emb_false_xor_top]
        have hRi : R i = true := by
          by_contra hnot
          rw [if_neg hnot] at hle
          simp only [castLow_val] at hle
          have := (VL i).isLt
          omega
        have hrho : rhoPred k R i.rev = true := by
          have hrr : i.rev ^^^ top k = i := by
            rw [rev_eq_xor_top]
            exact xor_cancel_right_fin i (top k)
          simpa [rhoPred, hrr, hRi]
        simp only [glue_emb_true, hrho, if_true, liftVal_val]
        omega
      · have hgt : 2 ^ k < t.val := by omega
        let t0 : Fin (2 ^ k) := ⟨t.val - 2 ^ k, by omega⟩
        have ht0 : 1 ≤ t0.val := by
          change 1 ≤ t.val - 2 ^ k
          omega
        have htval : t.val = 2 ^ k + t0.val := by
          change t.val = 2 ^ k + (t.val - 2 ^ k)
          omega
        have htlift : liftVal k t0 = t := by
          apply Fin.ext
          rw [liftVal_val]
          change 2 ^ k + (t.val - 2 ^ k) = t.val
          omega
        have hd : dMask t = castLow k (dMask t0) := by
          rw [← htlift]
          exact dMask_liftVal k t0 ht0
        have hRi : R i = true := by
          by_contra hnot
          rw [if_neg hnot] at hle
          simp only [castLow_val] at hle
          have := (VL i).isLt
          omega
        rw [if_pos hRi] at hle
        simp only [liftVal_val] at hle
        have hle0 : t0.val ≤ (WL i).val := by
          change t.val - 2 ^ k ≤ (WL i).val
          omega
        have hp := hWL i t0 ht0 hle0
        rw [hd, embed_xor_castLow]
        simp only [glue_emb_false]
        by_cases hRp : R (i ^^^ dMask t0) = true
        · rw [if_pos hRp]
          simp only [liftVal_val]
          omega
        · rw [if_neg hRp]
          simp only [castLow_val]
          have hcomp : (!R (i ^^^ dMask t0)) = true := by
            cases hb : R (i ^^^ dMask t0) <;> simp_all
          have hz := hWLzero (i ^^^ dMask t0) hcomp
          rw [hz, zeroH_val] at hp
          omega
  · have hyy : y = emb k true i := emb_true_of_split_symm hy
    rw [hyy] at hle ⊢
    rw [glue_emb_true] at hle
    by_cases hlt : t.val < 2 ^ k
    · let t0 : Fin (2 ^ k) := ⟨t.val, hlt⟩
      have ht0 : 1 ≤ t0.val := ht
      have htcast : castLow k t0 = t := by
        apply Fin.ext
        rfl
      have hleVR : t0.val ≤ (VR i).val := by
        by_cases hRi : rhoPred k R i = true
        · have htop := hVRtop i hRi
          rw [htop, top_val]
          omega
        · rw [if_neg hRi] at hle
          simpa [t0] using hle
      have hp := hVR i t0 ht0 hleVR
      have hd : dMask t = castLow k (dMask t0) := by
        rw [← htcast]
        exact dMask_castLow k t0
      rw [hd, embed_xor_castLow]
      simp only [glue_emb_true]
      by_cases hRp : rhoPred k R (i ^^^ dMask t0) = true
      · rw [if_pos hRp]
        simp only [liftVal_val]
        omega
      · rw [if_neg hRp]
        simpa [t0] using hp
    · by_cases hmeq : t.val = 2 ^ k
      · have htmid : t = midT k := by
          apply Fin.ext
          rw [hmeq]
          rfl
        have hd : dMask t = top (k + 1) := by
          rw [htmid]
          exact dMask_mid k
        rw [hd, emb_true_xor_top]
        have hRi : rhoPred k R i = true := by
          by_contra hnot
          rw [if_neg hnot] at hle
          simp only [castLow_val] at hle
          have := (VR i).isLt
          omega
        have hrho : R i.rev = true := by
          have hrr : i ^^^ top k = i.rev := (rev_eq_xor_top k i).symm
          simpa [rhoPred, hrr] using hRi
        simp only [glue_emb_false, hrho, if_true, liftVal_val]
        omega
      · have hgt : 2 ^ k < t.val := by omega
        let t0 : Fin (2 ^ k) := ⟨t.val - 2 ^ k, by omega⟩
        have ht0 : 1 ≤ t0.val := by
          change 1 ≤ t.val - 2 ^ k
          omega
        have htval : t.val = 2 ^ k + t0.val := by
          change t.val = 2 ^ k + (t.val - 2 ^ k)
          omega
        have htlift : liftVal k t0 = t := by
          apply Fin.ext
          rw [liftVal_val]
          change 2 ^ k + (t.val - 2 ^ k) = t.val
          omega
        have hd : dMask t = castLow k (dMask t0) := by
          rw [← htlift]
          exact dMask_liftVal k t0 ht0
        have hRi : rhoPred k R i = true := by
          by_contra hnot
          rw [if_neg hnot] at hle
          simp only [castLow_val] at hle
          have := (VR i).isLt
          omega
        rw [if_pos hRi] at hle
        simp only [liftVal_val] at hle
        have hle0 : t0.val ≤ (WR i).val := by
          change t.val - 2 ^ k ≤ (WR i).val
          omega
        have hp := hWR i t0 ht0 hle0
        rw [hd, embed_xor_castLow]
        simp only [glue_emb_true]
        by_cases hRp : rhoPred k R (i ^^^ dMask t0) = true
        · rw [if_pos hRp]
          simp only [liftVal_val]
          omega
        · rw [if_neg hRp]
          simp only [castLow_val]
          have hcomp : (!rhoPred k R (i ^^^ dMask t0)) = true := by
            cases hb : rhoPred k R (i ^^^ dMask t0) <;> simp_all
          have hz := hWRzero (i ^^^ dMask t0) hcomp
          rw [hz, zeroH_val] at hp
          omega

theorem lowSlice_glue_false (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k))
    (hVLtop : ∀ i, R i = true → VL i = top k) :
    lowSlice k (glue k R VL WL VR WR) false = VL := by
  funext i
  change lowPart k (glue k R VL WL VR WR (emb k false i)) = VL i
  by_cases hRi : R i = true
  · have hglue : glue k R VL WL VR WR (emb k false i) = liftVal k (WL i) := by
      rw [glue_emb_false, if_pos hRi]
    have hhigh : 2 ^ k ≤ (glue k R VL WL VR WR (emb k false i)).val := by
      rw [hglue, liftVal_val]
      omega
    rw [lowPart_eq_top_of_high k _ hhigh, hVLtop i hRi]
  · have hglue : glue k R VL WL VR WR (emb k false i) = castLow k (VL i) := by
      rw [glue_emb_false, if_neg hRi]
    have hval : (glue k R VL WL VR WR (emb k false i)).val = (VL i).val := by
      rw [hglue]
      rfl
    have hlow : (glue k R VL WL VR WR (emb k false i)).val < 2 ^ k := by
      rw [hval]
      exact (VL i).isLt
    rw [lowPart_eq_val_of_low k _ hlow]
    apply Fin.ext
    exact hval

theorem lowSlice_glue_true (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k))
    (hVRtop : ∀ j, rhoPred k R j = true → VR j = top k) :
    lowSlice k (glue k R VL WL VR WR) true = VR := by
  funext i
  change lowPart k (glue k R VL WL VR WR (emb k true i)) = VR i
  by_cases hRi : rhoPred k R i = true
  · have hglue : glue k R VL WL VR WR (emb k true i) = liftVal k (WR i) := by
      rw [glue_emb_true, if_pos hRi]
    have hhigh : 2 ^ k ≤ (glue k R VL WL VR WR (emb k true i)).val := by
      rw [hglue, liftVal_val]
      omega
    rw [lowPart_eq_top_of_high k _ hhigh, hVRtop i hRi]
  · have hglue : glue k R VL WL VR WR (emb k true i) = castLow k (VR i) := by
      rw [glue_emb_true, if_neg hRi]
    have hval : (glue k R VL WL VR WR (emb k true i)).val = (VR i).val := by
      rw [hglue]
      rfl
    have hlow : (glue k R VL WL VR WR (emb k true i)).val < 2 ^ k := by
      rw [hval]
      exact (VR i).isLt
    rw [lowPart_eq_val_of_low k _ hlow]
    apply Fin.ext
    exact hval

theorem slice_glue_false (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k))
    (hWLzero : ∀ i, (!R i) = true → WL i = zeroH k) :
    slice k (glue k R VL WL VR WR) false = WL := by
  funext i
  change clip k (glue k R VL WL VR WR (emb k false i)) = WL i
  by_cases hRi : R i = true
  · have hglue : glue k R VL WL VR WR (emb k false i) = liftVal k (WL i) := by
      rw [glue_emb_false, if_pos hRi]
    rw [hglue, clip_liftVal]
  · have hglue : glue k R VL WL VR WR (emb k false i) = castLow k (VL i) := by
      rw [glue_emb_false, if_neg hRi]
    have hcomp : (!R i) = true := by
      cases hb : R i <;> simp_all
    have hzero := hWLzero i hcomp
    have hnot : ¬ 2 ^ k ≤ (castLow k (VL i)).val := by
      rw [castLow_val]
      exact Nat.not_le.mpr (VL i).isLt
    apply Fin.ext
    simp [hglue, clip_val, hnot, hzero]

theorem slice_glue_true (k : ℕ) (R : Fin (2 ^ k) → Bool)
    (VL WL VR WR : Fin (2 ^ k) → Fin (2 ^ k))
    (hWRzero : ∀ j, (!rhoPred k R j) = true → WR j = zeroH k) :
    slice k (glue k R VL WL VR WR) true = WR := by
  funext i
  change clip k (glue k R VL WL VR WR (emb k true i)) = WR i
  by_cases hRi : rhoPred k R i = true
  · have hglue : glue k R VL WL VR WR (emb k true i) = liftVal k (WR i) := by
      rw [glue_emb_true, if_pos hRi]
    rw [hglue, clip_liftVal]
  · have hglue : glue k R VL WL VR WR (emb k true i) = castLow k (VR i) := by
      rw [glue_emb_true, if_neg hRi]
    have hcomp : (!rhoPred k R i) = true := by
      cases hb : rhoPred k R i <;> simp_all
    have hzero := hWRzero i hcomp
    have hnot : ¬ 2 ^ k ≤ (castLow k (VR i)).val := by
      rw [castLow_val]
      exact Nat.not_le.mpr (VR i).isLt
    apply Fin.ext
    simp [hglue, clip_val, hnot, hzero]

/-- The fibre over a fixed middle-level left subset `R`. -/
abbrev FiberType (k : ℕ) (R : Fin (2 ^ k) → Bool) : Type :=
  {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) //
    Valid (k + 1) T ∧ highLeft k T = R}

def fiberEquiv (k : ℕ) (R : Fin (2 ^ k) → Bool) :
    FiberType k R ≃
      (BT k R × ZT k (complPred k R)) ×
      (BT k (rhoPred k R) × ZT k (complPred k (rhoPred k R))) where
  toFun := fun T => by
    let Tv := T.1
    have hT : Valid (k + 1) Tv := T.2.1
    have hR : highLeft k Tv = R := T.2.2
    have hRR : highRight k Tv = rhoPred k R := by
      rw [highRight_eq_rhoPred hT, hR]
    have vL : BT k R :=
      ⟨lowSlice k Tv false, lowSlice_valid hT false, by
        intro i hi
        have hdec : highLeft k Tv i = true := by rw [hR]; exact hi
        have hhigh : 2 ^ k ≤ (Tv (emb k false i)).val := by
          simpa [highLeft, highAt] using hdec
        change lowPart k (Tv (emb k false i)) = top k
        exact lowPart_eq_top_of_high k _ hhigh⟩
    have wL : ZT k (complPred k R) :=
      ⟨slice k Tv false, slice_valid hT false, by
        intro i hi
        have hRfalse : R i = false := by
          cases hb : R i <;> simp_all [complPred]
        have hdec : highLeft k Tv i = false := by rw [hR]; exact hRfalse
        have hnot : ¬ 2 ^ k ≤ (Tv (emb k false i)).val := by
          simpa [highLeft, highAt] using hdec
        change clip k (Tv (emb k false i)) = zeroH k
        apply Fin.ext
        simp [clip_val, hnot]⟩
    have vR : BT k (rhoPred k R) :=
      ⟨lowSlice k Tv true, lowSlice_valid hT true, by
        intro i hi
        have hdec : highRight k Tv i = true := by rw [hRR]; exact hi
        have hhigh : 2 ^ k ≤ (Tv (emb k true i)).val := by
          simpa [highRight, highAt] using hdec
        change lowPart k (Tv (emb k true i)) = top k
        exact lowPart_eq_top_of_high k _ hhigh⟩
    have wR : ZT k (complPred k (rhoPred k R)) :=
      ⟨slice k Tv true, slice_valid hT true, by
        intro i hi
        have hRRfalse : rhoPred k R i = false := by
          cases hb : rhoPred k R i <;> simp_all [complPred]
        have hdec : highRight k Tv i = false := by rw [hRR]; exact hRRfalse
        have hnot : ¬ 2 ^ k ≤ (Tv (emb k true i)).val := by
          simpa [highRight, highAt] using hdec
        change clip k (Tv (emb k true i)) = zeroH k
        apply Fin.ext
        simp [clip_val, hnot]⟩
    exact ((vL, wL), (vR, wR))
  invFun := fun P => by
    rcases P with ⟨⟨⟨VL, hVLv, hVLt⟩, ⟨WL, hWLv, hWLz⟩⟩,
      ⟨⟨VR, hVRv, hVRt⟩, ⟨WR, hWRv, hWRz⟩⟩⟩
    refine ⟨glue k R VL WL VR WR, ?_, ?_⟩
    · exact glue_valid k R hVLv hVLt hWLv hWLz hVRv hVRt hWRv hWRz
    · funext i
      simp only [highLeft, highAt]
      by_cases hRi : R i = true
      · have hglue : glue k R VL WL VR WR (emb k false i) = liftVal k (WL i) := by
          rw [glue_emb_false, if_pos hRi]
        have hle : 2 ^ k ≤ (glue k R VL WL VR WR (emb k false i)).val := by
          rw [hglue, liftVal_val]
          omega
        simp [hglue, hRi, hle]
      · have hRfalse : R i = false := by
          cases hb : R i <;> simp_all
        have hglue : glue k R VL WL VR WR (emb k false i) = castLow k (VL i) := by
          rw [glue_emb_false, if_neg hRi]
        have hnot : ¬ 2 ^ k ≤ (VL i).val := Nat.not_le.mpr (VL i).isLt
        simp [hglue, castLow_val, hRfalse, hnot]
  left_inv := fun T => by
    apply Subtype.ext
    funext y
    rcases h : (splitEquiv k).symm y with i | i
    · have hyy : y = emb k false i := emb_false_of_split_symm h
      rw [hyy]
      simp only [glue_emb_false]
      have hRval : highLeft k T.1 i = R i := congrFun T.2.2 i
      by_cases hRi : R i = true
      · rw [if_pos hRi]
        have hhigh : 2 ^ k ≤ (T.1 (emb k false i)).val := by
          have hdec : highLeft k T.1 i = true := by rw [hRval]; exact hRi
          simpa [highLeft, highAt] using hdec
        change liftVal k (clip k (T.1 (emb k false i))) = T.1 (emb k false i)
        exact liftVal_clip k _ hhigh
      · rw [if_neg hRi]
        have hlow : (T.1 (emb k false i)).val < 2 ^ k := by
          have hdec : highLeft k T.1 i = false := by
            rw [hRval]
            cases hb : R i <;> simp_all
          have hnot : ¬ 2 ^ k ≤ (T.1 (emb k false i)).val := by
            simpa [highLeft, highAt] using hdec
          omega
        apply Fin.ext
        change (lowPart k (T.1 (emb k false i))).val = (T.1 (emb k false i)).val
        rw [lowPart_val]
        simp [Nat.not_le.mpr hlow]
    · have hyy : y = emb k true i := emb_true_of_split_symm h
      rw [hyy]
      simp only [glue_emb_true]
      have hRval : highRight k T.1 i = rhoPred k R i := by
        rw [highRight_eq_rhoPred T.2.1, T.2.2]
      by_cases hRi : rhoPred k R i = true
      · rw [if_pos hRi]
        have hhigh : 2 ^ k ≤ (T.1 (emb k true i)).val := by
          have hdec : highRight k T.1 i = true := by rw [hRval]; exact hRi
          simpa [highRight, highAt] using hdec
        change liftVal k (clip k (T.1 (emb k true i))) = T.1 (emb k true i)
        exact liftVal_clip k _ hhigh
      · rw [if_neg hRi]
        have hlow : (T.1 (emb k true i)).val < 2 ^ k := by
          have hdec : highRight k T.1 i = false := by
            rw [hRval]
            cases hb : rhoPred k R i <;> simp_all
          have hnot : ¬ 2 ^ k ≤ (T.1 (emb k true i)).val := by
            simpa [highRight, highAt] using hdec
          omega
        apply Fin.ext
        change (lowPart k (T.1 (emb k true i))).val = (T.1 (emb k true i)).val
        rw [lowPart_val]
        simp [Nat.not_le.mpr hlow]
  right_inv := fun P => by
    rcases P with ⟨⟨⟨VL, hVLv, hVLt⟩, ⟨WL, hWLv, hWLz⟩⟩,
      ⟨⟨VR, hVRv, hVRt⟩, ⟨WR, hWRv, hWRz⟩⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        exact lowSlice_glue_false k R VL WL VR WR hVLt
      · apply Subtype.ext
        exact slice_glue_false k R VL WL VR WR hWLz
    · apply Prod.ext
      · apply Subtype.ext
        exact lowSlice_glue_true k R VL WL VR WR hVRt
      · apply Subtype.ext
        exact slice_glue_true k R VL WL VR WR hWRz

theorem a_succ_eq_sum_fiber (k : ℕ) :
    a (k + 1) =
      ∑ R : Fin (2 ^ k) → Bool, Fintype.card (FiberType k R) := by
  unfold a
  rw [← Fintype.card_sigma]
  apply Fintype.card_congr
  let e : {T : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) // Valid (k + 1) T} ≃
      Sigma (fun R : Fin (2 ^ k) → Bool => FiberType k R) :=
    { toFun := fun T => ⟨highLeft k T.1, ⟨T.1, T.2, rfl⟩⟩
      invFun := fun P => ⟨P.2.1, P.2.2.1⟩
      left_inv := fun T => rfl
      right_inv := fun P => by
        rcases P with ⟨R, T, hT, hR⟩
        dsimp only
        subst R
        rfl }
  exact e

theorem complPred_pairPred (k : ℕ) (R0 R1 : Fin (2 ^ k) → Bool) :
    complPred (k + 1) (pairPred k R0 R1) =
      pairPred k (complPred k R0) (complPred k R1) := by
  funext y
  rcases h : (splitEquiv k).symm y with i | i <;> simp [complPred, pairPred, h]

theorem card_fiber (k : ℕ) (R : Fin (2 ^ k) → Bool) :
    Fintype.card (FiberType k R) =
      (E k R * E k (complPred k R)) ^ 2 := by
  rw [Fintype.card_congr (fiberEquiv k R)]
  simp only [Fintype.card_prod]
  simp only [card_ZT]
  simp only [Z_eq_E]
  change (E k R * E k (complPred k R)) *
      (E k (rhoPred k R) * E k (complPred k (rhoPred k R))) =
        (E k R * E k (complPred k R)) ^ 2
  have hrho : E k (rhoPred k R) = E k R := E_rhoPred k R
  have hrhoc : E k (complPred k (rhoPred k R)) =
      E k (complPred k R) := by
    have hfun : complPred k (rhoPred k R) =
        rhoPred k (complPred k R) := by
      funext i
      simp [complPred, rhoPred]
    rw [hfun, E_rhoPred]
  rw [hrho, hrhoc]
  ring

theorem a_middle (k : ℕ) :
    a (k + 1) =
      ∑ R : Fin (2 ^ k) → Bool,
        (E k R * E k (complPred k R)) ^ 2 := by
  rw [a_succ_eq_sum_fiber]
  apply Finset.sum_congr rfl
  intro R _
  exact card_fiber k R

/-! ## Summing the boundary recursion -/

def predPairEquiv (k : ℕ) :
    ((Fin (2 ^ k) → Bool) × (Fin (2 ^ k) → Bool)) ≃
      (Fin (2 ^ (k + 1)) → Bool) where
  toFun p := pairPred k p.1 p.2
  invFun R := (fun i => R (emb k false i), fun i => R (emb k true i))
  left_inv p := by
    rcases p with ⟨R0, R1⟩
    apply Prod.ext <;> funext i <;> simp
  right_inv R := by
    funext y
    rcases h : (splitEquiv k).symm y with i | i
    · have hyy : y = emb k false i := emb_false_of_split_symm h
      rw [hyy]
      simp [pairPred]
    · have hyy : y = emb k true i := emb_true_of_split_symm h
      rw [hyy]
      simp [pairPred]

theorem sum_eq_add_two_sub {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℕ) (p0 p1 : α) (hp : p0 ≠ p1)
    (h_eq : ∀ x, x ≠ p0 → x ≠ p1 → f x = g x)
    (h0 : g p0 ≤ f p0) (h1 : g p1 ≤ f p1) :
    ∑ x, f x = ∑ x, g x + (f p0 - g p0) + (f p1 - g p1) := by
  let d0 := f p0 - g p0
  let d1 := f p1 - g p1
  have hpoint : ∀ x, f x =
      g x + (if x = p0 then d0 else 0) + (if x = p1 then d1 else 0) := by
    intro x
    by_cases hx0 : x = p0
    · subst x
      simp [d0, d1, hp, Nat.add_sub_of_le h0]
    · by_cases hx1 : x = p1
      · subst x
        have hp' : p1 ≠ p0 := Ne.symm hp
        simp [d0, d1, hp', Nat.add_sub_of_le h1]
      · have hfg := h_eq x hx0 hx1
        simp [hx0, hx1, hfg]
  calc
    ∑ x, f x = ∑ x, (g x + (if x = p0 then d0 else 0) +
        (if x = p1 then d1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact hpoint x
    _ = ∑ x, g x + ∑ x, (if x = p0 then d0 else 0) +
        ∑ x, (if x = p1 then d1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ x, g x + d0 + d1 := by
      simp [Finset.sum_ite_eq', Finset.sum_ite_eq, hp]

theorem exists_true_of_ne_false {α : Type*} [Fintype α] (R : α → Bool)
    (h : R ≠ fun _ => false) : ∃ i, R i = true := by
  by_contra hno
  apply h
  funext i
  cases hb : R i <;> simp_all

theorem exists_compl_true_of_ne_true {α : Type*} [Fintype α] (R : α → Bool)
    (h : R ≠ fun _ => true) : ∃ i, (!R i) = true := by
  by_contra hno
  apply h
  funext i
  cases hb : R i <;> simp_all

theorem a_recurrence (j : ℕ) :
    a (j + 2) = 3 * a (j + 1) ^ 2 - 2 * a j ^ 4 := by
  let X := Fin (2 ^ j) → Bool
  let z : X := fun _ => false
  let o : X := fun _ => true
  let g : X → ℕ := fun S => (E j S * E j (complPred j S)) ^ 2
  let F : (Fin (2 ^ (j + 1)) → Bool) → ℕ := fun R =>
    (E (j + 1) R * E (j + 1) (complPred (j + 1) R)) ^ 2
  let h : X × X → ℕ := fun p => F (pairPred j p.1 p.2)
  let b : X × X → ℕ := fun p => g p.1 * g p.2
  let p00 : X × X := (z, z)
  let p11 : X × X := (o, o)
  have hsum_split : ∑ R : Fin (2 ^ (j + 1)) → Bool, F R =
      ∑ p : X × X, h p := by
    have h1 := (Fintype.sum_equiv (predPairEquiv j)
      (fun p : X × X => F ((predPairEquiv j) p)) F (fun _ => rfl)).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro p _
    rfl
  have hz : complPred j z = o := by
    funext i
    simp [complPred, z, o]
  have hc_o : complPred j o = z := by
    funext i
    simp [complPred, z, o]
  have hgz : g z = a j ^ 2 := by
    simp only [g]
    rw [E_false, hz, E_true]
    ring
  have hgo : g o = a j ^ 2 := by
    simp only [g]
    rw [hc_o, E_false, E_true]
    ring
  have hterm_le : a j ^ 2 ≤ a (j + 1) := by
    rw [a_middle j]
    have hs : g z ≤ ∑ S : X, g S :=
      Finset.single_le_sum (fun S _ => Nat.zero_le (g S)) (Finset.mem_univ z)
    rwa [hgz] at hs
  have hbound : a j ^ 4 ≤ a (j + 1) ^ 2 := by
    have hp := Nat.pow_le_pow_left hterm_le 2
    calc
      a j ^ 4 = (a j ^ 2) ^ 2 := by ring
      _ ≤ a (j + 1) ^ 2 := hp
  have hbase : ∑ p : X × X, b p = a (j + 1) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [b]
    rw [← Finset.sum_mul_sum]
    have hm := a_middle j
    change (∑ S : X, g S) * (∑ S : X, g S) = a (j + 1) ^ 2
    rw [← hm]
    ring
  have hpoint : ∀ p : X × X, p ≠ p00 → p ≠ p11 → h p = b p := by
    rintro ⟨R0, R1⟩ hp0 hp1
    have hneR0 : R0 ≠ z ∨ R1 ≠ z := by
      by_contra hcon
      push_neg at hcon
      apply hp0
      rcases hcon with ⟨h0, h1⟩
      simp [p00, h0, h1]
    have hneR0' : R0 ≠ z → ∃ i, R0 i = true := exists_true_of_ne_false R0
    have hneR1' : R1 ≠ z → ∃ i, R1 i = true := exists_true_of_ne_false R1
    have hneR : (∃ i, R0 i = true) ∨ (∃ i, R1 i = true) := by
      rcases hneR0 with h0 | h1
      · exact Or.inl (hneR0' h0)
      · exact Or.inr (hneR1' h1)
    have hneC0 : R0 ≠ o ∨ R1 ≠ o := by
      by_contra hcon
      push_neg at hcon
      apply hp1
      rcases hcon with ⟨h0, h1⟩
      simp [p11, h0, h1]
    have hneC0' : R0 ≠ o → ∃ i, (!R0 i) = true :=
      exists_compl_true_of_ne_true R0
    have hneC1' : R1 ≠ o → ∃ i, (!R1 i) = true :=
      exists_compl_true_of_ne_true R1
    have hneC : (∃ i, complPred j R0 i = true) ∨
        (∃ i, complPred j R1 i = true) := by
      rcases hneC0 with h0 | h1
      · exact Or.inl (hneC0' h0)
      · exact Or.inr (hneC1' h1)
    have hE1 := E_pair_nonempty j R0 R1 hneR
    have hE2 := E_pair_nonempty j (complPred j R0) (complPred j R1) hneC
    have hcomp := complPred_pairPred j R0 R1
    simp only [h, F, b, g]
    rw [hE1, hcomp, hE2]
    ring
  have hpne : p00 ≠ p11 := by
    intro heq
    have h0 : z = o := by
      have := congrArg (fun p : X × X => p.1) heq
      simpa [p00, p11] using this
    have hv := congrFun h0 (⟨0, Nat.pow_pos (a := 2) (n := j) (by norm_num)⟩ : Fin (2 ^ j))
    simp [z, o] at hv
  have hf00 : h p00 = a (j + 1) ^ 2 := by
    simp only [h, F, p00]
    have hpred : pairPred j z z = fun _ => false := by
      funext y
      rcases hh : (splitEquiv j).symm y with i | i <;> simp [pairPred, z, hh]
    have hcomp : complPred (j + 1) (fun _ => false) = fun _ => true := by
      funext y
      simp [complPred]
    rw [hpred, hcomp, E_false, E_true]
    ring
  have hb00 : b p00 = a j ^ 4 := by
    simp only [b, p00, hgz]
    ring
  have hf11 : h p11 = a (j + 1) ^ 2 := by
    simp only [h, F, p11]
    have hpred : pairPred j o o = fun _ => true := by
      funext y
      rcases hh : (splitEquiv j).symm y with i | i <;> simp [pairPred, o, hh]
    have hcomp : complPred (j + 1) (fun _ => true) = fun _ => false := by
      funext y
      simp [complPred]
    rw [hpred, hcomp, E_false, E_true]
    ring
  have hb11 : b p11 = a j ^ 4 := by
    simp only [b, p11, hgo]
    ring
  have hsum := sum_eq_add_two_sub h b p00 p11 hpne hpoint
    (by rw [hf00, hb00]; exact hbound)
    (by rw [hf11, hb11]; exact hbound)
  rw [a_middle (j + 1)]
  change ∑ R : Fin (2 ^ (j + 1)) → Bool, F R = _
  rw [hsum_split]
  rw [hsum, hbase, hf00, hb00, hf11, hb11]
  omega

/-! ## Base cases and the final count -/

theorem valid_zero : ∀ T : Fin (2 ^ 0) → Fin (2 ^ 0), Valid 0 T := by
  intro T x t ht
  have ht0 : t.val = 0 := by
    have := t.isLt
    omega
  omega

theorem a_zero : a 0 = 1 := by
  unfold a
  let e : {T : Fin (2 ^ 0) → Fin (2 ^ 0) // Valid 0 T} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => zeroH 0, valid_zero _⟩
      left_inv := fun T => by
        apply Subtype.ext
        funext x
        apply Fin.ext
        have hx := (T.1 x).isLt
        simp [zeroH]
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e]
  simp

theorem valid_one_eq (T : Fin 2 → Fin 2) (hT : Valid 1 T) : T 0 = T 1 := by
  have hsym := (Valid.symm hT (x := (0 : Fin 2)) (t := top 1) (by decide)).symm
  have hdm : dMask (top 1) = (1 : Fin 2) := by decide
  have h01 : (0 : Fin 2) ^^^ (1 : Fin 2) = (1 : Fin 2) := by decide
  rw [hdm, h01, top_val] at hsym
  norm_num at hsym
  have hiff : 1 ≤ (T 0).val ↔ 1 ≤ (T 1).val := by
    exact hsym
  have h0 := (T 0).isLt
  have h1 := (T 1).isLt
  apply Fin.ext
  have hv0 : (T 0).val = 0 ∨ (T 0).val = 1 := by omega
  have hv1 : (T 1).val = 0 ∨ (T 1).val = 1 := by omega
  rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> simp_all

theorem a_one : a 1 = 2 := by
  unfold a
  let e : {T : Fin 2 → Fin 2 // Valid 1 T} ≃ Bool :=
    { toFun := fun T => decide (T.1 0 = top 1)
      invFun := fun b =>
        if b then
          ⟨fun _ => top 1, valid_topVec 1⟩
        else
          ⟨fun _ => zeroH 1, by
            intro x t ht h
            rw [zeroH_val] at h
            omega⟩
      left_inv := fun T => by
        apply Subtype.ext
        funext x
        have hsame := valid_one_eq T.1 T.2
        have hcases : T.1 0 = top 1 ∨ T.1 0 = zeroH 1 := by
          have hlt := (T.1 0).isLt
          have hv : (T.1 0).val = 0 ∨ (T.1 0).val = 1 := by omega
          rcases hv with h | h
          · right
            apply Fin.ext
            simpa [zeroH] using h
          · left
            apply Fin.ext
            simpa [top] using h
        rcases hcases with h | h
        · have hdec : decide (T.1 0 = top 1) = true := by simp [h]
          simp only [hdec, if_true]
          fin_cases x
          · exact h.symm
          · exact h.symm.trans hsame
        · have hdec : decide (T.1 0 = top 1) = false := by
            have hne : T.1 0 ≠ top 1 := by
              rw [h]
              intro hh
              have hv := congrArg Fin.val hh
              simp [zeroH, top] at hv
            simp [hne]
          simp only [hdec, Bool.false_eq_true, if_false]
          fin_cases x
          · exact h.symm
          · exact h.symm.trans hsame
      right_inv := fun b => by
        cases b <;> simp [top, zeroH] }
  exact (Fintype.card_congr e).trans (by simp)

theorem a_eq_A (k : ℕ) : a k = A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · rw [a_zero, A_zero]
      · rw [a_one, A_one]
      · rw [a_recurrence k, ih (k + 1) (by omega), ih k (by omega), A_succ_succ]

/-- The counting identity: the number of valid dyadic height vectors on
`Fin (2^k)` is the Irving–Leather sequence `A k`. -/
theorem card_validT_eq_A (k : ℕ) :
    Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} = A k :=
  a_eq_A k

end

end GbWork.IrvingLeatherCount

#print axioms GbWork.IrvingLeatherCount.card_validT_eq_A
#print axioms GbWork.IrvingLeatherCount.a_middle
#print axioms GbWork.IrvingLeatherCount.a_recurrence

-- ===== Stability and injection side (from IrvingLeather.lean) =====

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


/-- The two copies of the Irving–Leather sequence agree. -/
theorem A_eq_countA (k : ℕ) : A k = GbWork.IrvingLeatherCount.A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · rfl
      · rw [A_succ_succ, GbWork.IrvingLeatherCount.A_succ_succ,
          ih (k + 1) (by omega), ih k (by omega)]

/-- The two copies of the dyadic validity predicate agree. -/
theorem valid_iff_countValid (k : ℕ) (T : Fin (2 ^ k) → Fin (2 ^ k)) :
    Valid k T ↔ GbWork.IrvingLeatherCount.Valid k T := by
  unfold Valid GbWork.IrvingLeatherCount.Valid
  unfold dMask GbWork.IrvingLeatherCount.dMask
  unfold predFin GbWork.IrvingLeatherCount.predFin
  rfl

/-- Cardinality bridge from the self-contained counting file to this namespace. -/
theorem card_validT_eq_A_bridge (k : ℕ) :
    Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} = A k := by
  have hcard := GbWork.IrvingLeatherCount.card_validT_eq_A k
  let e : {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} ≃
      {T : Fin (2 ^ k) → Fin (2 ^ k) // GbWork.IrvingLeatherCount.Valid k T} :=
    Equiv.subtypeEquivRight (fun T => valid_iff_countValid k T)
  have hc : Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) // Valid k T} =
      Fintype.card {T : Fin (2 ^ k) → Fin (2 ^ k) //
        GbWork.IrvingLeatherCount.Valid k T} :=
    Fintype.card_congr e
  rw [hc, hcard, A_eq_countA k]

/-- Unconditional Irving–Leather lower bound: the count of valid height vectors
realizes `A k`, so `A k ≤ M (2^k)` for every `k`. -/
theorem lower_bound (k : ℕ) : A k ≤ M (2 ^ k) :=
  lower_bound_of_card k (card_validT_eq_A_bridge k)

end GbWork.IrvingLeather

#print axioms GbWork.IrvingLeather.finalPerm_isStable
#print axioms GbWork.IrvingLeather.validFinalPerm_injective
#print axioms GbWork.IrvingLeather.lower_bound_of_card


namespace GbWork.IrvingLeatherFinal

/-- Final-file entry point for the unconditional Irving–Leather lower bound. -/
theorem irving_leather_lower_bound (k : ℕ) :
    GbWork.IrvingLeather.A k ≤ GbWork.IrvingLeather.M (2 ^ k) :=
  GbWork.IrvingLeather.lower_bound k

end GbWork.IrvingLeatherFinal

#print axioms GbWork.IrvingLeather.lower_bound
#print axioms GbWork.IrvingLeatherFinal.irving_leather_lower_bound
