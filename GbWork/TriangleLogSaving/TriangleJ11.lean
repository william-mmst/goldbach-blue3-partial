import Mathlib

/-!
# TriangleLogSaving J11: mask coset structure at a singular transition

Work over `F₂ = ZMod 2` with `V = Fin m → F₂`, `one` the all-ones vector.
Let `col : Fin m → V` be the `m` ordinary columns (first `m` prime columns),
and let

`colMap col : (Fin m → F₂) →ₗ[F₂] V,  a ↦ ∑ j, a j • col j`.

A mask is a coefficient vector `a : Fin m → F₂`; its weight is the number of
selected columns.  The XOR of the selected columns is `colMap col a`.

The J10/J11 singular-transition theorem supplies
`finrank (range (colMap col)) = m - 1` and `one ∉ range (colMap col)`.

Under these two hypotheses this file proves:

* for every row `q`, exactly one of `e_q` and `one + e_q` lies in the column
  space `C = range (colMap col)`, so masks isolating `q` are exactly the
  solutions of `colMap col a = t_q` for that unique target `t_q ∈ C`;
* the kernel of `colMap col` has `finrank = 1`, hence has exactly two
  elements `0` and a unique nonzero relation `w`;
* every nonempty solution fibre `{a | colMap col a = t}` (`t ∈ C`) has
  exactly two elements `a` and `a + w`;
* consequently the shortest isolating-mask length for `t` is
  `min (weight a) (weight (a + w))`.

The stochastic statement about the maximum `B` over all `q` in the actual
prime matrices is not proved here; it is analysed in `notes_triangle_j0711.md`.
-/

namespace TriangleJ11

open Submodule Module

abbrev F₂ := ZMod 2
abbrev V (m : ℕ) := Fin m → F₂

/-- All-ones row vector. -/
def one (m : ℕ) : V m := fun _ => 1

/-- Coordinate vector at `q`. -/
def e {m : ℕ} (q : Fin m) : V m := fun i => if i = q then 1 else 0

/-- The linear map from column masks to XOR sums of columns. -/
noncomputable def colMap {m : ℕ} (col : Fin m → V m) :
    (Fin m → F₂) →ₗ[F₂] V m where
  toFun a := ∑ j : Fin m, a j • col j
  map_add' a b := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [Finset.smul_sum, smul_smul]

/-- Column space (range of the mask map). -/
noncomputable def C {m : ℕ} (col : Fin m → V m) : Submodule F₂ (V m) :=
  LinearMap.range (colMap col)

/-- Hamming weight of a mask. -/
def weight {m : ℕ} (a : Fin m → F₂) : ℕ :=
  (Finset.univ.filter fun j : Fin m => a j ≠ 0).card

lemma zmod2_eq_zero_or_one (a : F₂) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma f2_add_self (a : F₂) : a + a = 0 := by
  fin_cases a <;> decide

lemma vec_add_self_eq_zero {m : ℕ} (v : V m) : v + v = 0 := by
  ext i
  exact f2_add_self (v i)

lemma one_ne_zero {m : ℕ} (hm : 0 < m) : one m ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hm⟩
  simp [one] at h0

lemma finrank_V (m : ℕ) : finrank F₂ (V m) = m := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp

/-- A codimension-one subspace not containing `one` together with `one` spans
the whole space. -/
lemma finrank_sup_one {m : ℕ} {D : Submodule F₂ (V m)}
    (hm : 1 ≤ m) (hD : finrank F₂ D = m - 1) (hone : one m ∉ D) :
    finrank F₂ ↥(D ⊔ Submodule.span F₂ ({one m} : Set (V m))) = m := by
  have h0 : 0 < m := by omega
  have hne : one m ≠ 0 := one_ne_zero h0
  have hinf : D ⊓ Submodule.span F₂ ({one m} : Set (V m)) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyD : y ∈ D := (Submodule.mem_inf.mp hy).1
    have hyU : y ∈ Submodule.span F₂ ({one m} : Set (V m)) := (Submodule.mem_inf.mp hy).2
    rw [Submodule.mem_span_singleton] at hyU
    obtain ⟨a, rfl⟩ := hyU
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · exfalso
      exact hone (by simpa using hyD)
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq D
    (Submodule.span F₂ ({one m} : Set (V m)))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne, hD] at hfr
  omega

lemma sup_one_eq_top {m : ℕ} {D : Submodule F₂ (V m)}
    (hm : 1 ≤ m) (hD : finrank F₂ D = m - 1) (hone : one m ∉ D) :
    D ⊔ Submodule.span F₂ ({one m} : Set (V m)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_sup_one hm hD hone, finrank_V]

/-- Every vector lies in `D` or differs from `one` by an element of `D`. -/
lemma mem_or_one_add_mem {m : ℕ} {D : Submodule F₂ (V m)}
    (hm : 1 ≤ m) (hD : finrank F₂ D = m - 1) (hone : one m ∉ D) (v : V m) :
    v ∈ D ∨ one m + v ∈ D := by
  have htop := sup_one_eq_top hm hD hone
  have hv : v ∈ D ⊔ Submodule.span F₂ ({one m} : Set (V m)) := by
    rw [htop]; trivial
  obtain ⟨d, hd, z, hz, hdz⟩ := Submodule.mem_sup.mp hv
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨a, rfl⟩ := hz
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · left
    have hv_eq : v = d := by simpa using hdz.symm
    simpa [hv_eq] using hd
  · right
    have hv_eq : v = d + one m := by simpa using hdz.symm
    -- one + (d + one) = d in characteristic two
    have heq : one m + (d + one m) = d := by
      calc one m + (d + one m) = d + (one m + one m) := by abel
        _ = d + 0 := by rw [vec_add_self_eq_zero]
        _ = d := add_zero d
    rw [hv_eq]
    simpa [heq] using hd

/-- Uniqueness of the isolating target: exactly one of `e_q`, `one + e_q`
lies in a hyperplane `D` not containing `one`. -/
lemma exactly_one_target {m : ℕ} {D : Submodule F₂ (V m)}
    (hm : 1 ≤ m) (hD : finrank F₂ D = m - 1) (hone : one m ∉ D) (q : Fin m) :
    (e q ∈ D ∧ one m + e q ∉ D) ∨ (e q ∉ D ∧ one m + e q ∈ D) := by
  by_cases he : e q ∈ D
  · left
    refine ⟨he, ?_⟩
    intro ho
    apply hone
    have hsum : e q + (one m + e q) = one m := by
      calc e q + (one m + e q) = one m + (e q + e q) := by abel
        _ = one m + 0 := by rw [vec_add_self_eq_zero]
        _ = one m := add_zero _
    rw [← hsum]
    exact D.add_mem he ho
  · right
    refine ⟨he, ?_⟩
    exact (mem_or_one_add_mem hm hD hone (e q)).resolve_left he

/-- Kernel of the mask map has dimension one under the singular transition
rank hypotheses. -/
theorem finrank_ker_colMap {m : ℕ} (hm : 1 ≤ m) (col : Fin m → V m)
    (hC : finrank F₂ (C col) = m - 1) :
    finrank F₂ (LinearMap.ker (colMap col)) = 1 := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (colMap col)
  have hdom : finrank F₂ (Fin m → F₂) = m := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  change finrank F₂ (LinearMap.range (colMap col)) = m - 1 at hC
  rw [hC, hdom] at hnull
  omega

/-- The fibre of the mask map over a point of its range has exactly two
elements. -/
theorem card_fibre_eq_two {m : ℕ} (hm : 1 ≤ m) (col : Fin m → V m)
    (hC : finrank F₂ (C col) = m - 1) {t : V m} (ht : t ∈ C col) :
    Nat.card {a : Fin m → F₂ // colMap col a = t} = 2 := by
  have hker := finrank_ker_colMap hm col hC
  obtain ⟨a0, ha0⟩ := ht
  -- translate the fibre to the kernel
  have e : {a : Fin m → F₂ // colMap col a = t} ≃ LinearMap.ker (colMap col) :=
  { toFun := fun a => ⟨a.1 - a0, by
      have h : colMap col (a.1 - a0) = colMap col a.1 - colMap col a0 :=
        (colMap col).map_sub a.1 a0
      rw [LinearMap.mem_ker]
      rw [h, a.2, ← ha0, sub_self]
      ⟩
    invFun := fun k => ⟨a0 + k.1, by
      have h : colMap col (a0 + k.1) = colMap col a0 + colMap col k.1 :=
        (colMap col).map_add a0 k.1
      rw [h, k.2, add_zero, ha0]
      ⟩
    left_inv := by
      intro a
      apply Subtype.ext
      simp
    right_inv := by
      intro k
      apply Subtype.ext
      simp }
  rw [Nat.card_congr e]
  have hcard : Nat.card (LinearMap.ker (colMap col)) = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F₂) (V := LinearMap.ker (colMap col)), hker]
    norm_num
  exact hcard

/-- Any nonzero kernel element spans the full kernel. -/
lemma ker_eq_span_of_ne_zero {m : ℕ} (hm : 1 ≤ m) (col : Fin m → V m)
    (hC : finrank F₂ (C col) = m - 1) {w : Fin m → F₂}
    (hw : w ∈ LinearMap.ker (colMap col)) (hw0 : w ≠ 0) :
    LinearMap.ker (colMap col) = Submodule.span F₂ ({w} : Set (Fin m → F₂)) := by
  have hker := finrank_ker_colMap hm col hC
  exact eq_span_singleton_of_mem_of_finrank_eq_one hker hw hw0

/-- Two masks have the same XOR sum iff they differ by the unique nonzero
kernel relation `w`. -/
theorem eq_or_add_w_of_map_eq {m : ℕ} (hm : 1 ≤ m) (col : Fin m → V m)
    (hC : finrank F₂ (C col) = m - 1) {w : Fin m → F₂}
    (hw : w ∈ LinearMap.ker (colMap col)) (hw0 : w ≠ 0)
    {a b : Fin m → F₂} (hab : colMap col a = colMap col b) :
    b = a ∨ b = a + w := by
  have hsub : a - b ∈ LinearMap.ker (colMap col) := by
    rw [LinearMap.mem_ker]
    have h : colMap col (a - b) = colMap col a - colMap col b :=
      (colMap col).map_sub a b
    rw [h, hab, sub_self]
  have hspan := ker_eq_span_of_ne_zero hm col hC hw hw0
  have hmem : a - b ∈ Submodule.span F₂ ({w} : Set (Fin m → F₂)) := by
    rw [← hspan]; exact hsub
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · left
    simp at hc
    exact (sub_eq_zero.mp hc.symm).symm
  · right
    simp at hc
    -- a - b = w  ⇒  b = a + w  (characteristic two)
    have hw2 : w + w = 0 := vec_add_self_eq_zero w
    calc b = a - (a - b) := by abel
      _ = a - w := by rw [hc]
      _ = a + w := by
        rw [sub_eq_add_neg]
        -- -w = w in characteristic two
        have : -w = w := by
          calc -w = -w + 0 := (add_zero _).symm
            _ = -w + (w + w) := by rw [hw2]
            _ = w := by abel
        rw [this]

/-- The set of mask lengths mapping to `t` has minimum attained by exactly
`min (weight a0) (weight (a0 + w))`, where `a0` is any one solution and `w`
is the nonzero kernel relation. -/
theorem isLeast_weight_fibre {m : ℕ} (hm : 1 ≤ m) (col : Fin m → V m)
    (hC : finrank F₂ (C col) = m - 1) {w : Fin m → F₂}
    (hw : w ∈ LinearMap.ker (colMap col)) (hw0 : w ≠ 0)
    {t : V m} {a0 : Fin m → F₂} (ha0 : colMap col a0 = t) :
    IsLeast {s : ℕ | ∃ a : Fin m → F₂, colMap col a = t ∧ weight a = s}
      (min (weight a0) (weight (a0 + w))) := by
  constructor
  · rcases le_total (weight a0) (weight (a0 + w)) with hle | hle
    · rw [min_eq_left hle]
      exact ⟨a0, ha0, rfl⟩
    · rw [min_eq_right hle]
      refine ⟨a0 + w, ?_, rfl⟩
      rw [(colMap col).map_add, LinearMap.mem_ker.mp hw, add_zero, ha0]
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := hs
    have hpair := eq_or_add_w_of_map_eq hm col hC hw hw0 (hab := ha0.trans ha.symm)
    rcases hpair with h | h
    · rw [h]
      exact min_le_left _ _
    · rw [h]
      exact min_le_right _ _

end TriangleJ11
