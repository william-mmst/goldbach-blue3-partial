import Mathlib

/-!
# Partial results for the `oddtwin` cusp tasks

Target tasks (desk `twin-primes`, both open at the time of writing):

* `L-twin-primes-oddtwin-cusp-finite-hermite` (313 points)
* `L-twin-primes-oddtwin-cusp-infinity-shell` (313 points)

The general statements require Drinfeld's Ramanujan bound / Hecke-operator
spectral theory.  This file proves the elementary boundary cases which are
completely self-contained:

* `N_W0_right_eq`: right multiplication of the two endpoints by the constant
  matrix `W0 c = !![0,-c;1,0]` (`c ≠ 0`) leaves the overlap number `N Q A B`
  unchanged.
* `N_diag_left_eq`: left multiplication of the two endpoints by
  `diag(1, c)` (`c ≠ 0`) leaves `N Q A B` unchanged.
* `cusp_infinity_shell_k0`: the full conclusion of
  `oddtwin-cusp-infinity-shell` in the boundary case `k = 0` (with `C = 1`).
* `cusp_finite_hermite_deg_zero`: the full conclusion of
  `oddtwin-cusp-finite-hermite` for `H` of degree zero (with `C = 1`).

No `sorry`, no `admit`, no new axioms.
-/

open Polynomial Matrix
open scoped Matrix

set_option maxHeartbeats 3000000

namespace OddtwinAux

attribute [local instance] Classical.propDecidable
noncomputable section

/-! ## Basic rational-function degree lemmas -/

section RatLe

variable {F : Type} [Field F]

/-- `x` vanishes at infinity (or is zero). -/
def Om (x : RatFunc F) : Prop := x = 0 ∨ RatFunc.intDegree x < 0

lemma om_zero : Om (0 : RatFunc F) := Or.inl rfl

lemma om_neg {x : RatFunc F} (hx : Om x) : Om (-x) := by
  rcases hx with rfl | hx
  · simp [Om]
  · exact Or.inr (by simpa using hx)

lemma om_add {x y : RatFunc F} (hx : Om x) (hy : Om y) : Om (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa only [add_zero] using (show Om x from Or.inr hx)
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · refine Or.inr ?_
    have h := RatFunc.intDegree_add_le (x := x) (y := y) hxy
    exact lt_of_le_of_lt h (max_lt hx hy)

lemma om_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc F)
    (hf : ∀ i ∈ s, Om (f i)) : Om (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Om]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact om_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma om_finset_sum {ι : Type*} [Fintype ι] (f : ι → RatFunc F)
    (hf : ∀ i, Om (f i)) : Om (∑ i, f i) := by
  simpa using om_sum (Finset.univ : Finset ι) f (fun i _ => hf i)

lemma intDegree_C' (a : F) : RatFunc.intDegree (RatFunc.C a) = 0 := by
  have h : RatFunc.C a = algebraMap (Polynomial F) (RatFunc F) (Polynomial.C a) := by
    rfl
  rw [h, RatFunc.intDegree_polynomial, Polynomial.natDegree_C]
  simp

lemma om_C_mul (a : F) {x : RatFunc F} (hx : Om x) : Om (RatFunc.C a * x) := by
  rcases hx with rfl | hx
  · simp [Om]
  by_cases ha : a = 0
  · simp [ha, Om]
  · have hCa : RatFunc.C a ≠ 0 := by
      intro h
      apply ha
      apply RatFunc.C_injective
      simpa using h
    have hx0 : x ≠ 0 := by
      intro h; rw [h] at hx; simp at hx
    refine Or.inr ?_
    rw [RatFunc.intDegree_mul hCa hx0, intDegree_C', zero_add]
    exact hx

lemma om_mul_C (a : F) {x : RatFunc F} (hx : Om x) : Om (x * RatFunc.C a) := by
  rw [mul_comm]
  exact om_C_mul a hx

end RatLe

/-! ## Matrix-level conjugation by constant matrices -/

section MatConst

variable {F : Type} [Field F]

abbrev Mat := Matrix (Fin 2) (Fin 2) (RatFunc F)

/-- A matrix whose entries are constants in `F`. -/
def IsConstMat (M : Mat (F := F)) : Prop :=
  ∀ i j : Fin 2, ∃ a : F, M i j = RatFunc.C a

lemma om_const_mat_mul {P X : Mat (F := F)} (hP : IsConstMat P)
    (hX : ∀ i j, Om (X i j)) : ∀ i j, Om ((P * X) i j) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply om_add
  · obtain ⟨a, ha⟩ := hP i 0
    rw [ha]; exact om_C_mul a (hX 0 j)
  · obtain ⟨a, ha⟩ := hP i 1
    rw [ha]; exact om_C_mul a (hX 1 j)

lemma om_const_mat_mul_right {X P : Mat (F := F)} (hX : ∀ i j, Om (X i j))
    (hP : IsConstMat P) : ∀ i j, Om ((X * P) i j) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply om_add
  · obtain ⟨a, ha⟩ := hP 0 j
    rw [ha]; exact om_mul_C a (hX i 0)
  · obtain ⟨a, ha⟩ := hP 1 j
    rw [ha]; exact om_mul_C a (hX i 1)

lemma om_const_conj {P Q X : Mat (F := F)} (hP : IsConstMat P) (hQ : IsConstMat Q)
    (hX : ∀ i j, Om (X i j)) : ∀ i j, Om ((P * X * Q) i j) := by
  intro i j
  exact om_const_mat_mul_right (om_const_mat_mul hP hX) hQ i j

lemma isConstMat_neg {M : Mat (F := F)} (hM : IsConstMat M) : IsConstMat (-M) := by
  intro i j
  obtain ⟨a, ha⟩ := hM i j
  refine ⟨-a, ?_⟩
  simp [Matrix.neg_apply, ha]

lemma isConstMat_one : IsConstMat (1 : Mat (F := F)) := by
  intro i j
  by_cases h : i = j
  · subst h
    refine ⟨1, ?_⟩
    simp
  · refine ⟨0, ?_⟩
    simp [h]

lemma isConstMat_sub {M N : Mat (F := F)} (hM : IsConstMat M) (hN : IsConstMat N) :
    IsConstMat (M - N) := by
  intro i j
  obtain ⟨a, ha⟩ := hM i j
  obtain ⟨b, hb⟩ := hN i j
  refine ⟨a - b, ?_⟩
  simp [Matrix.sub_apply, ha, hb]

/-- Reverse-product rule for the nonsingular matrix inverse. -/
lemma matrix_mul_inv_rev {A W : Mat (F := F)} (hA : IsUnit A.det) (hW : IsUnit W.det) :
    (A * W)⁻¹ = W⁻¹ * A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  calc
    (W⁻¹ * A⁻¹) * (A * W) = W⁻¹ * (A⁻¹ * A) * W := by
      simp only [Matrix.mul_assoc]
    _ = W⁻¹ * W := by rw [Matrix.nonsing_inv_mul A hA]; simp
    _ = 1 := Matrix.nonsing_inv_mul W hW

/-- The constant antidiagonal `!![0,-c;1,0]` (`W 0 c`). -/
def W0 (c : F) : Mat (F := F) := !![0, -RatFunc.C c; 1, 0]

lemma isConstMat_W0 (c : F) : IsConstMat (W0 c) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp [W0]⟩
  · exact ⟨-c, by simp [W0]⟩
  · exact ⟨1, by simp [W0]⟩
  · exact ⟨0, by simp [W0]⟩

lemma det_W0 (c : F) : (W0 c).det = RatFunc.C c := by
  rw [Matrix.det_fin_two]
  simp [W0]

lemma isConstMat_W0_inv {c : F} (hc : c ≠ 0) : IsConstMat (W0 c)⁻¹ := by
  have hinv : (W0 c)⁻¹ = !![0, 1; RatFunc.C (-c⁻¹), 0] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W0, Matrix.mul_apply, Fin.sum_univ_two, hc]
  rw [hinv]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-c⁻¹, by simp⟩
  · exact ⟨0, by simp⟩

lemma N_W0_right_eq {Q : Polynomial F} {c : F} (hc : c ≠ 0) {A B : Mat (F := F)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
        g.det = 1 ∧ Q ∣ g 1 0 ∧
        ∀ i j : Fin 2, Om (((A * W0 c)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * (B * W0 c) - 1) i j)} =
    Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
        g.det = 1 ∧ Q ∣ g 1 0 ∧
        ∀ i j : Fin 2, Om ((A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j)} := by
  classical
  have hWdet : (W0 c).det ≠ 0 := by
    rw [det_W0]
    intro h
    apply hc
    apply RatFunc.C_injective
    simpa using h
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hWu : IsUnit (W0 c).det := isUnit_iff_ne_zero.mpr hWdet
  have hW_invmul : (W0 c)⁻¹ * W0 c = 1 := Matrix.nonsing_inv_mul (W0 c) hWu
  have hpred : ∀ g : Matrix (Fin 2) (Fin 2) (Polynomial F),
      (∀ i j : Fin 2, Om (((A * W0 c)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * (B * W0 c) - 1) i j)) ↔
      (∀ i j : Fin 2, Om ((A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j)) := by
    intro g
    set G : Mat (F := F) := g.map (algebraMap (Polynomial F) (RatFunc F))
    set Y : Mat (F := F) := A⁻¹ * G * B - 1
    have hW_mulinv : (W0 c) * (W0 c)⁻¹ = 1 := Matrix.mul_nonsing_inv (W0 c) hWu
    have hEqR : (W0 c)⁻¹ * Y * W0 c = (A * W0 c)⁻¹ * G * (B * W0 c) - 1 := by
      rw [matrix_mul_inv_rev hAu hWu]
      calc
        (W0 c)⁻¹ * Y * W0 c = (W0 c)⁻¹ * ((A⁻¹ * G * B - 1) * W0 c) := by
          rw [Matrix.mul_assoc]
        _ = (W0 c)⁻¹ * ((A⁻¹ * G * B) * W0 c - 1 * W0 c) := by rw [Matrix.sub_mul]
        _ = (W0 c)⁻¹ * ((A⁻¹ * G * B) * W0 c) - (W0 c)⁻¹ * (1 * W0 c) := by
          rw [Matrix.mul_sub]
        _ = (W0 c)⁻¹ * ((A⁻¹ * G * B) * W0 c) - 1 := by simp [hW_invmul]
        _ = ((W0 c)⁻¹ * A⁻¹) * G * (B * W0 c) - 1 := by noncomm_ring
    have hEq : (A * W0 c)⁻¹ * G * (B * W0 c) - 1 = (W0 c)⁻¹ * Y * W0 c := hEqR.symm
    have hconj₁ : ∀ Z : Mat (F := F), (∀ i j, Om (Z i j)) →
        ∀ i j, Om (((W0 c)⁻¹ * Z * W0 c) i j) :=
      fun Z hZ => om_const_conj (isConstMat_W0_inv hc) (isConstMat_W0 c) hZ
    have hconj₂ : ∀ Z : Mat (F := F), (∀ i j, Om (Z i j)) →
        ∀ i j, Om ((W0 c * Z * (W0 c)⁻¹) i j) :=
      fun Z hZ => om_const_conj (isConstMat_W0 c) (isConstMat_W0_inv hc) hZ
    have hEq2 : W0 c * ((W0 c)⁻¹ * Y * W0 c) * (W0 c)⁻¹ = Y := by
      simp only [Matrix.mul_assoc]
      rw [hW_mulinv, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hW_mulinv, Matrix.one_mul]
    constructor
    · intro hO
      have hO' : ∀ i j, Om (((W0 c)⁻¹ * Y * W0 c) i j) := by
        intro i j
        have := hO i j
        rwa [hEq] at this
      have h1 := hconj₂ ((W0 c)⁻¹ * Y * W0 c) hO'
      intro i j
      have := h1 i j
      rwa [hEq2] at this
    · intro hY
      have h1 := hconj₁ Y hY
      intro i j
      have := h1 i j
      rwa [← hEq] at this
  exact Nat.card_congr ((Equiv.refl _).subtypeEquiv (fun g => by
    constructor
    · rintro ⟨hd, hQ, hO⟩; exact ⟨hd, hQ, (hpred g).mp hO⟩
    · rintro ⟨hd, hQ, hO⟩; exact ⟨hd, hQ, (hpred g).mpr hO⟩))

/-! ### Left multiplication by `diag(1,c)` -/

/-- The constant diagonal matrix `!![1,0;0,c]`. -/
def diag1 (a : F) : Mat (F := F) := !![1, 0; 0, RatFunc.C a]

def diag1Inv (a : F) : Mat (F := F) := !![1, 0; 0, RatFunc.C a⁻¹]

lemma isConstMat_diag1 (a : F) : IsConstMat (diag1 a) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [diag1]⟩
  · exact ⟨0, by simp [diag1]⟩
  · exact ⟨0, by simp [diag1]⟩
  · exact ⟨a, by simp [diag1]⟩

lemma isConstMat_diag1Inv (a : F) : IsConstMat (diag1Inv a) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [diag1Inv]⟩
  · exact ⟨0, by simp [diag1Inv]⟩
  · exact ⟨0, by simp [diag1Inv]⟩
  · exact ⟨a⁻¹, by simp [diag1Inv]⟩

lemma det_diag1 (a : F) : (diag1 a).det = RatFunc.C a := by
  rw [Matrix.det_fin_two]
  simp [diag1]

lemma inv_diag1 {a : F} (ha : a ≠ 0) : (diag1 a)⁻¹ = diag1Inv a := by
  have hCa : RatFunc.C a ≠ 0 := by
    intro h
    apply ha
    apply RatFunc.C_injective
    simpa using h
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag1, diag1Inv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hCa,
      mul_inv_cancel₀ hCa]

lemma diag1_mul (a : F) : diag1 a = (1 : Mat (F := F)) * diag1 a := by simp

/-- The conjugation `g ↦ diag(1,a⁻¹) g diag(1,a)` on polynomial matrices. -/
def Tmat (a : F) (g : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    Matrix (Fin 2) (Fin 2) (Polynomial F) :=
  !![g 0 0, Polynomial.C a * g 0 1;
     Polynomial.C a⁻¹ * g 1 0, g 1 1]

lemma Tmat_inv_Tmat {a : F} (ha : a ≠ 0) (g : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    Tmat a⁻¹ (Tmat a g) = g := by
  have h1 : Polynomial.C a⁻¹ * Polynomial.C a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Tmat]
  all_goals
    first
      | rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      | rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

lemma Tmat_Tmat_inv {a : F} (ha : a ≠ 0) (g : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    Tmat a (Tmat a⁻¹ g) = g := by
  have h2 : Polynomial.C a * Polynomial.C a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Tmat]
  all_goals
    first
      | rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      | rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

lemma Tmat_det {a : F} (ha : a ≠ 0) (g : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    (Tmat a g).det = g.det := by
  have hCA : Polynomial.C a * Polynomial.C a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc
    (Tmat a g).det = g 0 0 * g 1 1 - (Polynomial.C a * g 0 1) * (Polynomial.C a⁻¹ * g 1 0) := by
      simp [Tmat, Matrix.det_fin_two]
    _ = g 0 0 * g 1 1 - (Polynomial.C a * Polynomial.C a⁻¹) * (g 0 1 * g 1 0) := by ring
    _ = g.det := by rw [hCA, one_mul, Matrix.det_fin_two]

lemma Tmat_entry10 (a : F) (g : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    (Tmat a g) 1 0 = Polynomial.C a⁻¹ * g 1 0 := by
  simp [Tmat]

lemma map_Tmat {a : F} (ha : a ≠ 0) (g : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    (Tmat a g).map (algebraMap (Polynomial F) (RatFunc F)) =
      (diag1 a)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * diag1 a := by
  have hCa : RatFunc.C a ≠ 0 := by
    intro h
    apply ha
    apply RatFunc.C_injective
    simpa using h
  rw [inv_diag1 ha]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [Tmat, diag1, diag1Inv]
  · simp [Tmat, diag1, diag1Inv]
    ring
  · simp [Tmat, diag1, diag1Inv, inv_mul_cancel₀ hCa]
  · simp [Tmat, diag1, diag1Inv]
    rw [mul_assoc, mul_comm (algebraMap (Polynomial F) (RatFunc F) (g 1 1)) (RatFunc.C a),
      ← mul_assoc, inv_mul_cancel₀ hCa, one_mul]

lemma N_diag_left_eq {Q : Polynomial F} {a : F} (ha : a ≠ 0) {A B : Mat (F := F)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
        g.det = 1 ∧ Q ∣ g 1 0 ∧
        ∀ i j : Fin 2, Om (((diag1 a * A)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * (diag1 a * B) - 1) i j)} =
    Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
        g.det = 1 ∧ Q ∣ g 1 0 ∧
        ∀ i j : Fin 2, Om ((A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j)} := by
  classical
  have hWdet : (diag1 a).det ≠ 0 := by
    rw [det_diag1]
    intro h
    apply ha
    apply RatFunc.C_injective
    simpa using h
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hWu : IsUnit (diag1 a).det := isUnit_iff_ne_zero.mpr hWdet
  let eT : Matrix (Fin 2) (Fin 2) (Polynomial F) ≃ Matrix (Fin 2) (Fin 2) (Polynomial F) :=
    { toFun := Tmat a
      invFun := Tmat a⁻¹
      left_inv := Tmat_inv_Tmat ha
      right_inv := Tmat_Tmat_inv ha }
  have hQ10 : ∀ g : Matrix (Fin 2) (Fin 2) (Polynomial F),
      (Q ∣ (Tmat a g) 1 0) ↔ (Q ∣ g 1 0) := by
    intro g
    rw [Tmat_entry10]
    constructor
    · intro h
      rcases h with ⟨k, hk⟩
      refine ⟨Polynomial.C a * k, ?_⟩
      calc
        g 1 0 = (Polynomial.C a * Polynomial.C a⁻¹) * g 1 0 := by
          rw [← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
        _ = Polynomial.C a * (Polynomial.C a⁻¹ * g 1 0) := by ring
        _ = Polynomial.C a * (Q * k) := by rw [hk]
        _ = Q * (Polynomial.C a * k) := by ring
    · intro h
      rcases h with ⟨k, hk⟩
      refine ⟨Polynomial.C a⁻¹ * k, ?_⟩
      rw [hk]
      ring
  have hE : ∀ g : Matrix (Fin 2) (Fin 2) (Polynomial F),
      ((diag1 a * A)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * (diag1 a * B) - 1) =
        A⁻¹ * ((Tmat a g).map (algebraMap (Polynomial F) (RatFunc F))) * B - 1 := by
    intro g
    rw [matrix_mul_inv_rev hWu hAu, map_Tmat ha g]
    noncomm_ring
  have hpred : ∀ g : Matrix (Fin 2) (Fin 2) (Polynomial F),
      (g.det = 1 ∧ Q ∣ g 1 0 ∧
        ∀ i j : Fin 2, Om (((diag1 a * A)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * (diag1 a * B) - 1) i j)) ↔
      ((Tmat a g).det = 1 ∧ Q ∣ (Tmat a g) 1 0 ∧
        ∀ i j : Fin 2, Om ((A⁻¹ * ((Tmat a g).map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j)) := by
    intro g
    have hdet := Tmat_det ha g
    have hq := hQ10 g
    have he := hE g
    constructor
    · rintro ⟨hd, hQd, hO⟩
      refine ⟨by rw [hdet, hd], hq.mpr hQd, ?_⟩
      intro i j
      have ho := hO i j
      rwa [he] at ho
    · rintro ⟨hd, hQd, hO⟩
      refine ⟨by rw [← hdet, hd], hq.mp hQd, ?_⟩
      intro i j
      have ho := hO i j
      rwa [← he] at ho
  exact Nat.card_congr (Equiv.subtypeEquiv eT hpred)

end MatConst

/-! ## The two cusp statements and their elementary boundary cases -/

section MainDefs

variable {F : Type} [Field F] [Fintype F]

/-- Polynomial of degree `< k` with coefficient vector `c`. -/
def mkV (k : ℕ) (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

/-- Monic polynomial `X^k + mkV k c` of degree `k`. -/
def mkM (k : ℕ) (c : Fin k → F) : Polynomial F :=
  Polynomial.X ^ k + mkV k c

/-- `t = X⁻¹` in the rational function field. -/
def tRat : RatFunc F :=
  ((algebraMap (Polynomial F) (RatFunc F)) Polynomial.X)⁻¹

/-- The `k`-digit series `∑ v_i t^{i+1}`. -/
def xseries (k : ℕ) (v : Fin k → F) : RatFunc F :=
  ∑ i : Fin k, RatFunc.C (v i) * tRat ^ ((i : ℕ) + 1)

/-- The infinity-shell matrix `W k c v`. -/
def W (k : ℕ) (c : F) (v : Fin k → F) : Mat (F := F) :=
  !![1, xseries k v; 0, 1] *
    !![0, -RatFunc.C c * tRat ^ k; 1, 0]

/-- The overlap number `N Q A B`. -/
def N (Q : Polynomial F) (A B : Mat (F := F)) : ℕ :=
  Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
    g.det = 1 ∧ Q ∣ g 1 0 ∧
    ∀ i j : Fin 2, Om ((A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j)}

/-- The quadratic form `G I Q A z`. -/
def G (Q : Polynomial F) {I : Type} [Fintype I]
    (A : I → Mat (F := F)) (z : I → ℂ) : ℝ :=
  |(∑ a : I, ∑ b : I,
      (N Q (A a) (A b) : ℂ) * starRingEnd ℂ (z a) * z b).re|

lemma W_zero (c : F) (v : Fin 0 → F) : W 0 c v = W0 c := by
  simp [W, xseries, W0]

lemma N_W0_right_eq' {Q : Polynomial F} {c : F} (hc : c ≠ 0)
    {A B : Mat (F := F)} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    N Q (A * W0 c) (B * W0 c) = N Q A B :=
  N_W0_right_eq hc hA hB

lemma N_diag_left_eq' {Q : Polynomial F} {a : F} (ha : a ≠ 0)
    {A B : Mat (F := F)} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    N Q (diag1 a * A) (diag1 a * B) = N Q A B :=
  N_diag_left_eq ha hA hB

/-- Boundary case `k = 0` of `oddtwin-cusp-infinity-shell`, with `C = 1`. -/
theorem cusp_infinity_shell_k0 (F : Type) [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Polynomial F), Q.Monic →
      ∀ (I : Type) [Fintype I] (A : I → Mat (F := F)) (z : I → ℂ),
        (∃ b : RatFunc F, b ≠ 0 ∧ ∀ i, (A i).det = b) → (∑ i, z i) = 0 →
        ∀ (d : ℕ) (c : F), c ≠ 0 →
          G Q (fun p : I × (Fin 0 → F) => A p.1 * W 0 c p.2) (fun p => z p.1) ≤
            1 * (Fintype.card F : ℝ) ^ ((0 : ℝ) + ε * (d : ℝ)) * G Q A z := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro Q hQ I _ A z hdet hsum d c hc
  have hAi : ∀ i, (A i).det ≠ 0 := by
    intro i
    rw [hdet.choose_spec.2 i]
    exact hdet.choose_spec.1
  have hfun : (fun p : I × (Fin 0 → F) => A p.1 * W 0 c p.2) =
      (fun p : I × (Fin 0 → F) => A p.1 * W0 c) := by
    funext p
    rw [W_zero]
  rw [hfun]
  have hprod : G Q (fun p : I × (Fin 0 → F) => A p.1 * W0 c) (fun p => z p.1) =
      G Q (fun i => A i * W0 c) (fun i => z i) := by
    unfold G
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hG0 : G Q (fun i => A i * W0 c) (fun i => z i) = G Q A z := by
    have hsum : (∑ a : I, ∑ b : I,
          (N Q (A a * W0 c) (A b * W0 c) : ℂ) * starRingEnd ℂ (z a) * z b) =
        (∑ a : I, ∑ b : I,
          (N Q (A a) (A b) : ℂ) * starRingEnd ℂ (z a) * z b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [N_W0_right_eq' hc (hAi i) (hAi j)]
    unfold G
    rw [hsum]
  have hpow : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (ε * (d : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    exact Real.one_le_rpow hq1 (by positivity)
  calc
    G Q (fun p : I × (Fin 0 → F) => A p.1 * W0 c) (fun p => z p.1)
        = G Q A z := by rw [hprod, hG0]
    _ = 1 * G Q A z := by rw [one_mul]
    _ ≤ (Fintype.card F : ℝ) ^ (ε * (d : ℝ)) * G Q A z :=
      mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = 1 * (Fintype.card F : ℝ) ^ ((0 : ℝ) + ε * (d : ℝ)) * G Q A z := by
      rw [one_mul, zero_add]

/-- The finite Hermite divisor family `R H`. -/
def R (H : Polynomial F) : Type :=
  {e : Σ r : Fin (H.natDegree + 1),
      (Fin (r : ℕ) → F) × (Fin (H.natDegree - (r : ℕ)) → F) //
    mkM (e.1 : ℕ) e.2.1 ∣ H}

instance instFintypeR (H : Polynomial F) : Fintype (R H) := by
  classical
  unfold R
  infer_instance

/-- The triangular representative matrix `B H e`. -/
def Bmat (H : Polynomial F) (e : R H) : Mat (F := F) :=
  let a := mkM (e.val.1 : ℕ) e.val.2.1
  !![algebraMap (Polynomial F) (RatFunc F) a,
     algebraMap (Polynomial F) (RatFunc F) (mkV (H.natDegree - (e.val.1 : ℕ)) e.val.2.2);
     0,
     algebraMap (Polynomial F) (RatFunc F) (H / a)]

lemma coeff_zero_ne_zero {H : Polynomial F} (hH : H ≠ 0) (hdeg : H.natDegree = 0) :
    H.coeff 0 ≠ 0 := by
  have hlc : H.leadingCoeff = H.coeff 0 := by
    rw [Polynomial.leadingCoeff, hdeg]
  rw [← hlc]
  exact Polynomial.leadingCoeff_ne_zero.mpr hH

lemma mkV_eq_zero_of_eq_zero {r : ℕ} (hr : r = 0) (f : Fin r → F) : mkV r f = 0 := by
  subst r
  simp [mkV]

lemma mkM_eq_one_of_eq_zero {r : ℕ} (hr : r = 0) (f : Fin r → F) : mkM r f = 1 := by
  subst r
  simp [mkM, mkV]

lemma Bmat_eq_diag1 {H : Polynomial F} (hdeg : H.natDegree = 0) (e : R H) :
    Bmat H e = diag1 (H.coeff 0) := by
  have hr : (e.val.1 : ℕ) = 0 := by
    have hlt : (e.val.1 : ℕ) < H.natDegree + 1 := Fin.isLt e.val.1
    omega
  have hHc : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have ha : mkM (e.val.1 : ℕ) e.val.2.1 = 1 := mkM_eq_one_of_eq_zero hr e.val.2.1
  have hzero : H.natDegree - (e.val.1 : ℕ) = 0 := by
    rw [hr, hdeg]
  have hv : mkV (H.natDegree - (e.val.1 : ℕ)) e.val.2.2 = 0 :=
    mkV_eq_zero_of_eq_zero hzero e.val.2.2
  have hdiv : H / mkM (e.val.1 : ℕ) e.val.2.1 = H := by
    rw [ha]
    simp
  have hrat : algebraMap (Polynomial F) (RatFunc F) H = RatFunc.C (H.coeff 0) := by
    conv_lhs => rw [hHc]
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bmat, diag1, ha, hv, hdiv, hrat]

lemma R_subsingleton {H : Polynomial F} (hdeg : H.natDegree = 0) :
    Subsingleton (R H) := by
  constructor
  intro e1 e2
  apply Subtype.ext
  rcases e1 with ⟨⟨r1, f1, g1⟩, hp1⟩
  rcases e2 with ⟨⟨r2, f2, g2⟩, hp2⟩
  have hr1 : (r1 : ℕ) = 0 := by
    have := r1.isLt
    omega
  have hr2 : (r2 : ℕ) = 0 := by
    have := r2.isLt
    omega
  have hr : r1 = r2 := Fin.ext (by omega)
  subst r2
  have hf : f1 = f2 := by
    funext i
    exact Fin.elim0 (hr1 ▸ i)
  have hgtype : H.natDegree - (r1 : ℕ) = 0 := by
    rw [hr1, hdeg]
  have hg : g1 = g2 := by
    funext i
    exact Fin.elim0 (hgtype ▸ i)
  subst hf
  subst hg
  rfl

def R_inhabited {H : Polynomial F} (hdeg : H.natDegree = 0) : Inhabited (R H) :=
  ⟨⟨⟨⟨0, by omega⟩, (fun i : Fin 0 => i.elim0),
      (fun i : Fin (H.natDegree - 0) => by
        rw [hdeg] at i
        exact i.elim0)⟩,
    by simp [mkM, mkV]⟩⟩

/-- Degree-zero case of `oddtwin-cusp-finite-hermite`, with `C = 1`. -/
theorem cusp_finite_hermite_deg_zero (F : Type) [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Polynomial F), Q.Monic →
      ∀ (I : Type) [Fintype I] (A : I → Mat (F := F)) (z : I → ℂ),
        (∃ b : RatFunc F, b ≠ 0 ∧ ∀ i, (A i).det = b) → (∑ i, z i) = 0 →
        ∀ (d : ℕ) (H : Polynomial F), H ≠ 0 → IsCoprime Q H → H.natDegree ≤ 2 * d →
          H.natDegree = 0 →
          G Q (fun p : I × R H => Bmat H p.2 * A p.1) (fun p => z p.1) ≤
            1 * (Fintype.card F : ℝ) ^ ((H.natDegree : ℝ) + ε * (d : ℝ)) * G Q A z := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro Q hQ I _ A z hdet hsum d H hH hcop hbound hdeg
  have hAi : ∀ i, (A i).det ≠ 0 := by
    intro i
    rw [hdet.choose_spec.2 i]
    exact hdet.choose_spec.1
  have ha : H.coeff 0 ≠ 0 := coeff_zero_ne_zero hH hdeg
  haveI : Subsingleton (R H) := R_subsingleton hdeg
  letI : Inhabited (R H) := R_inhabited hdeg
  letI : Unique (R H) := uniqueOfSubsingleton default
  have hfun : (fun p : I × R H => Bmat H p.2 * A p.1) =
      (fun p : I × R H => diag1 (H.coeff 0) * A p.1) := by
    funext p
    rw [Bmat_eq_diag1 hdeg p.2]
  rw [hfun]
  have hprod : G Q (fun p : I × R H => diag1 (H.coeff 0) * A p.1) (fun p => z p.1) =
      G Q (fun i => diag1 (H.coeff 0) * A i) (fun i => z i) := by
    unfold G
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hG0 : G Q (fun i => diag1 (H.coeff 0) * A i) (fun i => z i) = G Q A z := by
    have hsum : (∑ a : I, ∑ b : I,
          (N Q (diag1 (H.coeff 0) * A a) (diag1 (H.coeff 0) * A b) : ℂ) *
            starRingEnd ℂ (z a) * z b) =
        (∑ a : I, ∑ b : I,
          (N Q (A a) (A b) : ℂ) * starRingEnd ℂ (z a) * z b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [N_diag_left_eq' ha (hAi i) (hAi j)]
    unfold G
    rw [hsum]
  have hpow : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (ε * (d : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    exact Real.one_le_rpow hq1 (by positivity)
  calc
    G Q (fun p : I × R H => diag1 (H.coeff 0) * A p.1) (fun p => z p.1)
        = G Q A z := by rw [hprod, hG0]
    _ = 1 * G Q A z := by rw [one_mul]
    _ ≤ (Fintype.card F : ℝ) ^ (ε * (d : ℝ)) * G Q A z :=
      mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = 1 * (Fintype.card F : ℝ) ^ ((H.natDegree : ℝ) + ε * (d : ℝ)) * G Q A z := by
      rw [hdeg, one_mul]
      simp

end MainDefs

end

end OddtwinAux
