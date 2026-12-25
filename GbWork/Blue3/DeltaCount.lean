import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Delta-decomposition: the counting skeleton

This file continues `GbWork.DeltaDecomp` and records the counting part of the
`(y, δ)` reparameterization used by the Blue3 reduction.

For triples `x, y : Fin 3 → A` with `A : Finset ℕ`:

* `(x, y) ↦ (y, δ)` with `δ i = x i - y i` is an equivalence onto the subtype
  of admissible `(y, δ)` pairs (`Liftable`).
* `wt P x = wt P y` iff `∑ i, (Q P (δ i)).eval (y i) = 0`.
* Collision pairs are counted exactly by summing, over all difference vectors,
  the number of admissible `y` satisfying that equation.  The file also gives
  the box-sum version and an upper-bound version where admissibility of
  `y_i + δ_i ∈ A` is dropped exactly as an upper bound.
* Once `δ₁, δ₂, y₁` are fixed (with `δ₃ = -(δ₁ + δ₂)`), the remaining
  condition is the two-variable affine equation supplied by
  `cubic_delta_relation`.
-/

namespace DeltaCount

open Finset Polynomial

variable {A : Finset ℕ}

/-! ### The δ-difference polynomial (inlined from `DeltaDecomp`) -/

/-- The δ-difference `P(y + d) - P(y)` as a polynomial in `y`. -/
noncomputable def Q (P : Polynomial ℤ) (d : ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C d) - P

theorem Q_eval (P : Polynomial ℤ) (d y : ℤ) :
    (Q P d).eval y = P.eval (y + d) - P.eval y := by
  simp [Q]

theorem sum_Q_eval (P : Polynomial ℤ) (x y : Fin 3 → ℤ) :
    (∑ i : Fin 3, (Q P (x i - y i)).eval (y i)) =
      (∑ i : Fin 3, P.eval (x i)) - (∑ i : Fin 3, P.eval (y i)) := by
  have h : ∀ i : Fin 3,
      (Q P (x i - y i)).eval (y i) = P.eval (x i) - P.eval (y i) := by
    intro i
    rw [Q_eval]
    have hxy : y i + (x i - y i) = x i := by ring
    rw [hxy]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib]

theorem cubic_delta_relation (P : Polynomial ℤ) (_hP : P.natDegree = 3)
    (δ₁ δ₂ : ℤ) (y₁ y₂ y₃ : ℤ) :
    (Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
        (Q P (-(δ₁ + δ₂))).eval y₃ = 0 ↔
      (Q P δ₂).eval y₂ + (Q P (-(δ₁ + δ₂))).eval y₃ =
        -((Q P δ₁).eval y₁) := by
  constructor <;> intro h <;> omega

theorem cubic_delta_relation_eq (P : Polynomial ℤ) (_hP : P.natDegree = 3)
    (δ₁ δ₂ c : ℤ) (y₁ y₂ y₃ : ℤ) :
    (Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
        (Q P (-(δ₁ + δ₂))).eval y₃ = c ↔
      (Q P δ₂).eval y₂ + (Q P (-(δ₁ + δ₂))).eval y₃ =
        c - (Q P δ₁).eval y₁ := by
  constructor <;> intro h <;> omega

/-- The weighted sum on triples from `A`, matching `GbWork.wt` / `Blue3Fiber.wt`. -/
def wt (P : Polynomial ℤ) (x : Fin 3 → A) : ℤ :=
  ∑ i : Fin 3, P.eval ((x i : ℕ) : ℤ)

/-- The coordinate sum on triples from `A`. -/
def lin (x : Fin 3 → A) : ℤ :=
  ∑ i : Fin 3, ((x i : ℕ) : ℤ)

/-- Coordinatewise difference vector `δ i = x i - y i`. -/
def delta (z : (Fin 3 → A) × (Fin 3 → A)) (i : Fin 3) : ℤ :=
  ((z.1 i : ℕ) : ℤ) - ((z.2 i : ℕ) : ℤ)

/-- The difference vector as a function `Fin 3 → ℤ`. -/
def dvec (z : (Fin 3 → A) × (Fin 3 → A)) : Fin 3 → ℤ := fun i => delta z i

/-- Recover `x` from `y` and `δ` coordinatewise:
`x_i = y_i + δ_i` as integers. -/
theorem x_eq_y_add_delta (z : (Fin 3 → A) × (Fin 3 → A)) (i : Fin 3) :
    ((z.1 i : ℕ) : ℤ) = ((z.2 i : ℕ) : ℤ) + delta z i := by
  simp only [delta]
  ring

/-- The sum of coordinate differences is the difference of the coordinate sums. -/
theorem sum_delta_eq_lin_sub (z : (Fin 3 → A) × (Fin 3 → A)) :
    (∑ i : Fin 3, delta z i) = lin z.1 - lin z.2 := by
  simp only [delta, lin, Finset.sum_sub_distrib]

/-- A shift vector `δ` is liftable from `y` over `A` if every `y_i + δ_i` is
represented by an element of `A`.  This is precisely the image condition for
the reparameterization `(x, y) ↦ (y, x - y)`. -/
def Liftable (A : Finset ℕ) (δ : Fin 3 → ℤ) (y : Fin 3 → A) : Prop :=
  ∀ i : Fin 3, ∃ a : A, ((a : ℕ) : ℤ) = ((y i : ℕ) : ℤ) + δ i

/-- `(x, y) ↦ (y, δ := x - y)`. -/
def reparam (z : (Fin 3 → A) × (Fin 3 → A)) : (Fin 3 → A) × (Fin 3 → ℤ) :=
  (z.2, dvec z)

@[simp] theorem reparam_fst (z : (Fin 3 → A) × (Fin 3 → A)) :
    (reparam z).1 = z.2 := rfl

@[simp] theorem reparam_snd (z : (Fin 3 → A) × (Fin 3 → A)) (i : Fin 3) :
    (reparam z).2 i = delta z i := rfl

/-- The inverse of `(x, y) ↦ (y, δ)` on admissible pairs, choosing the unique
preimage in `A` for every `y_i + δ_i`. -/
noncomputable def inverseReparam (w : (Fin 3 → A) × (Fin 3 → ℤ))
    (hw : Liftable A w.2 w.1) : (Fin 3 → A) × (Fin 3 → A) :=
  (fun i => Classical.choose (hw i), w.1)

theorem inverseReparam_x_cast (w : (Fin 3 → A) × (Fin 3 → ℤ))
    (hw : Liftable A w.2 w.1) (i : Fin 3) :
    (((inverseReparam w hw).1 i : ℕ) : ℤ) = ((w.1 i : ℕ) : ℤ) + w.2 i := by
  exact Classical.choose_spec (hw i)

theorem reparam_inverseReparam (w : (Fin 3 → A) × (Fin 3 → ℤ))
    (hw : Liftable A w.2 w.1) :
    reparam (inverseReparam w hw) = w := by
  apply Prod.ext
  · rfl
  · funext i
    have h := inverseReparam_x_cast w hw i
    simp only [inverseReparam] at h
    simp only [reparam, dvec, delta, inverseReparam]
    omega

theorem reparam_valid (z : (Fin 3 → A) × (Fin 3 → A)) :
    Liftable A (reparam z).2 (reparam z).1 := by
  intro i
  refine ⟨z.1 i, ?_⟩
  simp only [reparam, dvec, delta]
  ring

theorem inverseReparam_reparam (z : (Fin 3 → A) × (Fin 3 → A)) :
    inverseReparam (reparam z) (reparam_valid z) = z := by
  apply Prod.ext
  · funext i
    apply Subtype.ext
    have h := inverseReparam_x_cast (reparam z) (reparam_valid z) i
    have h' : (((inverseReparam (reparam z) (reparam_valid z)).1 i : ℕ) : ℤ) =
        ((z.1 i : ℕ) : ℤ) := by
      rw [h]
      simp only [reparam, dvec, delta]
      ring
    omega
  · rfl

/-- The reparameterization is an equivalence onto admissible pairs. -/
noncomputable def reparamEquiv :
    ((Fin 3 → A) × (Fin 3 → A)) ≃
      {w : (Fin 3 → A) × (Fin 3 → ℤ) // Liftable A w.2 w.1} where
  toFun z := ⟨reparam z, reparam_valid z⟩
  invFun w := inverseReparam w.1 w.2
  left_inv z := inverseReparam_reparam z
  right_inv w := by
    apply Subtype.ext
    exact reparam_inverseReparam w.1 w.2

/-- In particular the reparameterization is injective. -/
theorem reparam_injective : Function.Injective (reparam (A := A)) := by
  intro z₁ z₂ h
  exact (reparamEquiv (A := A)).injective (Subtype.ext h)

/-! ### Translating the weight equation -/

theorem sum_Q_eval_delta (P : Polynomial ℤ)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    (∑ i : Fin 3, (Q P (delta z i)).eval ((z.2 i : ℕ) : ℤ)) =
      wt P z.1 - wt P z.2 := by
  simpa [wt, delta] using
    (sum_Q_eval P
      (fun i : Fin 3 => ((z.1 i : ℕ) : ℤ))
      (fun i : Fin 3 => ((z.2 i : ℕ) : ℤ)))

/-- `wt x = wt y` is equivalent to the three-term `Q`-equation in `(y, δ)`. -/
theorem wt_eq_iff_sum_Q_eval (P : Polynomial ℤ) (x y : Fin 3 → A) :
    wt P x = wt P y ↔
      (∑ i : Fin 3,
        (Q P (delta (x, y) i)).eval ((y i : ℕ) : ℤ)) = 0 := by
  rw [sum_Q_eval_delta P (x, y)]
  exact sub_eq_zero.symm

/-- Coordinate form with `δ i = x i - y i` written explicitly. -/
theorem wt_eq_iff_sum_Q_eval_coord (P : Polynomial ℤ) (x y : Fin 3 → A) :
    wt P x = wt P y ↔
      (∑ i : Fin 3,
        (Q P (((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ))).eval
          ((y i : ℕ) : ℤ)) = 0 := by
  simpa [delta] using wt_eq_iff_sum_Q_eval P x y

/-! ### Counting by difference vectors -/

/-- The collision pairs `(x, y) ∈ A³ × A³` with equal `P`-weight. -/
noncomputable def collisionPairs (P : Polynomial ℤ) :
    Finset ((Fin 3 → A) × (Fin 3 → A)) := by
  classical
  exact Finset.univ.filter (fun z => wt P z.1 = wt P z.2)

theorem mem_collisionPairs (P : Polynomial ℤ)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    z ∈ collisionPairs (A := A) P ↔ wt P z.1 = wt P z.2 := by
  classical
  simp [collisionPairs]

/-- Pairs in `A³` satisfying only the `Q`-equation for a fixed `δ` (no condition
that `y_i + δ_i` lies in `A`). -/
noncomputable def equationYs (P : Polynomial ℤ) (δ : Fin 3 → ℤ) :
    Finset (Fin 3 → A) := by
  classical
  exact Finset.univ.filter (fun y =>
    ∑ i : Fin 3, (Q P (δ i)).eval ((y i : ℕ) : ℤ) = 0)

theorem mem_equationYs (P : Polynomial ℤ) (δ : Fin 3 → ℤ) (y : Fin 3 → A) :
    y ∈ equationYs (A := A) P δ ↔
      (∑ i : Fin 3, (Q P (δ i)).eval ((y i : ℕ) : ℤ)) = 0 := by
  classical
  simp [equationYs]

/-- Actual fibers of the reparameterization: admissible solutions of the
`Q`-equation for a fixed `δ`. -/
noncomputable def solutionYs (P : Polynomial ℤ) (δ : Fin 3 → ℤ) :
    Finset (Fin 3 → A) := by
  classical
  exact (Finset.univ.filter (fun y : Fin 3 → A => Liftable A δ y)).filter
    (fun y => ∑ i : Fin 3, (Q P (δ i)).eval ((y i : ℕ) : ℤ) = 0)

theorem mem_solutionYs (P : Polynomial ℤ) (δ : Fin 3 → ℤ) (y : Fin 3 → A) :
    y ∈ solutionYs (A := A) P δ ↔
      Liftable A δ y ∧
        (∑ i : Fin 3, (Q P (δ i)).eval ((y i : ℕ) : ℤ)) = 0 := by
  classical
  simp [solutionYs]

theorem solutionYs_subset_equationYs (P : Polynomial ℤ) (δ : Fin 3 → ℤ) :
    solutionYs (A := A) P δ ⊆ equationYs (A := A) P δ := by
  intro y hy
  rw [mem_solutionYs] at hy
  rw [mem_equationYs]
  exact hy.2

/-- The fiber of collision pairs over a fixed difference vector `δ`. -/
noncomputable def collisionFiber (P : Polynomial ℤ) (δ : Fin 3 → ℤ) :
    Finset ((Fin 3 → A) × (Fin 3 → A)) := by
  classical
  exact (collisionPairs (A := A) P).filter (fun z => dvec z = δ)

theorem mem_collisionFiber (P : Polynomial ℤ) (δ : Fin 3 → ℤ)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    z ∈ collisionFiber (A := A) P δ ↔
      wt P z.1 = wt P z.2 ∧ dvec z = δ := by
  classical
  simp [collisionFiber, mem_collisionPairs]

theorem inverseReparam_mem_collisionPairs
    (P : Polynomial ℤ) (δ : Fin 3 → ℤ) (y : Fin 3 → A)
    (hLift : Liftable A δ y)
    (hEq : (∑ i : Fin 3,
      (Q P (δ i)).eval ((y i : ℕ) : ℤ)) = 0) :
    inverseReparam (y, δ) hLift ∈ collisionPairs (A := A) P ∧
      dvec (inverseReparam (y, δ) hLift) = δ := by
  classical
  let z : (Fin 3 → A) × (Fin 3 → A) := inverseReparam (y, δ) hLift
  change z ∈ collisionPairs (A := A) P ∧ dvec z = δ
  have hzrep : reparam z = (y, δ) := reparam_inverseReparam (y, δ) hLift
  have hz2 : z.2 = y := congrArg Prod.fst hzrep
  have hzd : dvec z = δ := congrArg Prod.snd hzrep
  have hcol : wt P z.1 = wt P z.2 := by
    apply (wt_eq_iff_sum_Q_eval P z.1 z.2).mpr
    calc
      (∑ i : Fin 3,
          (Q P (delta z i)).eval ((z.2 i : ℕ) : ℤ)) =
          ∑ i : Fin 3, (Q P (δ i)).eval ((y i : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hdi : delta z i = δ i := by
          simpa [dvec] using congrFun hzd i
        have hyi : z.2 i = y i := congrFun hz2 i
        rw [hdi, hyi]
      _ = 0 := hEq
  exact ⟨(mem_collisionPairs P z).mpr hcol, hzd⟩

/-- The fiber over `δ` is in bijection with the admissible solutions `y`. -/
theorem card_collisionFiber_eq_solutionYs (P : Polynomial ℤ) (δ : Fin 3 → ℤ) :
    (collisionFiber (A := A) P δ).card = (solutionYs (A := A) P δ).card := by
  classical
  refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
  · intro z hz
    rw [mem_collisionFiber] at hz
    obtain ⟨hcol, hd⟩ := hz
    rw [mem_solutionYs]
    constructor
    · intro i
      refine ⟨z.1 i, ?_⟩
      have hx := x_eq_y_add_delta z i
      have hdi : delta z i = δ i := by
        simpa [dvec] using congrFun hd i
      omega
    · have hsum : (∑ i : Fin 3,
          (Q P (delta z i)).eval ((z.2 i : ℕ) : ℤ)) = 0 :=
        (wt_eq_iff_sum_Q_eval P z.1 z.2).mp hcol
      calc
        (∑ i : Fin 3, (Q P (δ i)).eval ((z.2 i : ℕ) : ℤ)) =
            ∑ i : Fin 3,
              (Q P (delta z i)).eval ((z.2 i : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hdi : delta z i = δ i := by
            simpa [dvec] using congrFun hd i
          rw [hdi]
        _ = 0 := hsum
  · intro z₁ hz₁ z₂ hz₂ hmap
    rw [mem_collisionFiber] at hz₁ hz₂
    obtain ⟨_, hd₁⟩ := hz₁
    obtain ⟨_, hd₂⟩ := hz₂
    have hx : z₁.1 = z₂.1 := by
      funext i
      apply Subtype.ext
      have hx₁ := x_eq_y_add_delta z₁ i
      have hx₂ := x_eq_y_add_delta z₂ i
      have hd₁i : delta z₁ i = δ i := by
        simpa [dvec] using congrFun hd₁ i
      have hd₂i : delta z₂ i = δ i := by
        simpa [dvec] using congrFun hd₂ i
      have hy : ((z₁.2 i : ℕ) : ℤ) = ((z₂.2 i : ℕ) : ℤ) := by
        rw [hmap]
      have hcast : ((z₁.1 i : ℕ) : ℤ) = ((z₂.1 i : ℕ) : ℤ) := by
        rw [hx₁, hx₂, hd₁i, hd₂i, hy]
      omega
    exact Prod.ext hx hmap
  · intro y hy
    rw [mem_solutionYs] at hy
    obtain ⟨hLift, hEq⟩ := hy
    obtain ⟨hzcol, hzd⟩ := inverseReparam_mem_collisionPairs P δ y hLift hEq
    refine ⟨inverseReparam (y, δ) hLift, ?_, ?_⟩
    · rw [mem_collisionFiber]
      exact ⟨(mem_collisionPairs P _).mp hzcol, hzd⟩
    · exact congrArg Prod.fst (reparam_inverseReparam (y, δ) hLift)

/-- Exact collision count, grouped by difference vectors. -/
theorem card_collisionPairs_eq_sum_solutionYs (P : Polynomial ℤ) :
    (collisionPairs (A := A) P).card =
      ∑ δ ∈ (collisionPairs (A := A) P).image (dvec (A := A)),
        (solutionYs (A := A) P δ).card := by
  classical
  rw [Finset.card_eq_sum_card_image (dvec (A := A)) (collisionPairs (A := A) P)]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  simpa [collisionFiber] using card_collisionFiber_eq_solutionYs P δ

theorem image_dvec_subset_box (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (collisionPairs (A := A) P).image (dvec (A := A)) ⊆
      Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
  intro δ hδ
  obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hδ
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hx := Finset.mem_Icc.mp (hA (z.1 i).2)
  have hy := Finset.mem_Icc.mp (hA (z.2 i).2)
  have hx1 : (1 : ℤ) ≤ ((z.1 i : ℕ) : ℤ) := by omega
  have hx2 : ((z.1 i : ℕ) : ℤ) ≤ (M : ℤ) := by omega
  have hy1 : (1 : ℤ) ≤ ((z.2 i : ℕ) : ℤ) := by omega
  have hy2 : ((z.2 i : ℕ) : ℤ) ≤ (M : ℤ) := by omega
  simp only [dvec, delta]
  constructor <;> omega

theorem solutionYs_eq_empty_of_not_mem_image (P : Polynomial ℤ)
    (δ : Fin 3 → ℤ)
    (hδ : δ ∉ (collisionPairs (A := A) P).image (dvec (A := A))) :
    solutionYs (A := A) P δ = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_solutionYs] at hy
  obtain ⟨hLift, hEq⟩ := hy
  have hmem := (inverseReparam_mem_collisionPairs P δ y hLift hEq).1
  have hzd := (inverseReparam_mem_collisionPairs P δ y hLift hEq).2
  exact hδ (Finset.mem_image.mpr
    ⟨inverseReparam (y, δ) hLift, hmem, hzd⟩)

/-- Exact collision count summed over the concrete box of all possible
difference vectors when `A ⊆ [1, M]`. -/
theorem card_collisionPairs_eq_sum_solutionYs_box (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (collisionPairs (A := A) P).card =
      ∑ δ ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ)),
        (solutionYs (A := A) P δ).card := by
  classical
  rw [card_collisionPairs_eq_sum_solutionYs P]
  refine Finset.sum_subset (image_dvec_subset_box P M hA) ?_
  intro δ _ hδ
  rw [solutionYs_eq_empty_of_not_mem_image P δ hδ]
  simp

/-- Dropping the admissibility condition `y_i + δ_i ∈ A` gives an upper bound
in the simpler equation-only form. -/
theorem card_collisionPairs_le_sum_equationYs_box (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (collisionPairs (A := A) P).card ≤
      ∑ δ ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ)),
        (equationYs (A := A) P δ).card := by
  rw [card_collisionPairs_eq_sum_solutionYs_box P M hA]
  exact Finset.sum_le_sum
    (fun δ _ => Finset.card_le_card (solutionYs_subset_equationYs P δ))

/-! ### Fixing the first coordinate: the binary equation -/

/-- With `δ₁, δ₂, y₁` fixed and `δ₃ = -(δ₁ + δ₂)`, the remaining condition is
the two-variable equation `Q_{δ₂}(y₂) + Q_{δ₃}(y₃) = -Q_{δ₁}(y₁)`. -/
theorem binary_equation_after_fixing_first (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (δ₁ δ₂ y₁ c : ℤ)
    (hc : c = -((Q P δ₁).eval y₁)) :
    ∀ y₂ y₃ : ℤ,
      let δ₃ : ℤ := -(δ₁ + δ₂)
      ((Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
          (Q P δ₃).eval y₃ = 0 ↔
        (Q P δ₂).eval y₂ + (Q P δ₃).eval y₃ = c) := by
  intro y₂ y₃
  dsimp only
  rw [hc]
  exact cubic_delta_relation P hP δ₁ δ₂ y₁ y₂ y₃

/-- Inhomogeneous version with a general right-hand side `c`. -/
theorem binary_equation_after_fixing_first_eq (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (δ₁ δ₂ y₁ c : ℤ) :
    ∀ y₂ y₃ : ℤ,
      let δ₃ : ℤ := -(δ₁ + δ₂)
      ((Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
          (Q P δ₃).eval y₃ = c ↔
        (Q P δ₂).eval y₂ + (Q P δ₃).eval y₃ =
          c - (Q P δ₁).eval y₁) := by
  intro y₂ y₃
  dsimp only
  exact cubic_delta_relation_eq P hP δ₁ δ₂ c y₁ y₂ y₃

/-- General total-difference version: if `δ₁ + δ₂ + δ₃ = D`, fixing `δ₁`,
`δ₂`, `y₁` still leaves a two-variable affine equation. -/
theorem binary_equation_after_fixing_first_sumDelta (P : Polynomial ℤ)
    (_hP : P.natDegree = 3) (D δ₁ δ₂ y₁ c : ℤ)
    (hc : c = -((Q P δ₁).eval y₁)) :
    ∀ y₂ y₃ : ℤ,
      let δ₃ : ℤ := D - δ₁ - δ₂
      ((Q P δ₁).eval y₁ + (Q P δ₂).eval y₂ +
          (Q P δ₃).eval y₃ = 0 ↔
        (Q P δ₂).eval y₂ + (Q P δ₃).eval y₃ = c) := by
  intro y₂ y₃
  dsimp only
  rw [hc]
  constructor <;> intro h <;> omega

end DeltaCount
