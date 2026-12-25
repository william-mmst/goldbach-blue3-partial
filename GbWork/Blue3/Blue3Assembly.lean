import Mathlib

/-!
# Blue3 assembly: from binary-conic fibres to the frozen statement

This file assembles the counting skeleton between the already checked
binary-conic estimates and `Blue3Step5.frozen_statement_of_collision_bound`.

For a cubic `P`, `A ⊆ [1,M]`, and a difference vector
`δ = (δ₀,δ₁,δ₂) ∈ [-M,M]³`, the collision equation is

    Q_{δ₀}(y₀) + Q_{δ₁}(y₁) + Q_{δ₂}(y₂) = 0,

where `Q_d(t) = P(t+d) - P(t)`.  Fixing `y₀ = a` leaves a binary equation

    Q_{δ₁}(y₁) + Q_{δ₂}(y₂) = -Q_{δ₀}(a)

in two variables.  `conicSum` is the total number of solutions of these
binary equations over all `δ` and all `a ∈ A`.

The main unconditional counting results are:

* `collisionPairs_card_le_conicSum` — every collision is counted by the
  sum of these binary-conic fibres;
* `collisionPairs_card_le_of_conicFiberBound` — a uniform pointwise bound
  `K` on each binary fibre gives `#collisions ≤ (2M+1)^3 |A| K`;
* `collision_bound_of_small_card` — for `|A|³ ≤ Cb M^ε`, the trivial
  `#collisions ≤ |A|⁶` already gives the target bound.

The final conditional theorems consume either

* the summed conic bound `conicSum ≤ Cb M^ε |A|³`, or
* the small-card alternative `|A|³ ≤ Cb M^ε` together with the summed
  conic bound on the complementary range,

and produce the exact frozen-statement shape (with the same constants and
exponents as `Blue3Step5`).  No analytic estimate on `conicSum` is asserted
here: that is the precise remaining input.
-/

namespace Blue3Assembly

open Finset Polynomial

variable {A : Finset ℕ}

/-! ## Difference polynomials and the collision set -/

/-- The δ-difference `P(y+d) - P(y)`, as a polynomial in `y`. -/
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

/-- Weighted sum on triples from `A`. -/
def wt (P : Polynomial ℤ) (x : Fin 3 → A) : ℤ :=
  ∑ i : Fin 3, P.eval ((x i : ℕ) : ℤ)

/-- Coordinate sum on triples from `A`. -/
def lin (x : Fin 3 → A) : ℤ :=
  ∑ i : Fin 3, ((x i : ℕ) : ℤ)

/-- Coordinatewise difference vector `δ i = x i - y i`. -/
def dvec (z : (Fin 3 → A) × (Fin 3 → A)) : Fin 3 → ℤ :=
  fun i => ((z.1 i : ℕ) : ℤ) - ((z.2 i : ℕ) : ℤ)

theorem x_eq_y_add_dvec (z : (Fin 3 → A) × (Fin 3 → A)) (i : Fin 3) :
    ((z.1 i : ℕ) : ℤ) = ((z.2 i : ℕ) : ℤ) + dvec z i := by
  simp only [dvec]
  ring

theorem sum_dvec_eq_lin_sub (z : (Fin 3 → A) × (Fin 3 → A)) :
    (∑ i : Fin 3, dvec z i) = lin z.1 - lin z.2 := by
  simp only [dvec, lin, Finset.sum_sub_distrib]

/-- The collision pairs `(x,y) ∈ A³ × A³` with equal `P`-weight. -/
noncomputable def collisionPairs (P : Polynomial ℤ) :
    Finset ((Fin 3 → A) × (Fin 3 → A)) := by
  classical
  exact Finset.univ.filter (fun z => wt P z.1 = wt P z.2)

theorem mem_collisionPairs (P : Polynomial ℤ)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    z ∈ collisionPairs (A := A) P ↔ wt P z.1 = wt P z.2 := by
  classical
  simp [collisionPairs]

theorem sum_Q_eval_dvec (P : Polynomial ℤ)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    (∑ i : Fin 3, (Q P (dvec z i)).eval ((z.2 i : ℕ) : ℤ)) =
      wt P z.1 - wt P z.2 := by
  simpa [wt, dvec] using
    (sum_Q_eval P
      (fun i : Fin 3 => ((z.1 i : ℕ) : ℤ))
      (fun i : Fin 3 => ((z.2 i : ℕ) : ℤ)))

theorem wt_eq_iff_sum_Q_eval (P : Polynomial ℤ) (x y : Fin 3 → A) :
    wt P x = wt P y ↔
      (∑ i : Fin 3,
        (Q P (((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ))).eval ((y i : ℕ) : ℤ)) = 0 := by
  change wt P x = wt P y ↔
    (∑ i : Fin 3, (Q P (dvec (x, y) i)).eval ((y i : ℕ) : ℤ)) = 0
  rw [sum_Q_eval_dvec P (x, y)]
  exact sub_eq_zero.symm

/-- Pairs in `A³` satisfying the `Q`-equation for a fixed difference vector. -/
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

/-! ## The box of difference vectors -/

/-- All difference vectors with coordinates in `[-M,M]`. -/
noncomputable def diffBox (M : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ))

theorem dvec_mem_diffBox (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    dvec z ∈ diffBox M := by
  rw [diffBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hx := Finset.mem_Icc.mp (hA (z.1 i).2)
  have hy := Finset.mem_Icc.mp (hA (z.2 i).2)
  have hx1 : (1 : ℤ) ≤ ((z.1 i : ℕ) : ℤ) := by omega
  have hx2 : ((z.1 i : ℕ) : ℤ) ≤ (M : ℤ) := by omega
  have hy1 : (1 : ℤ) ≤ ((z.2 i : ℕ) : ℤ) := by omega
  have hy2 : ((z.2 i : ℕ) : ℤ) ≤ (M : ℤ) := by omega
  simp only [dvec]
  constructor <;> omega

theorem diffBox_card (M : ℕ) : (diffBox M).card = (2 * M + 1) ^ 3 := by
  rw [diffBox, Fintype.card_piFinset_const]
  congr 1
  rw [Int.card_Icc]
  have hz : ((M : ℤ) + 1 - (-(M : ℤ))) = ((2 * M + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hz, Int.toNat_natCast]

/-! ## Exact reparametrisation at the level of counts -/

def pairMap (z : (Fin 3 → A) × (Fin 3 → A)) : (Fin 3 → ℤ) × (Fin 3 → A) :=
  (dvec z, z.2)

theorem pairMap_injective : Function.Injective (pairMap (A := A)) := by
  intro z₁ z₂ h
  have hd : dvec z₁ = dvec z₂ := congrArg Prod.fst h
  have hy : z₁.2 = z₂.2 :=
    congrArg (fun q : (Fin 3 → ℤ) × (Fin 3 → A) => q.2) h
  have hx : z₁.1 = z₂.1 := by
    funext i
    apply Subtype.ext
    have h1 := x_eq_y_add_dvec z₁ i
    have h2 := x_eq_y_add_dvec z₂ i
    have hdi : dvec z₁ i = dvec z₂ i := congrFun hd i
    have hyi : ((z₁.2 i : ℕ) : ℤ) = ((z₂.2 i : ℕ) : ℤ) := by rw [hy]
    have hcast : ((z₁.1 i : ℕ) : ℤ) = ((z₂.1 i : ℕ) : ℤ) := by omega
    omega
  exact Prod.ext hx hy

/-- The finite set of `(δ,y)` pairs satisfying the difference equation. -/
noncomputable def equationPairs (P : Polynomial ℤ) (M : ℕ) :
    Finset ((Fin 3 → ℤ) × (Fin 3 → A)) := by
  classical
  exact (diffBox M).biUnion
    (fun δ => (equationYs (A := A) P δ).image (fun y => (δ, y)))

theorem collisionPairs_image_subset_equationPairs (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (collisionPairs (A := A) P).image (pairMap (A := A)) ⊆ equationPairs P M := by
  classical
  intro q hq
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
  rw [equationPairs, Finset.mem_biUnion]
  refine ⟨dvec z, dvec_mem_diffBox P M hA z, ?_⟩
  rw [Finset.mem_image]
  refine ⟨z.2, ?_, rfl⟩
  rw [mem_equationYs]
  exact (wt_eq_iff_sum_Q_eval P z.1 z.2).mp ((mem_collisionPairs P z).mp hz)

theorem collisionPairs_card_le_sum_equationYs (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (collisionPairs (A := A) P).card ≤
      ∑ δ ∈ diffBox M, (equationYs (A := A) P δ).card := by
  classical
  calc (collisionPairs (A := A) P).card
      = ((collisionPairs (A := A) P).image (pairMap (A := A))).card :=
        (Finset.card_image_of_injective _ (pairMap_injective (A := A))).symm
    _ ≤ (equationPairs (A := A) P M).card :=
        Finset.card_le_card (collisionPairs_image_subset_equationPairs P M hA)
    _ ≤ ∑ δ ∈ diffBox M, ((equationYs (A := A) P δ).image
          (fun y => (δ, y))).card := by
        rw [equationPairs]
        exact Finset.card_biUnion_le
    _ ≤ ∑ δ ∈ diffBox M, (equationYs (A := A) P δ).card := by
        exact Finset.sum_le_sum (fun _ _ => Finset.card_image_le)

/-! ## Binary-conic fibres -/

/-- The binary fibre: pairs `(b,c) ∈ A × A` satisfying
`Q_{d₁}(b) + Q_{d₂}(c) = rhs`. -/
noncomputable def conicPairs (P : Polynomial ℤ) (A : Finset ℕ)
    (d₁ d₂ rhs : ℤ) : Finset (A × A) := by
  classical
  exact Finset.univ.filter (fun p : A × A =>
    (Q P d₁).eval ((p.1 : ℕ) : ℤ) + (Q P d₂).eval ((p.2 : ℕ) : ℤ) = rhs)

theorem mem_conicPairs (P : Polynomial ℤ) (A : Finset ℕ)
    (d₁ d₂ rhs : ℤ) (p : A × A) :
    p ∈ conicPairs P A d₁ d₂ rhs ↔
      (Q P d₁).eval ((p.1 : ℕ) : ℤ) + (Q P d₂).eval ((p.2 : ℕ) : ℤ) = rhs := by
  classical
  simp [conicPairs]

/-- Fixing the first coordinate `y₀ = a` turns the three-variable
`Q`-equation into the binary equation
`Q_{δ₁}(y₁) + Q_{δ₂}(y₂) = -Q_{δ₀}(a)`. -/
theorem equationYs_card_le_sum_conic (P : Polynomial ℤ) (δ : Fin 3 → ℤ) :
    (equationYs (A := A) P δ).card ≤
      ∑ a : A, (conicPairs P A (δ 1) (δ 2)
        (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card := by
  classical
  let S := equationYs (A := A) P δ
  have hsplit : S.card =
      ∑ a : A, (S.filter (fun y : Fin 3 → A => y 0 = a)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
      (f := fun y : Fin 3 → A => y 0) (fun _ _ => Finset.mem_univ _)
  have hfiber : ∀ a : A, (S.filter (fun y : Fin 3 → A => y 0 = a)).card ≤
      (conicPairs P A (δ 1) (δ 2)
        (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card := by
    intro a
    let F := S.filter (fun y : Fin 3 → A => y 0 = a)
    let g : (Fin 3 → A) → A × A := fun y => (y 1, y 2)
    have hsub : F.image g ⊆ conicPairs P A (δ 1) (δ 2)
        (-((Q P (δ 0)).eval ((a : ℕ) : ℤ))) := by
      intro p hp
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hp
      rw [mem_conicPairs]
      have hyS : y ∈ S := (Finset.mem_filter.mp hyF).1
      have hy0 : y 0 = a := (Finset.mem_filter.mp hyF).2
      have hsum : (∑ i : Fin 3, (Q P (δ i)).eval ((y i : ℕ) : ℤ)) = 0 :=
        (mem_equationYs P δ y).mp hyS
      rw [Fin.sum_univ_three] at hsum
      simp only [g]
      rw [hy0] at hsum
      omega
    have hinj : Set.InjOn g (F : Set (Fin 3 → A)) := by
      intro y hy z hz hg
      have hy0 : y 0 = a := (Finset.mem_filter.mp hy).2
      have hz0 : z 0 = a := (Finset.mem_filter.mp hz).2
      have h1 : y 1 = z 1 := congrArg Prod.fst hg
      have h2 : y 2 = z 2 := congrArg Prod.snd hg
      funext i
      fin_cases i
      · simpa using hy0.trans hz0.symm
      · simpa using h1
      · simpa using h2
    calc F.card = (F.image g).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  calc S.card = ∑ a : A, (S.filter (fun y : Fin 3 → A => y 0 = a)).card := hsplit
    _ ≤ ∑ a : A, (conicPairs P A (δ 1) (δ 2)
        (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card :=
        Finset.sum_le_sum (fun a _ => hfiber a)

/-- Total number of solutions of all binary-conic fibres cut out by
difference vectors in `[-M,M]³` and first coordinates `a ∈ A`. -/
noncomputable def conicSum (P : Polynomial ℤ) (A : Finset ℕ) (M : ℕ) : ℕ :=
  ∑ δ ∈ diffBox M,
    ∑ a : A, (conicPairs P A (δ 1) (δ 2)
      (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card

/-- **Assembly inequality**: every collision pair contributes a solution of
one of the binary-conic fibres counted by `conicSum`. -/
theorem collisionPairs_card_le_conicSum (P : Polynomial ℤ) (M : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (collisionPairs (A := A) P).card ≤ conicSum P A M := by
  calc (collisionPairs (A := A) P).card
      ≤ ∑ δ ∈ diffBox M, (equationYs (A := A) P δ).card :=
        collisionPairs_card_le_sum_equationYs P M hA
    _ ≤ ∑ δ ∈ diffBox M, ∑ a : A, (conicPairs P A (δ 1) (δ 2)
        (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card :=
        Finset.sum_le_sum (fun δ _ => equationYs_card_le_sum_conic P δ)

/-- A uniform pointwise conic-fibre bound `K` gives the summed estimate. -/
theorem conicSum_le_card_mul (P : Polynomial ℤ) (A : Finset ℕ) (M K : ℕ)
    (hK : ∀ d₀ d₁ d₂ rhs : ℤ,
      (conicPairs P A d₁ d₂ rhs).card ≤ K) :
    conicSum P A M ≤ (diffBox M).card * (A.card * K) := by
  classical
  unfold conicSum
  calc ∑ δ ∈ diffBox M, ∑ a : A, (conicPairs P A (δ 1) (δ 2)
          (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card
      ≤ ∑ _δ ∈ diffBox M, A.card * K := by
        apply Finset.sum_le_sum
        intro δ _
        calc ∑ a : A, (conicPairs P A (δ 1) (δ 2)
              (-((Q P (δ 0)).eval ((a : ℕ) : ℤ)))).card
            ≤ ∑ _a : A, K :=
              Finset.sum_le_sum (fun a _ =>
                hK (δ 0) (δ 1) (δ 2) (-((Q P (δ 0)).eval ((a : ℕ) : ℤ))))
          _ = A.card * K := by simp [Finset.sum_const, smul_eq_mul]
    _ = (diffBox M).card * (A.card * K) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Pointwise-to-collision estimate**:
`#collisions ≤ (2M+1)³ · |A| · K`. -/
theorem collisionPairs_card_le_of_conicFiberBound (P : Polynomial ℤ) (M K : ℕ)
    (hA : A ⊆ Finset.Icc 1 M)
    (hK : ∀ d₀ d₁ d₂ rhs : ℤ,
      (conicPairs P A d₁ d₂ rhs).card ≤ K) :
    (collisionPairs (A := A) P).card ≤ (2 * M + 1) ^ 3 * A.card * K := by
  have h1 := collisionPairs_card_le_conicSum P M hA
  have h2 := conicSum_le_card_mul P A M K hK
  have h3 : (collisionPairs (A := A) P).card ≤
      (2 * M + 1) ^ 3 * (A.card * K) := by
    rw [← diffBox_card M]
    exact h1.trans h2
  calc (collisionPairs (A := A) P).card
      ≤ (2 * M + 1) ^ 3 * (A.card * K) := h3
    _ = (2 * M + 1) ^ 3 * A.card * K := by ring

/-! ## Trivial small-card case -/

theorem collisionPairs_card_le_pow_six (P : Polynomial ℤ) :
    (collisionPairs (A := A) P).card ≤ A.card ^ 6 := by
  classical
  have htot : (Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))).card =
      A.card ^ 6 := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    ring
  have hsub : collisionPairs (A := A) P ⊆
      (Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))) :=
    Finset.subset_univ _
  calc (collisionPairs (A := A) P).card
      ≤ (Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))).card :=
        Finset.card_le_card hsub
    _ = A.card ^ 6 := htot

/-- If `|A|³ ≤ Cb M^ε`, the trivial bound `|collisions| ≤ |A|⁶`
gives the target collision estimate. -/
theorem collision_bound_of_small_card (P : Polynomial ℤ) (M : ℕ) (ε Cb : ℝ)
    (hsmall : (A.card : ℝ) ^ 3 ≤ Cb * (M : ℝ) ^ ε) :
    ((collisionPairs (A := A) P).card : ℝ) ≤
      Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  have hcard : ((collisionPairs (A := A) P).card : ℝ) ≤ (A.card : ℝ) ^ 6 := by
    exact_mod_cast collisionPairs_card_le_pow_six (A := A) P
  have hA3 : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
  have hmul : (A.card : ℝ) ^ 3 * (A.card : ℝ) ^ 3 ≤
      (A.card : ℝ) ^ 3 * (Cb * (M : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_left hsmall hA3
  calc ((collisionPairs (A := A) P).card : ℝ)
      ≤ (A.card : ℝ) ^ 6 := hcard
    _ = (A.card : ℝ) ^ 3 * (A.card : ℝ) ^ 3 := by ring
    _ ≤ (A.card : ℝ) ^ 3 * (Cb * (M : ℝ) ^ ε) := hmul
    _ = Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring

/-! ## The frozen statement -/

/-- The set counted by the frozen statement. -/
def counted (P : Polynomial ℤ) (M H : ℕ)
    (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin z.1 - lin z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧
  ((lin z.1 - lin z.2).natAbs : ℝ) < 2 * (H : ℝ)

noncomputable instance countedDecidable (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (counted (A := A) P M H) :=
  fun z => Classical.propDecidable (counted P M H z)

theorem counted_filter_subset_collisionPairs (P : Polynomial ℤ) (M H : ℕ) :
    (univ.filter (counted (A := A) P M H)) ⊆ collisionPairs (A := A) P := by
  intro z hz
  rw [mem_collisionPairs]
  exact (Finset.mem_filter.mp hz).2.1

theorem counted_card_le_collisionPairs (P : Polynomial ℤ) (M H : ℕ) :
    (univ.filter (counted (A := A) P M H)).card ≤
      (collisionPairs (A := A) P).card :=
  Finset.card_le_card (counted_filter_subset_collisionPairs P M H)

theorem rpow_le_rpow_quarter_add {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    M ^ ε ≤ M ^ (1 / 4 + ε) := by
  apply Real.rpow_le_rpow_of_exponent_le hM
  linarith

/-- **Main assembly theorem**.  For each `(M,A)`, either the small-card
branch `|A|³ ≤ Cb M^ε` applies, or the summed conic-fibre bound
`conicSum ≤ Cb M^ε |A|³` applies.  Then the frozen statement follows with
constant `Cb` and exponent `1/4 + ε`. -/
theorem frozen_statement_of_conic_or_small (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (Cb : ℝ) (hCb : 0 < Cb) (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((A.card : ℝ) ^ 3 ≤ Cb * (M : ℝ) ^ ε) ∨
      ((conicSum P A M : ℝ) ≤ Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)) :
    ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ H : ℕ, 1 ≤ H →
      ((univ.filter (counted (A := A) P M H)).card : ℝ)
        ≤ Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by
  intro M hM A hA H hH
  have hcol : ((collisionPairs (A := A) P).card : ℝ) ≤
      Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    rcases hbound M hM A hA with hsmall | hsum
    · exact collision_bound_of_small_card P M ε Cb hsmall
    · exact le_trans (by exact_mod_cast collisionPairs_card_le_conicSum P M hA) hsum
  have hstep : ((univ.filter (counted (A := A) P M H)).card : ℝ) ≤
      ((collisionPairs (A := A) P).card : ℝ) := by
    exact_mod_cast counted_card_le_collisionPairs P M H
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hrpow : (M : ℝ) ^ ε ≤ (M : ℝ) ^ (1 / 4 + ε) :=
    rpow_le_rpow_quarter_add hM1 hε.le
  have hAcard : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
  have h1 : (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 ≤
      (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hrpow hAcard
  calc ((univ.filter (counted (A := A) P M H)).card : ℝ)
      ≤ ((collisionPairs (A := A) P).card : ℝ) := hstep
    _ ≤ Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := hcol
    _ = Cb * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by ring
    _ ≤ Cb * ((M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 hCb.le
    _ = Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by ring

/-- Corollary: on the whole range, the summed conic-fibre bound alone
implies the frozen statement. -/
theorem frozen_statement_of_conicSum_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (Cb : ℝ) (hCb : 0 < Cb) (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((conicSum P A M : ℝ) ≤ Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)) :
    ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ H : ℕ, 1 ≤ H →
      ((univ.filter (counted (A := A) P M H)).card : ℝ)
        ≤ Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by
  apply frozen_statement_of_conic_or_small P hP Cb hCb ε hε
  intro M hM A hA
  exact Or.inr (hbound M hM A hA)

end Blue3Assembly
