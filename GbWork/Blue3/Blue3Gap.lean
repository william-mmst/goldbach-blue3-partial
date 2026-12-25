import Mathlib

/-!
# Blue3 gap: what the window buys and what it does not

This file records the sharpened counting skeleton for the remaining gap in the
Blue3 formalisation (`Blue3Assembly.lean`).

For a cubic `P`, `A ⊆ [1,M]` and `H ≥ 1`, the frozen statement counts pairs
`z = (x,y) ∈ A³ × A³` with

* `wt P x = wt P y`,
* `∀ i j, x i ≠ y j` (which forces the shift `δᵢ = xᵢ - yᵢ` to be nonzero),
* `H ≤ |lin x - lin y| < 2H` and `|lin x - lin y| > M^{1/4}`.

The key point formalised here is the **parameter count with a window**:

* fixing `D = lin x - lin y`, the two shifts `d₁ = δ₁`, `d₂ = δ₂` and the first
  coordinate `y₀ = a ∈ A`, the third shift is **determined**:
  `δ₀ = D - d₁ - d₂`;
* the remaining two coordinates `(y₁,y₂) ∈ A²` lie on the binary conic
  `Q_{d₁}(y₁) + Q_{d₂}(y₂) = -Q_{δ₀}(a)`;
* because `xᵢ ≠ yᵢ` for good pairs, only the **nondegenerate** fibres
  `d₁ ≠ 0`, `d₂ ≠ 0` are used (the all-zero fibre `d₁ = d₂ = 0, rhs = 0`
  contains all of `A × A`, so a pointwise bound valid for degenerate fibres
  can never be `≪ M^η`).

Hence, if every nondegenerate fibre has at most `K` solutions, then

    #good pairs in the window [H, 2H)
      ≤ (4H+1) · (2M+1)² · |A| · K.

This is the correct replacement of the `(2M+1)³ · |A| · K` count in
`Blue3Assembly.collisionPairs_card_le_of_conicFiberBound`, where no window was
used and degenerate fibres were not separated.

For dense `A` and `K ≪ M^η`, this gives the frozen bound
`C·M^{1/4+ε}·|A|³` as long as `H ≤ M^{1/4+ε-η}`, matching the paper-level
count `H · (2M)² · |A| · C(M)` at `H = M^{1/4}`.  It does **not** give the
global collision bound `M^ε |A|³` (summing over all `D` costs another `M`),
and it does not cover the windows with `H ≫ M^{1/4}` (for which `H` itself is
too large).  Those regimes require genuinely averaged information about the
fibres: for `P = X³` and `A = [1,M]`, the total collision count is the sixth
moment `∫ |Σ_{n≤M} e(α n³)|⁶ dα`, whose bound `≪ M^{13/4+ε}` is Vaughan's
theorem and whose conjectural `M^{3+ε}` bound is Hooley's conjecture.
-/

namespace Blue3Gap

open Finset Polynomial

variable {A : Finset ℕ}

/-! ## Difference polynomials and the good-pair set -/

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

theorem sum_Q_eval_dvec (P : Polynomial ℤ)
    (z : (Fin 3 → A) × (Fin 3 → A)) :
    (∑ i : Fin 3, (Q P (dvec z i)).eval ((z.2 i : ℕ) : ℤ)) =
      wt P z.1 - wt P z.2 := by
  simpa [wt, dvec] using
    (sum_Q_eval P
      (fun i : Fin 3 => ((z.1 i : ℕ) : ℤ))
      (fun i : Fin 3 => ((z.2 i : ℕ) : ℤ)))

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

/-! ## Binary conic fibres -/

/-- Pairs `(y₁,y₂) ∈ A × A` satisfying
`Q_{d₁}(y₁) + Q_{d₂}(y₂) = rhs`. -/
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

/-- The fibre `d₁ = d₂ = 0, rhs = 0` is the whole of `A × A`.  Consequently
the hypothesis of `Blue3Assembly.conicSum_le_card_mul` (which ranges over all
`d₁,d₂,rhs`) forces `K ≥ |A|²` and cannot express a bound `K ≪ M^η`. -/
theorem conicPairs_zero_zero_zero_card (P : Polynomial ℤ) (A : Finset ℕ) :
    (conicPairs P A 0 0 0).card = A.card ^ 2 := by
  classical
  have h : conicPairs P A 0 0 0 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro p
    rw [mem_conicPairs]
    simp [Q]
  rw [h, Finset.card_univ]
  simp [Fintype.card_prod, Fintype.card_coe, sq]

/-- All difference vectors with coordinates in `[-M,M]`. -/
noncomputable def diffBox (M : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ))

theorem dvec_mem_diffBox (M : ℕ) (hA : A ⊆ Finset.Icc 1 M)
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

/-- The nonzero shifts in `[-M,M]`.  Only these occur for good pairs. -/
def nzIcc (M : ℕ) : Finset ℤ :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0

theorem mem_nzIcc {M : ℕ} {d : ℤ} :
    d ∈ nzIcc M ↔ d ≠ 0 ∧ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  simp [nzIcc]

/-- Possible values of the signed linear difference `lin x - lin y` in the
frozen window (a generous interval containing `[-2H, 2H]`). -/
def windowD (H : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))

/-- Windowed conic sum: `D` ranges over the window, the shifts `d₁,d₂` over
the nonzero elements of `[-M,M]`, and the third shift `d₀` is eliminated as
`D - d₁ - d₂`. -/
noncomputable def windowConicSum (P : Polynomial ℤ) (A : Finset ℕ) (M H : ℕ) : ℕ :=
  ∑ D ∈ windowD H, ∑ d₁ ∈ nzIcc M, ∑ d₂ ∈ nzIcc M,
    ∑ a : A, (conicPairs P A d₁ d₂
      (-((Q P (D - d₁ - d₂)).eval ((a : ℕ) : ℤ)))).card

/-! ## Properties of good pairs -/

theorem dvec_ne_zero_of_counted {P : Polynomial ℤ} {M H : ℕ}
    {z : (Fin 3 → A) × (Fin 3 → A)} (hz : counted (A := A) P M H z) (i : Fin 3) :
    dvec z i ≠ 0 := by
  intro h0
  refine hz.2.1 i i (Subtype.ext ?_)
  simp only [dvec] at h0
  omega

theorem window_mem_of_counted {P : Polynomial ℤ} {M H : ℕ}
    {z : (Fin 3 → A) × (Fin 3 → A)} (hz : counted (A := A) P M H z) :
    lin z.1 - lin z.2 ∈ windowD H := by
  rw [windowD, Finset.mem_Icc]
  set D : ℤ := lin z.1 - lin z.2 with hDdef
  have hHn : H ≤ D.natAbs := by
    exact_mod_cast hz.2.2.2.1
  have h2n : D.natAbs < 2 * H := by
    have h : ((D.natAbs : ℕ) : ℝ) < ((2 * H : ℕ) : ℝ) := by
      calc ((D.natAbs : ℕ) : ℝ) < 2 * (H : ℝ) := hz.2.2.2.2
        _ = ((2 * H : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast h
  have h2le : D.natAbs ≤ 2 * H := Nat.le_of_lt h2n
  have habs : (|D| : ℤ) ≤ 2 * (H : ℤ) := by
    rw [Int.abs_eq_natAbs]
    have hcast : (D.natAbs : ℤ) ≤ ((2 * H : ℕ) : ℤ) := by exact_mod_cast h2le
    have hcast' : ((2 * H : ℕ) : ℤ) = 2 * (H : ℤ) := by push_cast; ring
    omega
  exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩

/-- The key tuple: the window value `D`, the two independent shifts and the
first coordinate of `y`. -/
def keyMap (z : (Fin 3 → A) × (Fin 3 → A)) :
    (ℤ × ℤ × ℤ × A) × (A × A) :=
  ((lin z.1 - lin z.2, dvec z 1, dvec z 2, z.2 0), (z.2 1, z.2 2))

theorem keyMap_injOn_counted (P : Polynomial ℤ) (M H : ℕ) :
    Set.InjOn (keyMap (A := A))
      ((univ.filter (counted (A := A) P M H)) : Set ((Fin 3 → A) × (Fin 3 → A))) := by
  intro z hz z' hz' h
  rw [Finset.mem_coe, Finset.mem_filter] at hz hz'
  have hD : lin z.1 - lin z.2 = lin z'.1 - lin z'.2 :=
    congrArg (fun q : (ℤ × ℤ × ℤ × A) × (A × A) => q.1.1) h
  have hd1 : dvec z 1 = dvec z' 1 :=
    congrArg (fun q : (ℤ × ℤ × ℤ × A) × (A × A) => q.1.2.1) h
  have hd2 : dvec z 2 = dvec z' 2 :=
    congrArg (fun q : (ℤ × ℤ × ℤ × A) × (A × A) => q.1.2.2.1) h
  have ha : z.2 0 = z'.2 0 :=
    congrArg (fun q : (ℤ × ℤ × ℤ × A) × (A × A) => q.1.2.2.2) h
  have hy1 : z.2 1 = z'.2 1 :=
    congrArg (fun q : (ℤ × ℤ × ℤ × A) × (A × A) => q.2.1) h
  have hy2 : z.2 2 = z'.2 2 :=
    congrArg (fun q : (ℤ × ℤ × ℤ × A) × (A × A) => q.2.2) h
  have hy : z.2 = z'.2 := by
    funext i
    fin_cases i
    · exact ha
    · exact hy1
    · exact hy2
  have hlin : lin z.1 = lin z'.1 := by
    rw [hy] at hD
    omega
  have hsum : dvec z 0 + dvec z 1 + dvec z 2 = lin z.1 - lin z.2 := by
    have h := sum_dvec_eq_lin_sub z
    rwa [Fin.sum_univ_three] at h
  have hsum' : dvec z' 0 + dvec z' 1 + dvec z' 2 = lin z'.1 - lin z'.2 := by
    have h := sum_dvec_eq_lin_sub z'
    rwa [Fin.sum_univ_three] at h
  have hd0 : dvec z 0 = dvec z' 0 := by omega
  have hd : dvec z = dvec z' := by
    funext i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hx : z.1 = z'.1 := by
    funext i
    apply Subtype.ext
    have hx1 := x_eq_y_add_dvec z i
    have hx2 := x_eq_y_add_dvec z' i
    have hyi : ((z.2 i : ℕ) : ℤ) = ((z'.2 i : ℕ) : ℤ) := by
      rw [congrFun hy i]
    have hdi : dvec z i = dvec z' i := congrFun hd i
    omega
  exact Prod.ext hx hy

/-! ## Windowed counting -/

/-- **Windowed assembly**: the frozen good pairs inject into the windowed
conic-fibre data, so their cardinality is at most `windowConicSum`. -/
theorem counted_card_le_windowConicSum (P : Polynomial ℤ) (M H : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) :
    (univ.filter (counted (A := A) P M H)).card ≤ windowConicSum P A M H := by
  classical
  let S := univ.filter (counted (A := A) P M H)
  let idx : Finset (ℤ × ℤ × ℤ × A) :=
    windowD H ×ˢ (nzIcc M ×ˢ (nzIcc M ×ˢ (Finset.univ : Finset A)))
  let fiber : (ℤ × ℤ × ℤ × A) → Finset (A × A) := fun q =>
    conicPairs P A q.2.1 q.2.2.1
      (-((Q P (q.1 - q.2.1 - q.2.2.1)).eval ((q.2.2.2 : ℕ) : ℤ)))
  let T : Finset ((ℤ × ℤ × ℤ × A) × (A × A)) :=
    idx.biUnion (fun q => (fiber q).image (fun p => (q, p)))
  have hinj : Set.InjOn (keyMap (A := A)) (S : Set ((Fin 3 → A) × (Fin 3 → A))) :=
    keyMap_injOn_counted P M H
  have hsub : S.image (keyMap (A := A)) ⊆ T := by
    intro q hq
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hq
    have hz : counted (A := A) P M H z := (Finset.mem_filter.mp hzS).2
    let D : ℤ := lin z.1 - lin z.2
    let d₁ : ℤ := dvec z 1
    let d₂ : ℤ := dvec z 2
    let a : A := z.2 0
    have hD : D ∈ windowD H := window_mem_of_counted hz
    have hmem := dvec_mem_diffBox M hA z
    rw [diffBox, Fintype.mem_piFinset] at hmem
    have hd₁box : d₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := hmem 1
    have hd₂box : d₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := hmem 2
    have hd₁ : d₁ ∈ nzIcc M := by
      rw [mem_nzIcc]
      exact ⟨dvec_ne_zero_of_counted hz 1, hd₁box⟩
    have hd₂ : d₂ ∈ nzIcc M := by
      rw [mem_nzIcc]
      exact ⟨dvec_ne_zero_of_counted hz 2, hd₂box⟩
    let q₀ : ℤ × ℤ × ℤ × A := (D, d₁, d₂, a)
    have hq₀ : q₀ ∈ idx := by
      simp only [idx, q₀, Finset.mem_product, hD, hd₁, hd₂, Finset.mem_univ,
        and_true]
    rw [Finset.mem_biUnion]
    refine ⟨q₀, hq₀, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(z.2 1, z.2 2), ?_, ?_⟩
    · rw [mem_conicPairs]
      have hsum : dvec z 0 + dvec z 1 + dvec z 2 = lin z.1 - lin z.2 := by
        have h := sum_dvec_eq_lin_sub z
        rwa [Fin.sum_univ_three] at h
      have hD0 : D - d₁ - d₂ = dvec z 0 := by
        simp only [D, d₁, d₂]
        omega
      have hQ := sum_Q_eval_dvec (A := A) P z
      rw [Fin.sum_univ_three, hz.1, sub_self] at hQ
      simp only [q₀, a, d₁, d₂, hD0]
      omega
    · rfl
  have hcard1 : S.card ≤ T.card := by
    calc S.card = (S.image (keyMap (A := A))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  have hcard2 : T.card ≤ ∑ q ∈ idx, (fiber q).card := by
    calc T.card ≤ ∑ q ∈ idx, ((fiber q).image (fun p => (q, p))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ idx, (fiber q).card :=
          Finset.sum_le_sum (fun q _ => Finset.card_image_le)
  have hsum : (∑ q ∈ idx, (fiber q).card) = windowConicSum P A M H := by
    simp [idx, fiber, windowConicSum, Finset.sum_product]
  exact hcard1.trans (hcard2.trans (le_of_eq hsum))

theorem windowD_card (H : ℕ) : (windowD H).card = 4 * H + 1 := by
  unfold windowD
  rw [Int.card_Icc]
  have hz : (2 * (H : ℤ) + 1 - -(2 * (H : ℤ))) = ((4 * H + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hz, Int.toNat_natCast]

theorem nzIcc_card_le (M : ℕ) : (nzIcc M).card ≤ 2 * M + 1 := by
  have hsub : nzIcc M ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro d hd
    exact (mem_nzIcc.mp hd).2
  calc (nzIcc M).card ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
        Finset.card_le_card hsub
    _ = 2 * M + 1 := by
        rw [Int.card_Icc]
        have hz : ((M : ℤ) + 1 - (-(M : ℤ))) = ((2 * M + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hz, Int.toNat_natCast]

/-- A pointwise bound `K` on **nondegenerate** binary fibres gives the
windowed estimate `(4H+1)(2M+1)²|A|K`. -/
theorem windowConicSum_le_card_mul (P : Polynomial ℤ) (A : Finset ℕ) (M H K : ℕ)
    (hK : ∀ d₁ d₂ rhs : ℤ, d₁ ≠ 0 → d₂ ≠ 0 →
      (conicPairs P A d₁ d₂ rhs).card ≤ K) :
    windowConicSum P A M H ≤ (4 * H + 1) * (2 * M + 1) ^ 2 * A.card * K := by
  unfold windowConicSum
  have hstep : ∀ D ∈ windowD H, ∀ d₁ ∈ nzIcc M, ∀ d₂ ∈ nzIcc M,
      (∑ a : A, (conicPairs P A d₁ d₂
        (-((Q P (D - d₁ - d₂)).eval ((a : ℕ) : ℤ)))).card) ≤ A.card * K := by
    intro D _ d₁ hd₁ d₂ hd₂
    have hd₁' : d₁ ≠ 0 := (mem_nzIcc.mp hd₁).1
    have hd₂' : d₂ ≠ 0 := (mem_nzIcc.mp hd₂).1
    calc ∑ a : A, (conicPairs P A d₁ d₂
            (-((Q P (D - d₁ - d₂)).eval ((a : ℕ) : ℤ)))).card
        ≤ ∑ _a : A, K := Finset.sum_le_sum (fun a _ => hK d₁ d₂ _ hd₁' hd₂')
      _ = A.card * K := by simp [Finset.sum_const, smul_eq_mul]
  calc ∑ D ∈ windowD H, ∑ d₁ ∈ nzIcc M, ∑ d₂ ∈ nzIcc M,
          ∑ a : A, (conicPairs P A d₁ d₂
            (-((Q P (D - d₁ - d₂)).eval ((a : ℕ) : ℤ)))).card
      ≤ ∑ D ∈ windowD H, ∑ d₁ ∈ nzIcc M, ∑ d₂ ∈ nzIcc M, A.card * K := by
        apply Finset.sum_le_sum
        intro D hD
        apply Finset.sum_le_sum
        intro d₁ hd₁
        apply Finset.sum_le_sum
        intro d₂ hd₂
        exact hstep D hD d₁ hd₁ d₂ hd₂
    _ = (windowD H).card * ((nzIcc M).card * ((nzIcc M).card * (A.card * K))) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * H + 1) * (2 * M + 1) ^ 2 * A.card * K := by
        rw [windowD_card H]
        have hnz := nzIcc_card_le M
        calc (4 * H + 1) * ((nzIcc M).card * ((nzIcc M).card * (A.card * K)))
            ≤ (4 * H + 1) * ((2 * M + 1) * ((2 * M + 1) * (A.card * K))) := by
              gcongr
          _ = (4 * H + 1) * (2 * M + 1) ^ 2 * A.card * K := by ring

/-- **Windowed fibre-bound theorem**: a uniform bound `K` on nondegenerate
binary conic fibres gives
`#good pairs in [H,2H) ≤ (4H+1)(2M+1)² |A| K`. -/
theorem counted_card_le_of_window_fiberBound
    (P : Polynomial ℤ) (M H K : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (hK : ∀ d₁ d₂ rhs : ℤ, d₁ ≠ 0 → d₂ ≠ 0 →
      (conicPairs P A d₁ d₂ rhs).card ≤ K) :
    (univ.filter (counted (A := A) P M H)).card ≤
      (4 * H + 1) * (2 * M + 1) ^ 2 * A.card * K :=
  (counted_card_le_windowConicSum P M H hA).trans
    (windowConicSum_le_card_mul P A M H K hK)

/-- **Real form**: if the parameter count `(4H+1)(2M+1)²K` fits under
`Cb · M^(1/4+ε) · |A|²`, then the frozen window bound follows.  In
particular this covers dense `A` and `H ≤ M^(1/4+ε-η)` when `K ≤ M^η`. -/
theorem counted_card_le_rpow_of_window
    (P : Polynomial ℤ) (M H K : ℕ) (ε Cb : ℝ) (hA : A ⊆ Finset.Icc 1 M)
    (_hCb : 0 ≤ Cb)
    (hK : ∀ d₁ d₂ rhs : ℤ, d₁ ≠ 0 → d₂ ≠ 0 →
      (conicPairs P A d₁ d₂ rhs).card ≤ K)
    (hsmall : (((4 * H + 1 : ℕ) * (2 * M + 1) ^ 2 * K : ℕ) : ℝ) ≤
      Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2) :
    ((univ.filter (counted (A := A) P M H)).card : ℝ) ≤
      Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by
  let B : ℕ := (4 * H + 1) * (2 * M + 1) ^ 2 * K
  have hnat : (univ.filter (counted (A := A) P M H)).card ≤ B * A.card := by
    have h := counted_card_le_of_window_fiberBound P M H K hA hK
    have heq : (4 * H + 1) * (2 * M + 1) ^ 2 * A.card * K = B * A.card := by
      simp only [B]
      ring
    rwa [heq] at h
  have hreal : ((univ.filter (counted (A := A) P M H)).card : ℝ) ≤
      (B : ℝ) * (A.card : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul] using h
  have hsmall' : (B : ℝ) ≤ Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2 := by
    simpa only [B] using hsmall
  have hAcard : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  calc ((univ.filter (counted (A := A) P M H)).card : ℝ)
      ≤ (B : ℝ) * (A.card : ℝ) := hreal
    _ ≤ (Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall' hAcard
    _ = Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by ring

end Blue3Gap
