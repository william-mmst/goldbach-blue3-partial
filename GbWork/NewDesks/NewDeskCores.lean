import Mathlib

/-!
# New-desk core statements: formalization audit (2026-12-22)

Copies of the statements/predicates of the four open research desks
(`chromatic-trees`, `antimagic-graphs`, `abelian-cayley-hamilton`,
`steiner-four-five-twenty-one`) exactly as given by the Goldbach API, with a
few definitional sanity lemmas checked by the Lean kernel (zero `sorry`).

Nothing here claims a proof of any open task; see notes_newdesk_cores.md.
-/

namespace GbWork.NewDeskCores

open SimpleGraph

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ## chromatic-trees (four/five-branching frontier) -/
section ChromaticTrees

def chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∑ c : (Fin n → Fin k),
    if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0

def OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
  ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k

def branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card

/-- With zero colours only the empty graph has a proper colouring. -/
theorem chromSymPoly_zero {n : ℕ} (T : SimpleGraph (Fin n)) :
    chromSymPoly T 0 = if n = 0 then 1 else 0 := by
  unfold chromSymPoly
  by_cases hn : n = 0
  · subst hn
    simp [chromSymPoly]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    simp [hn, chromSymPoly]

/-- `OrdinaryCSFEq` decides whether the two orders vanish. -/
theorem csfeq_zero_iff {n m : ℕ} {T : SimpleGraph (Fin n)} {T' : SimpleGraph (Fin m)}
    (h : OrdinaryCSFEq T T') : (n = 0 ↔ m = 0) := by
  have h0 := h 0
  rw [chromSymPoly_zero, chromSymPoly_zero] at h0
  by_cases hn : n = 0 <;> by_cases hm : m = 0
  · simp [hn, hm]
  · exfalso
    simp [hn, hm] at h0
  · exfalso
    simp [hn, hm] at h0
  · simp [hn, hm]

end ChromaticTrees

/-! ## antimagic-graphs -/
section AntimagicGraphs

def IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
  fun {V} _ _ G _ =>
    ∃ f : (Sym2 V → ℕ),
      Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)

def IsCaterpillar : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
  fun {V} _ _ G _ =>
    ∀ v : V, 2 ≤ G.degree v →
      (Finset.univ.filter (fun u : V => G.Adj v u ∧ 2 ≤ G.degree u)).card ≤ 2

def IsSpider : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
  fun {V} _ _ G _ =>
    (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤ 1

def IsEvenDegPath : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
  fun {V} _ _ G _ =>
    (∀ v : V, G.degree v % 2 = 0 →
      (Finset.univ.filter (fun u : V => G.Adj v u ∧ G.degree u % 2 = 0)).card ≤ 2) ∧
    2 * (Finset.univ.filter (fun v : V => G.degree v % 2 = 0)).card ≤
      (∑ v ∈ Finset.univ.filter (fun v : V => G.degree v % 2 = 0),
        (Finset.univ.filter (fun u : V => G.Adj v u ∧ G.degree u % 2 = 0)).card) + 2

end AntimagicGraphs

/-! ## abelian-cayley-hamilton -/
section AbelianCayleyHamilton

def HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
  fun {V} _ G k =>
    ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
      (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)

def IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
  fun {A} _ S k =>
    1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
    AddSubgroup.closure (S : Set A) = ⊤

/-- A valid generator set with `k ≥ 1` is nonempty. -/
theorem validCayleyGen_nonempty {A : Type} [AddCommGroup A] {S : Finset A} {k : ℕ}
    (h : IsValidCayleyGen S k) : S.Nonempty := by
  obtain ⟨hk, h0, hneg, hcard, hcl⟩ := h
  exact Finset.card_pos.mp (by omega)

/-- For symmetric `S` avoiding `0`, `addCayley S` is the difference graph `v - u ∈ S`. -/
theorem addCayley_adj_iff {A : Type} [AddCommGroup A] {S : Set A}
    (hsymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : A) ∉ S) (u v : A) :
    (SimpleGraph.addCayley S).Adj u v ↔ v - u ∈ S := by
  rw [SimpleGraph.addCayley_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · rwa [show v - u = -u + v by abel]
    · have h' : -(-v + u) ∈ S := hsymm _ h
      rwa [show v - u = -(-v + u) by abel]
  · intro h
    refine ⟨?_, Or.inl ?_⟩
    · intro huv
      apply h0
      have hv0 : v - u = 0 := by rw [huv, sub_self]
      rwa [hv0] at h
    · rwa [show -u + v = v - u by abel]

end AbelianCayleyHamilton

/-! ## steiner-four-five-twenty-one -/
section Steiner

def SteinerNonexistenceTarget : Prop :=
  ¬ ∃ blocks : Finset (Finset (Fin 21)),
    (∀ B ∈ blocks, B.card = 5) ∧
    (∀ T : Finset (Fin 21),
      T.card = 4 →
        ∃! B : Finset (Fin 21), B ∈ blocks ∧ T ⊆ B)

def SteinerOddCycleTarget : Prop :=
  ∀ a b : Fin 21, a ≠ b →
    ∀ P : Finset (Finset (Fin 21)),
      P.card = 684 →
      (∀ B ∈ P, B.card = 5 ∧ a ∉ B ∧ b ∉ B) →
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
      ∃ n : ℕ, ∃ q : Fin (2 * n + 3) → Finset (Fin 21),
        (∀ i, (q i).card = 4 ∧ a ∉ q i ∧ b ∉ q i ∧ ∀ B ∈ P, ¬ q i ⊆ B) ∧
        (∀ i, (q i ∩ q (i + 1)).card = 3)

end Steiner

end

end GbWork.NewDeskCores

#print axioms GbWork.NewDeskCores.chromSymPoly_zero
#print axioms GbWork.NewDeskCores.csfeq_zero_iff
#print axioms GbWork.NewDeskCores.validCayleyGen_nonempty
#print axioms GbWork.NewDeskCores.addCayley_adj_iff
