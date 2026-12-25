import Mathlib

/-!
# Stong's theorem on Hamilton decompositions of Cartesian products

Self-contained attack on the task
`L-abelian-cayley-hamilton-stong-cartesian-product`.

The exact predicate `HasHamiltonDecomp` from the task statement is reproduced
below.  The complete theorem is not proved in this file.  The file contains
proved structural lemmas (no unfinished proofs) which are the first steps of
the reduction in the task brief:

* `edgeNcard_of_hamDecomp`: a Hamilton decomposition into `k` cycles uses
  exactly `k * |V|` edges;
* `three_le_card_of_hamDecomp`: the underlying graph has at least three
  vertices;
* `two_mul_add_one_le_card_of_hamDecomp`: simplicity gives `2*k + 1 ≤ |V|`;
* `ceil_bound_of_three_le`: if `3 ≤ r ≤ s`, then
  `6 * ((s + r - 1) / r) ≤ 2*s + 4`, which absorbs the disjunct `3 ≤ r`
  into the ceiling-order disjunct once `2*s + 1 ≤ |V₂|` is used.
-/

open SimpleGraph

namespace Stong

/-- The exact `HasHamiltonDecomp` predicate of the task statement. -/
def HasHamiltonDecomp {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsHamiltonianCycle) ∧
    (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)

/-- A Hamilton decomposition into `k` cycles uses exactly `k * |V|` edges. -/
lemma edgeNcard_of_hamDecomp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (h : HasHamiltonDecomp G k) :
    G.edgeSet.ncard = k * Fintype.card V := by
  classical
  obtain ⟨u, c, hcyc, hdisj, hcov⟩ := h
  let s : Fin k → Finset (Sym2 V) := fun i => (c i).edges.toFinset
  have hs_card : ∀ i, (s i).card = Fintype.card V := by
    intro i
    rw [List.toFinset_card_of_nodup (hcyc i).isCycle.edges_nodup, Walk.length_edges,
      (hcyc i).length_eq]
  have hdisj' : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) s := by
    intro i _ j _ hij
    change Disjoint (s i) (s j)
    rw [Finset.disjoint_left]
    intro e hei hej
    exact hdisj i j hij e (List.mem_toFinset.mp hei) (List.mem_toFinset.mp hej)
  have hunion : G.edgeSet = ↑(Finset.univ.biUnion s) := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, s,
      List.mem_toFinset]
    constructor
    · exact hcov e
    · rintro ⟨i, hi⟩
      exact (c i).edges_subset_edgeSet hi
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj']
  have hsum : ∑ i : Fin k, (s i).card = ∑ _i : Fin k, Fintype.card V :=
    Finset.sum_congr rfl (fun i _ => hs_card i)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A nonempty Hamilton decomposition forces at least three vertices. -/
lemma three_le_card_of_hamDecomp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : HasHamiltonDecomp G k) :
    3 ≤ Fintype.card V := by
  obtain ⟨u, c, hcyc, _, _⟩ := h
  let i : Fin k := ⟨0, hk⟩
  have h3 : 3 ≤ (c i).length := (hcyc i).isCycle.three_le_length
  have heq : (c i).length = Fintype.card V := (hcyc i).length_eq
  omega

/-- A simple graph carrying a decomposition into `k ≥ 1` Hamilton cycles has at
least `2*k + 1` vertices (the brief's "simplicity forces |V| ≥ 2s + 1"). -/
lemma two_mul_add_one_le_card_of_hamDecomp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : HasHamiltonDecomp G k) :
    2 * k + 1 ≤ Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  have hn3 : 3 ≤ n := three_le_card_of_hamDecomp hk h
  have hE : G.edgeSet.ncard = k * n := by
    simpa [hn] using edgeNcard_of_hamDecomp h
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hEn : G.edgeSet.ncard ≤ n.choose 2 := by
    rw [h1]
    simpa [hn] using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  rw [Nat.choose_two_right] at hEn
  have hmod := Nat.div_add_mod (n * (n - 1)) 2
  have hmul : 2 * (k * n) ≤ n * (n - 1) := by omega
  have hcomm : n * (2 * k) = 2 * (k * n) := by ring
  have hnat : n * (2 * k) ≤ n * (n - 1) := by omega
  have hle : 2 * k ≤ n - 1 := Nat.le_of_mul_le_mul_left hnat (by omega)
  omega

/-- Arithmetic lemma: for `3 ≤ r ≤ s`, the ceiling of `s / r` satisfies
`6 * ⌈s/r⌉ ≤ 2 * s + 4`. -/
lemma ceil_bound_of_three_le {r s : ℕ} (hr : 3 ≤ r) (_hrs : r ≤ s) :
    6 * ((s + r - 1) / r) ≤ 2 * s + 4 := by
  have hrpos : 0 < r := by omega
  have h3q : s ≤ 3 * ((s + 2) / 3) := by
    have h := Nat.div_add_mod (s + 2) 3
    have hlt := Nat.mod_lt (s + 2) (by norm_num : 0 < 3)
    omega
  have hrq : 3 * ((s + 2) / 3) ≤ r * ((s + 2) / 3) := Nat.mul_le_mul_right _ hr
  have key : s ≤ r * ((s + 2) / 3) := le_trans h3q hrq
  have hdiv : (s + r - 1) / r ≤ (s + 2) / 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred hrpos]
    omega
  have h6 : 6 * ((s + 2) / 3) ≤ 2 * s + 4 := by omega
  omega

/-- Under `3 ≤ r`, the ceiling disjunct follows from `2*s + 1 ≤ n`; this is
the algebraic step eliminating the redundant disjunct `3 ≤ r` in Stong's
statement for simple graphs. -/
lemma fourth_of_three_le {r s n : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s)
    (hn : 2 * s + 1 ≤ n) :
    6 * ((s + r - 1) / r) ≤ n + 3 := by
  have h := ceil_bound_of_three_le hr hrs
  omega

/-- `HasHamiltonDecomp` is invariant under graph isomorphism. -/
lemma hasHamiltonDecomp_of_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HasHamiltonDecomp G k) : HasHamiltonDecomp H k := by
  classical
  obtain ⟨u, c, hcyc, hdisj, hcov⟩ := h
  refine ⟨fun i => e (u i), fun i => (c i).map e.toHom, ?_, ?_, ?_⟩
  · intro i
    exact (hcyc i).map e.bijective
  · intro i j hij ed hedi hedj
    rw [Walk.edges_map] at hedi hedj
    obtain ⟨e', he'i, rfl⟩ := List.mem_map.mp hedi
    have he'j : e' ∈ (c j).edges := by
      obtain ⟨e'', he''j, heq⟩ := List.mem_map.mp hedj
      exact (Sym2.map.injective e.injective) heq ▸ he''j
    exact hdisj i j hij e' he'i he'j
  · intro ed hed
    induction ed using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at hed
      have hsn : G.Adj (e.symm a) (e.symm b) := by
        rw [← e.map_rel_iff]
        simpa using hed
      have hmem : s(e.symm a, e.symm b) ∈ G.edgeSet :=
        (SimpleGraph.mem_edgeSet G).mpr hsn
      obtain ⟨i, hi⟩ := hcov _ hmem
      refine ⟨i, ?_⟩
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(e.symm a, e.symm b), hi, by simp⟩

/-- Cartesian product of graph isomorphisms. -/
def boxProdCongr {V₁ V₂ W₁ W₂ : Type}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    intro x y
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, boxProd_adj]
    change (G₂.Adj (e₁ a) (e₁ a') ∧ e₂ b = e₂ b' ∨ H₂.Adj (e₂ b) (e₂ b') ∧ e₁ a = e₁ a') ↔
      (G₁.Adj a a' ∧ b = b' ∨ H₁.Adj b b' ∧ a = a')
    rw [e₁.map_rel_iff, e₂.map_rel_iff]
    simp only [e₂.injective.eq_iff, e₁.injective.eq_iff]

/-- The exact conclusion-shaped statement of the platform task, recorded for
reference.  `StongStatement` is NOT proved in this file. -/
def StongStatement : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
    1 ≤ r → r ≤ s →
    HasHamiltonDecomp G₁ r → HasHamiltonDecomp G₂ s →
    (s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V₁) ∨
      6 * ((s + r - 1) / r) ≤ Fintype.card V₂ + 3) →
    HasHamiltonDecomp (SimpleGraph.boxProd G₁ G₂) (r + s)

/-- The core "one Hamilton cycle × a `2t`-regular Hamilton-decomposable
graph" statement to which the brief reduces the theorem by balanced grouping
of the `s` cycles.  This is also NOT proved in this file. -/
def StongCore : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (P : SimpleGraph V₁) (H : SimpleGraph V₂) (t : ℕ),
    1 ≤ t → HasHamiltonDecomp P 1 → HasHamiltonDecomp H t →
    (t ≤ 3 ∨ Even (Fintype.card V₁) ∨ 6 * t ≤ Fintype.card V₂ + 3) →
    HasHamiltonDecomp (SimpleGraph.boxProd P H) (t + 1)

end Stong
