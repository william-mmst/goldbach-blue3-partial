import Mathlib

/-!
Scout artifact for `L-antimagic-graphs-biregular-bipartite-strongly-antimagic`
(status: proved by another contributor while this scout was running).

This file is NOT a proof of the frozen target.  It machine-checks the elementary
reduction that isolates the only hard residual statement:

* `IsStronglyAntimagic` implies `IsAntimagic` (`strong_imp_antimagic`);
* if a `d`-regular graph (`d ≥ 2`) is antimagic then it is strongly antimagic
  (`strongly_of_regular`) — the degree-order condition is vacuous, and the
  hypothesis `hreg` is exactly the statement of the already verified module
  `Conjectures.AntimagicGraphs.RegularGraphsComplete`;
* hence conclusions (1) and (2) of the target follow from `hreg` together with
  the single residual statement `hlt`: every `(s,t)`-biregular bipartite graph
  with `2 ≤ s < t` is strongly antimagic (`main_of_lt`).

The residual `s < t` case is the content of Yunfei Li, "Strongly antimagic
biregular bipartite graphs", hexagon:2612.07538v1 (11 pages, four case families).
-/

open SimpleGraph

namespace AntimagicBiregularReduction

/-- Standard 1-indexed antimagic labeling (definition copied from the target). -/
def IsAntimagic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : (Sym2 V → ℕ),
    Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)

/-- Strongly antimagic labeling (definition copied from the target). -/
def IsStronglyAntimagic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : (Sym2 V → ℕ),
    Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
    ∀ u v : V, G.degree u < G.degree v →
      (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e)

/-- Biregular bipartite graph (definition copied from the target). -/
def IsBiregularBipartite {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (s t : ℕ) (X Y : Finset V),
    2 ≤ s ∧ s ≤ t ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
    (∀ x ∈ X, G.degree x = s) ∧ (∀ y ∈ Y, G.degree y = t) ∧
    (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)

/-- One-subdivision graph (definition copied from the target). -/
def subdivOne {W : Type} (R : W → W → Prop) : SimpleGraph (W ⊕ ({ p : W × W // R p.1 p.2 } × Fin 1)) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl u, .inr (p, i) => (p.1.1 = u ∧ i.val = 0) ∨ (p.1.2 = u ∧ i.val = 0)
    | _, _ => False

/-- Every strongly antimagic graph is antimagic. -/
theorem strong_imp_antimagic {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsStronglyAntimagic G) : IsAntimagic G := by
  obtain ⟨f, hbij, hinj, _⟩ := h
  exact ⟨f, hbij, hinj⟩

/-- If `G` is `d`-regular (`d ≥ 2`) and antimagic, then it is strongly antimagic:
the strict degree-order condition is vacuous.  `hanti` is provided by
`Conjectures.AntimagicGraphs.RegularGraphsComplete`. -/
theorem strongly_of_regular {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (_hd : 2 ≤ d) (hG : G.IsRegularOfDegree d)
    (hanti : IsAntimagic G) : IsStronglyAntimagic G := by
  obtain ⟨f, hbij, hinj⟩ := hanti
  refine ⟨f, hbij, hinj, ?_⟩
  intro u v huv
  rw [hG u, hG v] at huv
  exact absurd huv (lt_irrefl d)

/-- Reduction: conclusions (1) and (2) of the target follow from the regular case
(`hreg`, the statement of the verified `RegularGraphsComplete` module) and the
single residual `s < t` case (`hlt`). -/
theorem main_of_lt
    (hreg : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      2 ≤ d → G.IsRegularOfDegree d → IsAntimagic G)
    (hlt : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ (s t : ℕ) (X Y : Finset V), 2 ≤ s ∧ s < t ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        (∀ x ∈ X, G.degree x = s) ∧ (∀ y ∈ Y, G.degree y = t) ∧
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)) →
        IsStronglyAntimagic G) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsStronglyAntimagic G) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsAntimagic G) := by
  have hstrong : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsStronglyAntimagic G := by
    intro V _ _ G _ hB
    obtain ⟨s, t, X, Y, hs, hst, hXY, hcov, hX, hY, hnoX, hnoY⟩ := hB
    by_cases heq : s = t
    · -- regular case: all vertices have degree `s`, so `RegularGraphsComplete` applies
      have hY' : ∀ y ∈ Y, G.degree y = s := by
        intro y hy
        rw [hY y hy, ← heq]
      have hregG : G.IsRegularOfDegree s := by
        intro v
        have hv : v ∈ X ∪ Y := by rw [hcov]; exact Finset.mem_univ v
        rcases Finset.mem_union.mp hv with h | h
        · exact hX v h
        · exact hY' v h
      exact strongly_of_regular hs hregG (hreg G s hs hregG)
    · -- residual case `s < t`
      have hlt' : s < t := lt_of_le_of_ne hst heq
      exact hlt G ⟨s, t, X, Y, hs, hlt', hXY, hcov, hX, hY, hnoX, hnoY⟩
  refine ⟨hstrong, ?_⟩
  intro V _ _ G _ hB
  exact strong_imp_antimagic (hstrong G hB)

end AntimagicBiregularReduction
