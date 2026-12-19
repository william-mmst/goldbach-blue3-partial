import Mathlib

namespace GbWork

open Polynomial

variable {A : Finset ℕ} (P : Polynomial ℤ) (M H : ℕ)

def wt (x : Fin 3 → A) : ℤ := ∑ i, P.eval ((x i : ℕ) : ℤ)

def lin (x : Fin 3 → A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

def good (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  Function.Injective z.1 ∧ Function.Injective z.2 ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin z.1 - lin z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧
  ((lin z.1 - lin z.2).natAbs : ℝ) < 2 * (H : ℝ)

noncomputable instance goodDecidable (A : Finset ℕ) (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (good (A := A) P M H) := by
  intro z
  unfold good
  infer_instance

theorem card_total (A : Finset ℕ) :
    (Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))).card = A.card ^ 6 := by
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  ring

theorem card_good_le_total (A : Finset ℕ) :
    (Finset.univ.filter (good (A := A) P M H)).card ≤ A.card ^ 6 := by
  rw [← card_total A]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end GbWork