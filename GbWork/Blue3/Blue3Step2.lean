import Mathlib
import GbWork.Blue3.Blue3Step1
namespace GbWork

open Polynomial

variable {A : Finset ℕ} (P : Polynomial ℤ) (M H : ℕ)

/-- 差向量 -/
def diff (z : (Fin 3 → A) × (Fin 3 → A)) : ℤ := lin z.1 - lin z.2

/-- 把 good 的计数按差向量切片求和 -/
theorem card_good_eq_sum_slices :
    (Finset.univ.filter (good (A := A) P M H)).card
      = ∑ d ∈ ((Finset.univ.filter (good (A := A) P M H)).image (diff (A := A))),
          ((Finset.univ.filter (good (A := A) P M H)).filter (fun z => diff (A := A) z = d)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ.filter (good (A := A) P M H)).image (diff (A := A))) (f := diff (A := A))]
  intro z hz
  exact Finset.mem_image_of_mem _ hz

/-- 每个切片不超过「同差向量」的全集大小 -/
theorem slice_le_diff_class (d : ℤ) :
    ((Finset.univ.filter (good (A := A) P M H)).filter (fun z => diff (A := A) z = d)).card
      ≤ ((Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))).filter (fun z => diff (A := A) z = d)).card := by
  classical
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact hz.2

end GbWork