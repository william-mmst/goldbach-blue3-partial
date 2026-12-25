import Mathlib
import GbWork.Blue3.GaussConic
/-!
# 定型圆锥曲线：一个关联类里至多四个解

`X² + Y² = N` 的解 `(x,y)` 对应高斯整数 `z = x + iy`。
固定一个关联类（代表元 `w`），类中的元素只能是 `w, −w, iw, −iw`，
而解到 `ℤ[i]` 的映射是单射 —— 所以**一个关联类里至多四个解**。

配合 `#(↑N 的高斯除子类) ≤ τ(N)²`（待建），即得 `#解 ≤ 4·τ(N)²`。
-/

namespace GaussConic

open GaussianInt

/-- **一个关联类里至多四个解**。 -/
theorem fiber_card_le_four (w : GaussianInt)
    (S : Finset (ℤ × ℤ))
    (hassoc : ∀ p ∈ S, Associated (⟨p.1, p.2⟩ : GaussianInt) w) :
    S.card ≤ 4 := by
  classical
  have hmem : ∀ p ∈ S,
      (⟨p.1, p.2⟩ : GaussianInt) ∈
        ({w, -w, (⟨0, 1⟩ : GaussianInt) * w, -((⟨0, 1⟩ : GaussianInt) * w)} :
          Finset GaussianInt) := by
    intro p hp
    rcases associated_eq_four (hassoc p hp) with h | h | h | h <;> simp [h]
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) (S : Set (ℤ × ℤ)) := by
    intro a ha b hb heq
    exact toGauss_inj heq
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : (S.image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))) ⊆
      ({w, -w, (⟨0, 1⟩ : GaussianInt) * w, -((⟨0, 1⟩ : GaussianInt) * w)} :
        Finset GaussianInt) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hmem p hp
  have hcard4 : ({w, -w, (⟨0, 1⟩ : GaussianInt) * w, -((⟨0, 1⟩ : GaussianInt) * w)} :
      Finset GaussianInt).card ≤ 4 := by
    have heq : ({w, -w, (⟨0, 1⟩ : GaussianInt) * w, -((⟨0, 1⟩ : GaussianInt) * w)} :
        Finset GaussianInt) = {w} ∪ {-w} ∪ {(⟨0, 1⟩ : GaussianInt) * w} ∪
          {-((⟨0, 1⟩ : GaussianInt) * w)} := by
      ext x; simp
    rw [heq]
    have a := Finset.card_union_le ({w} : Finset GaussianInt) ({-w} : Finset GaussianInt)
    have b := Finset.card_union_le (({w} : Finset GaussianInt) ∪ {-w})
      ({(⟨0, 1⟩ : GaussianInt) * w} : Finset GaussianInt)
    have c := Finset.card_union_le (({w} : Finset GaussianInt) ∪ {-w} ∪ {(⟨0, 1⟩ : GaussianInt) * w})
      ({-((⟨0, 1⟩ : GaussianInt) * w)} : Finset GaussianInt)
    simp only [Finset.card_singleton] at a b c
    omega
  exact (Finset.card_le_card hsub).trans hcard4
/-- **按关联类分纤维的计数**：解集大小不超过 `4 × 类数`。 -/
theorem sq_add_sq_card_le_four_mul_classes
    (S : Finset (ℤ × ℤ)) (C : Finset GaussianInt)
    (hmaps : ∀ p ∈ S, ∃ w ∈ C, Associated (⟨p.1, p.2⟩ : GaussianInt) w) :
    S.card ≤ 4 * C.card := by
  classical
  set f : ℤ × ℤ → GaussianInt := fun p =>
    if hp : p ∈ S then Classical.choose (hmaps p hp) else Classical.arbitrary GaussianInt with hf
  have hfC : ∀ p ∈ S, f p ∈ C := by
    intro p hp
    simp only [hf, dif_pos hp]
    exact (Classical.choose_spec (hmaps p hp)).1
  have hfA : ∀ p ∈ S, Associated (⟨p.1, p.2⟩ : GaussianInt) (f p) := by
    intro p hp
    simp only [hf, dif_pos hp]
    exact (Classical.choose_spec (hmaps p hp)).2
  rw [Finset.card_eq_sum_card_fiberwise hfC]
  calc ∑ w ∈ C, (S.filter (fun p => f p = w)).card
      ≤ ∑ _w ∈ C, 4 := by
        refine Finset.sum_le_sum ?_
        intro w _
        exact fiber_card_le_four w _ (fun p hp => by
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          have hpe : f p = w := (Finset.mem_filter.mp hp).2
          rw [← hpe]
          exact hfA p hpS)
    _ = 4 * C.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end GaussConic