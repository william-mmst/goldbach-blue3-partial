import Mathlib

/-!
# Blue3 第六层：碰撞能量归约（Cauchy–Schwarz）

「delta 方法」的机检版：

* 把好对按第一个坐标分层：`#好对 = Σ_x #(层_x)`；
* Cauchy–Schwarz：`(#好对)² ≤ |A|³ · Σ_x #(层_x)²`；
* `Σ_x #(层_x)²` 是「同一个 `x` 下的解对数」能量 `E`。

于是 `#好对² ≤ |A|³ · E`。要证 `#好对 ≤ C·M^(1/4+ε)·|A|³`，
只需能量界 `E ≤ C²·M^(1/2+2ε)·|A|³`。
-/

namespace Blue3Energy

open Finset Polynomial

variable {A : Finset ℕ}

/-- 加权和。 -/
def wt (P : Polynomial ℤ) (x : Fin 3 → A) : ℤ := ∑ i, P.eval ((x i : ℕ) : ℤ)

/-- 线性和。 -/
def lin (x : Fin 3 → A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

/-- 被计数的集合。 -/
def counted (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin z.1 - lin z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧
  ((lin z.1 - lin z.2).natAbs : ℝ) < 2 * (H : ℝ)

noncomputable instance countedDecidable (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (counted (A := A) P M H) :=
  fun z => Classical.propDecidable (counted P M H z)

/-- **纤维 Cauchy–Schwarz**：`|S|² ≤ #(像) · #(碰撞对)`。 -/
theorem card_sq_le_image_mul_collisions {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (S : Finset γ) (f : γ → β) :
    S.card ^ 2 ≤ (S.image f).card *
      ((S ×ˢ S).filter (fun p : γ × γ => f p.1 = f p.2)).card := by
  classical
  set C : Finset (γ × γ) := (S ×ˢ S).filter (fun p : γ × γ => f p.1 = f p.2) with hC
  set fib : β → Finset γ := fun b => S.filter (fun a => f a = b) with hfib
  have hmaps : ∀ a ∈ S, f a ∈ S.image f := fun a ha => Finset.mem_image_of_mem f ha
  have hmapsC : ∀ p ∈ C, f p.1 ∈ S.image f := by
    intro p hp
    rw [hC] at hp
    exact hmaps p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  -- 每个 `b` 上，两个纤维的乘积是整个碰撞集在这一层的子集
  have hfib_le : ∀ b ∈ S.image f, (fib b).card ^ 2 ≤ (C.filter (fun p => f p.1 = b)).card := by
    intro b _
    have hsub : fib b ×ˢ fib b ⊆ C.filter (fun p => f p.1 = b) := by
      intro p hp
      simp only [hfib, hC, Finset.mem_product, Finset.mem_filter] at hp ⊢
      obtain ⟨⟨h1, hb1⟩, h2, hb2⟩ := hp
      exact ⟨⟨⟨h1, h2⟩, by rw [hb1, hb2]⟩, hb1⟩
    calc (fib b).card ^ 2 = (fib b ×ˢ fib b).card := by
          rw [Finset.card_product, sq]
      _ ≤ _ := Finset.card_le_card hsub
  -- Cauchy–Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S.image f)
    (f := fun b => (fib b).card) (g := fun _ => (1 : ℕ))
  have hcs' : (∑ b ∈ S.image f, (fib b).card) ^ 2
      ≤ (S.image f).card * ∑ b ∈ S.image f, (fib b).card ^ 2 := by
    have h := hcs
    have h1 : (∑ i ∈ S.image f, (fib i).card * 1) = ∑ i ∈ S.image f, (fib i).card := by simp
    have h2 : (∑ i ∈ S.image f, (1 : ℕ) ^ 2) = (S.image f).card := by simp
    rw [h1, h2] at h
    rw [Nat.mul_comm]
    exact h
  have hsum_le : ∑ b ∈ S.image f, (fib b).card ^ 2 ≤ C.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmapsC]
    exact Finset.sum_le_sum hfib_le
  have hsplit : S.card = ∑ b ∈ S.image f, (fib b).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsplit]
  calc (∑ b ∈ S.image f, (fib b).card) ^ 2
      ≤ (S.image f).card * ∑ b ∈ S.image f, (fib b).card ^ 2 := hcs'
    _ ≤ (S.image f).card * C.card := Nat.mul_le_mul_left _ hsum_le

/-- 主不等式：`#好对² ≤ |A|³ · E`。 -/
theorem counted_sq_le_energy (P : Polynomial ℤ) (M H : ℕ) :
    ((univ.filter (counted (A := A) P M H)).card) ^ 2
      ≤ (univ : Finset (Fin 3 → A)).card *
        (((univ.filter (counted (A := A) P M H)) ×ˢ
            (univ.filter (counted (A := A) P M H))).filter
          (fun p => p.1.1 = p.2.1)).card := by
  classical
  have h := card_sq_le_image_mul_collisions
    (S := univ.filter (counted (A := A) P M H)) (f := fun z => z.1)
  have himg : ((univ.filter (counted (A := A) P M H)).image (fun z => z.1)).card
      ≤ (univ : Finset (Fin 3 → A)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  exact h.trans (Nat.mul_le_mul_right _ himg)

end Blue3Energy
