import Mathlib

/-!
# Blue3 第四层（修正版）：用 (wt, lin) 纤维上界压窗口计数

上一版走的是「δ 个数 × 单纤维」的分家路，常数是 `(2M+1)^3`，宽了三个数量级。
正确的骨架是对每个固定的 `x` 直接数 `y`：

* 好对里 `wt y = wt x`；
* 窗口条件 `H ≤ |lin x − lin y| < 2H` 把 `lin y` 限制在至多 `4H+1` 个整数上；
* 同一 `(wt x, lin y)` 下的 `y` 个数就是 `ψ(y) = (wt y, lin y)` 的纤维大小。

于是

    #好对 ≤ |A|³ · (4H+1) · K,

其中 `K` 是 `ψ` 的纤维上界。取 `H ≍ M^(1/4)`、`K = M^ε` 就正是目标形状
`C·M^(1/4+ε)·|A|³`。缺的那块（`K = M^ε`）要靠 cut 模块的碰撞估计补。
-/

namespace Blue3Fiber

open Finset Polynomial

variable {A : Finset ℕ}

/-- 加权和。 -/
def wt (P : Polynomial ℤ) (x : Fin 3 → A) : ℤ := ∑ i, P.eval ((x i : ℕ) : ℤ)

/-- 线性和。 -/
def lin (x : Fin 3 → A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

/-- 目标题里的好对。 -/
def good (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  Function.Injective z.1 ∧ Function.Injective z.2 ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin z.1 - lin z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧
  ((lin z.1 - lin z.2).natAbs : ℝ) < 2 * (H : ℝ)

noncomputable instance goodDecidable (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (good (A := A) P M H) :=
  fun z => Classical.propDecidable (good P M H z)

/-- 固定 `x` 时，`lin y` 只落在 `lin x ± 2H` 之内，至多 `4H+1` 个取值。 -/
theorem image_lin_card_le (P : Polynomial ℤ) (M H : ℕ) (x : Fin 3 → A) :
    (((univ.filter (good (A := A) P M H)).filter (fun z => z.1 = x)).image
        (fun z => lin z.2)).card ≤ 4 * H + 1 := by
  classical
  have hsub : (((univ.filter (good (A := A) P M H)).filter (fun z => z.1 = x)).image
        (fun z => lin z.2)) ⊆ Finset.Icc (lin x - 2 * (H : ℤ)) (lin x + 2 * (H : ℤ)) := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hgood, hx1⟩ := hz
    have hwin := hgood.2.2.2.2.2.2
    have hlin1 : lin z.1 = lin x := by rw [hx1]
    rw [hlin1] at hwin
    have hnat : (lin x - lin z.2).natAbs < 2 * H := by
      have hc : ((lin x - lin z.2).natAbs : ℝ) < 2 * (H : ℝ) := hwin
      exact_mod_cast hc
    have hle : ((lin x - lin z.2).natAbs : ℤ) ≤ 2 * (H : ℤ) := by exact_mod_cast hnat.le
    have hup : lin x - lin z.2 ≤ ((lin x - lin z.2).natAbs : ℤ) := Int.le_natAbs
    have hdn : -(lin x - lin z.2) ≤ ((lin x - lin z.2).natAbs : ℤ) := by
      have h := (Int.le_natAbs : -(lin x - lin z.2) ≤ ((-(lin x - lin z.2)).natAbs : ℤ))
      rwa [Int.natAbs_neg] at h
    simp only [Finset.mem_Icc]
    constructor <;> linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  omega

/-- 固定 `x` 的好对：`lin y` 至多 `4H+1` 个取值，每个取值下 `y` 不超过纤维上界 `K`。 -/
theorem fiber_x_card_le (P : Polynomial ℤ) (M H K : ℕ) (x : Fin 3 → A)
    (hK : ∀ v t : ℤ,
      (univ.filter (fun y : Fin 3 → A => wt (A := A) P y = v ∧ lin y = t)).card ≤ K) :
    ((univ.filter (good (A := A) P M H)).filter (fun z => z.1 = x)).card
      ≤ (4 * H + 1) * K := by
  classical
  set s : Finset ((Fin 3 → A) × (Fin 3 → A)) :=
    (univ.filter (good (A := A) P M H)).filter (fun z => z.1 = x) with hs
  have hsplit : s.card = ∑ t ∈ s.image (fun z => lin z.2),
      (s.filter (fun z => lin z.2 = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem _ hz)
  rw [hsplit]
  have hfib : ∀ t ∈ s.image (fun z => lin z.2),
      (s.filter (fun z => lin z.2 = t)).card ≤ K := by
    intro t _
    have himg : ((s.filter (fun z => lin z.2 = t)).image (fun z => z.2)) ⊆
        (univ.filter (fun y : Fin 3 → A => wt (A := A) P y = wt (A := A) P x ∧ lin y = t)) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨⟨hgood, hx1⟩, hlin⟩ := hz
      refine ⟨?_, hlin⟩
      have h1 : wt (A := A) P z.1 = wt (A := A) P z.2 := hgood.1
      rw [hx1] at h1
      exact h1.symm
    have hinj : (s.filter (fun z => lin z.2 = t)).card
        = ((s.filter (fun z => lin z.2 = t)).image (fun z => z.2)).card := by
      rw [Finset.card_image_of_injOn]
      intro z1 hz1 z2 hz2 heq
      have hz1s : z1 ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hz1)).1
      have hz2s : z2 ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hz2)).1
      have h1 : z1.1 = x := by
        rw [hs] at hz1s
        exact (Finset.mem_filter.mp hz1s).2
      have h2 : z2.1 = x := by
        rw [hs] at hz2s
        exact (Finset.mem_filter.mp hz2s).2
      exact Prod.ext (by rw [h1, h2]) heq
    rw [hinj]
    exact (Finset.card_le_card himg).trans (hK _ _)
  calc ∑ t ∈ s.image (fun z => lin z.2), (s.filter (fun z => lin z.2 = t)).card
      ≤ ∑ _t ∈ s.image (fun z => lin z.2), K := Finset.sum_le_sum hfib
    _ = (s.image (fun z => lin z.2)).card * K := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * H + 1) * K :=
        Nat.mul_le_mul_right K (image_lin_card_le P M H x)

/-- 汇总结论：`#好对 ≤ |A|³ · (4H+1) · K`。 -/
theorem card_good_le (P : Polynomial ℤ) (M H K : ℕ)
    (hK : ∀ v t : ℤ,
      (univ.filter (fun y : Fin 3 → A => wt (A := A) P y = v ∧ lin y = t)).card ≤ K) :
    (univ.filter (good (A := A) P M H)).card ≤ A.card ^ 3 * ((4 * H + 1) * K) := by
  classical
  have hsplit : (univ.filter (good (A := A) P M H)).card
      = ∑ x ∈ (univ : Finset (Fin 3 → A)),
          ((univ.filter (good (A := A) P M H)).filter (fun z => z.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun z _ => Finset.mem_univ _)
  rw [hsplit]
  calc ∑ x ∈ (univ : Finset (Fin 3 → A)),
        ((univ.filter (good (A := A) P M H)).filter (fun z => z.1 = x)).card
      ≤ ∑ _x ∈ (univ : Finset (Fin 3 → A)), (4 * H + 1) * K :=
        Finset.sum_le_sum (fun x _ => fiber_x_card_le P M H K x hK)
    _ = (univ : Finset (Fin 3 → A)).card * ((4 * H + 1) * K) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 3 * ((4 * H + 1) * K) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
/-! ### 补：`H` 自动有界

`lin` 差被 `3M` 卡住，所以窗口参数 `H > 3M` 时好对集合为空。
这条把冻结命题里「`H` 无上界」的漏洞补掉：窗口骨架只对 `H ≤ 3M` 有意义。
-/

/-- 坐标都在 `[1, M]` 时，`lin` 差被 `3M` 卡住。 -/
theorem lin_sub_natAbs_le (hA : A ⊆ Finset.Icc 1 M) (x y : Fin 3 → A) :
    ((lin x - lin y).natAbs : ℤ) ≤ 3 * (M : ℤ) := by
  have hcoord : ∀ (w : Fin 3 → A) (i : Fin 3),
      (1 : ℤ) ≤ ((w i : ℕ) : ℤ) ∧ ((w i : ℕ) : ℤ) ≤ (M : ℤ) := by
    intro w i
    have h := Finset.mem_Icc.mp (hA (w i).2)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hxle : lin x ≤ 3 * (M : ℤ) := by
    simp only [lin]
    calc ∑ i, ((x i : ℕ) : ℤ) ≤ ∑ _i : Fin 3, (M : ℤ) :=
          Finset.sum_le_sum (fun i _ => (hcoord x i).2)
      _ = 3 * (M : ℤ) := by simp [Finset.sum_const]
  have hyle : lin y ≤ 3 * (M : ℤ) := by
    simp only [lin]
    calc ∑ i, ((y i : ℕ) : ℤ) ≤ ∑ _i : Fin 3, (M : ℤ) :=
          Finset.sum_le_sum (fun i _ => (hcoord y i).2)
      _ = 3 * (M : ℤ) := by simp [Finset.sum_const]
  have hxge : 3 * (1 : ℤ) ≤ lin x := by
    simp only [lin]
    calc 3 * (1 : ℤ) = ∑ _i : Fin 3, (1 : ℤ) := by simp [Finset.sum_const]
      _ ≤ ∑ i, ((x i : ℕ) : ℤ) := Finset.sum_le_sum (fun i _ => (hcoord x i).1)
  have hyge : 3 * (1 : ℤ) ≤ lin y := by
    simp only [lin]
    calc 3 * (1 : ℤ) = ∑ _i : Fin 3, (1 : ℤ) := by simp [Finset.sum_const]
      _ ≤ ∑ i, ((y i : ℕ) : ℤ) := Finset.sum_le_sum (fun i _ => (hcoord y i).1)
  have hup : lin x - lin y ≤ 3 * (M : ℤ) := by linarith
  have hdn : -(3 * (M : ℤ)) ≤ lin x - lin y := by linarith
  have hle : ((lin x - lin y).natAbs : ℤ) ≤ 3 * (M : ℤ) := by omega
  exact hle

/-- `H > 3M` 时没有任何好对。 -/
theorem not_good_of_large_H (P : Polynomial ℤ) (M H : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) (hH : 3 * M < H) (z : (Fin 3 → A) × (Fin 3 → A)) :
    ¬ good (A := A) P M H z := by
  intro hz
  have hbound := lin_sub_natAbs_le (A := A) hA z.1 z.2
  have hlow := hz.2.2.2.2.2.1
  have hHM : (H : ℤ) ≤ ((lin z.1 - lin z.2).natAbs : ℤ) := by exact_mod_cast hlow
  have hH3 : (H : ℤ) ≤ 3 * (M : ℤ) := le_trans hHM hbound
  have hbig : 3 * (M : ℤ) < (H : ℤ) := by exact_mod_cast hH
  linarith
/-- 窗口骨架对**所有** `H` 成立：把窗口宽度换成 `min H (3M)`。

`H > 3M` 时好对为空，`H ≤ 3M` 时用 `(4H+1)`，两条合起来就是 `min` 版本。
-/
theorem card_good_le_min (P : Polynomial ℤ) (M H K : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (hK : ∀ v t : ℤ,
      (univ.filter (fun y : Fin 3 → A => wt (A := A) P y = v ∧ lin y = t)).card ≤ K) :
    (univ.filter (good (A := A) P M H)).card
      ≤ A.card ^ 3 * ((4 * min H (3 * M) + 1) * K) := by
  classical
  by_cases h : H ≤ 3 * M
  · rw [min_eq_left h]
    exact card_good_le P M H K hK
  · have hlt : 3 * M < H := Nat.lt_of_not_le h
    have hempty : (univ.filter (good (A := A) P M H)) = ∅ :=
      Finset.filter_false_of_mem (fun z _ hgood => not_good_of_large_H P M H hA hlt z hgood)
    have h0 : (univ.filter (good (A := A) P M H)).card = 0 := by rw [hempty]; simp
    rw [h0]
    exact Nat.zero_le _

end Blue3Fiber