import Mathlib

/-!
# Blue3 第五层：把整道题归约成「三变量碰撞界」

冻结命题数的是带窗口、带坐标互异条件的「好对」。但好对集合是
`{z | wt z.1 = wt z.2}` 的子集，所以

    #好对 ≤ #(wt 碰撞对)。

而碰撞界如果长成 `C · M^ε · |A|³`，那么因为 `ε ≤ 1/4 + ε`、`M ≥ 1`，

    #好对 ≤ C · M^(1/4+ε) · |A|³

就正是冻结命题想要的形状（多出来的 `M^(1/4)` 是白送的余量）。

也就是说：**Blue3 的全部剩余内容 = 三变量碰撞界**。本文件把这句话机检化。
-/

namespace Blue3Reduce

open Finset Polynomial

variable {A : Finset ℕ}

/-- 加权和。 -/
def wt (P : Polynomial ℤ) (x : Fin 3 → A) : ℤ := ∑ i, P.eval ((x i : ℕ) : ℤ)

/-- 线性和。 -/
def lin (x : Fin 3 → A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

/-- 冻结命题里被计数的集合（注意：原题只要坐标互异，不要求每一侧单射）。 -/
def counted (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin z.1 - lin z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧
  ((lin z.1 - lin z.2).natAbs : ℝ) < 2 * (H : ℝ)

noncomputable instance countedDecidable (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (counted (A := A) P M H) :=
  fun z => Classical.propDecidable (counted P M H z)

/-- 碰撞对：只要 wt 相等。 -/
def collision (P : Polynomial ℤ) (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2

noncomputable instance collisionDecidable (P : Polynomial ℤ) :
    DecidablePred (collision (A := A) P) :=
  fun z => Classical.propDecidable (collision P z)

/-- 第一步：被计数的集合是碰撞对的子集。 -/
theorem counted_card_le_collision (P : Polynomial ℤ) (M H : ℕ) :
    (univ.filter (counted (A := A) P M H)).card
      ≤ (univ.filter (collision (A := A) P)).card := by
  classical
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact hz.1

/-- 指数记账：`M^ε ≤ M^(1/4+ε)`（`M ≥ 1`）。 -/
theorem rpow_le_rpow_quarter_add {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    M ^ ε ≤ M ^ (1 / 4 + ε) := by
  apply Real.rpow_le_rpow_of_exponent_le hM
  linarith

/-- **主归约**：只要三变量碰撞界 `#{wt 碰撞} ≤ Cb·M^ε·|A|³` 成立，
冻结命题（好对计数 `≤ C·M^(1/4+ε)·|A|³`）立刻成立。 -/
theorem counted_card_le_of_collision_bound (P : Polynomial ℤ) (M H : ℕ) (ε Cb : ℝ)
    (hM : 2 ≤ M) (hε : 0 < ε) (hCb : 0 ≤ Cb)
    (hcol : ((univ.filter (collision (A := A) P)).card : ℝ)
      ≤ Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
    ((univ.filter (counted (A := A) P M H)).card : ℝ)
      ≤ Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by
  classical
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hstep : ((univ.filter (counted (A := A) P M H)).card : ℝ)
      ≤ ((univ.filter (collision (A := A) P)).card : ℝ) := by
    exact_mod_cast counted_card_le_collision P M H
  have hrpow : (M : ℝ) ^ ε ≤ (M : ℝ) ^ (1 / 4 + ε) :=
    rpow_le_rpow_quarter_add hM1 hε.le
  have hAcard : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
  have h1 : (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 ≤ (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hrpow hAcard
  calc ((univ.filter (counted (A := A) P M H)).card : ℝ)
      ≤ ((univ.filter (collision (A := A) P)).card : ℝ) := hstep
    _ ≤ Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := hcol
    _ = Cb * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by ring
    _ ≤ Cb * ((M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 hCb
    _ = Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by ring

/-- **冻结命题的直接归约**：只要对每个 `(M, A)` 有三变量碰撞界，
冻结命题的全部量词结构（`∀ε ∃C ∀M ∀A ∀H`）都能兑现。 -/
theorem frozen_statement_of_collision_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (Cb : ℝ) (hCb : 0 < Cb) (ε : ℝ) (hε : 0 < ε)
    (hcol : ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((univ.filter (collision (A := A) P)).card : ℝ)
        ≤ Cb * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
    ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ H : ℕ, 1 ≤ H →
      ((univ.filter (counted (A := A) P M H)).card : ℝ)
        ≤ Cb * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 3 := by
  intro M hM A hA H hH
  exact counted_card_le_of_collision_bound (A := A) P M H ε Cb hM hε hCb.le
    (hcol M hM A hA)

end Blue3Reduce