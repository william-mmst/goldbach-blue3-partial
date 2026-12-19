import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

/-!
# Blue3 第七层：把同一套方法降到 d = 2，用已验证的 cut 模块一次证出来

Blue3（d = 3）卡在「三变量碰撞界」。这里验证整套方法论是对的：
把维度降到 d = 2，碰撞界正好是已核验的 cut 模块
`Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b` 提供的，于是同形状的界
可以直接证出来。

这既是对 Step5 归约的实证检验，也给出 d = 3 版本需要的模板：
d = 2 时 `#碰撞 ≤ C·M^ε·|A|²` 是可用的；d = 3 缺的正是对应的
`#碰撞 ≤ C·M^ε·|A|³`。
-/

namespace Blue3D2

open Finset Polynomial

variable {A : Finset ℕ}

/-- 二变量加权和（与 cut 模块里的写法一致）。 -/
def wt2 (P : Polynomial ℤ) (x : Fin 2 → A) : ℤ :=
  ∑ i, Polynomial.eval ((x i : ℕ) : ℤ) P

/-- 二变量线性和。 -/
def lin2 (x : Fin 2 → A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

/-- 二变量版本的「被计数的集合」。 -/
def counted2 (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 2 → A) × (Fin 2 → A)) : Prop :=
  wt2 P z.1 = wt2 P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin2 z.1 - lin2 z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin2 z.1 - lin2 z.2).natAbs : ℝ) ∧
  ((lin2 z.1 - lin2 z.2).natAbs : ℝ) < 2 * (H : ℝ)

noncomputable instance counted2Decidable (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (counted2 (A := A) P M H) :=
  fun z => Classical.propDecidable (counted2 P M H z)

/-- 被计数的集合是碰撞对的子集。 -/
theorem counted2_le_collision (P : Polynomial ℤ) (M H : ℕ) :
    ((univ.filter (counted2 (A := A) P M H)).card : ℝ)
      ≤ (((univ : Finset ((Fin 2 → A) × (Fin 2 → A))).filter
          (fun z => wt2 (A := A) P z.1 = wt2 (A := A) P z.2)).card : ℝ) := by
  classical
  have h : (univ.filter (counted2 (A := A) P M H)).card
      ≤ ((univ : Finset ((Fin 2 → A) × (Fin 2 → A))).filter
          (fun z => wt2 (A := A) P z.1 = wt2 (A := A) P z.2)).card := by
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.1
  exact_mod_cast h

/-- 指数记账：`M^(ε/2) ≤ M^(1/4+ε)`。 -/
theorem rpow_half_le {M : ℝ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    M ^ (ε / 2) ≤ M ^ (1 / 4 + ε) := by
  apply Real.rpow_le_rpow_of_exponent_le hM
  linarith

/-- **d = 2 版的 Blue3**：同一形状的界，靠 cut 模块的碰撞界直接得到。 -/
theorem blue3_analogue_d2 (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ∀ H : ℕ, 1 ≤ H →
      ((univ.filter (counted2 (A := A) P M H)).card : ℝ)
        ≤ C * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2 := by
  obtain ⟨C, hC, hcut⟩ :=
    Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P hP (ε / 2) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA H hH
  have hcol := hcut M hM A hA
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hrpow : (M : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ (1 / 4 + ε) := rpow_half_le hM1 hε
  have hAcard : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := by positivity
  have hstep := counted2_le_collision (A := A) P M H
  have hmono := mul_le_mul_of_nonneg_right hrpow hAcard
  calc ((univ.filter (counted2 (A := A) P M H)).card : ℝ)
      ≤ (((univ : Finset ((Fin 2 → A) × (Fin 2 → A))).filter
          (fun z => wt2 (A := A) P z.1 = wt2 (A := A) P z.2)).card : ℝ) := hstep
    _ ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := hcol
    _ ≤ C * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2 := by
        have h1 : C * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2)
            ≤ C * ((M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmono hC.le
        calc C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2
            = C * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) := by ring
          _ ≤ C * ((M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2) := h1
          _ = C * (M : ℝ) ^ (1 / 4 + ε) * (A.card : ℝ) ^ 2 := by ring

end Blue3D2
