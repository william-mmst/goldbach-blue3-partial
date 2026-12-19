import Mathlib

/-!
# Blue3 第一步：把「好对」重参数化成 (y, δ)

目标题（`L-goldbach-blue-power3-triple-defect-band`）数的是三元组对
  `(x, y) ∈ A³ × A³`：`wt x = wt y`、逐坐标全不相等、两边单射、
  线性差落在二进窗口 `[H, 2H)` 且模长超过 `M^(1/4)`。

这里做出真正有内容的结构性一步：把每一对映射到 **(y, δ)**，其中
`δ i = x i - y i`。这个映射在「好对」集合上是单射，于是

    好对的数量 ≤ (y, δ) 可达组合的数量。

后面的算术才在这个 (y, δ) 坐标里做（三次多项式的差可以线性化），
所以这层重参数化是整条 glue 的地基。
-/

namespace GbWork

open Finset Polynomial

variable {A : Finset ℕ}

/-- 加权和：三次多项式在三个坐标上的取值之和。 -/
def wt (P : Polynomial ℤ) (x : Fin 3 → A) : ℤ := ∑ i, P.eval ((x i : ℕ) : ℤ)

/-- 线性和：三个坐标之和。 -/
def lin (x : Fin 3 → A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

/-- 目标题里被计数的「好对」。 -/
def good (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 3 → A) × (Fin 3 → A)) : Prop :=
  wt P z.1 = wt P z.2 ∧
  (∀ i j, z.1 i ≠ z.2 j) ∧
  Function.Injective z.1 ∧ Function.Injective z.2 ∧
  ((M : ℝ) ^ (1 / 4 : ℝ) < ((lin z.1 - lin z.2).natAbs : ℝ)) ∧
  (H : ℝ) ≤ ((lin z.1 - lin z.2).natAbs : ℝ) ∧
  ((lin z.1 - lin z.2).natAbs : ℝ) < 2 * (H : ℝ)

/-- 好对是可判定的（语句里出现 `Finset.filter` 需要它；非计算用途）。 -/
noncomputable instance goodDecidable (P : Polynomial ℤ) (M H : ℕ) :
    DecidablePred (good (A := A) P M H) :=
  fun z => Classical.propDecidable (good P M H z)

/-- 坐标差向量。 -/
def delta (z : (Fin 3 → A) × (Fin 3 → A)) (i : Fin 3) : ℤ :=
  ((z.1 i : ℕ) : ℤ) - ((z.2 i : ℕ) : ℤ)

/-- 差向量之和就是线性差——这是窗口条件能翻译到 δ 上的原因。 -/
theorem sum_delta (z : (Fin 3 → A) × (Fin 3 → A)) :
    (∑ i, delta z i) = lin z.1 - lin z.2 := by
  simp only [delta, lin, Finset.sum_sub_distrib]

/-- 逐坐标全不相等，强于「δ 非零」：每一维都非零。 -/
theorem delta_ne_zero (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 3 → A) × (Fin 3 → A))
    (hz : good P M H z) (i : Fin 3) : delta z i ≠ 0 := by
  intro h
  have h' : ((z.1 i : ℕ) : ℤ) = ((z.2 i : ℕ) : ℤ) := sub_eq_zero.mp h
  exact hz.2.1 i i (by exact_mod_cast h')

/-- 好对 → (y, δ)。 -/
def vecOf (z : (Fin 3 → A) × (Fin 3 → A)) : (Fin 3 → A) × (Fin 3 → ℤ) :=
  (z.2, fun i => delta z i)

/-- 关键：重参数化在好对集合上是单射。 -/
theorem vecOf_injOn (P : Polynomial ℤ) (M H : ℕ) :
    Set.InjOn (vecOf (A := A)) {z | good (A := A) P M H z} := by
  intro z₁ _ z₂ _ h
  have h2 : z₁.2 = z₂.2 := congrArg Prod.fst h
  have hd : (fun i => delta z₁ i) = (fun i => delta z₂ i) := congrArg Prod.snd h
  have h1 : z₁.1 = z₂.1 := by
    funext i
    have hi : delta z₁ i = delta z₂ i := congrFun hd i
    simp only [delta] at hi
    have hb : ((z₁.2 i : ℕ) : ℤ) = ((z₂.2 i : ℕ) : ℤ) := by rw [h2]
    have hcast : ((z₁.1 i : ℕ) : ℤ) = ((z₂.1 i : ℕ) : ℤ) := by omega
    exact_mod_cast hcast
  exact Prod.ext h1 h2

/-- 于是好对的数量不超过它在 (y, δ) 空间里的像。 -/
theorem card_good_le_image (P : Polynomial ℤ) (M H : ℕ) :
    (univ.filter (good (A := A) P M H)).card
      = ((univ.filter (good (A := A) P M H)).image (vecOf (A := A))).card := by
  classical
  rw [Finset.card_image_of_injOn]
  intro z hz z' hz' h
  exact vecOf_injOn P M H (by simpa using hz) (by simpa using hz') h

/-- 最终形状：只要给出任何一个包住像的有限集合 K，好对数量就被 K 的大小控制。 -/
theorem card_good_le (P : Polynomial ℤ) (M H : ℕ)
    (K : Finset ((Fin 3 → A) × (Fin 3 → ℤ)))
    (hK : ∀ z, good (A := A) P M H z → vecOf (A := A) z ∈ K) :
    (univ.filter (good (A := A) P M H)).card ≤ K.card := by
  classical
  rw [card_good_le_image P M H]
  exact Finset.card_le_card (fun w hw => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact hK z (Finset.mem_filter.mp hz).2)

/-- 差向量作为独立函数，用于按 δ 切片。 -/
def dvec (z : (Fin 3 → A) × (Fin 3 → A)) : Fin 3 → ℤ := fun i => delta z i

/-- 计数按差向量切片：好对数量 = 各 δ 纤维大小之和。

这是全部后续估计的真正入口——固定 δ 之后，纤维里的条件变成
"三个 y 满足一条 wt 方程"，而那正是三次多项式差（关于 y 是二次）能施力的地方。
-/
theorem card_good_eq_sum_fiber (P : Polynomial ℤ) (M H : ℕ) :
    (univ.filter (good (A := A) P M H)).card
      = ∑ d ∈ ((univ.filter (good (A := A) P M H)).image (dvec (A := A))),
          ((univ.filter (good (A := A) P M H)).filter (fun z => dvec (A := A) z = d)).card := by
  classical
  refine Finset.card_eq_sum_card_fiberwise ?_
  intro z hz
  exact Finset.mem_image_of_mem _ hz

/-- 切片之后：每个 δ 纤维不超过「该 δ 下全部 y 组合」的数量，与 wt 方程无关。 -/
theorem fiber_le_ycount (P : Polynomial ℤ) (M H : ℕ) (d : Fin 3 → ℤ) :
    ((univ.filter (good (A := A) P M H)).filter (fun z => dvec (A := A) z = d)).card
      ≤ ((univ : Finset ((Fin 3 → A) × (Fin 3 → A))).filter
          (fun z => dvec (A := A) z = d)).card := by
  classical
  exact Finset.card_le_card (fun z hz => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.2)

/-! ### 第二层：把 wt 方程翻译成 (y, δ) 里的二次方程 -/

/-- 平移差的 Taylor 表达：`P(t+δ) - P(t) = ((taylor δ P) - P)(t)`。 -/
theorem eval_shift_sub_taylor (P : Polynomial ℤ) (t δ : ℤ) :
    P.eval (t + δ) - P.eval t = (P.taylor δ - P).eval t := by
  rw [Polynomial.eval_sub, Polynomial.taylor_apply, Polynomial.eval_comp]
  simp

/-- `taylor δ P - P` 的次数严格低于 `P`（首项相消）。 -/
theorem natDegree_taylor_sub_lt (P : Polynomial ℤ) (δ : ℤ) (hP : 1 ≤ P.natDegree) :
    (P.taylor δ - P).natDegree < (P.taylor δ).natDegree := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  have hq0 : (P.taylor δ) ≠ 0 := by
    intro h
    have h1 : (P.taylor δ).natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    rw [Polynomial.natDegree_taylor] at h1
    omega
  have hd : (P.taylor δ).degree = P.degree := by
    rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hP0,
      Polynomial.natDegree_taylor]
  have hlt : (P.taylor δ - P).degree < (P.taylor δ).degree :=
    Polynomial.degree_sub_lt_left hd hq0 (Polynomial.leadingCoeff_taylor δ P)
  rcases eq_or_ne (P.taylor δ - P) 0 with h0 | h0
  · rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_taylor]
    omega
  · exact (Polynomial.natDegree_lt_natDegree_iff h0).mpr hlt

/-- 三次（或更低）多项式的平移差关于 `y` 至多二次。 -/
theorem taylor_sub_natDegree_le_two (P : Polynomial ℤ) (hP : P.natDegree ≤ 3)
    (h1 : 1 ≤ P.natDegree) (δ : ℤ) :
    (P.taylor δ - P).natDegree ≤ 2 := by
  have hlt := natDegree_taylor_sub_lt P δ h1
  rw [Polynomial.natDegree_taylor] at hlt
  omega

/-- wt 差在 (y, δ) 坐标下的表达。 -/
theorem wt_diff_eq_sum_taylor (P : Polynomial ℤ) (z : (Fin 3 → A) × (Fin 3 → A)) :
    wt P z.1 - wt P z.2
      = ∑ i, (P.taylor (delta z i) - P).eval ((z.2 i : ℕ) : ℤ) := by
  simp only [wt]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hx : ((z.1 i : ℕ) : ℤ) = ((z.2 i : ℕ) : ℤ) + delta z i := by
    simp only [delta]; ring
  rw [hx, eval_shift_sub_taylor]

/-- 好对的 wt 条件，在 (y, δ) 坐标下就是「三个二次式取值之和为零」。 -/
theorem good_wt_sum_zero (P : Polynomial ℤ) (M H : ℕ) (z : (Fin 3 → A) × (Fin 3 → A))
    (hz : good P M H z) :
    ∑ i, (P.taylor (delta z i) - P).eval ((z.2 i : ℕ) : ℤ) = 0 := by
  rw [← wt_diff_eq_sum_taylor, hz.1, sub_self]

/-! ### 第三层：差向量落在盒子里，于是 δ 的可选值有限 -/

/-- `A ⊆ [1, M]` 时，每个坐标差都在 `[-M, M]` 内。 -/
theorem delta_mem_Icc (hA : A ⊆ Finset.Icc 1 M)
    (z : (Fin 3 → A) × (Fin 3 → A)) (i : Fin 3) :
    delta z i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  have hx := Finset.mem_Icc.mp (hA (z.1 i).2)
  have hy := Finset.mem_Icc.mp (hA (z.2 i).2)
  have hx1 : (1 : ℤ) ≤ ((z.1 i : ℕ) : ℤ) := by exact_mod_cast hx.1
  have hx2 : ((z.1 i : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hx.2
  have hy1 : (1 : ℤ) ≤ ((z.2 i : ℕ) : ℤ) := by exact_mod_cast hy.1
  have hy2 : ((z.2 i : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hy.2
  simp only [delta, Finset.mem_Icc]
  constructor <;> linarith

/-- 好对的差向量全部落在盒子里，所以可选 δ 只有 `(2M+1)^3` 个。 -/
theorem dvec_image_card_le (P : Polynomial ℤ) (M H : ℕ) (hA : A ⊆ Finset.Icc 1 M) :
    ((univ.filter (good (A := A) P M H)).image (dvec (A := A))).card ≤ (2 * M + 1) ^ 3 := by
  classical
  have hsub : ((univ.filter (good (A := A) P M H)).image (dvec (A := A)))
      ⊆ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
    intro f hf
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr (fun i => delta_mem_Icc (A := A) (M := M) hA z i)
  refine (Finset.card_le_card hsub).trans ?_
  have hcard : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Fintype.card_piFinset]
  simp only [hcard]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 第四层：三层拼起来——总数 ≤ δ 可选值数 × 单纤维上界 -/

/-- 只要每个 δ 纤维都不超过 `K`，好对总数就被 `(2M+1)^3 · K` 控制。

这就是整条 glue 的最终骨架：剩下的全部工作只是把 `K` 压到 `M^(1/4+ε)` 量级。 -/
theorem card_good_le_box_mul_fiber (P : Polynomial ℤ) (M H K : ℕ)
    (hA : A ⊆ Finset.Icc 1 M)
    (hK : ∀ d ∈ ((univ.filter (good (A := A) P M H)).image (dvec (A := A))),
      ((univ.filter (good (A := A) P M H)).filter (fun z => dvec (A := A) z = d)).card ≤ K) :
    (univ.filter (good (A := A) P M H)).card ≤ (2 * M + 1) ^ 3 * K := by
  classical
  rw [card_good_eq_sum_fiber]
  calc ∑ d ∈ ((univ.filter (good (A := A) P M H)).image (dvec (A := A))),
        ((univ.filter (good (A := A) P M H)).filter (fun z => dvec (A := A) z = d)).card
      ≤ ∑ _d ∈ ((univ.filter (good (A := A) P M H)).image (dvec (A := A))), K :=
        Finset.sum_le_sum hK
    _ = ((univ.filter (good (A := A) P M H)).image (dvec (A := A))).card * K := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * M + 1) ^ 3 * K :=
        Nat.mul_le_mul_right K (dvec_image_card_le P M H hA)
/-! ### 补：好对在同时置换两个三元组下不变

`wt`、`lin` 都是 `Fin 3` 上的求和，所以把两个三元组按**同一个**置换重排，
好对仍是好对。这条解释了为什么最终计数里天然带 `6` 的倍数因子，
也说明为什么必须靠「逐坐标互异」而不是位置来锁死配对。
-/
/-- 把 `Fin 3` 上的求和按置换重排不变。 -/
theorem wt_perm (P : Polynomial ℤ) (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → A) :
    wt (A := A) P (fun i => w (σ i)) = wt (A := A) P w := by
  simp only [wt]
  exact Equiv.sum_comp σ (fun i => P.eval ((w i : ℕ) : ℤ))

theorem lin_perm (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → A) :
    lin (A := A) (fun i => w (σ i)) = lin (A := A) w := by
  simp only [lin]
  exact Equiv.sum_comp σ (fun i => ((w i : ℕ) : ℤ))

/-- 好对在同时置换两个三元组下不变。 -/
theorem good_perm (P : Polynomial ℤ) (M H : ℕ) (σ : Equiv.Perm (Fin 3))
    (z : (Fin 3 → A) × (Fin 3 → A)) (hz : good P M H z) :
    good P M H (fun i => z.1 (σ i), fun i => z.2 (σ i)) := by
  classical
  have hlin : lin (A := A) (fun i => z.1 (σ i)) - lin (A := A) (fun i => z.2 (σ i))
      = lin (A := A) z.1 - lin (A := A) z.2 := by
    rw [lin_perm (A := A) σ z.1, lin_perm (A := A) σ z.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wt_perm (A := A) P σ z.1, wt_perm (A := A) P σ z.2]
    exact hz.1
  · intro i j
    exact hz.2.1 (σ i) (σ j)
  · intro i j hij
    exact σ.injective (hz.2.2.1 hij)
  · intro i j hij
    exact σ.injective (hz.2.2.2.1 hij)
  · rw [hlin]; exact hz.2.2.2.2.1
  · rw [hlin]; exact hz.2.2.2.2.2.1
  · rw [hlin]; exact hz.2.2.2.2.2.2
/-- 交换两个三元组：好对仍然成立（`wt` 相等是对称的，`|lin 差|` 取绝对值后不变）。 -/
theorem good_swap (P : Polynomial ℤ) (M H : ℕ)
    (z : (Fin 3 → A) × (Fin 3 → A)) (hz : good P M H z) :
    good P M H (z.2, z.1) := by
  classical
  have hnat : ((lin (A := A) z.2 - lin (A := A) z.1).natAbs)
      = ((lin (A := A) z.1 - lin (A := A) z.2).natAbs) := by
    rw [show lin (A := A) z.2 - lin (A := A) z.1
        = -(lin (A := A) z.1 - lin (A := A) z.2) by ring, Int.natAbs_neg]
  refine ⟨hz.1.symm, ?_, hz.2.2.2.1, hz.2.2.1, ?_, ?_, ?_⟩
  · intro i j
    exact (hz.2.1 j i).symm
  · rw [hnat]; exact hz.2.2.2.2.1
  · rw [hnat]; exact hz.2.2.2.2.2.1
  · rw [hnat]; exact hz.2.2.2.2.2.2

end GbWork