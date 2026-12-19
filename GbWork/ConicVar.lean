import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 圆锥曲线的变量代换、单射性与计数不变性

对整数系数 `A B C D E`，考虑圆锥曲线

    A x² + B x + C y² + D y + E = 0

以及变量代换

    u = 2 A x + B,     v = 4 A C y + 2 A D.

本文件形式化 Blue3 归约链中「配方 + 变量代换 + 计数」这一步：

* `conic_canonical`：配方恒等式
  `4AC·u² + v² − N′ = 16A²C·(Ax² + Bx + Cy² + Dy + E)`；
* `conic_eq_iff`：当 `A ≠ 0`、`C ≠ 0` 时，消去非零因子 `16A²C`，
  原曲线方程等价于规范方程 `4AC·u² + v² = N′`，其中
  `N′ = 4AC(B² − 4AE) + 4A²D²`；
* `u_injective` / `v_injective`：两个分量分别关于 `x`、`y` 单射；
* `varMap_injective`：`(x,y) ↦ (u,v)` 在整个 `ℤ × ℤ` 上单射；
* `varMap_mapsTo` / `varMap_surjOn` / `varMap_bijOn` / `image_conicSol_eq_targetSet`：
  该映射把曲线整数解集**双射**到
  `{ (u,v) : 4AC·u² + v² = N′ }` 与同余类
  `u ≡ B (mod 2A)`、`v ≡ 2AD (mod 4AC)` 的交集上；
* `mem_conicSol_iff_varMap_mem_targetSet`：上述双射的逐点判定形式；
* `card_image_varMap`：有限解集 `S` 的像与原集等势（计数不变性）。

本文件不依赖 `GbWork.ConicBound`，配方恒等式在此独立重证。
-/

namespace ConicVar

/-! ### 定义 -/

/-- 原圆锥曲线左端的二次式 `Ax² + Bx + Cy² + Dy + E`。 -/
def conicForm (A B C D E x y : ℤ) : ℤ :=
  A * x ^ 2 + B * x + C * y ^ 2 + D * y + E

/-- 代换后的规范二次型 `4AC·u² + v²`。 -/
def quadForm (A C : ℤ) (q : ℤ × ℤ) : ℤ :=
  4 * A * C * q.1 ^ 2 + q.2 ^ 2

/-- 规范方程右端的常数 `N′ = 4AC(B² − 4AE) + 4A²D²`。 -/
def conicN (A B C D E : ℤ) : ℤ :=
  4 * A * C * (B ^ 2 - 4 * A * E) + 4 * A ^ 2 * D ^ 2

/-- 变量代换 `(x,y) ↦ (u,v) = (2Ax+B, 4ACy+2AD)`。 -/
def varMap (A B C D : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (2 * A * p.1 + B, 4 * A * C * p.2 + 2 * A * D)

/-- 圆锥曲线的整数解集 `{(x,y) ∈ ℤ² : Ax² + Bx + Cy² + Dy + E = 0}`。 -/
def conicSol (A B C D E : ℤ) : Set (ℤ × ℤ) :=
  {p | conicForm A B C D E p.1 p.2 = 0}

/-- 规范方程 `4AC·u² + v² = N′` 的整数解集。 -/
def quadSol (A B C D E : ℤ) : Set (ℤ × ℤ) :=
  {q | quadForm A C q = conicN A B C D E}

/-- 目标集合：规范方程的解，且满足两条同余条件
`u ≡ B (mod 2A)`、`v ≡ 2AD (mod 4AC)`。 -/
def targetSet (A B C D E : ℤ) : Set (ℤ × ℤ) :=
  {q | quadForm A C q = conicN A B C D E ∧
       q.1 ≡ B [ZMOD 2 * A] ∧ q.2 ≡ 2 * A * D [ZMOD 4 * A * C]}

/-! ### 配方恒等式与方程等价 -/

/-- **配方恒等式**：
`4AC(2Ax+B)² + (4ACy+2AD)² − N′ = 16A²C·(Ax² + Bx + Cy² + Dy + E)`。 -/
theorem conic_canonical (A B C D E x y : ℤ) :
    4 * A * C * (2 * A * x + B) ^ 2 + (4 * A * C * y + 2 * A * D) ^ 2
        - (4 * A * C * (B ^ 2 - 4 * A * E) + 4 * A ^ 2 * D ^ 2)
      = 16 * A ^ 2 * C * (A * x ^ 2 + B * x + C * y ^ 2 + D * y + E) := by
  ring_nf

/-- **方程等价**：当 `A ≠ 0`、`C ≠ 0` 时，系数 `16A²C` 非零，可以消去，
于是原方程 `Ax² + Bx + Cy² + Dy + E = 0` 等价于
`4AC(2Ax+B)² + (4ACy+2AD)² = 4AC(B² − 4AE) + 4A²D²`。 -/
theorem conic_eq_iff {A B C D E x y : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) :
    A * x ^ 2 + B * x + C * y ^ 2 + D * y + E = 0 ↔
      4 * A * C * (2 * A * x + B) ^ 2 + (4 * A * C * y + 2 * A * D) ^ 2
        = 4 * A * C * (B ^ 2 - 4 * A * E) + 4 * A ^ 2 * D ^ 2 := by
  have hcoef : (16 : ℤ) * A ^ 2 * C ≠ 0 := by
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
    exact mul_ne_zero (mul_ne_zero (by decide : (16 : ℤ) ≠ 0) hA2) hC
  have hid := conic_canonical A B C D E x y
  constructor
  · intro h
    rw [h, mul_zero] at hid
    linarith
  · intro h
    have hzero : 16 * A ^ 2 * C * (A * x ^ 2 + B * x + C * y ^ 2 + D * y + E) = 0 := by
      rw [← hid, h]
      ring
    exact (mul_eq_zero.mp hzero).resolve_left hcoef

/-- 用定义 `conicSol`、`quadSol`、`varMap` 包装的方程等价：
`p` 是曲线整数解当且仅当 `varMap p` 是规范方程的整数解。 -/
theorem conicSol_iff_quadSol {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) (p : ℤ × ℤ) :
    p ∈ conicSol A B C D E ↔ varMap A B C D p ∈ quadSol A B C D E := by
  obtain ⟨x, y⟩ := p
  exact conic_eq_iff hA hC

/-! ### 变量代换的单射性 -/

/-- 第一分量 `u = 2Ax + B` 关于 `x` 单射（`A ≠ 0`）。 -/
theorem u_injective {A B x x' : ℤ} (hA : A ≠ 0)
    (h : 2 * A * x + B = 2 * A * x' + B) : x = x' := by
  have h2A : (2 : ℤ) * A ≠ 0 := mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hA
  apply mul_left_cancel₀ h2A
  linarith

/-- 第二分量 `v = 4ACy + 2AD` 关于 `y` 单射（`A * C ≠ 0`）。 -/
theorem v_injective {A C D y y' : ℤ} (hAC : A * C ≠ 0)
    (h : 4 * A * C * y + 2 * A * D = 4 * A * C * y' + 2 * A * D) : y = y' := by
  have h4AC : (4 : ℤ) * A * C ≠ 0 := by
    have h1 : (4 : ℤ) * A * C = 4 * (A * C) := by ring
    rw [h1]
    exact mul_ne_zero (by decide : (4 : ℤ) ≠ 0) hAC
  apply mul_left_cancel₀ h4AC
  linarith

/-- 第二分量单射的 `A ≠ 0`、`C ≠ 0` 版本。 -/
theorem v_injective_of_ne_zero {A C D y y' : ℤ} (hA : A ≠ 0) (hC : C ≠ 0)
    (h : 4 * A * C * y + 2 * A * D = 4 * A * C * y' + 2 * A * D) : y = y' :=
  v_injective (mul_ne_zero hA hC) h

/-- **整体单射**：当 `A ≠ 0`、`C ≠ 0` 时，
`(x,y) ↦ (2Ax+B, 4ACy+2AD)` 在整个 `ℤ × ℤ` 上单射。 -/
theorem varMap_injective {A B C D : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) :
    Function.Injective (varMap A B C D) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 : 2 * A * x + B = 2 * A * x' + B := congrArg Prod.fst h
  have h2 : 4 * A * C * y + 2 * A * D = 4 * A * C * y' + 2 * A * D := congrArg Prod.snd h
  exact Prod.ext (u_injective hA h1) (v_injective (mul_ne_zero hA hC) h2)

/-- 整体单射的 `InjOn` 形式：在任意点集上单射。 -/
theorem varMap_injOn {A B C D : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) (s : Set (ℤ × ℤ)) :
    Set.InjOn (varMap A B C D) s :=
  (varMap_injective hA hC).injOn

/-! ### 像自动落入同余类 -/

/-- `u = 2Ax + B` 自动满足同余 `u ≡ B (mod 2A)`。 -/
theorem varMap_fst_modEq (A B x : ℤ) :
    2 * A * x + B ≡ B [ZMOD 2 * A] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-x, by ring⟩

/-- `v = 4ACy + 2AD` 自动满足同余 `v ≡ 2AD (mod 4AC)`。 -/
theorem varMap_snd_modEq (A C D y : ℤ) :
    4 * A * C * y + 2 * A * D ≡ 2 * A * D [ZMOD 4 * A * C] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-y, by ring⟩

/-! ### 解集之间的双射 -/

/-- 变量代换把曲线整数解集映入目标集合。 -/
theorem varMap_mapsTo {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) :
    Set.MapsTo (varMap A B C D) (conicSol A B C D E) (targetSet A B C D E) := by
  rintro ⟨x, y⟩ hp
  have h : conicForm A B C D E x y = 0 := hp
  refine ⟨?_, varMap_fst_modEq A B x, varMap_snd_modEq A C D y⟩
  have h' := (conic_eq_iff hA hC).mp h
  simpa [quadForm, conicN, varMap] using h'

/-- **满射到目标集合**：规范方程 `4AC·u² + v² = N′` 的整数解 `(u,v)`，
只要满足同余条件 `u ≡ B (mod 2A)`、`v ≡ 2AD (mod 4AC)`，
就来自原曲线的某个整数解 `(x,y)`。 -/
theorem varMap_surjOn {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) :
    Set.SurjOn (varMap A B C D) (conicSol A B C D E) (targetSet A B C D E) := by
  rintro ⟨u, v⟩ ⟨hq, hu, hv⟩
  obtain ⟨x, hx⟩ := Int.modEq_iff_add_fac.mp (show B ≡ u [ZMOD 2 * A] from hu.symm)
  obtain ⟨y, hy⟩ := Int.modEq_iff_add_fac.mp (show 2 * A * D ≡ v [ZMOD 4 * A * C] from hv.symm)
  have hx' : 2 * A * x + B = u := by rw [hx]; ring
  have hy' : 4 * A * C * y + 2 * A * D = v := by rw [hy]; ring
  refine ⟨(x, y), ?_, ?_⟩
  · show conicForm A B C D E x y = 0
    apply (conic_eq_iff hA hC).mpr
    rw [hx', hy']
    simpa [quadForm, conicN] using hq
  · show varMap A B C D (x, y) = (u, v)
    simp only [varMap, Prod.mk.injEq]
    exact ⟨hx', hy'⟩

/-- **核心双射**：当 `A ≠ 0`、`C ≠ 0` 时，变量代换
`(x,y) ↦ (2Ax+B, 4ACy+2AD)` 把原曲线的整数解集双射到
`{(u,v) : 4AC·u² + v² = N′}` 与两条同余类
`u ≡ B (mod 2A)`、`v ≡ 2AD (mod 4AC)` 的交集上。 -/
theorem varMap_bijOn {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) :
    Set.BijOn (varMap A B C D) (conicSol A B C D E) (targetSet A B C D E) :=
  ⟨varMap_mapsTo hA hC, (varMap_injective hA hC).injOn, varMap_surjOn hA hC⟩

/-- 双射的像集形式：曲线整数解集在 `varMap` 下的像恰为目标集合。 -/
theorem image_conicSol_eq_targetSet {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0) :
    varMap A B C D '' conicSol A B C D E = targetSet A B C D E := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact varMap_mapsTo hA hC hp
  · intro hq
    obtain ⟨p, hp, rfl⟩ :=
      varMap_surjOn (A := A) (B := B) (C := C) (D := D) (E := E) hA hC hq
    exact ⟨p, hp, rfl⟩

/-- 逐点判定形式：`(x,y)` 是曲线整数解当且仅当它的像落入目标集合。 -/
theorem mem_conicSol_iff_varMap_mem_targetSet {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0)
    (p : ℤ × ℤ) :
    p ∈ conicSol A B C D E ↔ varMap A B C D p ∈ targetSet A B C D E := by
  constructor
  · intro hp
    exact varMap_mapsTo hA hC hp
  · intro hq
    obtain ⟨q, hqconic, hqp⟩ :=
      varMap_surjOn (A := A) (B := B) (C := C) (D := D) (E := E) hA hC hq
    have hEq : q = p := varMap_injective hA hC hqp
    rwa [hEq] at hqconic

/-! ### 有限解集上的计数不变性 -/

/-- 有限解集的像落在目标集合中（供 `card_image_varMap` 配套使用）。 -/
theorem image_varMap_subset_targetSet {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0)
    (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, p ∈ conicSol A B C D E) :
    ∀ q ∈ S.image (varMap A B C D), q ∈ targetSet A B C D E := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact varMap_mapsTo hA hC (hS p hp)

/-- **计数不变性**：对任意有限解集 `S : Finset (ℤ × ℤ)`，像集
`S.image (fun p => (2Ap.1+B, 4ACp.2+2AD))` 与原集有相同基数。

（`hS` 表明 `S` 含于原曲线整数解集；等势实际上只用到 `varMap` 的整体单射性。） -/
theorem card_image_varMap {A B C D E : ℤ} (hA : A ≠ 0) (hC : C ≠ 0)
    (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, p ∈ conicSol A B C D E) :
    (S.image (varMap A B C D)).card = S.card := by
  classical
  have _ := image_varMap_subset_targetSet hA hC S hS
  have hinj : Set.InjOn (varMap A B C D) (S : Set (ℤ × ℤ)) :=
    (varMap_injective hA hC).injOn
  exact Finset.card_image_of_injOn hinj

end ConicVar
