import Mathlib

/-!
# 定型圆锥曲线：`X² + Y² = N` 的表示数与高斯整数

Blue3 的 δ-分解里，配方后 `D < 0` 的情形给出 `X² + Y² = N`。
表示数界走高斯整数：

    每个解 `(x,y) ↦ z = x + iy ∈ ℤ[i]`，`norm z = N = x² + y²`，
    而 `z * star z = ↑(norm z) = ↑N`，所以 **`z ∣ ↑N`**。

`ℤ[i]` 在 Mathlib 里是 `EuclideanDomain`（`GaussianInt.lean:229`），
所以它是 UFD，除子结构可用。

本文件是这一支的第一块：解 ⟹ 高斯整除关系。后续需要把
「`ℤ[i]` 的除子类数 ≤ `∏(e+1)² = τ(N)²`」接上。
-/

namespace GaussConic

open GaussianInt

/-- 基本恒等式：`z * star z = ↑(norm z)`。 -/
theorem mul_star_eq_norm (z : GaussianInt) : z * star z = ((z.norm : ℤ) : GaussianInt) := by
  ext <;> simp [Zsqrtd.norm] <;> ring

/-- 范数是 `ℕ` 时，`z` 整除 `↑N`。 -/
theorem norm_eq_natCast_dvd {z : GaussianInt} {N : ℕ} (h : z.norm = (N : ℤ)) :
    z ∣ (N : GaussianInt) := by
  refine ⟨star z, ?_⟩
  rw [mul_star_eq_norm, h]
  push_cast
  rfl

/-- 解到高斯整数的映射是单射。 -/
theorem toGauss_inj : Function.Injective (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) := by
  intro a b h
  have h1 : a.1 = b.1 := congrArg (fun z : GaussianInt => z.re) h
  have h2 : a.2 = b.2 := congrArg (fun z : GaussianInt => z.im) h
  exact Prod.ext h1 h2

/-- **`X² + Y² = N` 的每个解都对应 `ℤ[i]` 中一个范数为 `N` 的元素**，
从而对应 `↑N` 的一个除子。 -/
theorem solution_dvd {N : ℕ} {p : ℤ × ℤ} (h : p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)) :
    (⟨p.1, p.2⟩ : GaussianInt) ∣ (N : GaussianInt) := by
  apply norm_eq_natCast_dvd
  have hnorm : (⟨p.1, p.2⟩ : GaussianInt).norm = p.1 * p.1 + p.2 * p.2 := by
    simp [Zsqrtd.norm]
  rw [hnorm]
  simpa [sq] using h
/-- 范数为 1 的元素恰好是四个单位 `±1, ±i`（显式坐标版）。 -/
theorem norm_eq_one_iff_mk {r i : ℤ} :
    (⟨r, i⟩ : GaussianInt).norm = 1 ↔
      (r = 1 ∧ i = 0) ∨ (r = -1 ∧ i = 0) ∨ (r = 0 ∧ i = 1) ∨ (r = 0 ∧ i = -1) := by
  have hnorm : (⟨r, i⟩ : GaussianInt).norm = r * r + i * i := by simp [Zsqrtd.norm]
  constructor
  · intro h
    rw [hnorm] at h
    have hr2 : (0:ℤ) ≤ r * r := mul_self_nonneg r
    have hi2 : (0:ℤ) ≤ i * i := mul_self_nonneg i
    have hrb : r ≤ 1 := by nlinarith
    have hrb2 : -1 ≤ r := by nlinarith
    have hib : i ≤ 1 := by nlinarith
    have hib2 : -1 ≤ i := by nlinarith
    interval_cases r <;> interval_cases i <;> simp_all <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      subst h1 <;> subst h2 <;> simp [hnorm]

/-- 范数为 1 的元素恰好是四个单位 `±1, ±i`。 -/
theorem norm_eq_one_iff {z : GaussianInt} :
    z.norm = 1 ↔
      (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨
      (z.re = 0 ∧ z.im = 1) ∨ (z.re = 0 ∧ z.im = -1) := by
  obtain ⟨r, i⟩ := z
  exact norm_eq_one_iff_mk
/-- 范数对乘法可乘。 -/
theorem norm_mul (u v : GaussianInt) : (u * v).norm = u.norm * v.norm := by
  simp [Zsqrtd.norm]
  ring

/-- 单位元的范数为 1。 -/
theorem norm_eq_one_of_isUnit {u : GaussianInt} (hu : IsUnit u) : u.norm = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h := congrArg (fun w : GaussianInt => w.norm) hv
  rw [norm_mul] at h
  have h1 : ((1 : GaussianInt)).norm = 1 := by simp [Zsqrtd.norm]
  rw [h1] at h
  have hu0 : 0 ≤ u.norm := norm_nonneg u
  have hdvd : u.norm ∣ 1 := ⟨v.norm, h.symm⟩
  have hu1 : IsUnit u.norm := isUnit_iff_dvd_one.mpr hdvd
  rcases Int.isUnit_iff.mp hu1 with h2 | h2
  · exact h2
  · rw [h2] at hu0
    omega
/-- **单位只有四个**：`1, -1, I, -I`。 -/
theorem isUnit_eq_four {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm = 1 := norm_eq_one_of_isUnit hu
  obtain ⟨r, i⟩ := u
  have h2 := norm_eq_one_iff_mk.mp h1
  rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left; subst a; subst b; rfl
  · right; left; subst a; subst b; rfl
  · right; right; left; subst a; subst b; rfl
  · right; right; right; subst a; subst b; rfl
/-- **乘一个单位只有四种结果**：`z·u ∈ {z, −z, i·z, −i·z}`。

这是「解 → 关联类」映射是 4 对 1 的核心。 -/
theorem mul_unit_eq_four {z u : GaussianInt} (hu : IsUnit u) :
    z * u = z ∨ z * u = -z ∨ z * u = (⟨0, 1⟩ : GaussianInt) * z ∨
      z * u = -((⟨0, 1⟩ : GaussianInt) * z) := by
  rcases isUnit_eq_four hu with h | h | h | h
  · left; rw [h, mul_one]
  · right; left; rw [h]; ring_nf
  · right; right; left; rw [h]; ring_nf
  · right; right; right
    rw [h]
    have hI : (⟨0, -1⟩ : GaussianInt) = -((⟨0, 1⟩ : GaussianInt)) := by
      ext <;> simp
    rw [hI]
    ring_nf
/-- **关联元只有四个**：`z ≠ 0` 时，与 `z` 关联且范数为 `↑N` 的元素必是 `z, −z, iz, −iz` 之一。 -/
theorem associated_eq_four {w z : GaussianInt} (h : Associated w z) :
    w = z ∨ w = -z ∨ w = (⟨0, 1⟩ : GaussianInt) * z ∨
      w = -((⟨0, 1⟩ : GaussianInt) * z) := by
  obtain ⟨u, hu⟩ := h
  have hw : w = z * (((u⁻¹ : GaussianIntˣ)) : GaussianInt) := by
    rw [← hu]
    simp
  rcases mul_unit_eq_four (z := z) (u := (((u⁻¹ : GaussianIntˣ)) : GaussianInt))
    (Units.isUnit u⁻¹) with
    h1 | h1 | h1 | h1
  · left; rw [hw, h1]
  · right; left; rw [hw, h1]
  · right; right; left; rw [hw, h1]
  · right; right; right; rw [hw, h1]

end GaussConic