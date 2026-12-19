import Mathlib

/-!
# 不定方程 `x² − Dy² = N'` 的解之间的间隔

两个解 `(x,y)`、`(x',y')`（`0 < y < y'`）满足核心不等式

    2·D·y²·y′²  ≤  N′²·(y′² − y²)²

它等价于（令 `t = y′/y`）`t − 1/t ≥ √(2D)/|N′|`，于是 **`t ≥ 1 + √(2D)/(2|N′|) > 1`**：
解按 `y` 排序后按**几何级数**增长，所以 `|y| ≤ B` 的解数是 `O(log B)`。

证明只用两件事：
* `(xy′ − x′y)(xy′ + x′y) = N′(y′² − y²)`（恒等式）
* `xy′ − x′y` 是非零整数，故平方 `≥ 1`；而 `(xy′ + x′y)² ≥ (xy′)² + (x′y)²`
-/

namespace PellGap

/-- **核心间隔不等式**。 -/
theorem pell_gap {D N' x y x' y' : ℤ} (hD : 0 < D) (hN' : 0 < N')
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : 0 < y) (hlt : y < y')
    (h1 : x ^ 2 - D * y ^ 2 = N') (h2 : x' ^ 2 - D * y' ^ 2 = N') :
    2 * D * y ^ 2 * y' ^ 2 ≤ N' ^ 2 * (y' ^ 2 - y ^ 2) ^ 2 := by
  -- 恒等式
  have hkey : (x * y' - x' * y) * (x * y' + x' * y) = N' * (y' ^ 2 - y ^ 2) := by
    nlinarith [h1, h2]
  -- 第一因子非零
  have hne : x * y' - x' * y ≠ 0 := by
    intro h0
    have hy0 : 0 < y' := by omega
    have hxy : x * y' = x' * y := by linarith
    -- 由 x·y′ = x′·y 得 x′·y² = x·y·y′，代回两组方程
    have h3 : x' ^ 2 * y ^ 2 = x ^ 2 * y' ^ 2 := by
      have : (x' * y) ^ 2 = (x * y') ^ 2 := by rw [hxy]
      ring_nf at this ⊢
      linarith [this]
    have h4 : N' * y ^ 2 = N' * y' ^ 2 := by
      have e1 : x ^ 2 * y' ^ 2 = (N' + D * y ^ 2) * y' ^ 2 := by
        have := h1; ring_nf at this ⊢; nlinarith [this]
      have e2 : x' ^ 2 * y ^ 2 = (N' + D * y' ^ 2) * y ^ 2 := by
        have := h2; ring_nf at this ⊢; nlinarith [this]
      nlinarith [h3, e1, e2]
    have : y ^ 2 = y' ^ 2 := by nlinarith [h4, hN']
    nlinarith [this, hy, hlt]
  -- 第一因子平方 ≥ 1
  have hsq1 : 1 ≤ (x * y' - x' * y) ^ 2 := by
    have : (1 : ℤ) ≤ |x * y' - x' * y| := Int.one_le_abs hne
    nlinarith [this, abs_nonneg (x * y' - x' * y), sq_abs (x * y' - x' * y)]
  -- 第二因子平方下界
  have hsq2 : 2 * D * y ^ 2 * y' ^ 2 ≤ (x * y' + x' * y) ^ 2 := by
    have hexp : (x * y' + x' * y) ^ 2 =
        (x * y') ^ 2 + (x' * y) ^ 2 + 2 * (x * y') * (x' * y) := by ring
    have hy' : 0 < y' := by omega
    have hcross : 0 ≤ 2 * (x * y') * (x' * y) := by
      have a : 0 ≤ x * y' := mul_nonneg hx (by omega)
      have b : 0 ≤ x' * y := mul_nonneg hx' (by omega)
      nlinarith [a, b]
    have hsum : (x * y') ^ 2 + (x' * y) ^ 2 = N' * (y ^ 2 + y' ^ 2) + 2 * D * y ^ 2 * y' ^ 2 := by
      have e1 : (x * y') ^ 2 = (N' + D * y ^ 2) * y' ^ 2 := by
        have := h1; ring_nf at this ⊢; nlinarith [this]
      have e2 : (x' * y) ^ 2 = (N' + D * y' ^ 2) * y ^ 2 := by
        have := h2; ring_nf at this ⊢; nlinarith [this]
      nlinarith [e1, e2]
    have hy2 : 0 ≤ N' * (y ^ 2 + y' ^ 2) := by positivity
    nlinarith [hexp, hcross, hsum, hy2]
  calc 2 * D * y ^ 2 * y' ^ 2 ≤ (x * y' + x' * y) ^ 2 := hsq2
    _ ≤ (x * y' - x' * y) ^ 2 * (x * y' + x' * y) ^ 2 := by
        have hnn : 0 ≤ (x * y' + x' * y) ^ 2 := sq_nonneg _
        nlinarith [hsq1, hnn]
    _ = (N' * (y' ^ 2 - y ^ 2)) ^ 2 := by rw [← mul_pow, hkey]
    _ = N' ^ 2 * (y' ^ 2 - y ^ 2) ^ 2 := by ring

end PellGap
