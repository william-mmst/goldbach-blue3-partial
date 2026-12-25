import Mathlib
import GbWork.Blue3.PellGap
/-!
# 同一 `log₂` 块内，`x² − Dy² = N′` 的解之间的平方差距下界

`PellGap.pell_gap` 给出（`0 < y < y′`，`0 < D`，`0 < N′`，`0 ≤ x, x′`）

    2·D·y²·y′² ≤ N′²·(y′² − y²)²

若 `y, y′` 落在同一块 `[X, 2X)`（即 `X ≤ y`，`y′ < 2X`），则 `(y′+y)² ≤ 16X²`，
且 `y²·y′² ≥ X⁴`，于是

    D·X² ≤ 8·N′²·(y′ − y)²

这正是 `SparseCount.card_le_of_gap_sq` 需要的 `G ≤ (y′−y)²` 形式（取 `G = ⌊D·X²/(8N′²)⌋`）。
-/

namespace PellGap

theorem pell_gap_block {D N' X x y x' y' : ℤ} (hD : 0 < D) (hN' : 0 < N')
    (hX : 0 < X) (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hylo : X ≤ y) (hyhi : y' < 2 * X) (hlt : y < y')
    (h1 : x ^ 2 - D * y ^ 2 = N') (h2 : x' ^ 2 - D * y' ^ 2 = N') :
    D * X ^ 2 ≤ 8 * N' ^ 2 * (y' - y) ^ 2 := by
  have hy : 0 < y := by omega
  have hgap := pell_gap hD hN' hx hx' hy hlt h1 h2
  have hfac : y' ^ 2 - y ^ 2 = (y' - y) * (y' + y) := by ring
  rw [hfac] at hgap
  -- (y′+y)² ≤ 16X²
  have hsum : (y' + y) ^ 2 ≤ 16 * X ^ 2 := by nlinarith
  have hnn : (0:ℤ) ≤ (y' - y) ^ 2 := by positivity
  have h1' : ((y' - y) * (y' + y)) ^ 2 ≤ (y' - y) ^ 2 * (16 * X ^ 2) := by
    nlinarith [hnn, hsum]
  have h2' : N' ^ 2 * ((y' - y) * (y' + y)) ^ 2 ≤ N' ^ 2 * ((y' - y) ^ 2 * (16 * X ^ 2)) :=
    mul_le_mul_of_nonneg_left h1' (by positivity)
  have h3 : 2 * D * y ^ 2 * y' ^ 2 ≤ N' ^ 2 * ((y' - y) ^ 2 * (16 * X ^ 2)) :=
    le_trans hgap h2'
  have hsq : X ^ 2 ≤ y ^ 2 := by nlinarith [hylo, hX]
  have hsq2 : X ^ 2 ≤ y' ^ 2 := by nlinarith [hylo, hlt, hX]
  have hyy : X ^ 4 ≤ y ^ 2 * y' ^ 2 := by nlinarith [hsq, hsq2, hX]
  have h4 : (D * X ^ 2) * X ^ 2 ≤ (8 * N' ^ 2 * (y' - y) ^ 2) * X ^ 2 := by
    nlinarith [h3, hyy, hD, hN', hX]
  exact le_of_mul_le_mul_right h4 (by positivity : (0:ℤ) < X ^ 2)

end PellGap
