import Mathlib

/-!
# Four-class arithmetic for `FB10`

If the rough rows split into the four disjoint classes

* `g`: non-hit rows with prime reflection,
* `p`: hit rows with prime reflection,
* `h`: hit rows with composite reflection,
* `u`: non-hit rows with composite reflection,

then `r = g + p + h + u`, `A = p + h`, `D = h + u`, and the three good
conditions of `FB10` become linear inequalities among `g, p, h, u`:

* `4 A ≤ r`          ↔ `3 (p + h) ≤ g + u`          (`Γ ≥ 0`);
* `10 D ≤ r + 30 A`  ↔ `9 u ≤ g + 31 p + 21 h`      (`Δ ≥ 0`);
* `3 D ≤ 10 A`       ↔ `3 u ≤ 7 h + 10 p`           (`FB01`'s inequality).

This file checks these equivalences.  The analytic assertion that only
`O(X^(1-δ))` even numbers violate them is not proved here.
-/

namespace Fb10

theorem gamma_nonneg_iff (g p h u : ℕ) :
    let r := g + p + h + u
    let A := p + h
    4 * A ≤ r ↔ 3 * (p + h) ≤ g + u := by
  intro r A
  dsimp [r, A]
  omega

theorem delta_nonneg_iff (g p h u : ℕ) :
    let r := g + p + h + u
    let A := p + h
    let D := h + u
    10 * D ≤ r + 30 * A ↔ 9 * u ≤ g + 31 * p + 21 * h := by
  intro r A D
  dsimp [r, A, D]
  omega

theorem fb01_ineq_class_iff (p h u : ℕ) :
    3 * (h + u) ≤ 10 * (p + h) ↔ 3 * u ≤ 7 * h + 10 * p := by
  omega

/-- If both `Γ ≥ 0` and `Δ ≥ 0` hold, then `(8/3) * u` is controlled by
`g + (38/3) p + (37/3) h`; in particular the two inequalities together force
a definite ratio bound between the four classes. -/
theorem gamma_delta_combine (g p h u : ℕ)
    (hg : 3 * (p + h) ≤ g + u)
    (hd : 9 * u ≤ g + 31 * p + 21 * h) :
    8 * u ≤ 3 * g + 38 * p + 37 * h := by
  omega

end Fb10
