import Mathlib

/-!
# Stability lemmas for the double-erasure / `n+4` question JX08

This file isolates two elementary implications used in the attack on JX08.

* If a family satisfies the homogeneous regularity condition `Reg`, and the
  associated bilinear form has an explicit positive lower bound (`Lower`),
  then the squared readings have a linear stability bound `stable` with
  threshold `a` (in fact the constant does not depend on `a`).
* Conversely, failure of `Reg` produces arbitrarily small pairs of normed
  signals whose measurement discrepancies are quadratic in their L1
  distance.  Consequently no positive `r` can satisfy `stable` for that
  threshold, in particular no polynomial lower bound `c*a*delta/n^K` can.

These statements are self-contained and use only Mathlib.
-/

open Finset

noncomputable section

namespace Jx08

abbrev Vec := ℕ → ℝ

/-- Signed linear reading of a vector on a cut. -/
def signed (D U : Finset ℕ) (z : Vec) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -z x else z x

/-- Exact squared reading of an admissible signal. -/
def sq (D U : Finset ℕ) (w : Vec) : ℝ := (signed D U w) ^ 2

/-- Admissible signal: nonnegative on `D`, positive at at least three points. -/
def good (D : Finset ℕ) (w : Vec) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

/-- Normalized admissible signals with three entries at least `a`. -/
def normed (D : Finset ℕ) (a : ℝ) (w : Vec) : Prop :=
  good D w ∧ (∑ x ∈ D, w x) = 1 ∧
    3 ≤ (D.filter fun x => a ≤ w x).card

/-- Quantitative stability after one erasure from `H`. -/
def stable (D : Finset ℕ) (H : Finset (Finset ℕ)) (a r : ℝ) : Prop :=
  ∀ w v : Vec, normed D a w → normed D a v →
    ∃ U ∈ H, r * (∑ x ∈ D, |w x - v x|) ≤ |sq D U w - sq D U v|

/-- Erasure robustness on all admissible (not necessarily normalized) signals. -/
def robust (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ H, ∀ w v : Vec, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ x ∈ D, w x = v x

/-- The homogeneous regularity condition from the stability analysis. -/
def Reg (D : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ H, ∀ p z : Vec, good D p → (∑ x ∈ D, p x) = 1 →
    (∑ x ∈ D, z x) = 0 →
    (∀ U ∈ H.erase E, signed D U p ≠ 0 → signed D U z = 0) →
    ∀ x ∈ D, z x = 0

/-- Explicit lower bound for the product of the two signed linear forms. -/
def Lower (D : Finset ℕ) (H : Finset (Finset ℕ)) (c : ℝ) : Prop :=
  ∀ p z : Vec, good D p → (∑ x ∈ D, p x) = 1 →
    (∑ x ∈ D, z x) = 0 → (∑ x ∈ D, |z x|) = 1 →
    ∃ U ∈ H, c ≤ |signed D U p * signed D U z|

lemma signed_add (D U : Finset ℕ) (a b : Vec) :
    signed D U (fun x => a x + b x) = signed D U a + signed D U b := by
  unfold signed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma signed_sub (D U : Finset ℕ) (a b : Vec) :
    signed D U (fun x => a x - b x) = signed D U a - signed D U b := by
  unfold signed
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma signed_const_mul (D U : Finset ℕ) (c : ℝ) (z : Vec) :
    signed D U (fun x => c * z x) = c * signed D U z := by
  unfold signed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma signed_abs_le (D U : Finset ℕ) (z : Vec) :
    |signed D U z| ≤ ∑ x ∈ D, |z x| := by
  unfold signed
  calc
    |∑ x ∈ D, (if x ∈ U then -z x else z x)|
        ≤ ∑ x ∈ D, |if x ∈ U then -z x else z x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ D, |z x| := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp

/-- If an explicit bilinear lower bound holds, then squared readings are
linearly stable with constant `2*c`, uniformly in the threshold `a`. -/
theorem stable_of_lower (D : Finset ℕ) (J : Finset (Finset ℕ)) {c : ℝ} (hc : 0 < c)
    (hJ : J.Nonempty) (hl : Lower D J c) :
    ∀ a : ℝ, 0 < a → stable D J a (2 * c) := by
  intro a ha w v hw hv
  let d : Vec := fun x => w x - v x
  let δ : ℝ := ∑ x ∈ D, |d x|
  by_cases hδ : δ = 0
  · obtain ⟨U, hU⟩ := hJ
    refine ⟨U, hU, ?_⟩
    have hδ' : (∑ x ∈ D, |w x - v x|) = 0 := by simpa [d] using hδ
    rw [hδ']
    simp
  · have hδpos : 0 < δ := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => abs_nonneg _) (Ne.symm hδ)
    let p : Vec := fun x => (w x + v x) / 2
    let z : Vec := fun x => d x / δ
    have hpgood : good D p := by
      refine ⟨?_, ?_⟩
      · intro x hx
        exact div_nonneg (add_nonneg (hw.1.1 x hx) (hv.1.1 x hx)) (by norm_num)
      · apply hw.1.2.trans
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hxmem, hxpos⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxmem, ?_⟩
        have hvnon : 0 ≤ v x := hv.1.1 x hxmem
        exact div_pos (by linarith) (by norm_num)
    have hsum_p : (∑ x ∈ D, p x) = 1 := by
      unfold p
      rw [← Finset.sum_div, Finset.sum_add_distrib, hw.2.1, hv.2.1]
      norm_num
    have hsum_z : (∑ x ∈ D, z x) = 0 := by
      unfold z d
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hw.2.1, hv.2.1]
      simp
    have hl1_z : (∑ x ∈ D, |z x|) = 1 := by
      calc
        ∑ x ∈ D, |z x| = ∑ x ∈ D, |d x| / δ := by
          apply Finset.sum_congr rfl
          intro x _
          unfold z
          rw [abs_div, abs_of_pos hδpos]
        _ = δ / δ := by
          rw [← Finset.sum_div]
        _ = 1 := div_self hδ
    obtain ⟨U, hU, hcU⟩ := hl p z hpgood hsum_p hsum_z hl1_z
    refine ⟨U, hU, ?_⟩
    have hprod : |signed D U p * signed D U z| =
        |sq D U w - sq D U v| / (2 * δ) := by
      have hpz : signed D U p =
          (signed D U w + signed D U v) / 2 := by
        have he : p = fun x => (1 / 2) * (w x + v x) := by
          funext x; unfold p; ring
        rw [he, signed_const_mul, signed_add]
        ring
      have hzz : signed D U z =
          (signed D U w - signed D U v) / δ := by
        have he : z = fun x => (1 / δ) * (w x - v x) := by
          funext x; unfold z d; ring
        rw [he, signed_const_mul, signed_sub]
        ring
      rw [hpz, hzz]
      have hid : (signed D U w + signed D U v) / 2 *
          ((signed D U w - signed D U v) / δ) =
          ((signed D U w) ^ 2 - (signed D U v) ^ 2) / (2 * δ) := by
        field_simp
        ring
      rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ)]
      rfl
    rw [hprod] at hcU
    have hineq : c * (2 * δ) ≤ |sq D U w - sq D U v| := by
      have h2δ : 0 < 2 * δ := by positivity
      rw [le_div_iff₀ h2δ] at hcU
      linarith
    calc
      (2 * c) * ∑ x ∈ D, |w x - v x|
          = c * (2 * δ) := by
            change (2 * c) * δ = c * (2 * δ)
            ring
      _ ≤ |sq D U w - sq D U v| := hineq

/-- Failure of `Reg` gives arbitrarily small quadratic-collision pairs, hence
destroys every positive linear stability rate at the same threshold. -/
theorem not_reg_no_stable (D : Finset ℕ) (H : Finset (Finset ℕ)) (h : ¬ Reg D H) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 6 ∧
      ∃ E ∈ H, ∀ r : ℝ, 0 < r → ¬ stable D (H.erase E) a r := by
  unfold Reg at h
  push_neg at h
  obtain ⟨E, hE, p, z, hp, hp_sum, hz_sum, hkill, hz_ne⟩ := h
  obtain ⟨i, hi, hzi⟩ := hz_ne
  let N : ℝ := ∑ x ∈ D, |z x|
  have hNpos : 0 < N := by
    refine Finset.sum_pos' (fun x _ => abs_nonneg (z x)) ?_
    exact ⟨i, hi, abs_pos.mpr hzi⟩
  let S := D.filter fun x => 0 < p x
  have hS_card : 3 ≤ S.card := hp.2
  have hS_non : S.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 3) hS_card)
    exact ⟨x, hx⟩
  obtain ⟨x0, hx0mem, hx0min⟩ :=
    Finset.exists_min_image S (fun x => p x / 2) hS_non
  have hx0pos : 0 < p x0 / 2 := by
    exact half_pos (Finset.mem_filter.mp hx0mem).2
  let a : ℝ := min (p x0 / 2) (1 / 6)
  have ha_pos : 0 < a := lt_min hx0pos (by norm_num)
  have ha_le : a ≤ 1 / 6 := min_le_right _ _
  refine ⟨a, ha_pos, ha_le, E, hE, ?_⟩
  intro r hr hstable
  let m : ℝ := min 1 (r / 2)
  have hmpos : 0 < m := lt_min (by norm_num) (by positivity)
  let t : ℝ := m / (4 * N)
  have htpos : 0 < t := div_pos hmpos (by positivity)
  have htN : t * N = m / 4 := by
    unfold t
    field_simp
  have hm_le_one : m ≤ 1 := min_le_left _ _
  have hm_le_r : m ≤ r / 2 := min_le_right _ _
  let s : ℝ := t * N
  have hs_le : s ≤ 1 / 4 := by
    rw [show s = m / 4 from htN]
    linarith
  have hs_non : 0 ≤ s := mul_nonneg htpos.le hNpos.le
  let rad : Vec := fun x => |z x|
  let core : Vec := fun x => (1 - s) * p x + t * |z x|
  let w : Vec := fun x => core x + t * z x
  let v : Vec := fun x => core x - t * z x
  have hNrad : (∑ x ∈ D, |rad x|) = N := by simp [rad, N]
  have hNcal : (∑ x ∈ D, rad x) = N := by
    simp [rad, N, abs_of_nonneg (abs_nonneg (z _))]
  have hwv_nonneg : ∀ x ∈ D, 0 ≤ w x ∧ 0 ≤ v x := by
    intro x hx
    unfold w v core
    have hpnon := hp.1 x hx
    have hzabs : 0 ≤ |z x| := abs_nonneg _
    have hbase : 0 ≤ (1 - s) * p x := mul_nonneg (by linarith) hpnon
    have hwt : 0 ≤ t * (|z x| + z x) := by
      apply mul_nonneg htpos.le
      linarith [neg_le_abs (z x)]
    have hvt : 0 ≤ t * (|z x| - z x) := by
      apply mul_nonneg htpos.le
      linarith [le_abs_self (z x)]
    constructor
    · calc
        (1 - s) * p x + t * |z x| + t * z x
            = (1 - s) * p x + t * (|z x| + z x) := by ring
        _ ≥ 0 := add_nonneg hbase hwt
    · calc
        (1 - s) * p x + t * |z x| - t * z x
            = (1 - s) * p x + t * (|z x| - z x) := by ring
        _ ≥ 0 := add_nonneg hbase hvt
  have hlarge : ∀ x ∈ S, a ≤ w x ∧ a ≤ v x := by
    intro x hxS
    have hxmem := Finset.mem_filter.mp hxS
    have hpx : 0 < p x := hxmem.2
    have ha_p : a ≤ p x / 2 := by
      have := min_le_left (p x0 / 2) (1 / 6)
      have hmin := hx0min x hxS
      have : a ≤ p x0 / 2 := this
      linarith
    have hwlow : (1 - s) * p x ≥ p x / 2 := by
      nlinarith
    have hvlow : (1 - s) * p x ≥ p x / 2 := by
      nlinarith
    unfold w v core
    have hwt : 0 ≤ t * (|z x| + z x) := by
      apply mul_nonneg htpos.le
      linarith [neg_le_abs (z x)]
    have hvt : 0 ≤ t * (|z x| - z x) := by
      apply mul_nonneg htpos.le
      linarith [le_abs_self (z x)]
    constructor
    · calc
        (1 - s) * p x + t * |z x| + t * z x
            = (1 - s) * p x + t * (|z x| + z x) := by ring
        _ ≥ a := by linarith
    · calc
        (1 - s) * p x + t * |z x| - t * z x
            = (1 - s) * p x + t * (|z x| - z x) := by ring
        _ ≥ a := by linarith
  have hwgood : good D w := by
    refine ⟨fun x hx => (hwv_nonneg x hx).1, ?_⟩
    apply hp.2.trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxmem, hxpos⟩ := Finset.mem_filter.mp hx
    have hwx : w x ≠ 0 := by
      have hpos := (hlarge x hx).1
      linarith
    exact Finset.mem_filter.mpr
      ⟨hxmem, lt_of_le_of_ne (hwv_nonneg x hxmem).1 (Ne.symm hwx)⟩
  have hvgood : good D v := by
    refine ⟨fun x hx => (hwv_nonneg x hx).2, ?_⟩
    apply hp.2.trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxmem, hxpos⟩ := Finset.mem_filter.mp hx
    have hvx : v x ≠ 0 := by
      have hpos := (hlarge x hx).2
      linarith
    exact Finset.mem_filter.mpr
      ⟨hxmem, lt_of_le_of_ne (hwv_nonneg x hxmem).2 (Ne.symm hvx)⟩
  have hsum_w : (∑ x ∈ D, w x) = 1 := by
    have hsum_core : (∑ x ∈ D, core x) = 1 - s + t * N := by
      unfold core
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, ← Finset.mul_sum]
      simp [N, mul_comm]
    have hsumz : (∑ x ∈ D, z x) = 0 := hz_sum
    unfold w
    rw [Finset.sum_add_distrib, hsum_core, ← Finset.mul_sum, hsumz]
    have hs_eq : s = t * N := rfl
    linarith
  have hsum_v : (∑ x ∈ D, v x) = 1 := by
    have hsum_core : (∑ x ∈ D, core x) = 1 - s + t * N := by
      unfold core
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, ← Finset.mul_sum]
      simp [N, mul_comm]
    unfold v
    rw [Finset.sum_sub_distrib, hsum_core, ← Finset.mul_sum, hz_sum]
    have hs_eq : s = t * N := rfl
    linarith
  have hbigw : 3 ≤ (D.filter fun x => a ≤ w x).card := by
    apply hS_card.trans
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (hlarge x hx).1⟩
  have hbigv : 3 ≤ (D.filter fun x => a ≤ v x).card := by
    apply hS_card.trans
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (hlarge x hx).2⟩
  have hwnorm : normed D a w := ⟨hwgood, hsum_w, hbigw⟩
  have hvnorm : normed D a v := ⟨hvgood, hsum_v, hbigv⟩
  have hdist : (∑ x ∈ D, |w x - v x|) = 2 * s := by
    calc
      ∑ x ∈ D, |w x - v x|
          = ∑ x ∈ D, |(2 * t) * z x| := by
            apply Finset.sum_congr rfl
            intro x _
            unfold w v core
            rw [show core x + t * z x - (core x - t * z x) = (2 * t) * z x by ring]
      _ = (2 * t) * ∑ x ∈ D, |z x| := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
      _ = 2 * s := by
            change (2 * t) * N = 2 * (t * N)
            ring
  have hδ_eq : 2 * s = m / 2 := by
    rw [show s = m / 4 from htN]; ring
  have hδpos : 0 < 2 * s := by positivity
  have hδle : 2 * s ≤ 1 / 2 := by linarith
  have hδlt_r : 2 * s < r := by
    have : m / 2 ≤ r / 4 := by linarith [hm_le_r]
    have hrpos := hr
    linarith [hδ_eq]
  obtain ⟨U, hUmem, hUineq⟩ := hstable w v hwnorm hvnorm
  have hdiff : |sq D U w - sq D U v| ≤ (2 * s) ^ 2 := by
    let Ap : ℝ := (1 - s) * signed D U p + t * signed D U rad
    have hLw : signed D U w = Ap + t * signed D U z := by
      have hwfun : w = fun x => ((1 - s) * p x + t * rad x) + t * z x := by
        funext x; simp [w, core, rad]
      rw [hwfun, signed_add, signed_add, signed_const_mul, signed_const_mul,
        signed_const_mul]
    have hLv : signed D U v = Ap - t * signed D U z := by
      have hvfun : v = fun x => ((1 - s) * p x + t * rad x) - t * z x := by
        funext x; simp [v, core, rad]
      rw [hvfun, signed_sub, signed_add, signed_const_mul, signed_const_mul,
        signed_const_mul]
    have hkillU : signed D U p ≠ 0 → signed D U z = 0 := by
      exact hkill U hUmem
    unfold sq
    rw [hLw, hLv]
    by_cases hpzero : signed D U p = 0
    · have hA : Ap = t * signed D U rad := by simp [Ap, hpzero]
      have hzabs := signed_abs_le D U z
      have hradabs := signed_abs_le D U rad
      rw [hNrad] at hradabs
      rw [hA]
      have id : (t * signed D U rad + t * signed D U z) ^ 2 -
          (t * signed D U rad - t * signed D U z) ^ 2 =
          4 * (t * signed D U rad) * (t * signed D U z) := by ring
      rw [id, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul,
        abs_of_pos htpos]
      have h1 : |t * signed D U rad| ≤ t * N := by
        rw [abs_mul, abs_of_pos htpos]
        exact mul_le_mul_of_nonneg_left hradabs htpos.le
      have h2 : |t * signed D U z| ≤ t * N := by
        rw [abs_mul, abs_of_pos htpos]
        exact mul_le_mul_of_nonneg_left hzabs htpos.le
      have hnonneg1 : 0 ≤ |t * signed D U rad| := abs_nonneg _
      have hnonneg2 : 0 ≤ |t * signed D U z| := abs_nonneg _
      have hmul := mul_le_mul h1 h2 hnonneg2 (mul_nonneg htpos.le hNpos.le)
      have h4 : 4 * |t * signed D U rad| * |t * signed D U z| ≤
          4 * (t * N) * (t * N) := by nlinarith
      calc
        4 * (t * |signed D U rad|) * (t * |signed D U z|)
            ≤ 4 * (t * N) * (t * N) := by
              simpa only [abs_mul, abs_of_pos htpos] using h4
        _ = (2 * s) ^ 2 := by unfold s; ring
    · have hz0 := hkillU hpzero
      rw [hz0]
      have hzero : (Ap + t * 0) ^ 2 - (Ap - t * 0) ^ 2 = 0 := by ring
      rw [hzero, abs_zero]
      positivity
  have hδposR : (0 : ℝ) < 2 * s := hδpos
  have hmul : r * (2 * s) ≤ (2 * s) ^ 2 := by
    have hdist' : (∑ x ∈ D, |w x - v x|) = 2 * s := hdist
    rw [hdist'] at hUineq
    exact hUineq.trans hdiff
  have : (2 * s) ^ 2 < r * (2 * s) := by nlinarith
  exact (not_le.mpr this) hmul

end Jx08
