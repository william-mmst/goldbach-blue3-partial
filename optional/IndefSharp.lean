import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

/-!
# `IndefSharp.lean` — 不定型 Pell 分支的初等轨道计数（已机检）

2026-12-19，worker `indef-sharp`。本文件已用 `leangate.py GbWork\IndefSharp.lean` 编译通过
（EXIT=0，零 `sorry`、零 `axiom`；仅有 linter 警告）。

主结果（`namespace IndefSharp`）：
- `rootsNat_card_le`：无平方因子 `d` 时，`#{r ∈ [0,n): r²≡d (mod n)} ≤ 4·2^{ω(n)}`；
- `pell_orbit_card_le_divisors_sq`：
  `#S ≤ 4·τ(N′)²·(B.log2+1)`；
- `pell_card_le_rpow`：接入已有 cut 模块 `GoldbachPolynomialDivisors.divisor_bound`，
  对任意 `η>0` 得 `∃ C>0, #S ≤ C·N′^η·(B.log2+1)`（取 `η=ε/6`、`N′≤K M⁶` 即得 `M^ε`）。

数学路线见 `E:\workplace\数学学习\notes_indef_sharp.md`。
-/

namespace IndefSharp

open Finset

/-! ## 1. 几何增长集合的对数计数（与 `GbWork/LogCount.lean` 相同） -/

/-- `a > 0` 且 `2a ≤ b` ⟹ `log₂ a < log₂ b`。 -/
theorem log2_lt {a b : ℕ} (ha : 0 < a) (h : 2 * a ≤ b) : a.log2 < b.log2 := by
  have ha' : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  have key : a.log2 + 1 ≤ b.log2 := by
    have hpowa : 2 ^ a.log2 ≤ a := (Nat.le_log2 ha').mp le_rfl
    have hpow : 2 ^ (a.log2 + 1) ≤ b := by
      rw [pow_succ]
      nlinarith
    exact (Nat.le_log2 hb).mpr hpow
  omega

/-- 比值 ≥ 2、元素 ≤ `B` 的集合，基数 ≤ `B.log2 + 1`。 -/
theorem geom_card_le_log {B : ℕ} (S : Finset ℕ)
    (hpos : ∀ y ∈ S, 0 < y) (hle : ∀ y ∈ S, y ≤ B)
    (hgap : ∀ y ∈ S, ∀ y' ∈ S, y < y' → 2 * y ≤ y') :
    S.card ≤ B.log2 + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hB : 0 < B := by
    obtain ⟨y, hy⟩ := hne
    have h1 := hpos y hy
    have h2 := hle y hy
    omega
  have hinj : Set.InjOn (fun y => y.log2) (S : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h' | h'
    · have h1 : x.log2 < y.log2 := log2_lt (hpos x hx) (hgap x hx y hy h')
      exact absurd hxy (ne_of_lt h1)
    · have h1 : y.log2 < x.log2 := log2_lt (hpos y hy) (hgap y hy x hx h')
      exact absurd hxy.symm (ne_of_lt h1)
  have hsub : S.image (fun y => y.log2) ⊆ Finset.range (B.log2 + 1) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_range.mpr ?_
    have hy0 : 0 < y := hpos y hy
    have hyle : y ≤ B := hle y hy
    have hpowy : 2 ^ y.log2 ≤ y := (Nat.le_log2 (by omega : y ≠ 0)).mp le_rfl
    have hb : y.log2 ≤ B.log2 := (Nat.le_log2 (by omega : B ≠ 0)).mpr (le_trans hpowy hyle)
    linarith
  calc S.card = (S.image (fun y => y.log2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (B.log2 + 1)).card := Finset.card_le_card hsub
    _ = B.log2 + 1 := Finset.card_range _

/-! ## 1b. `ℕ` 代表元版本的模平方根计数 -/

/-- `[0,n)` 中满足 `r² ≡ d (mod n)` 的剩余类代表元集合。 -/
def rootsNat (n d : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun r => r * r ≡ d [MOD n])

@[simp] theorem mem_rootsNat {n d r : ℕ} :
    r ∈ rootsNat n d ↔ r < n ∧ r * r ≡ d [MOD n] := by
  simp [rootsNat]

/-- `p ∣ d` 且 `p² ∣ p^e`（`e≥2`）时，`r² ≡ d (mod p^e)` 无解（`d` 无平方因子）。 -/
theorem rootsNat_primePow_eq_empty_of_dvd {p e d : ℕ} (hp : p.Prime)
    (hd : Squarefree d) (hpd : p ∣ d) (he : 2 ≤ e) :
    rootsNat (p ^ e) d = ∅ := by
  ext r
  simp only [Finset.notMem_empty, iff_false, mem_rootsNat]
  rintro ⟨hrlt, hrmod⟩
  have hsquare : ¬ p * p ∣ d := (Nat.squarefree_iff_prime_squarefree.mp hd) p hp
  have hp2dvdn : p * p ∣ p ^ e := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    refine ⟨p ^ k, ?_⟩
    rw [pow_add]
    ring
  have h1 : r * r ≡ d [MOD p * p] := Nat.ModEq.of_dvd hp2dvdn hrmod
  have h2 : r * r ≡ d [MOD p] := Nat.ModEq.of_dvd (dvd_mul_right p p) h1
  have hd0 : d ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpd
  have hrr0 : r * r ≡ 0 [MOD p] := h2.trans hd0
  have hprr : p ∣ r * r := Nat.modEq_zero_iff_dvd.mp hrr0
  have hpr : p ∣ r := by
    rcases hp.dvd_mul.mp hprr with h | h
    · exact h
    · exact h
  have hprr2 : p * p ∣ r * r := by
    obtain ⟨k, rfl⟩ := hpr
    refine ⟨k * k, ?_⟩
    ring
  have hminus : ((p * p : ℕ) : ℤ) ∣ (d : ℤ) - ((r * r : ℕ) : ℤ) :=
    Nat.modEq_iff_dvd.mp h1
  have hrr_int : ((p * p : ℕ) : ℤ) ∣ ((r * r : ℕ) : ℤ) := by
    exact_mod_cast hprr2
  have hd_int : ((p * p : ℕ) : ℤ) ∣ (d : ℤ) := by
    have := dvd_add hminus hrr_int
    simpa using this
  exact hsquare (Int.natCast_dvd_natCast.mp hd_int)

/-- `p` 为奇素数或任意素数，`p ∣ d` 时模 `p` 的平方根至多一个（只能是 `0`）。 -/
theorem rootsNat_prime_dvd_card_le_one {p d : ℕ} (hp : p.Prime) (hpd : p ∣ d) :
    (rootsNat p d).card ≤ 1 := by
  have hsub : rootsNat p d ⊆ {0} := by
    intro r hr
    rw [mem_rootsNat] at hr
    obtain ⟨hrlt, hrmod⟩ := hr
    have hd0 : d ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpd
    have hrr0 : r * r ≡ 0 [MOD p] := hrmod.trans hd0
    have hrr : p ∣ r * r := Nat.modEq_zero_iff_dvd.mp hrr0
    have hpr : p ∣ r := by
      rcases hp.dvd_mul.mp hrr with h | h
      · exact h
      · exact h
    have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hpr hrlt
    simp [hr0]
  calc (rootsNat p d).card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := by simp

/-- 奇素数 `p ∤ d` 时，模 `p^e` 的平方根在模 `p` 的约化下单射。 -/
theorem rootsNat_odd_lift_inj {p e d r s : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (he : 0 < e) (hpd : ¬ p ∣ d)
    (hr : r < p ^ e) (hs : s < p ^ e)
    (hr2 : r * r ≡ d [MOD p ^ e]) (hs2 : s * s ≡ d [MOD p ^ e])
    (hmodp : r ≡ s [MOD p]) : r = s := by
  have hp_dvd_n : p ∣ p ^ e := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [hk, pow_succ]
    exact ⟨p ^ k, by ring⟩
  have hpr : ¬ p ∣ r := by
    intro hpr
    have hrr0 : r * r ≡ 0 [MOD p] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left hpr r
    have hmodd : r * r ≡ d [MOD p] := Nat.ModEq.of_dvd hp_dvd_n hr2
    exact hpd (Nat.modEq_zero_iff_dvd.mp (hmodd.symm.trans hrr0))
  have hps : ¬ p ∣ s := by
    intro hps
    have hss0 : s * s ≡ 0 [MOD p] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left hps s
    have hmodd : s * s ≡ d [MOD p] := Nat.ModEq.of_dvd hp_dvd_n hs2
    exact hpd (Nat.modEq_zero_iff_dvd.mp (hmodd.symm.trans hss0))
  have hnotsum : ¬ p ∣ r + s := by
    intro hsum
    have hsum0 : r + s ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hsum
    have hsum_eq : r + s ≡ r + r [MOD p] := (hmodp.add_left r).symm
    have h2r0 : r + r ≡ 0 [MOD p] := hsum_eq.symm.trans hsum0
    have h2r : p ∣ r + r := Nat.modEq_zero_iff_dvd.mp h2r0
    have h2r' : p ∣ 2 * r := by simpa [two_mul] using h2r
    have hpnot2 : ¬ p ∣ 2 := by
      intro h
      exact hpodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    rcases hp.dvd_mul.mp h2r' with h | h
    · exact hpnot2 h
    · exact hpr h
  have hcop_p : Nat.Coprime p (r + s) := hp.coprime_iff_not_dvd.mpr hnotsum
  have hcop : Nat.Coprime (p ^ e) (r + s) := Nat.Coprime.pow_left e hcop_p
  have hmod : r * r ≡ s * s [MOD p ^ e] := hr2.trans hs2.symm
  have hdiff_int : ((p ^ e : ℕ) : ℤ) ∣ ((s : ℤ) ^ 2 - (r : ℤ) ^ 2) := by
    have h := Nat.modEq_iff_dvd.mp hmod
    simpa [pow_two] using h
  have habs1 : p ^ e ∣ (((s : ℤ) ^ 2 - (r : ℤ) ^ 2)).natAbs :=
    (Int.natCast_dvd).mp (by simpa using hdiff_int)
  have hprod_abs : (((s : ℤ) ^ 2 - (r : ℤ) ^ 2)).natAbs =
      ((r : ℤ) - (s : ℤ)).natAbs * (r + s) := by
    have hscope : (s : ℤ) ^ 2 - (r : ℤ) ^ 2 = -(((r : ℤ) - (s : ℤ)) * ((r : ℤ) + (s : ℤ))) := by
      ring
    have hsum_cast : (r : ℤ) + (s : ℤ) = ((r + s : ℕ) : ℤ) := by push_cast; ring
    rw [hscope, Int.natAbs_neg, Int.natAbs_mul, hsum_cast, Int.natAbs_natCast]
  have hprod_nat : p ^ e ∣ ((r : ℤ) - (s : ℤ)).natAbs * (r + s) := by
    rw [← hprod_abs]
    exact habs1
  have hdvd_diff : p ^ e ∣ ((r : ℤ) - (s : ℤ)).natAbs :=
    hcop.dvd_of_dvd_mul_right hprod_nat
  have hlt : ((r : ℤ) - (s : ℤ)).natAbs < p ^ e := by
    omega
  have hzero : ((r : ℤ) - (s : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
  have hzero' : (r : ℤ) - (s : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero
  omega

/-- 奇素数 `p`、`p ∤ d`：模 `p^e` 的平方根至多 2 个。 -/
theorem rootsNat_primePow_odd_le_two {p e d : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (he : 0 < e) (hpd : ¬ p ∣ d) :
    (rootsNat (p ^ e) d).card ≤ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let T : Finset (ZMod p) := Finset.univ.filter (fun x => x * x = (d : ZMod p))
  have hp_dvd_n : p ∣ p ^ e := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [hk, pow_succ]
    exact ⟨p ^ k, by ring⟩
  have hmaps : ∀ r ∈ rootsNat (p ^ e) d, (r : ZMod p) ∈ T := by
    intro r hr
    rw [mem_rootsNat] at hr
    obtain ⟨hrlt, hrmod⟩ := hr
    have hmodp : r * r ≡ d [MOD p] := Nat.ModEq.of_dvd hp_dvd_n hrmod
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((r * r : ℕ) : ZMod p) = (d : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (r * r) d p).mpr hmodp
    simpa [Nat.cast_mul] using hcast
  have hinj : Set.InjOn (fun r : ℕ => (r : ZMod p)) (rootsNat (p ^ e) d : Set ℕ) := by
    intro r hr s hs hEq
    rw [Finset.mem_coe, mem_rootsNat] at hr hs
    have hmodp : r ≡ s [MOD p] := (ZMod.natCast_eq_natCast_iff r s p).mp hEq
    exact rootsNat_odd_lift_inj hp hpodd he hpd hr.1 hs.1 hr.2 hs.2 hmodp
  have himg : (rootsNat (p ^ e) d).image (fun r : ℕ => (r : ZMod p)) ⊆ T := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact hmaps r hr
  have hcard : (rootsNat (p ^ e) d).card ≤ T.card := by
    calc (rootsNat (p ^ e) d).card
        = ((rootsNat (p ^ e) d).image (fun r : ℕ => (r : ZMod p))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card himg
  have hT : T.card ≤ 2 := by
    rcases T.eq_empty_or_nonempty with hTempty | hTne
    · simp [hTempty]
    · obtain ⟨x0, hx0⟩ := hTne
      have hsub : T ⊆ {x0, -x0} := by
        intro x hx
        have hx2 : x * x = (d : ZMod p) := (Finset.mem_filter.mp hx).2
        have hx02 : x0 * x0 = (d : ZMod p) := (Finset.mem_filter.mp hx0).2
        have hzero : (x - x0) * (x + x0) = 0 := by
          linear_combination hx2 - hx02
        rcases mul_eq_zero.mp hzero with h | h
        · have hxeq : x = x0 := by linear_combination h
          rw [hxeq]
          simp
        · have hxeq : x = -x0 := by linear_combination h
          rw [hxeq]
          simp
      calc T.card ≤ ({x0, -x0} : Finset (ZMod p)).card := Finset.card_le_card hsub
        _ ≤ 2 := by
          calc ({x0, -x0} : Finset (ZMod p)).card ≤ 1 + ({-x0} : Finset (ZMod p)).card :=
                Finset.card_insert_le _ _
            _ = 2 := by simp
  exact hcard.trans hT

/-! ### 2-进局部根数 -/

/-- 若 `A*B` 被 `2^e` 整除，`A` 恰被 `2` 整除一次（`2∣A`, `4∤A`），则 `2^(e-1) ∣ B`。 -/
theorem two_pow_pred_dvd_of_mul {e A B : ℕ} (he : 2 ≤ e)
    (hAB : 2 ^ e ∣ A * B) (hA2 : 2 ∣ A) (hA4 : ¬ 4 ∣ A) :
    2 ^ (e - 1) ∣ B := by
  obtain ⟨a, rfl⟩ := hA2
  have haodd : ¬ 2 ∣ a := by
    intro ha
    obtain ⟨c, rfl⟩ := ha
    exact hA4 ⟨c, by ring⟩
  have hcancel : 2 ^ (e - 1) ∣ a * B := by
    have he' : e = (e - 1) + 1 := by omega
    have h := hAB
    rw [he', pow_succ] at h
    have h' : (2 : ℕ) * (2 ^ (e - 1)) ∣ (2 : ℕ) * (a * B) := by
      calc (2 : ℕ) * (2 ^ (e - 1)) = 2 ^ (e - 1) * 2 := by ring
        _ ∣ 2 * a * B := h
        _ = 2 * (a * B) := by ring
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h'
  have hcop2 : Nat.Coprime 2 a := (Nat.prime_two.coprime_iff_not_dvd).mpr haodd
  have hcop : Nat.Coprime (2 ^ (e - 1)) a := Nat.Coprime.pow_left (e - 1) hcop2
  have hcomm : 2 ^ (e - 1) ∣ B * a := by rwa [mul_comm] at hcancel
  exact hcop.dvd_of_dvd_mul_right hcomm

/-- 两个奇数的和与差中，恰有一个被 4 整除；于是乘积被 `2^e` 整除时，另一个被 `2^(e-1)` 整除。 -/
theorem two_pow_pred_dvd_sum_or_diff {e s r : ℕ} (he : 3 ≤ e)
    (hsodd : Odd s) (hrodd : Odd r)
    (hprod : 2 ^ e ∣ (s + r) * ((s : ℤ) - (r : ℤ)).natAbs) :
    (2 ^ (e - 1) ∣ s + r) ∨ (2 ^ (e - 1) ∣ ((s : ℤ) - (r : ℤ)).natAbs) := by
  obtain ⟨u, hu⟩ := hsodd
  obtain ⟨v, hv⟩ := hrodd
  rcases le_total r s with hrs | hsr
  · have hD_eq : ((s : ℤ) - (r : ℤ)).natAbs = s - r := by
      have h2 : (s : ℤ) - (r : ℤ) = ((s - r : ℕ) : ℤ) := by omega
      rw [h2, Int.natAbs_natCast]
    have hpar : ((s + r) % 4 = 0 ∧ (s - r) % 4 = 2) ∨
        ((s + r) % 4 = 2 ∧ (s - r) % 4 = 0) := by
      omega
    have hprod' : 2 ^ e ∣ (s + r) * (s - r) := by rwa [hD_eq] at hprod
    rcases hpar with ⟨hA0, hD2⟩ | ⟨hA2, hD0⟩
    · have hD_even : 2 ∣ s - r := by omega
      have hD_not4 : ¬ 4 ∣ s - r := by omega
      have hprod'' : 2 ^ e ∣ (s - r) * (s + r) := by rwa [mul_comm] at hprod'
      have hres := two_pow_pred_dvd_of_mul (A := s - r) (B := s + r)
        (by omega : 2 ≤ e) hprod'' hD_even hD_not4
      exact Or.inl hres
    · have hA_even : 2 ∣ s + r := by omega
      have hA_not4 : ¬ 4 ∣ s + r := by omega
      have hres := two_pow_pred_dvd_of_mul (A := s + r) (B := s - r)
        (by omega : 2 ≤ e) hprod' hA_even hA_not4
      exact Or.inr (by rwa [hD_eq])
  · have hD_eq : ((s : ℤ) - (r : ℤ)).natAbs = r - s := by
      have h2 : (s : ℤ) - (r : ℤ) = -((r - s : ℕ) : ℤ) := by omega
      rw [h2, Int.natAbs_neg, Int.natAbs_natCast]
    have hpar : ((s + r) % 4 = 0 ∧ (r - s) % 4 = 2) ∨
        ((s + r) % 4 = 2 ∧ (r - s) % 4 = 0) := by
      omega
    have hprod' : 2 ^ e ∣ (s + r) * (r - s) := by rwa [hD_eq] at hprod
    rcases hpar with ⟨hA0, hD2⟩ | ⟨hA2, hD0⟩
    · have hD_even : 2 ∣ r - s := by omega
      have hD_not4 : ¬ 4 ∣ r - s := by omega
      have hprod'' : 2 ^ e ∣ (r - s) * (s + r) := by rwa [mul_comm] at hprod'
      have hres := two_pow_pred_dvd_of_mul (A := r - s) (B := s + r)
        (by omega : 2 ≤ e) hprod'' hD_even hD_not4
      exact Or.inl hres
    · have hA_even : 2 ∣ s + r := by omega
      have hA_not4 : ¬ 4 ∣ s + r := by omega
      have hres := two_pow_pred_dvd_of_mul (A := s + r) (B := r - s)
        (by omega : 2 ≤ e) hprod' hA_even hA_not4
      exact Or.inr (by rwa [hD_eq])

/-- `m ∣ |a−b|`（整数差的 natAbs）⟹ `a ≡ b (mod m)`。 -/
theorem modEq_of_dvd_natAbs_sub {m a b : ℕ} (h : m ∣ ((a : ℤ) - (b : ℤ)).natAbs) :
    a ≡ b [MOD m] := by
  have h' : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := (Int.natCast_dvd).mpr h
  have hneg : (m : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    have := dvd_neg.mpr h'
    simpa using this
  exact Nat.modEq_iff_dvd.mpr hneg

/-- `a + b ≡ 0 (mod m)` ⟹ `a ≡ −b (mod m)`（自然数代表元形式）。 -/
theorem mod_eq_sub_of_add_modEq_zero {m a b : ℕ} (hm : 0 < m)
    (h : a + b ≡ 0 [MOD m]) : a % m = (m - b % m) % m := by
  have hA : a % m < m := Nat.mod_lt a hm
  have hB : b % m < m := Nat.mod_lt b hm
  have hmod : (a % m + b % m) % m = 0 := by
    unfold Nat.ModEq at h
    rwa [Nat.add_mod] at h
  by_cases hAB : a % m + b % m = 0
  · have ha0 : a % m = 0 := by omega
    have hb0 : b % m = 0 := by omega
    rw [ha0, hb0]
    simp
  · have hABm : a % m + b % m = m := by
      have hdvd : m ∣ a % m + b % m := Nat.modEq_zero_iff_dvd.mp hmod
      obtain ⟨k, hk⟩ := hdvd
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        rw [hkz, mul_zero] at hk
        omega
      have hklt : k < 2 := by
        have hlt2 : a % m + b % m < 2 * m := by omega
        have : m * k < m * 2 := by omega
        exact (Nat.mul_lt_mul_left hm).mp (by simpa [mul_comm] using this)
      have hk1 : k = 1 := by omega
      subst k
      simpa using hk
    have hBpos : 0 < b % m := by omega
    have hsub : m - b % m = a % m := by omega
    rw [hsub, Nat.mod_eq_of_lt hA]

/-- 在 `[0,2m)` 中，固定模 `m` 剩余类的元素至多 2 个。 -/
theorem fiber_mod_le_two {m n x : ℕ} (hm : 0 < m) (hn : n = 2 * m)
    (S : Finset ℕ) (hS : ∀ s ∈ S, s < n) (hx : x < m) :
    (S.filter (fun s => s % m = x)).card ≤ 2 := by
  have hsub : S.filter (fun s => s % m = x) ⊆ {x, x + m} := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hsS, hmod⟩ := hs
    have hlt := hS s hsS
    have hq : s / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    set q := s / m with hqdef
    have hq' : q < 2 := hq
    have hdecomp : m * q + s % m = s := by
      rw [hqdef]
      exact Nat.div_add_mod s m
    interval_cases q
    · have hs : s = x := by
        have hdecomp' : s % m = s := by simpa using hdecomp
        omega
      rw [hs]; simp
    · have hs : s = x + m := by
        have hdecomp' : m + s % m = s := by simpa using hdecomp
        omega
      rw [hs]; simp
  calc (S.filter (fun s => s % m = x)).card ≤ ({x, x + m} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := by
      calc ({x, x + m} : Finset ℕ).card ≤ 1 + ({x + m} : Finset ℕ).card :=
            Finset.card_insert_le _ _
        _ = 2 := by simp

/-- **2-幂局部根数**：`d` 无平方因子，模 `2^e` 的平方根至多 4 个（`e≥1`）。 -/
theorem rootsNat_two_pow_le_four {e d : ℕ} (he : 1 ≤ e) (hd : Squarefree d) :
    (rootsNat (2 ^ e) d).card ≤ 4 := by
  by_cases he2 : e ≤ 2
  · have hsub : rootsNat (2 ^ e) d ⊆ Finset.range (2 ^ e) := Finset.filter_subset _ _
    calc (rootsNat (2 ^ e) d).card ≤ (Finset.range (2 ^ e)).card := Finset.card_le_card hsub
      _ = 2 ^ e := Finset.card_range _
      _ ≤ 4 := by interval_cases e <;> norm_num at *
  · have he3 : 3 ≤ e := by omega
    by_cases h2d : 2 ∣ d
    · rw [rootsNat_primePow_eq_empty_of_dvd Nat.prime_two hd h2d (by omega : 2 ≤ e)]
      simp
    · let S := rootsNat (2 ^ e) d
      rcases S.eq_empty_or_nonempty with hem | ⟨r0, hr0⟩
      · rw [show rootsNat (2 ^ e) d = S from rfl, hem]
        simp
      · have odd_of_mem : ∀ r ∈ S, Odd r := by
          intro r hr
          have hrmem : r ∈ rootsNat (2 ^ e) d := by
            rw [show rootsNat (2 ^ e) d = S from rfl]
            exact hr
          rw [mem_rootsNat] at hrmem
          obtain ⟨hrlt, hrmod⟩ := hrmem
          apply Nat.not_even_iff_odd.mp
          rw [even_iff_two_dvd]
          intro heven
          have h4dvdn : 4 ∣ 2 ^ e := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he3
            refine ⟨2 ^ k * 2, ?_⟩
            rw [hk, pow_add]
            ring
          have hmod4 : r * r ≡ d [MOD 4] := Nat.ModEq.of_dvd h4dvdn hrmod
          have hmod2 : r * r ≡ d [MOD 2] := Nat.ModEq.of_dvd (by norm_num : 2 ∣ 4) hmod4
          have h2rr : 2 ∣ r * r := dvd_mul_of_dvd_left heven r
          have hrr0 : r * r ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr h2rr
          exact h2d (Nat.modEq_zero_iff_dvd.mp (hmod2.symm.trans hrr0))
        have hr0mem : r0 ∈ rootsNat (2 ^ e) d := hr0
        rw [mem_rootsNat] at hr0mem
        have hr0odd : Odd r0 := odd_of_mem r0 hr0
        set m := 2 ^ (e - 1) with hm_def
        have hmpos : 0 < m := pow_pos (by norm_num) _
        have hn_eq : 2 ^ e = 2 * m := by
          have he' : e = (e - 1) + 1 := by omega
          rw [he', pow_succ]
          ring
        have hclass : ∀ s ∈ S, s % m = r0 % m ∨ s % m = (m - r0 % m) % m := by
          intro s hs
          have hsroot : s ∈ rootsNat (2 ^ e) d := hs
          rw [mem_rootsNat] at hsroot
          obtain ⟨hslt, hsmod⟩ := hsroot
          have hsodd : Odd s := odd_of_mem s hs
          have hmod : s * s ≡ r0 * r0 [MOD 2 ^ e] := hsmod.trans hr0mem.2.symm
          have hdiff_int : ((2 ^ e : ℕ) : ℤ) ∣ ((r0 : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
            have h := Nat.modEq_iff_dvd.mp hmod
            simpa [pow_two] using h
          have habs : 2 ^ e ∣ (((r0 : ℤ) ^ 2 - (s : ℤ) ^ 2)).natAbs :=
            (Int.natCast_dvd).mp (by simpa using hdiff_int)
          have hprod_abs : (((r0 : ℤ) ^ 2 - (s : ℤ) ^ 2)).natAbs =
              (s + r0) * ((s : ℤ) - (r0 : ℤ)).natAbs := by
            have hscope : (r0 : ℤ) ^ 2 - (s : ℤ) ^ 2 =
                -(((s : ℤ) - (r0 : ℤ)) * ((s : ℤ) + (r0 : ℤ))) := by ring
            have hsum_cast : (s : ℤ) + (r0 : ℤ) = ((s + r0 : ℕ) : ℤ) := by push_cast; ring
            rw [hscope, Int.natAbs_neg, Int.natAbs_mul, hsum_cast, Int.natAbs_natCast]
            ring
          have hprod : 2 ^ e ∣ (s + r0) * ((s : ℤ) - (r0 : ℤ)).natAbs := by
            rw [← hprod_abs]
            exact habs
          rcases two_pow_pred_dvd_sum_or_diff he3 hsodd hr0odd hprod with hsum | hdiff
          · exact Or.inr (mod_eq_sub_of_add_modEq_zero hmpos (Nat.modEq_zero_iff_dvd.mpr hsum))
          · exact Or.inl (modEq_of_dvd_natAbs_sub hdiff)
        let f : ℕ → ℕ := fun s => s % m
        have himg_sub : S.image f ⊆ {r0 % m, (m - r0 % m) % m} := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨s, hs, rfl⟩ := hx
          change s % m ∈ ({r0 % m, (m - r0 % m) % m} : Finset ℕ)
          rcases hclass s hs with h | h
          · rw [h]; simp
          · rw [h]; simp
        have himg : (S.image f).card ≤ 2 := by
          calc (S.image f).card ≤ ({r0 % m, (m - r0 % m) % m} : Finset ℕ).card :=
                Finset.card_le_card himg_sub
            _ ≤ 2 := by
              calc ({r0 % m, (m - r0 % m) % m} : Finset ℕ).card
                  ≤ 1 + ({(m - r0 % m) % m} : Finset ℕ).card := Finset.card_insert_le _ _
                _ = 2 := by simp
        have hfiber : ∀ x ∈ S.image f, (S.filter (fun s => f s = x)).card ≤ 2 := by
          intro x hx
          have hxsub := himg_sub hx
          have hxlt : x < m := by
            rcases Finset.mem_insert.mp hxsub with h | h
            · rw [h]
              exact Nat.mod_lt r0 hmpos
            · rw [Finset.mem_singleton.mp h]
              exact Nat.mod_lt _ hmpos
          exact fiber_mod_le_two hmpos hn_eq S (fun s hs => (mem_rootsNat.mp hs).1) hxlt
        have hmem : ∀ s ∈ S, f s ∈ S.image f := by
          intro s hs
          exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
        calc S.card = ∑ x ∈ S.image f, (S.filter (fun s => f s = x)).card :=
              Finset.card_eq_sum_card_fiberwise hmem
          _ ≤ ∑ x ∈ S.image f, 2 := Finset.sum_le_sum hfiber
          _ = (S.image f).card * 2 := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * 2 := by
                have := Nat.mul_le_mul_right 2 himg
                simpa [Nat.mul_comm] using this
          _ = 4 := by norm_num

/-- **全局平方根计数**：`n ≥ 1`，`d` 无平方因子，则
`#{r ∈ [0,n) : r² ≡ d (mod n)} ≤ 4 · 2^{ω(n)}`，其中 `ω(n)=n.primeFactors.card`。 -/
theorem rootsNat_card_le {n d : ℕ} (hn : 0 < n) (hd : Squarefree d) :
    (rootsNat n d).card ≤ 4 * 2 ^ n.primeFactors.card := by
  classical
  have hn0 : n ≠ 0 := by omega
  haveI : NeZero n := ⟨hn0⟩
  let T : Finset (Π p : n.primeFactors, ℕ) :=
    Fintype.piFinset (fun p : n.primeFactors =>
      rootsNat ((p : ℕ) ^ n.factorization (p : ℕ)) d)
  let φ : ℕ → Π p : n.primeFactors, ℕ :=
    fun r p => ((ZMod.equivPi n hn0 (r : ZMod n)) p).val
  have hmaps : ∀ r ∈ rootsNat n d, φ r ∈ T := by
    intro r hr
    rw [mem_rootsNat] at hr
    obtain ⟨hrlt, hrmod⟩ := hr
    have hsq : (r : ZMod n) * (r : ZMod n) = (d : ZMod n) := by
      have h := (ZMod.natCast_eq_natCast_iff (r * r) d n).mpr hrmod
      simpa [Nat.cast_mul] using h
    rw [Fintype.mem_piFinset]
    intro p
    have hp : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primeFactors p.2
    haveI : NeZero ((p : ℕ) ^ n.factorization (p : ℕ)) :=
      ⟨pow_ne_zero _ hp.ne_zero⟩
    have hcomp : (ZMod.equivPi n hn0 (r : ZMod n)) p * (ZMod.equivPi n hn0 (r : ZMod n)) p =
        (d : ZMod ((p : ℕ) ^ n.factorization (p : ℕ))) := by
      have hcongr := congrArg (ZMod.equivPi n hn0) hsq
      have hfun := congrFun hcongr p
      simpa [map_mul, map_natCast] using hfun
    rw [mem_rootsNat]
    constructor
    · exact ZMod.val_lt _
    · have hcast : ((((ZMod.equivPi n hn0 (r : ZMod n)) p).val *
          ((ZMod.equivPi n hn0 (r : ZMod n)) p).val : ℕ) :
            ZMod ((p : ℕ) ^ n.factorization (p : ℕ))) =
          (d : ZMod ((p : ℕ) ^ n.factorization (p : ℕ))) := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcomp
      exact (ZMod.natCast_eq_natCast_iff _ d ((p : ℕ) ^ n.factorization (p : ℕ))).mp hcast
  have hinj : Set.InjOn φ (rootsNat n d : Set ℕ) := by
    intro r hr s hs hEq
    rw [Finset.mem_coe, mem_rootsNat] at hr hs
    have hcompEq : ∀ p : n.primeFactors,
        (ZMod.equivPi n hn0 (r : ZMod n)) p = (ZMod.equivPi n hn0 (s : ZMod n)) p := by
      intro p
      have hp : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primeFactors p.2
      haveI : NeZero ((p : ℕ) ^ n.factorization (p : ℕ)) :=
        ⟨pow_ne_zero _ hp.ne_zero⟩
      have hvalEq := congrFun hEq p
      have hcastEq : ((((ZMod.equivPi n hn0 (r : ZMod n)) p).val : ℕ) :
          ZMod ((p : ℕ) ^ n.factorization (p : ℕ))) =
          (((ZMod.equivPi n hn0 (s : ZMod n)) p).val : ℕ) := by
        change ((φ r p : ℕ) : ZMod ((p : ℕ) ^ n.factorization (p : ℕ))) =
          ((φ s p : ℕ) : ZMod ((p : ℕ) ^ n.factorization (p : ℕ)))
        rw [hvalEq]
      simpa [ZMod.natCast_zmod_val] using hcastEq
    have htuple := funext hcompEq
    have hcast : (r : ZMod n) = (s : ZMod n) := (ZMod.equivPi n hn0).injective htuple
    have hmod : r ≡ s [MOD n] := (ZMod.natCast_eq_natCast_iff r s n).mp hcast
    exact Nat.ModEq.eq_of_lt_of_lt hmod hr.1 hs.1
  have himg : (rootsNat n d).image φ ⊆ T := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact hmaps r hr
  have hcard : (rootsNat n d).card ≤ T.card := by
    calc (rootsNat n d).card = ((rootsNat n d).image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card himg
  have hlocal : ∀ p : n.primeFactors,
      (rootsNat ((p : ℕ) ^ n.factorization (p : ℕ)) d).card ≤
        (if (p : ℕ) = 2 then 4 else 2) := by
    intro p
    have hp : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primeFactors p.2
    have hepos : 0 < n.factorization (p : ℕ) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.2)
    by_cases h2 : (p : ℕ) = 2
    · simp only [if_pos h2]
      have he2pos : 0 < n.factorization 2 := by simpa [h2] using hepos
      rw [h2]
      exact rootsNat_two_pow_le_four (by omega) hd
    · simp only [if_neg h2]
      by_cases hpd : (p : ℕ) ∣ d
      · rcases lt_or_ge (n.factorization (p : ℕ)) 2 with he2 | he2
        · have he1 : n.factorization (p : ℕ) = 1 := by omega
          rw [he1, pow_one]
          exact le_trans (rootsNat_prime_dvd_card_le_one hp hpd) (by norm_num)
        · rw [rootsNat_primePow_eq_empty_of_dvd hp hd hpd he2]
          simp
      · exact rootsNat_primePow_odd_le_two hp h2 hepos hpd
  have hTcard : T.card = ∏ p : n.primeFactors,
      (rootsNat ((p : ℕ) ^ n.factorization (p : ℕ)) d).card := by
    simp [T]
  have hprod_le : (∏ p : n.primeFactors,
      (rootsNat ((p : ℕ) ^ n.factorization (p : ℕ)) d).card) ≤
      ∏ p : n.primeFactors, (if (p : ℕ) = 2 then 4 else 2) := by
    exact Finset.prod_le_prod (fun p _ => hlocal p)
  let g : n.primeFactors → ℕ := fun p => if (p : ℕ) = 2 then 4 else 2
  have hg_le : (∏ p : n.primeFactors, g p) ≤ 4 * 2 ^ n.primeFactors.card := by
    by_cases h2mem : 2 ∈ n.primeFactors
    · let p0 : n.primeFactors := ⟨2, h2mem⟩
      have hsplit : ∏ p : n.primeFactors, g p =
          g p0 * ∏ p ∈ (Finset.univ.erase p0), g p := by
        rw [Finset.mul_prod_erase (Finset.univ : Finset n.primeFactors) g (Finset.mem_univ p0)]
      have hrest : ∀ p ∈ (Finset.univ.erase p0), g p = 2 := by
        intro p hp
        have hne : (p : ℕ) ≠ 2 := by
          intro h
          have : p = p0 := Subtype.ext h
          rw [this] at hp
          exact (Finset.notMem_erase p0 Finset.univ) hp
        simp [g, hne]
      rw [hsplit, Finset.prod_eq_pow_card (f := g) hrest]
      have hp0 : g p0 = 4 := by simp [g, p0]
      rw [hp0]
      have hle : (Finset.univ.erase p0).card ≤ (Finset.univ : Finset n.primeFactors).card :=
        Finset.card_erase_le
      have hpoweq : (Finset.univ : Finset n.primeFactors).card = n.primeFactors.card := by simp
      rw [← hpoweq]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hle)
    · have hconst : ∀ p : n.primeFactors, g p = 2 := by
        intro p
        have hne : (p : ℕ) ≠ 2 := by
          intro h
          apply h2mem
          rw [← h]
          exact p.2
        simp [g, hne]
      have hprod_eq : (∏ p : n.primeFactors, g p) = 2 ^ n.primeFactors.card := by
        calc (∏ p : n.primeFactors, g p) = ∏ _p : n.primeFactors, 2 :=
              Finset.prod_congr rfl (fun p _ => hconst p)
          _ = 2 ^ n.primeFactors.card := by simp
      rw [hprod_eq]
      have hpos : 0 < 2 ^ n.primeFactors.card := pow_pos (by norm_num) _
      nlinarith
  calc (rootsNat n d).card ≤ T.card := hcard
    _ = ∏ p : n.primeFactors,
        (rootsNat ((p : ℕ) ^ n.factorization (p : ℕ)) d).card := hTcard
    _ ≤ ∏ p : n.primeFactors, g p := hprod_le
    _ ≤ 4 * 2 ^ n.primeFactors.card := hg_le

/-! ## 2. 同余不变量给出的整除性

设 `(x_i, Y_i)` 为同一原始层 `(N, d₀)` 的两个解，且 `x_i ≡ r Y_i (mod N)`、`r² ≡ d₀ (mod N)`。
则 `N ∣ x₁x₂ − d₀Y₁Y₂` 与 `N ∣ Y₁x₂ − x₁Y₂`。
-/

/-- 根不变量给出 `A = x₁x₂ − d₀Y₁Y₂` 被 `N` 整除。 -/
theorem dvd_A_of_same_root {N : ℕ} {d0 x1 Y1 x2 Y2 : ℤ} {r : ZMod N}
    (hx1 : (x1 : ZMod N) = r * (Y1 : ZMod N))
    (hx2 : (x2 : ZMod N) = r * (Y2 : ZMod N))
    (hr : r ^ 2 = (d0 : ZMod N)) :
    (N : ℤ) ∣ x1 * x2 - d0 * Y1 * Y2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hx1, hx2]
  have hr2 : r * r = (d0 : ZMod N) := by simpa [pow_two] using hr
  linear_combination ((Y1 : ZMod N) * (Y2 : ZMod N)) * hr2

/-- 根不变量给出 `B = Y₁x₂ − x₁Y₂` 被 `N` 整除。 -/
theorem dvd_B_of_same_root {N : ℕ} {d0 x1 Y1 x2 Y2 : ℤ} {r : ZMod N}
    (hx1 : (x1 : ZMod N) = r * (Y1 : ZMod N))
    (hx2 : (x2 : ZMod N) = r * (Y2 : ZMod N)) :
    (N : ℤ) ∣ Y1 * x2 - x1 * Y2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hx1, hx2]
  ring

/-! ## 3. 整除性 ⟹ 单位关系（纯整数恒等式） -/

/-- **核心单位引理**：若 `x_i² − d₀Y_i² = N`（`N>0`）且 `N` 同时整除
`A = x₁x₂ − d₀Y₁Y₂` 与 `B = Y₁x₂ − x₁Y₂`，则存在整数 `a,b` 使
`α₁ = (a + b√d₀) α₂`，且 `a² − d₀b² = 1`。 -/
theorem unit_of_dvd {d0 N0 x1 Y1 x2 Y2 : ℤ} (hN0 : 0 < N0)
    (h1 : x1 ^ 2 - d0 * Y1 ^ 2 = N0) (h2 : x2 ^ 2 - d0 * Y2 ^ 2 = N0)
    (hA : N0 ∣ x1 * x2 - d0 * Y1 * Y2) (hB : N0 ∣ Y1 * x2 - x1 * Y2) :
    ∃ a b : ℤ, a ^ 2 - d0 * b ^ 2 = 1 ∧
      x1 = a * x2 + d0 * b * Y2 ∧ Y1 = b * x2 + a * Y2 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hx : x1 = a * x2 + d0 * b * Y2 := by
    have hmul : N0 * (x1 - (a * x2 + d0 * b * Y2)) = 0 := by
      calc
        N0 * (x1 - (a * x2 + d0 * b * Y2))
            = N0 * x1 - (N0 * a) * x2 - d0 * (N0 * b) * Y2 := by ring
        _ = N0 * x1 - (x1 * x2 - d0 * Y1 * Y2) * x2
              - d0 * (Y1 * x2 - x1 * Y2) * Y2 := by rw [← ha, ← hb]
        _ = x1 * (x2 ^ 2 - d0 * Y2 ^ 2) - (x1 * x2 - d0 * Y1 * Y2) * x2
              - d0 * (Y1 * x2 - x1 * Y2) * Y2 := by rw [← h2]; ring
        _ = 0 := by ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hN0)
    omega
  have hY : Y1 = b * x2 + a * Y2 := by
    have hmul : N0 * (Y1 - (b * x2 + a * Y2)) = 0 := by
      calc
        N0 * (Y1 - (b * x2 + a * Y2))
            = N0 * Y1 - (N0 * b) * x2 - (N0 * a) * Y2 := by ring
        _ = N0 * Y1 - (Y1 * x2 - x1 * Y2) * x2
              - (x1 * x2 - d0 * Y1 * Y2) * Y2 := by rw [← hb, ← ha]
        _ = Y1 * (x2 ^ 2 - d0 * Y2 ^ 2) - (Y1 * x2 - x1 * Y2) * x2
              - (x1 * x2 - d0 * Y1 * Y2) * Y2 := by rw [← h2]; ring
        _ = 0 := by ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hN0)
    omega
  have hnorm : a ^ 2 - d0 * b ^ 2 = 1 := by
    have hmul : N0 ^ 2 * (a ^ 2 - d0 * b ^ 2) = N0 ^ 2 := by
      calc
        N0 ^ 2 * (a ^ 2 - d0 * b ^ 2)
            = (N0 * a) ^ 2 - d0 * (N0 * b) ^ 2 := by ring
        _ = (x1 * x2 - d0 * Y1 * Y2) ^ 2 - d0 * (Y1 * x2 - x1 * Y2) ^ 2 := by
              rw [← ha, ← hb]
        _ = (x1 ^ 2 - d0 * Y1 ^ 2) * (x2 ^ 2 - d0 * Y2 ^ 2) := by ring
        _ = N0 ^ 2 := by rw [h1, h2]; ring
    have hN02 : N0 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hN0)
    have hmul' : N0 ^ 2 * (a ^ 2 - d0 * b ^ 2) = N0 ^ 2 * 1 := by
      rw [mul_one]
      exact hmul
    exact mul_left_cancel₀ hN02 hmul'
  exact ⟨a, b, hnorm, hx, hY⟩

/-- 同 `g`、同 `r` 的两个原始解，相差一个范数 1 的 `ℤ[√d₀]` 单位。 -/
theorem unit_of_same_root {N : ℕ} {d0 x1 Y1 x2 Y2 : ℤ} {r : ZMod N}
    (hN : 0 < N) (h1 : x1 ^ 2 - d0 * Y1 ^ 2 = (N : ℤ))
    (h2 : x2 ^ 2 - d0 * Y2 ^ 2 = (N : ℤ))
    (hx1 : (x1 : ZMod N) = r * (Y1 : ZMod N))
    (hx2 : (x2 : ZMod N) = r * (Y2 : ZMod N))
    (hr : r ^ 2 = (d0 : ZMod N)) :
    ∃ a b : ℤ, a ^ 2 - d0 * b ^ 2 = 1 ∧
      x1 = a * x2 + d0 * b * Y2 ∧ Y1 = b * x2 + a * Y2 := by
  exact unit_of_dvd (by exact_mod_cast hN) h1 h2
    (dvd_A_of_same_root hx1 hx2 hr) (dvd_B_of_same_root (d0 := d0) hx1 hx2)

/-! ## 4. 单位增长（正向像，`b ≥ 1, a ≥ 0` 的情形） -/

/-- 若 `a² − d₀b² = 1`、`a≥0`、`b≥1`、`d₀≥2`，则 `a≥2`。 -/
theorem a_ge_two_of_unit {d0 a b : ℤ} (hd0 : 2 ≤ d0) (hunit : a ^ 2 - d0 * b ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 1 ≤ b) : 2 ≤ a := by
  nlinarith [hunit, hd0, ha, hb]

/-- **正向单位增长**：若 `Y > 0`、`Y ≤ x`、`a≥2`、`b≥1`，则
`b x + a Y ≥ 2Y`。 -/
theorem unit_step_ge {a b x Y : ℤ} (hxY : Y ≤ x) (hY : 0 < Y)
    (ha : 2 ≤ a) (hb : 1 ≤ b) :
    2 * Y ≤ b * x + a * Y := by
  nlinarith [hxY, hY, ha, hb]

/-- 组装版（正向）：`x² = d₀Y² + N`（`N>0,d₀≥2`）⟹ `Y < x`；单位像的 `y` 分量至少翻倍。 -/
theorem unit_image_ge_two {d0 N a b x Y : ℤ} (hd0 : 2 ≤ d0) (hN : 0 < N)
    (hY : 0 < Y) (hx : 0 < x) (hsq : x ^ 2 = d0 * Y ^ 2 + N)
    (hunit : a ^ 2 - d0 * b ^ 2 = 1) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    2 * Y ≤ b * x + a * Y := by
  have hxY : Y ≤ x := by
    have hsq' : Y ^ 2 < x ^ 2 := by nlinarith [hsq, hd0, hY, hN]
    nlinarith [hsq', hx, hY]
  have ha2 : 2 ≤ a := a_ge_two_of_unit hd0 hunit ha hb
  exact unit_step_ge hxY hY ha2 hb

set_option maxHeartbeats 800000 in
/-- **定向单位增长**：两个正解由 `α₁=(a+b√d₀)α₂` 联系且 `Y₂<Y₁`，则必有
`a>0,b>0,a≥2`，从而 `Y₁≥3Y₂≥2Y₂`。 -/
theorem unit_oriented_growth {d0 N0 a b x1 Y1 x2 Y2 : ℤ}
    (hd0 : 2 ≤ d0) (hN0 : 0 < N0)
    (hx1 : 0 < x1) (hY1 : 0 < Y1) (hx2 : 0 < x2) (hY2 : 0 < Y2)
    (h1 : x1 ^ 2 - d0 * Y1 ^ 2 = N0) (h2 : x2 ^ 2 - d0 * Y2 ^ 2 = N0)
    (hunit : a ^ 2 - d0 * b ^ 2 = 1)
    (hxeq : x1 = a * x2 + d0 * b * Y2) (hYeq : Y1 = b * x2 + a * Y2)
    (hlt : Y2 < Y1) :
    2 * Y2 ≤ Y1 := by
  have ha_pos : 0 < a := by
    have hx1sq : d0 * Y1 ^ 2 < x1 ^ 2 := by nlinarith [h1, hN0]
    have hx2sq : d0 * Y2 ^ 2 < x2 ^ 2 := by nlinarith [h2, hN0]
    have hsum_pos : 0 < x1 * x2 + d0 * Y1 * Y2 := by
      have hA : 0 < x1 * x2 := mul_pos hx1 hx2
      have hB : 0 < d0 * Y1 * Y2 := by
        have hd0pos : 0 < d0 := by omega
        have hY1Y2 : 0 < Y1 * Y2 := mul_pos hY1 hY2
        nlinarith [mul_pos hd0pos hY1Y2]
      linarith
    have hprod_pos : 0 < (x1 * x2 - d0 * Y1 * Y2) * (x1 * x2 + d0 * Y1 * Y2) := by
      have hprod_sq : (d0 * Y1 * Y2) ^ 2 < (x1 * x2) ^ 2 := by
        have hd0pos : 0 < d0 := by omega
        have hp1 : 0 < d0 * Y1 ^ 2 := by
          exact mul_pos hd0pos (pow_pos hY1 2)
        have hp2 : 0 < d0 * Y2 ^ 2 := by
          exact mul_pos hd0pos (pow_pos hY2 2)
        have hmulA : (d0 * Y1 ^ 2) * (d0 * Y2 ^ 2) < x1 ^ 2 * (d0 * Y2 ^ 2) := by
          have h := mul_lt_mul_of_pos_right hx1sq hp2
          nlinarith [h]
        have hmulB : x1 ^ 2 * (d0 * Y2 ^ 2) < x1 ^ 2 * x2 ^ 2 :=
          mul_lt_mul_of_pos_left hx2sq (pow_pos hx1 2)
        have hmul : (d0 * Y1 ^ 2) * (d0 * Y2 ^ 2) < x1 ^ 2 * x2 ^ 2 :=
          lt_trans hmulA hmulB
        nlinarith [hmul]
      have hscale : (x1 * x2 - d0 * Y1 * Y2) * (x1 * x2 + d0 * Y1 * Y2) =
          (x1 * x2) ^ 2 - (d0 * Y1 * Y2) ^ 2 := by ring
      rw [hscale]
      linarith
    have hApos : 0 < x1 * x2 - d0 * Y1 * Y2 := by
      by_contra hle
      push_neg at hle
      have hnonpos : (x1 * x2 - d0 * Y1 * Y2) * (x1 * x2 + d0 * Y1 * Y2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum_pos)
      linarith
    have haN : N0 * a = x1 * x2 - d0 * Y1 * Y2 := by
      have e1 : x1 - a * x2 - d0 * b * Y2 = 0 := by rw [hxeq]; ring
      have e2 : Y1 - b * x2 - a * Y2 = 0 := by rw [hYeq]; ring
      linear_combination - x2 * e1 + d0 * Y2 * e2 - a * h2
    nlinarith [hApos, haN, hN0]
  have hb_pos : 0 < b := by
    rcases lt_trichotomy b 0 with hbneg | hbzero | hbpos
    · set c := -b with hcdef
      have hcpos : 0 < c := by omega
      have hc_eq : b = -c := by omega
      have ha_ge1 : 1 ≤ a := by omega
      have ha_ge2 : 2 ≤ a := by
        by_contra hcon
        have ha1 : a = 1 := by omega
        have hb2 : b ^ 2 = 0 := by nlinarith [hunit, ha1, hd0]
        nlinarith [hb2, hbneg]
      have h1' : (a - 1) * (a + 1) = d0 * c ^ 2 := by
        have hb2 : b ^ 2 = c ^ 2 := by rw [hc_eq]; ring
        nlinarith [hunit, hb2]
      have hlt1 : (a - 1) ^ 2 < d0 * c ^ 2 := by
        have hpos1 : 0 < a - 1 := by omega
        nlinarith [h1', hpos1]
      have hlt2 : d0 * Y2 ^ 2 < x2 ^ 2 := by nlinarith [h2, hN0]
      have hY2sqpos : 0 < Y2 ^ 2 := pow_pos hY2 2
      have hc2pos : 0 < c ^ 2 := pow_pos hcpos 2
      have hmul1 : (a - 1) ^ 2 * Y2 ^ 2 < (d0 * c ^ 2) * Y2 ^ 2 :=
        mul_lt_mul_of_pos_right hlt1 hY2sqpos
      have hmul2 : (d0 * c ^ 2) * Y2 ^ 2 < c ^ 2 * x2 ^ 2 := by
        have h := mul_lt_mul_of_pos_left hlt2 hc2pos
        nlinarith [h]
      have hsq_ineq : (a - 1) ^ 2 * Y2 ^ 2 < c ^ 2 * x2 ^ 2 := lt_trans hmul1 hmul2
      have hlin : (a - 1) * Y2 < c * x2 := by
        by_contra hle
        have hle' : c * x2 ≤ (a - 1) * Y2 := by omega
        have hP : 0 ≤ (a - 1) * Y2 :=
          mul_nonneg (by omega : (0 : ℤ) ≤ a - 1) (le_of_lt hY2)
        have hQ : 0 ≤ c * x2 := mul_nonneg (le_of_lt hcpos) (le_of_lt hx2)
        have hsquare : (c * x2) ^ 2 ≤ ((a - 1) * Y2) ^ 2 :=
          pow_le_pow_left₀ hQ hle' 2
        linarith
      have hY1lt : Y1 < Y2 := by
        rw [hYeq, hc_eq]
        nlinarith [hlin]
      exact absurd hY1lt (not_lt.mpr (le_of_lt hlt))
    · exfalso
      rw [hbzero] at hunit hYeq
      have ha1 : a = 1 := by nlinarith [hunit, ha_pos]
      rw [ha1] at hYeq
      nlinarith [hYeq, hlt]
    · exact hbpos
  have hb1 : 1 ≤ b := by omega
  have hb2pos : 1 ≤ b ^ 2 := by nlinarith [hb1]
  have ha2 : 2 ≤ a := by nlinarith [hunit, hd0, hb2pos, ha_pos]
  have hxY : Y2 ≤ x2 := by
    have hsq : Y2 ^ 2 < x2 ^ 2 := by nlinarith [h2, hd0, hY2, hN0]
    nlinarith [hsq, hx2, hY2]
  calc 2 * Y2 ≤ b * x2 + a * Y2 := unit_step_ge hxY hY2 ha2 hb1
    _ = Y1 := by rw [hYeq]

/-! ## 5. `τ(m)` 的初等下界与主轨道计数定理 -/

/-- `2^{ω(m)} ≤ τ(m)`。 -/
theorem two_pow_omega_le_tau {m : ℕ} (hm : 0 < m) :
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [Nat.card_divisors (Nat.pos_iff_ne_zero.mp hm)]
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by
        rw [Finset.prod_const]
    _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
        apply Finset.prod_le_prod
        intro p hp
        have hpos : 0 < m.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        omega

set_option maxHeartbeats 1600000 in
/-- **主轨道计数定理**：`D>0` 非平方，`N′>0`，则 `x²−Dy²=N′` 的 `y∈[1,B]`
至多有 `4·τ(N′)²·(log₂B+1)` 个。 -/
theorem pell_orbit_card_le_divisors_sq {D N' B : ℕ}
    (hD : 0 < D) (hnsq : ¬ IsSquare D) (hN' : 0 < N')
    (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) (hB : ∀ y ∈ S, y ≤ B)
    (hsol : ∀ y ∈ S, ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 - (D : ℤ) * (y : ℕ) ^ 2 = (N' : ℤ)) :
    S.card ≤ 4 * N'.divisors.card ^ 2 * (B.log2 + 1) := by
  classical
  -- 1. 拆出平方因子 D = s² d₀，d₀ 无平方因子。
  obtain ⟨s, d0, hDfac, hd0sqf⟩ := exists_sq_mul_squarefree D
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs
    · rw [hs0] at hDfac
      simp at hDfac
      omega
    · exact hs
  have hd0_pos : 0 < d0 := Nat.pos_of_ne_zero hd0sqf.ne_zero
  have hd0_ge2 : 2 ≤ d0 := by
    by_contra hcon
    have hd01 : d0 = 1 := by omega
    apply hnsq
    refine ⟨s, ?_⟩
    rw [← hDfac, hd01]
    ring
  -- 2. 每个 y∈S 选唯一的非负 x。
  have hxall : ∀ y : S, ∃ x : ℤ, 0 ≤ x ∧
      x ^ 2 - (D : ℤ) * ((y : ℕ) : ℤ) ^ 2 = (N' : ℤ) := fun y => hsol y y.2
  choose x hx using hxall
  let X : S → ℕ := fun y => (x y).toNat
  have hXcast : ∀ y : S, (X y : ℤ) = x y := fun y => Int.toNat_of_nonneg (hx y).1
  have hXpos : ∀ y : S, 0 < X y := by
    intro y
    have hxeq := (hx y).2
    have hx0 := (hx y).1
    have hy0 : (0 : ℤ) < ((y : ℕ) : ℤ) := by exact_mod_cast hpos y y.2
    have hxp : 0 < x y := by
      rcases lt_or_eq_of_le hx0 with h | h
      · exact h
      · exfalso
        rw [← h] at hxeq
        nlinarith [hD, hy0, hN']
    have hXz : (0 : ℤ) < (X y : ℤ) := by
      rw [hXcast y]
      exact hxp
    exact_mod_cast hXz
  let Y : S → ℕ := fun y => s * (y : ℕ)
  have hYpos : ∀ y : S, 0 < Y y := fun y => Nat.mul_pos hs_pos (hpos y y.2)
  have hYcast : ∀ y : S, ((Y y : ℕ) : ℤ) = (s : ℤ) * ((y : ℕ) : ℤ) := by
    intro y
    simp [Y]
  -- 原方程化为 X² − d₀ Y² = N′。
  have hint_eq : ∀ y : S, (X y : ℤ) ^ 2 - (d0 : ℤ) * (Y y : ℤ) ^ 2 = (N' : ℤ) := by
    intro y
    have h := (hx y).2
    have hDcast : (D : ℤ) = (d0 : ℤ) * (s : ℤ) ^ 2 := by
      have hh := congrArg (fun n : ℕ => (n : ℤ)) hDfac
      push_cast at hh
      nlinarith [hh]
    rw [hDcast] at h
    rw [hXcast y, hYcast y]
    ring_nf at h ⊢
    exact h
  -- 3. 原始化：g = gcd(X,Y)，x0 = X/g，Y0 = Y/g，N0 = N′/g²。
  let g : S → ℕ := fun y => Nat.gcd (X y) (Y y)
  let x0 : S → ℕ := fun y => X y / g y
  let Y0 : S → ℕ := fun y => Y y / g y
  let N0 : S → ℕ := fun y => N' / (g y) ^ 2
  have hgpos : ∀ y : S, 0 < g y := by
    intro y
    exact Nat.gcd_pos_of_pos_left (Y y) (hXpos y)
  have hX_eq : ∀ y : S, X y = g y * x0 y := by
    intro y
    dsimp [x0]
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left (X y) (Y y))).symm
  have hY_eq : ∀ y : S, Y y = g y * Y0 y := by
    intro y
    dsimp [Y0]
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right (X y) (Y y))).symm
  have hx0pos : ∀ y : S, 0 < x0 y := by
    intro y
    by_contra hcon
    have hz : x0 y = 0 := by omega
    have hX0 : X y = 0 := by rw [hX_eq y, hz, mul_zero]
    exact (Nat.pos_iff_ne_zero.mp (hXpos y)) hX0
  have hY0pos : ∀ y : S, 0 < Y0 y := by
    intro y
    by_contra hcon
    have hz : Y0 y = 0 := by omega
    have hY0 : Y y = 0 := by rw [hY_eq y, hz, mul_zero]
    exact (Nat.pos_iff_ne_zero.mp (hYpos y)) hY0
  have hg2_dvd_N : ∀ y : S, (g y) ^ 2 ∣ N' := by
    intro y
    have hgXz : (g y : ℤ) ∣ (X y : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left (X y) (Y y)
    have hgYz : (g y : ℤ) ∣ (Y y : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right (X y) (Y y)
    have hgXsq : (g y : ℤ) ^ 2 ∣ (X y : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ := hgXz
      refine ⟨k ^ 2, ?_⟩
      rw [hk]
      ring
    have hgYsq : (g y : ℤ) ^ 2 ∣ (Y y : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ := hgYz
      refine ⟨k ^ 2, ?_⟩
      rw [hk]
      ring
    have hgN : (g y : ℤ) ^ 2 ∣ (N' : ℤ) := by
      have hsub := dvd_sub hgXsq (dvd_mul_of_dvd_right hgYsq (d0 : ℤ))
      rw [hint_eq y] at hsub
      exact hsub
    exact Int.natCast_dvd_natCast.mp (by simpa using hgN)
  have hN0mul : ∀ y : S, N' = (g y) ^ 2 * N0 y := by
    intro y
    dsimp [N0]
    rw [mul_comm]
    exact (Nat.div_mul_cancel (hg2_dvd_N y)).symm
  have hN0pos : ∀ y : S, 0 < N0 y := by
    intro y
    have hprod : 0 < (g y) ^ 2 * N0 y := by
      rw [← hN0mul y]
      exact hN'
    have hg2pos : 0 < (g y) ^ 2 := pow_pos (hgpos y) 2
    by_contra hcon
    have hzero : N0 y = 0 := by omega
    rw [hzero, mul_zero] at hprod
    omega
  have hprimEq : ∀ y : S, (x0 y : ℤ) ^ 2 - (d0 : ℤ) * (Y0 y : ℤ) ^ 2 = (N0 y : ℤ) := by
    intro y
    have hxeq : (X y : ℤ) = (g y : ℤ) * (x0 y : ℤ) := by
      have h := hX_eq y
      push_cast [h]
      ring
    have hyeq : (Y y : ℤ) = (g y : ℤ) * (Y0 y : ℤ) := by
      have h := hY_eq y
      push_cast [h]
      ring
    have hgne : (g y : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hgpos y))
    have hg2nz : ((g y : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 hgne
    have hNcast : (N' : ℤ) = (g y : ℤ) ^ 2 * (N0 y : ℤ) := by
      have hh := congrArg (fun n : ℕ => (n : ℤ)) (hN0mul y)
      push_cast at hh
      exact hh
    have hmul : (g y : ℤ) ^ 2 * ((x0 y : ℤ) ^ 2 - (d0 : ℤ) * (Y0 y : ℤ) ^ 2) =
        (g y : ℤ) ^ 2 * (N0 y : ℤ) := by
      calc (g y : ℤ) ^ 2 * ((x0 y : ℤ) ^ 2 - (d0 : ℤ) * (Y0 y : ℤ) ^ 2)
          = (X y : ℤ) ^ 2 - (d0 : ℤ) * (Y y : ℤ) ^ 2 := by rw [hxeq, hyeq]; ring
        _ = (N' : ℤ) := hint_eq y
        _ = (g y : ℤ) ^ 2 * (N0 y : ℤ) := hNcast
    exact mul_left_cancel₀ hg2nz hmul
  have hcop0 : ∀ y : S, Nat.Coprime (x0 y) (Y0 y) := by
    intro y
    dsimp [x0, Y0, g]
    exact Nat.coprime_div_gcd_div_gcd (m := X y) (n := Y y) (hgpos y)
  have hNateq : ∀ y : S, (x0 y) ^ 2 = d0 * (Y0 y) ^ 2 + N0 y := by
    intro y
    have h := hprimEq y
    have h' : (x0 y : ℤ) ^ 2 = (d0 : ℤ) * (Y0 y : ℤ) ^ 2 + (N0 y : ℤ) := by linarith
    exact_mod_cast h'
  have hYN : ∀ y : S, Nat.Coprime (Y0 y) (N0 y) := by
    intro y
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hne1
    have hpy : p ∣ Y0 y := hpdiv.trans (Nat.gcd_dvd_left (Y0 y) (N0 y))
    have hpN : p ∣ N0 y := hpdiv.trans (Nat.gcd_dvd_right (Y0 y) (N0 y))
    have hpy2 : p ∣ (Y0 y) ^ 2 := by
      obtain ⟨k, hk⟩ := hpy
      refine ⟨p * k ^ 2, ?_⟩
      rw [hk]
      ring
    have hpx2 : p ∣ (x0 y) ^ 2 := by
      rw [hNateq y]
      exact dvd_add (dvd_mul_of_dvd_right hpy2 d0) hpN
    have hpx : p ∣ x0 y := hp.dvd_of_dvd_pow hpx2
    have hpxY : p ∣ Nat.gcd (x0 y) (Y0 y) := Nat.dvd_gcd hpx hpy
    have hgcd1 : Nat.gcd (x0 y) (Y0 y) = 1 := Nat.coprime_iff_gcd_eq_one.mp (hcop0 y)
    rw [hgcd1] at hpxY
    exact hp.not_dvd_one hpxY
  -- 4. 模 N0 的根 r = x0 · Y0⁻¹。
  let r : ∀ y : S, ZMod (N0 y) := fun y =>
    (x0 y : ZMod (N0 y)) * (Y0 y : ZMod (N0 y))⁻¹
  have hmul_inv : ∀ y : S, (Y0 y : ZMod (N0 y)) * (Y0 y : ZMod (N0 y))⁻¹ = 1 :=
    fun y => ZMod.coe_mul_inv_eq_one (Y0 y) (hYN y)
  have hx0sq_mod : ∀ y : S, (x0 y : ZMod (N0 y)) ^ 2 =
      (d0 : ZMod (N0 y)) * (Y0 y : ZMod (N0 y)) ^ 2 := by
    intro y
    have h := congrArg (fun n : ℕ => (n : ZMod (N0 y))) (hNateq y)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
  have hr2 : ∀ y : S, (r y) ^ 2 = (d0 : ZMod (N0 y)) := by
    intro y
    calc (r y) ^ 2
        = (x0 y : ZMod (N0 y)) ^ 2 * ((Y0 y : ZMod (N0 y))⁻¹) ^ 2 := by
          dsimp [r]
          ring
      _ = (d0 : ZMod (N0 y)) *
            ((Y0 y : ZMod (N0 y)) * (Y0 y : ZMod (N0 y))⁻¹) ^ 2 := by
          rw [hx0sq_mod y]
          ring
      _ = (d0 : ZMod (N0 y)) := by
          rw [hmul_inv y]
          ring
  have hxrel : ∀ y : S, (x0 y : ZMod (N0 y)) = r y * (Y0 y : ZMod (N0 y)) := by
    intro y
    calc (x0 y : ZMod (N0 y))
        = (x0 y : ZMod (N0 y)) * ((Y0 y : ZMod (N0 y)) * (Y0 y : ZMod (N0 y))⁻¹) := by
          rw [hmul_inv y, mul_one]
      _ = ((x0 y : ZMod (N0 y)) * (Y0 y : ZMod (N0 y))⁻¹) * (Y0 y : ZMod (N0 y)) := by
          ring
      _ = r y * (Y0 y : ZMod (N0 y)) := by rfl
  have hroot : ∀ y : S, (r y).val ∈ rootsNat (N0 y) d0 := by
    intro y
    haveI : NeZero (N0 y) := ⟨ne_of_gt (hN0pos y)⟩
    rw [mem_rootsNat]
    constructor
    · exact ZMod.val_lt (r y)
    · have hcast : ((((r y).val * (r y).val : ℕ)) : ZMod (N0 y)) = (d0 : ZMod (N0 y)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        simpa [pow_two] using hr2 y
      exact (ZMod.natCast_eq_natCast_iff _ d0 (N0 y)).mp hcast
  -- 5. 同 g、同 r.val 的两个解满足单位增长（从而 y 至少翻倍）。
  let Φ : S → ℕ × ℕ := fun y => (g y, (r y).val)
  have hgap : ∀ y z : S, Φ y = Φ z → (y : ℕ) < (z : ℕ) → 2 * (y : ℕ) ≤ (z : ℕ) := by
    intro y z hkey hyz
    haveI : NeZero (N0 y) := ⟨ne_of_gt (hN0pos y)⟩
    haveI : NeZero (N0 z) := ⟨ne_of_gt (hN0pos z)⟩
    have hgy : g y = g z := congrArg Prod.fst hkey
    have hrval : (r y).val = (r z).val := congrArg Prod.snd hkey
    have hN0eq : N0 y = N0 z := by
      dsimp [N0]
      rw [hgy]
    let v : ℕ := (r y).val
    have hy_rel : (x0 y : ZMod (N0 y)) = (v : ZMod (N0 y)) * (Y0 y : ZMod (N0 y)) := by
      dsimp [v]
      rw [ZMod.natCast_zmod_val]
      exact hxrel y
    have hz_rel : (x0 z : ZMod (N0 y)) = (v : ZMod (N0 y)) * (Y0 z : ZMod (N0 y)) := by
      rw [hN0eq]
      have hvz : (v : ZMod (N0 z)) = r z := by
        dsimp [v]
        rw [hrval]
        exact ZMod.natCast_zmod_val (r z)
      rw [hvz]
      exact hxrel z
    have hr2v : ((v : ZMod (N0 y)) ^ 2) = (((d0 : ℤ)) : ZMod (N0 y)) := by
      dsimp [v]
      rw [ZMod.natCast_zmod_val]
      simpa using hr2 y
    have hy_relZ : (((x0 y : ℤ)) : ZMod (N0 y)) =
        (v : ZMod (N0 y)) * (((Y0 y : ℤ)) : ZMod (N0 y)) := by
      simpa using hy_rel
    have hz_relZ : (((x0 z : ℤ)) : ZMod (N0 y)) =
        (v : ZMod (N0 y)) * (((Y0 z : ℤ)) : ZMod (N0 y)) := by
      simpa using hz_rel
    have hAzy := dvd_A_of_same_root (N := N0 y) (d0 := (d0 : ℤ)) (x1 := (x0 z : ℤ))
      (Y1 := (Y0 z : ℤ)) (x2 := (x0 y : ℤ)) (Y2 := (Y0 y : ℤ))
      (r := (v : ZMod (N0 y))) hz_relZ hy_relZ hr2v
    have hBzy := dvd_B_of_same_root (N := N0 y) (d0 := (d0 : ℤ)) (x1 := (x0 z : ℤ))
      (Y1 := (Y0 z : ℤ)) (x2 := (x0 y : ℤ)) (Y2 := (Y0 y : ℤ))
      (r := (v : ZMod (N0 y))) hz_relZ hy_relZ
    have hprimEq_z' : (x0 z : ℤ) ^ 2 - (d0 : ℤ) * (Y0 z : ℤ) ^ 2 = (N0 y : ℤ) := by
      rw [hN0eq]
      exact hprimEq z
    obtain ⟨a, b, hunit, hxeq, hYeq⟩ :=
      unit_of_dvd (by exact_mod_cast hN0pos y) hprimEq_z' (hprimEq y) hAzy hBzy
    have hYlt : Y y < Y z := by
      dsimp [Y]
      exact Nat.mul_lt_mul_of_pos_left hyz hs_pos
    have hY0lt : Y0 y < Y0 z := by
      rw [hY_eq y, hY_eq z, hgy] at hYlt
      exact (Nat.mul_lt_mul_left (hgpos z)).mp hYlt
    have hgrowth := unit_oriented_growth (d0 := (d0 : ℤ)) (N0 := (N0 y : ℤ))
      (a := a) (b := b) (x1 := (x0 z : ℤ)) (Y1 := (Y0 z : ℤ))
      (x2 := (x0 y : ℤ)) (Y2 := (Y0 y : ℤ))
      (by exact_mod_cast hd0_ge2) (by exact_mod_cast hN0pos y)
      (by exact_mod_cast hx0pos z) (by exact_mod_cast hY0pos z)
      (by exact_mod_cast hx0pos y) (by exact_mod_cast hY0pos y)
      (hprimEq_z') (hprimEq y) hunit hxeq hYeq (by exact_mod_cast hY0lt)
    have hgrowthNat : 2 * Y0 y ≤ Y0 z := by exact_mod_cast hgrowth
    have hmul := Nat.mul_le_mul_left (g y) hgrowthNat
    have hYy : (g y) * Y0 y = s * (y : ℕ) := by
      rw [← hY_eq y]
    have hYz : (g y) * Y0 z = s * (z : ℕ) := by
      rw [hgy, ← hY_eq z]
    have hmul' : s * (2 * (y : ℕ)) ≤ s * (z : ℕ) := by
      calc s * (2 * (y : ℕ)) = 2 * (s * (y : ℕ)) := by ring
        _ = 2 * ((g y) * Y0 y) := by rw [← hYy]
        _ = (g y) * (2 * Y0 y) := by ring
        _ ≤ (g y) * Y0 z := hmul
        _ = s * (z : ℕ) := hYz
    exact Nat.le_of_mul_le_mul_left hmul' hs_pos
  -- 6. 键集合的基数 ≤ 4 τ(N′)²。
  let U : Finset S := Finset.univ
  let Ksub : Finset (ℕ × ℕ) := U.image Φ
  let Gimg : Finset ℕ := U.image g
  have hGsub : Gimg ⊆ N'.divisors := by
    intro g0 hg0
    rw [Finset.mem_image] at hg0
    obtain ⟨y, hyU, rfl⟩ := hg0
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    exact (dvd_mul_right (g y) (g y)).trans (by simpa [pow_two] using hg2_dvd_N y)
  have hGcard : Gimg.card ≤ N'.divisors.card := Finset.card_le_card hGsub
  have hKsub_union : Ksub ⊆ Gimg.biUnion
      (fun g0 => (rootsNat (N' / g0 ^ 2) d0).image (fun rv => (g0, rv))) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨y, hyU, rfl⟩ := hk
    rw [Finset.mem_biUnion]
    refine ⟨g y, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨y, hyU, rfl⟩
    · rw [Finset.mem_image]
      refine ⟨(r y).val, ?_, rfl⟩
      exact hroot y
  have hsum_bound : ∀ g0 ∈ Gimg,
      (rootsNat (N' / g0 ^ 2) d0).card ≤ 4 * N'.divisors.card := by
    intro g0 hg0
    rw [Finset.mem_image] at hg0
    obtain ⟨y, hyU, rfl⟩ := hg0
    have hm_dvd : (N' / (g y) ^ 2) ∣ N' := by
      refine ⟨(g y) ^ 2, ?_⟩
      exact (Nat.div_mul_cancel (hg2_dvd_N y)).symm
    have hmpos : 0 < N' / (g y) ^ 2 := Nat.pos_of_dvd_of_pos hm_dvd hN'
    have htau_le : (N' / (g y) ^ 2).divisors.card ≤ N'.divisors.card := by
      apply Finset.card_le_card
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨hd.1.trans hm_dvd, by omega⟩
    calc (rootsNat (N' / (g y) ^ 2) d0).card
        ≤ 4 * 2 ^ (N' / (g y) ^ 2).primeFactors.card :=
          rootsNat_card_le hmpos hd0sqf
      _ ≤ 4 * (N' / (g y) ^ 2).divisors.card :=
          Nat.mul_le_mul_left 4 (two_pow_omega_le_tau hmpos)
      _ ≤ 4 * N'.divisors.card := Nat.mul_le_mul_left 4 htau_le
  have hKcard : Ksub.card ≤ 4 * N'.divisors.card ^ 2 := by
    calc Ksub.card
        ≤ (Gimg.biUnion (fun g0 => (rootsNat (N' / g0 ^ 2) d0).image
            (fun rv => (g0, rv)))).card := Finset.card_le_card hKsub_union
      _ ≤ ∑ g0 ∈ Gimg, ((rootsNat (N' / g0 ^ 2) d0).image
            (fun rv => (g0, rv))).card := Finset.card_biUnion_le
      _ = ∑ g0 ∈ Gimg, (rootsNat (N' / g0 ^ 2) d0).card := by
          apply Finset.sum_congr rfl
          intro g0 hg0
          exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
      _ ≤ ∑ _g0 ∈ Gimg, (4 * N'.divisors.card) := Finset.sum_le_sum hsum_bound
      _ = Gimg.card * (4 * N'.divisors.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N'.divisors.card * (4 * N'.divisors.card) := Nat.mul_le_mul_right _ hGcard
      _ = 4 * N'.divisors.card ^ 2 := by ring
  -- 7. 每个键纤维内 y 几何增长，基数 ≤ log₂ B + 1。
  have hfiber : ∀ k ∈ Ksub, (U.filter (fun y : S => Φ y = k)).card ≤ B.log2 + 1 := by
    intro k hk
    let Fsub : Finset S := U.filter (fun y : S => Φ y = k)
    let Fnat : Finset ℕ := Fsub.image Subtype.val
    have hcard_eq : Fnat.card = Fsub.card := by
      dsimp [Fnat]
      exact Finset.card_image_of_injective Fsub Subtype.val_injective
    have hFnat : Fnat.card ≤ B.log2 + 1 := by
      apply geom_card_le_log Fnat
      · intro n hn
        rw [Finset.mem_image] at hn
        obtain ⟨y, hyF, rfl⟩ := hn
        exact hpos y y.2
      · intro n hn
        rw [Finset.mem_image] at hn
        obtain ⟨y, hyF, rfl⟩ := hn
        exact hB y y.2
      · intro n hn m hm hlt
        rw [Finset.mem_image] at hn hm
        obtain ⟨y, hyF, rfl⟩ := hn
        obtain ⟨z, hzF, rfl⟩ := hm
        have hky : Φ y = k := (Finset.mem_filter.mp hyF).2
        have hkz : Φ z = k := (Finset.mem_filter.mp hzF).2
        exact hgap y z (hky.trans hkz.symm) hlt
    rw [← hcard_eq]
    exact hFnat
  have hmemK : ∀ y ∈ U, Φ y ∈ Ksub := by
    intro y hy
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  calc S.card = U.card := by simp [U]
    _ = ∑ k ∈ Ksub, (U.filter (fun y : S => Φ y = k)).card :=
          Finset.card_eq_sum_card_fiberwise hmemK
    _ ≤ ∑ _k ∈ Ksub, (B.log2 + 1) := Finset.sum_le_sum hfiber
    _ = Ksub.card * (B.log2 + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * N'.divisors.card ^ 2) * (B.log2 + 1) := Nat.mul_le_mul_right _ hKcard
    _ = 4 * N'.divisors.card ^ 2 * (B.log2 + 1) := rfl

/-- **任意 `N′^η` 的轨道计数**：接入已有 cut 模块的 `divisor_bound`，对任意 `η>0`
得到 `#S ≤ C·N′^η·(log₂B+1)`。取 `η=ε/6`、`N′≤K M⁶` 即得应用所需的 `M^ε` 界。 -/
theorem pell_card_le_rpow {D N' B : ℕ}
    (hD : 0 < D) (hnsq : ¬ IsSquare D) (hN' : 0 < N')
    (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) (hB : ∀ y ∈ S, y ≤ B)
    (hsol : ∀ y ∈ S, ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 - (D : ℤ) * (y : ℕ) ^ 2 = (N' : ℤ))
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (S.card : ℝ) ≤ C * (N' : ℝ) ^ η * ((B.log2 : ℝ) + 1) := by
  obtain ⟨C0, hC0, hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound (δ := η / 2) (by linarith)
  have hNposR : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'
  have hsquare : ((N' : ℝ) ^ (η / 2)) ^ 2 = (N' : ℝ) ^ η := by
    have h := Real.rpow_add hNposR (η / 2) (η / 2)
    rw [show η / 2 + η / 2 = η by ring] at h
    rw [h]
    ring
  have htau_sq : ((N'.divisors.card : ℝ)) ^ 2 ≤ C0 ^ 2 * (N' : ℝ) ^ η := by
    have hsq : ((N'.divisors.card : ℝ)) ^ 2 ≤ (C0 * (N' : ℝ) ^ (η / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv N' hN') 2
    calc ((N'.divisors.card : ℝ)) ^ 2 ≤ (C0 * (N' : ℝ) ^ (η / 2)) ^ 2 := hsq
      _ = C0 ^ 2 * ((N' : ℝ) ^ (η / 2)) ^ 2 := by ring
      _ = C0 ^ 2 * (N' : ℝ) ^ η := by rw [hsquare]
  refine ⟨4 * C0 ^ 2, by positivity, ?_⟩
  have hmain := pell_orbit_card_le_divisors_sq hD hnsq hN' S hpos hB hsol
  have hcast : (S.card : ℝ) ≤ 4 * ((N'.divisors.card : ℝ)) ^ 2 * ((B.log2 : ℝ) + 1) := by
    exact_mod_cast hmain
  calc (S.card : ℝ) ≤ 4 * ((N'.divisors.card : ℝ)) ^ 2 * ((B.log2 : ℝ) + 1) := hcast
    _ ≤ 4 * (C0 ^ 2 * (N' : ℝ) ^ η) * ((B.log2 : ℝ) + 1) := by gcongr
    _ = (4 * C0 ^ 2) * (N' : ℝ) ^ η * ((B.log2 : ℝ) + 1) := by ring

end IndefSharp
