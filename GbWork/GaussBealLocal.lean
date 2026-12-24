import Mathlib

/-!
# Gaussian Beal: elementary local consequences at `2` and `1 + i`

This file records the congruences forced by `a^3 + b^5 = c^n` that the two
"four" targets and the two "twice" targets of the `gaussian-beal` desk ask one
to start from.  They are unconditional necessary conditions; they do **not**
by themselves close any of the targets.
-/

namespace GaussBealLocal

open GaussianInt

/-- A residue computation in `ZMod 4`: if `x^2 + y^2 = 0` then both `x` and
`y` have the same parity as `0` or `2`, hence are even. -/
lemma zmod4_sq_add_sq_eq_zero {x y : ZMod 4} (h : x^2 + y^2 = 0) :
    (x.val % 2 = 0) ∧ (y.val % 2 = 0) := by
  revert h
  revert x y
  decide

/-- If `4` divides `a^2 + b^2`, then `a` and `b` are both even. -/
lemma even_of_four_dvd_sq_add_sq {a b : ℕ} (h : 4 ∣ a * a + b * b) :
    2 ∣ a ∧ 2 ∣ b := by
  have h0 : ((a * a + b * b : ℕ) : ZMod 4) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact h
  have h1 : (a : ZMod 4)^2 + (b : ZMod 4)^2 = 0 := by
    simpa [sq] using h0
  have h2 := zmod4_sq_add_sq_eq_zero h1
  simp only [ZMod.val_natCast] at h2
  constructor
  · omega
  · omega

/-- A residue computation in `ZMod 4`: if `x^2 + y^2 = 2` then both `x` and
`y` are odd. -/
lemma zmod4_sq_add_sq_eq_two {x y : ZMod 4} (h : x^2 + y^2 = 2) :
    (x.val % 2 = 1) ∧ (y.val % 2 = 1) := by
  revert h
  revert x y
  decide

/-- If `a^2 + b^2 ≡ 2 (mod 4)`, then `a` and `b` are both odd. -/
lemma odd_of_sq_add_sq_mod_four_eq_two {a b : ℕ} (h : (a * a + b * b) % 4 = 2) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have hcast : ((a * a + b * b : ℕ) : ZMod 4) = 2 := by
    exact (ZMod.natCast_eq_natCast_iff' (a * a + b * b) 2 4).mpr (by simpa using h)
  have h1 : (a : ZMod 4)^2 + (b : ZMod 4)^2 = 2 := by
    simpa [sq] using hcast
  have h2 := zmod4_sq_add_sq_eq_two h1
  simp only [ZMod.val_natCast] at h2
  omega

/-- The norm is multiplicative on powers. -/
lemma norm_pow (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp [Zsqrtd.norm_one]
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- If `4 ∣ N z` then `2 ∣ z` in the Gaussian integers. -/
lemma two_dvd_of_four_dvd_norm {z : GaussianInt} (h : 4 ∣ z.norm.natAbs) :
    (2 : GaussianInt) ∣ z := by
  rw [GaussianInt.natAbs_norm_eq] at h
  obtain ⟨ha, hb⟩ := even_of_four_dvd_sq_add_sq h
  have hre : (2 : ℤ) ∣ z.re := Int.natCast_dvd.mpr ha
  have him : (2 : ℤ) ∣ z.im := Int.natCast_dvd.mpr hb
  obtain ⟨ka, hka⟩ := hre
  obtain ⟨kb, hkb⟩ := him
  refine ⟨(ka : GaussianInt) + (kb : GaussianInt) * (⟨0, 1⟩ : GaussianInt), ?_⟩
  ext <;> simp [hka, hkb]

/-- The two coordinates of `z` have the same parity iff `1 + i` divides `z`. -/
lemma one_add_I_dvd_iff {z : GaussianInt} :
    ((1 + (⟨0, 1⟩ : GaussianInt)) ∣ z) ↔
      (z.re + z.im) % 2 = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    simp [add_comm, add_left_comm, add_assoc, mul_comm]
    omega
  · intro h
    have h' : (z.re + z.im) % 2 = 0 := h
    have hdvd : (2 : ℤ) ∣ z.re + z.im := by omega
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨⟨k, z.im - k⟩, ?_⟩
    ext
    · simp
      omega
    · simp

/-- If `N z ≡ 2 (mod 4)`, then `z` is odd in both coordinates, hence divisible
by `1 + i` and not by `(1 + i)^2`. -/
lemma one_add_I_dvd_of_norm_mod_four_eq_two {z : GaussianInt}
    (h : z.norm.natAbs % 4 = 2) :
    ((1 + (⟨0, 1⟩ : GaussianInt)) ∣ z) ∧
      ¬ ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 2 ∣ z) := by
  have hnorm := GaussianInt.natAbs_norm_eq z
  have hpar : (z.re + z.im) % 2 = 0 := by
    have h2 : (z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs) % 4 = 2 := by
      rw [← hnorm]
      exact h
    obtain ⟨hro, hio⟩ := odd_of_sq_add_sq_mod_four_eq_two h2
    have h1 : z.re % 2 = 1 := by omega
    have h2' : z.im % 2 = 1 := by omega
    omega
  constructor
  · exact one_add_I_dvd_iff.mpr hpar
  · intro hd
    -- `(1+i)^2 = 2*i`, so divisibility by `(1+i)^2` gives `2 ∣ z`
    have h2 : (2 : GaussianInt) ∣ z := by
      have heq : ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 2) =
          (2 : GaussianInt) * (⟨0, 1⟩ : GaussianInt) := by
        ext <;> simp [pow_two]
      rw [heq] at hd
      obtain ⟨w, hw⟩ := hd
      refine ⟨(⟨0, 1⟩ : GaussianInt) * w, ?_⟩
      rw [hw]
      ring
    obtain ⟨w, rfl⟩ := h2
    have hn : ((2 : GaussianInt) * w).norm.natAbs % 4 ≠ 2 := by
      have hM : ((2 : GaussianInt) * w).norm = 4 * w.norm := by
        rw [Zsqrtd.norm_mul]
        norm_num [Zsqrtd.norm]
      have hM2 : ((2 : GaussianInt) * w).norm.natAbs = 4 * w.norm.natAbs := by
        rw [hM, Int.natAbs_mul]
        norm_num
      rw [hM2]
      omega
    exact hn h

/-- **Nineteen-four and seventeen-four, local form.**
If `4 ∣ N c` and `a^3 + b^5 = c^19`, then `2^19 ∣ a^3 + b^5`. -/
theorem two_pow_nineteen_dvd_of_four_dvd_norm {a b c : GaussianInt}
    (h : a ^ 3 + b ^ 5 = c ^ 19) (hc : 4 ∣ c.norm.natAbs) :
    (2 : GaussianInt) ^ 19 ∣ a ^ 3 + b ^ 5 := by
  have h2 : (2 : GaussianInt) ∣ c := two_dvd_of_four_dvd_norm hc
  have hpow : (2 : GaussianInt) ^ 19 ∣ c ^ 19 := pow_dvd_pow_of_dvd h2 19
  rw [h]
  exact hpow

/-- **Seventeen-four, local form.**
If `4 ∣ N c` and `a^3 + b^5 = c^17`, then `2^17 ∣ a^3 + b^5`. -/
theorem two_pow_seventeen_dvd_of_four_dvd_norm {a b c : GaussianInt}
    (h : a ^ 3 + b ^ 5 = c ^ 17) (hc : 4 ∣ c.norm.natAbs) :
    (2 : GaussianInt) ^ 17 ∣ a ^ 3 + b ^ 5 := by
  have h2 : (2 : GaussianInt) ∣ c := two_dvd_of_four_dvd_norm hc
  have hpow : (2 : GaussianInt) ^ 17 ∣ c ^ 17 := pow_dvd_pow_of_dvd h2 17
  rw [h]
  exact hpow

/-- **Nineteen-twice, local form.**
If `N c ≡ 2 (mod 4)` and `a^3 + b^5 = c^19`, then `(1+i)^19 ∣ a^3 + b^5`. -/
theorem one_add_I_pow_nineteen_dvd_of_norm_mod_four_eq_two {a b c : GaussianInt}
    (h : a ^ 3 + b ^ 5 = c ^ 19) (hc : c.norm.natAbs % 4 = 2) :
    ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 19) ∣ a ^ 3 + b ^ 5 := by
  have hd := (one_add_I_dvd_of_norm_mod_four_eq_two hc).1
  have hpow : ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 19) ∣ c ^ 19 :=
    pow_dvd_pow_of_dvd hd 19
  rw [h]
  exact hpow

/-- **Seventeen-twice, local form.**
If `N c ≡ 2 (mod 4)` and `a^3 + b^5 = c^17`, then `(1+i)^17 ∣ a^3 + b^5`. -/
theorem one_add_I_pow_seventeen_dvd_of_norm_mod_four_eq_two {a b c : GaussianInt}
    (h : a ^ 3 + b ^ 5 = c ^ 17) (hc : c.norm.natAbs % 4 = 2) :
    ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 17) ∣ a ^ 3 + b ^ 5 := by
  have hd := (one_add_I_dvd_of_norm_mod_four_eq_two hc).1
  have hpow : ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 17) ∣ c ^ 17 :=
    pow_dvd_pow_of_dvd hd 17
  rw [h]
  exact hpow

/-- In the `twice` branch the valuation at `1+i` is exactly `n`: not only
`(1+i)^n` but not `(1+i)^(n+1)` divides `c^n`.  We record the version needed
for `n = 19`; the proof only uses the norm and works the same for `17`. -/
theorem one_add_I_pow_twenty_not_dvd_nineteen {c : GaussianInt}
    (hc : c.norm.natAbs % 4 = 2) :
    ¬ ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 20) ∣ c ^ 19 := by
  intro h20
  obtain ⟨w, hw⟩ := h20
  have hN : ((1 + (⟨0, 1⟩ : GaussianInt)) ^ 20).norm ∣ (c ^ 19).norm := by
    refine ⟨w.norm, ?_⟩
    rw [← Zsqrtd.norm_mul, ← hw]
  have hpi : (1 + (⟨0, 1⟩ : GaussianInt)).norm = 2 := by
    norm_num [Zsqrtd.norm]
  rw [norm_pow, norm_pow, hpi] at hN
  -- write `N c = 2 * k` with `k` odd
  set N := c.norm.natAbs with hNdef
  have hN0 : c.norm = (N : ℤ) := (GaussianInt.abs_natCast_norm c).symm
  rw [hN0] at hN
  -- `2^20 ∣ (N : ℤ)^19`
  have hNnat : (2 : ℕ) ^ 20 ∣ N ^ 19 := by
    exact_mod_cast hN
  have hk : N = 2 * (N / 2) ∧ (N / 2) % 2 = 1 := by omega
  obtain ⟨hNeq, hkodd⟩ := hk
  rw [hNeq, mul_pow] at hNnat
  have hcancel : (2 : ℕ) ^ 19 * 2 ∣ (2 : ℕ) ^ 19 * (N / 2) ^ 19 := by
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hNnat
  have h2 : (2 : ℕ) ∣ (N / 2) ^ 19 := by
    exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (2 : ℕ) ^ 19)).mp
      (by simpa [mul_comm] using hcancel)
  have h2' : (2 : ℕ) ∣ N / 2 := by
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  omega

end GaussBealLocal
