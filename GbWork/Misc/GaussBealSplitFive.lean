import Mathlib

namespace GaussBealSplitProof

open GaussianInt

lemma zmod25_pow20_of_mul_eq_one : ∀ x y : ZMod 25, x * y = 1 → x ^ 20 = 1 := by
  decide

lemma zmod25_fourth_of_pow_sixtyeight : ∀ x : ZMod 25, x ^ 68 = 1 → x ^ 4 = 1 := by
  decide

lemma zmod25_fourth_of_pow_seventysix : ∀ x : ZMod 25, x ^ 76 = 1 → x ^ 4 = 1 := by
  decide

lemma zmod25_fourth_of_cube_add_fifth_eq_zero :
    ∀ A B : ZMod 25, A ^ 20 = 1 → B ^ 20 = 1 → A ^ 3 + B ^ 5 = 0 → A ^ 4 = 1 := by
  decide

lemma zmod25_eq_zero_of_five_mul {t : ZMod 25} {m : ℕ} (hm : 2 ≤ m) :
    (5 * t) ^ m = 0 := by
  have h5 : (5 : ZMod 25) ^ m = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have : (5 : ZMod 25) ^ 2 = 0 := by decide
    rw [pow_add, this, zero_mul]
  rw [mul_pow, h5, zero_mul]

theorem gauss_beal_split_five :
  ∀ a b c : GaussianInt, ∀ n : ℕ, ∀ e : ℤ,
    (n = 17 ∨ n = 19) →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 5 = c ^ n →
    25 ∣ e ^ 2 + 1 →
    let f := fun z : GaussianInt => z.re + e * z.im
    (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧
    (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1) := by
  intro a b c n e hn hab hac hbc heq h25 f
  have h25' : (25 : ℤ) ∣ e ^ 2 + 1 := h25
  let r : ZMod 25 := (e : ZMod 25)
  have hr : r * r = -1 := by
    have he0 : ((e ^ 2 + 1 : ℤ) : ZMod 25) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + 1) 25).mpr h25'
    have h' : r ^ 2 + 1 = 0 := by
      simpa [r] using he0
    linear_combination h'
  let phi : GaussianInt →+* ZMod 25 := Zsqrtd.lift ⟨r, by rw [hr]; norm_num⟩
  have hphi_i : phi (⟨0, 1⟩ : GaussianInt) = r := by
    simp [phi]
  have hphi : ∀ z : GaussianInt, phi z = (z.re : ZMod 25) + r * (z.im : ZMod 25) := by
    intro z
    conv_lhs => rw [show z = (z.re : GaussianInt) + z.im * (⟨0, 1⟩ : GaussianInt) by
      ext <;> simp]
    rw [map_add, map_mul, map_intCast, hphi_i]
    simp [mul_comm]
  have hphi_f : ∀ z : GaussianInt, phi z = ((f z : ℤ) : ZMod 25) := by
    intro z
    rw [hphi]
    simp [f, r]
  have hfc : ∀ z : GaussianInt, ((f z : ℤ) : ZMod 25) = phi z := by
    intro z; rw [hphi_f]
  have hrel : phi a ^ 3 + phi b ^ 5 = phi c ^ n := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, heq]
  constructor
  · intro hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hA5 : phi a = 5 * (k : ZMod 25) := by
      calc phi a = ((f a : ℤ) : ZMod 25) := hphi_f a
        _ = ((5 * k : ℤ) : ZMod 25) := by rw [hk]
        _ = 5 * (k : ZMod 25) := by push_cast; ring
    obtain ⟨x, y, hxy⟩ := hab
    have hbez : phi x * phi a + phi y * phi b = 1 := by
      have := congrArg phi hxy
      simpa using this
    set s : ZMod 25 := (k : ZMod 25) * phi x with hs
    have hax : phi x * phi a = 5 * s := by rw [hA5]; ring
    have h1 : phi y * phi b = 1 - 5 * s := by
      rw [← hbez, hax]; ring
    have h2 : phi b * phi y = 1 - 5 * s := by rw [mul_comm, h1]
    have hBinv : phi b * (phi y * (1 + 5 * s)) = 1 := by
      rw [show phi b * (phi y * (1 + 5 * s)) = (phi b * phi y) * (1 + 5 * s) by ring, h2]
      ring_nf
      have h25z : (25 : ZMod 25) = 0 := by decide
      linear_combination (-s ^ 2) * h25z
    have hB20 : phi b ^ 20 = 1 := zmod25_pow20_of_mul_eq_one _ _ hBinv
    have hA3 : phi a ^ 3 = 0 := by
      rw [hA5]
      have h5 : (5 : ZMod 25) ^ 3 = 0 := by decide
      rw [mul_pow, h5, zero_mul]
    have hB5 : phi b ^ 5 = phi c ^ n := by
      rw [hA3, zero_add] at hrel
      exact hrel
    have hp := congrArg (· ^ 4) hB5
    rw [← pow_mul, ← pow_mul, hB20] at hp
    have hC4 : phi c ^ 4 = 1 := by
      rcases hn with h17 | h19
      · subst n
        have h68 : phi c ^ 68 = 1 := by
          have : phi c ^ (17 * 4) = 1 := hp.symm
          norm_num at this ⊢
          exact this
        exact zmod25_fourth_of_pow_sixtyeight _ h68
      · subst n
        have h76 : phi c ^ 76 = 1 := by
          have : phi c ^ (19 * 4) = 1 := hp.symm
          norm_num at this ⊢
          exact this
        exact zmod25_fourth_of_pow_seventysix _ h76
    have hcast : ((((f c) ^ 4 - 1 : ℤ)) : ZMod 25) = 0 := by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_one, hfc, hC4, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp hcast
  · intro hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hC5 : phi c = 5 * (k : ZMod 25) := by
      calc phi c = ((f c : ℤ) : ZMod 25) := hphi_f c
        _ = ((5 * k : ℤ) : ZMod 25) := by rw [hk]
        _ = 5 * (k : ZMod 25) := by push_cast; ring
    -- unit inverse for `phi a` from IsCoprime a c
    obtain ⟨x, y, hxy⟩ := hac
    have hbez : phi x * phi a + phi y * phi c = 1 := by
      have := congrArg phi hxy
      simpa using this
    set s : ZMod 25 := (k : ZMod 25) * phi y with hs
    have hcy : phi y * phi c = 5 * s := by rw [hC5]; ring
    have h1 : phi x * phi a = 1 - 5 * s := by
      rw [← hbez, hcy]; ring
    have hAinv : phi a * (phi x * (1 + 5 * s)) = 1 := by
      rw [show phi a * (phi x * (1 + 5 * s)) = (phi a * phi x) * (1 + 5 * s) by ring,
        mul_comm (phi a) (phi x), h1]
      ring_nf
      have h25z : (25 : ZMod 25) = 0 := by decide
      linear_combination (-s ^ 2) * h25z
    have hA20 : phi a ^ 20 = 1 := zmod25_pow20_of_mul_eq_one _ _ hAinv
    -- unit inverse for `phi b` from IsCoprime b c
    obtain ⟨u, v, huv⟩ := hbc
    have hbezb : phi u * phi b + phi v * phi c = 1 := by
      have := congrArg phi huv
      simpa using this
    set s2 : ZMod 25 := (k : ZMod 25) * phi v with hs2
    have hcv : phi v * phi c = 5 * s2 := by rw [hC5]; ring
    have h1b : phi u * phi b = 1 - 5 * s2 := by
      rw [← hbezb, hcv]; ring
    have hBinv : phi b * (phi u * (1 + 5 * s2)) = 1 := by
      rw [show phi b * (phi u * (1 + 5 * s2)) = (phi b * phi u) * (1 + 5 * s2) by ring,
        mul_comm (phi b) (phi u), h1b]
      ring_nf
      have h25z : (25 : ZMod 25) = 0 := by decide
      linear_combination (-s2 ^ 2) * h25z
    have hB20 : phi b ^ 20 = 1 := zmod25_pow20_of_mul_eq_one _ _ hBinv
    -- `phi c ^ n = 0`
    have hCn : phi c ^ n = 0 := by
      rcases hn with h17 | h19
      · subst n
        rw [show phi c = 5 * (k : ZMod 25) by exact hC5]
        exact zmod25_eq_zero_of_five_mul (by norm_num : 2 ≤ 17)
      · subst n
        rw [show phi c = 5 * (k : ZMod 25) by exact hC5]
        exact zmod25_eq_zero_of_five_mul (by norm_num : 2 ≤ 19)
    have hsum : phi a ^ 3 + phi b ^ 5 = 0 := by
      rw [hrel, hCn]
    have hA4 : phi a ^ 4 = 1 :=
      zmod25_fourth_of_cube_add_fifth_eq_zero _ _ hA20 hB20 hsum
    have hcast : ((((f a) ^ 4 - 1 : ℤ)) : ZMod 25) = 0 := by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_one, hfc, hA4, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp hcast

end GaussBealSplitProof
