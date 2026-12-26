import Mathlib

noncomputable section
open Finset

namespace SunH2

def F0 (a t : ℕ) : ℕ := a ^ 4 + (t * (a + 6 * t)) ^ 2
def Fa (a t : ℕ) : ℕ := 4 * a ^ 3 + 2 * t ^ 2 * (a + 6 * t)
def Ft (a t : ℕ) : ℕ := 2 * t * (a + 6 * t) * (a + 12 * t)

def eC (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

def sol (d N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)

def rho (d N : ℕ) : ℕ := (sol d N).card

def Psi (d N : ℕ) (h : ℤ × ℤ) : ℂ :=
  ∑ z ∈ Finset.range d ×ˢ Finset.range d,
    if F0 z.1 z.2 % d = N % d then
      eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
    else 0

def beta (N r m : ℕ) : ℂ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ (p ∣ r)), ((rho p N : ℂ) / (p : ℂ))

def fib (d r N : ℕ) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (sol d N).filter (fun z => z.1 % r = x.1 % r ∧ z.2 % r = x.2 % r)

lemma mem_sol {d N : ℕ} {z : ℕ × ℕ} :
    z ∈ sol d N ↔ z.1 < d ∧ z.2 < d ∧ F0 z.1 z.2 % d = N % d := by
  simp [sol, and_assoc]

lemma Psi_eq_sum (d N : ℕ) (h : ℤ × ℤ) :
    Psi d N h = ∑ z ∈ sol d N,
      eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ)) := by
  unfold Psi sol
  rw [Finset.sum_filter]

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eC_add_int (θ : ℝ) (n : ℤ) : eC (θ + (n : ℝ)) = eC θ := by
  rw [eC_add, eC_int, mul_one]

lemma F0_modEq {a a' t t' m : ℕ} (ha : a ≡ a' [MOD m]) (ht : t ≡ t' [MOD m]) :
    F0 a t ≡ F0 a' t' [MOD m] := by
  unfold F0
  exact (ha.pow 4).add ((ht.mul (ha.add (ht.mul_left 6))).pow 2)

lemma Fa_modEq {a a' t t' m : ℕ} (ha : a ≡ a' [MOD m]) (ht : t ≡ t' [MOD m]) :
    Fa a t ≡ Fa a' t' [MOD m] := by
  unfold Fa
  exact ((ha.pow 3).mul_left 4).add (((ht.pow 2).mul_left 2).mul (ha.add (ht.mul_left 6)))

lemma Ft_modEq {a a' t t' m : ℕ} (ha : a ≡ a' [MOD m]) (ht : t ≡ t' [MOD m]) :
    Ft a t ≡ Ft a' t' [MOD m] := by
  unfold Ft
  exact ((ht.mul_left 2).mul (ha.add (ht.mul_left 6))).mul (ha.add (ht.mul_left 12))

lemma red_mem_sol {d r N : ℕ} (hr : 0 < r) (h : r ∣ d) {z : ℕ × ℕ} (hz : z ∈ sol d N) :
    (z.1 % r, z.2 % r) ∈ sol r N := by
  refine mem_sol.mpr ⟨Nat.mod_lt _ hr, Nat.mod_lt _ hr, ?_⟩
  have u : F0 z.1 z.2 ≡ N [MOD d] := (mem_sol.mp hz).2.2
  have u' : F0 z.1 z.2 ≡ N [MOD r] := u.of_dvd h
  exact (F0_modEq (Nat.mod_modEq z.1 r) (Nat.mod_modEq z.2 r)).trans u'

lemma fib_one (d N : ℕ) (x : ℕ × ℕ) : fib d 1 N x = sol d N := by
  unfold fib
  ext z
  simp only [Finset.mem_filter]
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by simp [Nat.mod_one]⟩

lemma card_fib_crt {A B rA rB N : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (hrA : rA ∣ A) (hrB : rB ∣ B) (hrAB : Nat.Coprime rA rB)
    (x : ℕ × ℕ) :
    (fib (A * B) (rA * rB) N x).card =
      (fib A rA N x).card * (fib B rB N x).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (s := fib (A * B) (rA * rB) N x)
    (t := fib A rA N x ×ˢ fib B rB N x)
    (fun z _ => ((z.1 % A, z.2 % A), (z.1 % B, z.2 % B))) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_product]
    simp only [fib, Finset.mem_filter] at hz
    obtain ⟨hzsol, hz1, hz2⟩ := hz
    constructor
    · simp only [fib, Finset.mem_filter]
      refine ⟨red_mem_sol hA (dvd_mul_right A B) hzsol, ?_, ?_⟩
      · have h := congrArg (fun t => t % rA) hz1
        simpa [Nat.mod_mod_of_dvd _ hrA] using h
      · have h := congrArg (fun t => t % rA) hz2
        simpa [Nat.mod_mod_of_dvd _ hrA] using h
    · simp only [fib, Finset.mem_filter]
      refine ⟨red_mem_sol hB (dvd_mul_left B A) hzsol, ?_, ?_⟩
      · have h := congrArg (fun t => t % rB) hz1
        simpa [Nat.mod_mod_of_dvd _ hrB] using h
      · have h := congrArg (fun t => t % rB) hz2
        simpa [Nat.mod_mod_of_dvd _ hrB] using h
  · intro z1 hz1 z2 hz2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := heq
    have h1 := mem_sol.mp (Finset.mem_filter.mp hz1).1
    have h2 := mem_sol.mp (Finset.mem_filter.mp hz2).1
    apply Prod.ext
    · exact ((Nat.modEq_and_modEq_iff_modEq_mul hAB).mp ⟨hA1, hB1⟩).eq_of_lt_of_lt h1.1 h2.1
    · exact ((Nat.modEq_and_modEq_iff_modEq_mul hAB).mp ⟨hA2, hB2⟩).eq_of_lt_of_lt h1.2.1 h2.2.1
  · rintro ⟨⟨w1, w2⟩, ⟨v1, v2⟩⟩ hwv
    rw [Finset.mem_product] at hwv
    obtain ⟨hw, hv⟩ := hwv
    simp only [fib, Finset.mem_filter] at hw hv
    obtain ⟨hwsol, hw1, hw2⟩ := hw
    obtain ⟨hvsol, hv1, hv2⟩ := hv
    have hwlt := mem_sol.mp hwsol
    have hvlt := mem_sol.mp hvsol
    let c1 := Nat.chineseRemainder hAB w1 v1
    let c2 := Nat.chineseRemainder hAB w2 v2
    let z1 := c1.val
    let z2 := c2.val
    have hz1A : z1 ≡ w1 [MOD A] := c1.property.1
    have hz1B : z1 ≡ v1 [MOD B] := c1.property.2
    have hz2A : z2 ≡ w2 [MOD A] := c2.property.1
    have hz2B : z2 ≡ v2 [MOD B] := c2.property.2
    have hz1_lt : z1 < A * B := Nat.chineseRemainder_lt_mul hAB w1 v1 hA.ne' hB.ne'
    have hz2_lt : z2 < A * B := Nat.chineseRemainder_lt_mul hAB w2 v2 hA.ne' hB.ne'
    refine ⟨(z1, z2), ?_, ?_⟩
    · simp only [fib, Finset.mem_filter]
      refine ⟨mem_sol.mpr ⟨hz1_lt, hz2_lt, ?_⟩, ?_, ?_⟩
      · have hAeq : F0 z1 z2 ≡ F0 w1 w2 [MOD A] := F0_modEq hz1A hz2A
        have hAeq' : F0 w1 w2 ≡ N [MOD A] := hwlt.2.2
        have hBeq : F0 z1 z2 ≡ F0 v1 v2 [MOD B] := F0_modEq hz1B hz2B
        have hBeq' : F0 v1 v2 ≡ N [MOD B] := hvlt.2.2
        exact (Nat.modEq_and_modEq_iff_modEq_mul hAB).mp ⟨hAeq.trans hAeq', hBeq.trans hBeq'⟩
      · have e1 : z1 ≡ x.1 [MOD rA] := (hz1A.of_dvd hrA).trans hw1
        have e2 : z1 ≡ x.1 [MOD rB] := (hz1B.of_dvd hrB).trans hv1
        exact (Nat.modEq_and_modEq_iff_modEq_mul hrAB).mp ⟨e1, e2⟩
      · have e1 : z2 ≡ x.2 [MOD rA] := (hz2A.of_dvd hrA).trans hw2
        have e2 : z2 ≡ x.2 [MOD rB] := (hz2B.of_dvd hrB).trans hv2
        exact (Nat.modEq_and_modEq_iff_modEq_mul hrAB).mp ⟨e1, e2⟩
    · apply Prod.ext
      · apply Prod.ext
        · rw [hz1A, Nat.mod_eq_of_lt hwlt.1]
        · rw [hz2A, Nat.mod_eq_of_lt hwlt.2.1]
      · apply Prod.ext
        · rw [hz1B, Nat.mod_eq_of_lt hvlt.1]
        · rw [hz2B, Nat.mod_eq_of_lt hvlt.2.1]

lemma rho_mul {A B N : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B) :
    rho (A * B) N = rho A N * rho B N := by
  have h := card_fib_crt (rA := 1) (rB := 1) (x := (0, 0)) (N := N) hA hB hAB
    (one_dvd A) (one_dvd B) (by simp)
  simpa [rho, fib_one] using h

/-! ### Smoothness and Taylor expansion -/

lemma smooth_field {K : Type} [Field K] (a t : K)
    (h : (16:K)*3*577 ≠ 0)
    (ha : 4*a^3 + 2*t^2*(a+6*t) = 0)
    (ht : 2*t*(a+6*t)*(a+12*t) = 0) :
    a = 0 ∧ t = 0 := by
  have hn : (2:K) ≠ 0 ∧ (3:K) ≠ 0 ∧ (577:K) ≠ 0 := by
    rw [show (16:K) = 2^4 by norm_num] at h
    simpa only [ne_eq, mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0),
      not_or, and_assoc] using h
  obtain ⟨h2,h3,h577⟩ := hn
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6:K) ≠ 0 := by rw [show (6:K) = 2*3 by norm_num]; exact mul_ne_zero h2 h3
  have h0 (hz : t = 0) : a = 0 ∧ t = 0 := by
    subst t
    simpa [h4] using ha
  simp only [mul_eq_zero,h2,false_or] at ht
  rcases ht with (ht|hb)|hc
  · exact h0 ht
  · rw [hb] at ha
    have ha0 : a = 0 := by simpa [h4] using ha
    exact h0 (by simpa [ha0,h6] using hb)
  · have he : a = -(12*t) := eq_neg_of_add_eq_zero_left hc
    rw [he] at ha
    have heq : -(4*3*577*t^3) = 0 := by linear_combination ha
    exact h0 (by simpa [h4,h3,h577] using heq)

lemma smooth {p N : ℕ} (hp : p.Prime) (hc : ¬ p ∣ 6 * 577 * N) (a t : ℕ)
    (ha : p ∣ Fa a t) (ht : p ∣ Ft a t) : p ∣ a ∧ p ∣ t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hL : (((16 * 3 * 577 : ℕ) : ZMod p)) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 16 * 3 * 577 := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hcp : p.Coprime (6 * 577 * N) := hp.coprime_iff_not_dvd.mpr hc
    have hcp8 : p.Coprime 8 := by
      rw [hp.coprime_iff_not_dvd]
      intro h8
      have h8' : p ∣ 2 ^ 3 := by norm_num; exact h8
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h8'
      have hpeq : p = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h | h
        · exact absurd h hp.ne_one
        · exact h
      exact hc (hpeq ▸ ⟨3 * 577 * N, by ring⟩)
    have hcop : p.Coprime (8 * (6 * 577 * N)) := hcp8.mul_right hcp
    have hdvd2 : p.Coprime (16 * 3 * 577) := by
      refine hcop.coprime_dvd_right ?_
      exact ⟨N, by ring⟩
    exact (hp.coprime_iff_not_dvd.mp hdvd2) hdvd
  rw [← ZMod.natCast_eq_zero_iff] at ha ht ⊢
  rw [← ZMod.natCast_eq_zero_iff t p]
  unfold Fa at ha
  unfold Ft at ht
  push_cast at hL ha ht
  exact smooth_field _ _ (by norm_num; exact hL) ha ht

lemma grad_not_dvd {p N d : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N)
    (hpd : p ∣ d) {y : ℕ × ℕ} (hy : y ∈ sol d N) :
    ¬ (p ∣ Fa y.1 y.2 ∧ p ∣ Ft y.1 y.2) := by
  intro hgrad
  have hred := red_mem_sol hp.pos hpd hy
  have hmod1 : y.1 % p ≡ y.1 [MOD p] := Nat.mod_modEq y.1 p
  have hmod2 : y.2 % p ≡ y.2 [MOD p] := Nat.mod_modEq y.2 p
  have hFa' : p ∣ Fa (y.1 % p) (y.2 % p) :=
    Nat.modEq_zero_iff_dvd.mp
      ((Fa_modEq hmod1 hmod2).trans (Nat.modEq_zero_iff_dvd.mpr hgrad.1))
  have hFt' : p ∣ Ft (y.1 % p) (y.2 % p) :=
    Nat.modEq_zero_iff_dvd.mp
      ((Ft_modEq hmod1 hmod2).trans (Nat.modEq_zero_iff_dvd.mpr hgrad.2))
  have hd := smooth hp hpN (y.1 % p) (y.2 % p) hFa' hFt'
  obtain ⟨u, hu⟩ := hd.1
  obtain ⟨v, hv⟩ := hd.2
  have hF0d : p ∣ F0 (y.1 % p) (y.2 % p) := by
    refine ⟨p^3 * u^4 + p^3 * (v * (u + 6 * v))^2, ?_⟩
    rw [show y.1 % p = p * u from hu, show y.2 % p = p * v from hv]
    unfold F0
    ring
  have hNmod : N % p = 0 := by
    rw [← (mem_sol.mp hred).2.2, Nat.dvd_iff_mod_eq_zero.mp hF0d]
  have hpN' : p ∣ N := Nat.dvd_iff_mod_eq_zero.mpr hNmod
  exact hpN (dvd_mul_of_dvd_right hpN' (6 * 577))

lemma taylor (a t r u v : ℕ) :
    ∃ b : ℕ, F0 (a+r*u) (t+r*v) = F0 a t + r*(Fa a t*u + Ft a t*v) + r^2*b := by
  let B := t*(a+6*t)
  let C := t*(u+6*v)+v*(a+6*t)
  let D := v*(u+6*v)
  refine ⟨6*a^2*u^2+4*a*r*u^3+r^2*u^4+C^2+2*B*D+2*r*C*D+r^2*D^2,?_⟩
  unfold B C D F0 Fa Ft
  ring

lemma mod_eq_of_dvd_sub {m A N : ℕ} (h : (m : ℤ) ∣ (A : ℤ) - (N : ℤ)) : A % m = N % m := by
  have h' : (m : ℤ) ∣ (N : ℤ) - (A : ℤ) := by
    simpa [neg_sub] using dvd_neg.mpr h
  exact (Nat.modEq_iff_dvd).mpr h'

lemma lin_one {p : ℕ} (hp : p.Prime) (m c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ((Finset.range p).filter (fun s : ℕ => (p : ℤ) ∣ m + c * s)).card = 1 := by
  have := Fact.mk hp
  have hc' : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Finset.card_eq_one]
  refine ⟨((-(m : ZMod p)) * (c : ZMod p)⁻¹).val, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hd⟩
    have h1 : ((m + c * s : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
    push_cast at h1
    have h2 : (s : ZMod p) = -(m : ZMod p) * (c : ZMod p)⁻¹ := by
      field_simp
      linear_combination h1
    rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt hs]
  · intro hs
    refine ⟨hs ▸ ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hs, ZMod.natCast_zmod_val]
    field_simp
    ring

lemma lin_pair {p : ℕ} (hp : p.Prime) (c A1 A2 : ℤ) (h1 : ¬ (p : ℤ) ∣ A1) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun t : ℕ × ℕ => (p : ℤ) ∣ c + A1 * t.1 + A2 * t.2)).card = p := by
  have := Fact.mk hp
  have h1' : (A1 : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcard : (Finset.range p).card =
      ((Finset.range p ×ˢ Finset.range p).filter
        (fun t : ℕ × ℕ => (p : ℤ) ∣ c + A1 * t.1 + A2 * t.2)).card := by
    refine Finset.card_bij
      (fun s _ => (((-(c + A2 * (s : ℤ)) : ZMod p) * (A1 : ZMod p)⁻¹).val, s)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs ⊢
      refine ⟨⟨ZMod.val_lt _, hs⟩, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      ring
    · intro s1 hs1 s2 hs2 heq
      have := congrArg Prod.snd heq
      simpa using this
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨⟨ht1, ht2⟩, hd⟩ := ht
      refine ⟨t.2, Finset.mem_range.mpr ht2, ?_⟩
      apply Prod.ext
      · have h0 : ((c + A1 * (t.1 : ℤ) + A2 * (t.2 : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
        push_cast at h0
        have h2 : (t.1 : ZMod p) = (-(c + A2 * (t.2 : ℤ)) : ZMod p) * (A1 : ZMod p)⁻¹ := by
          push_cast
          field_simp
          linear_combination h0
        rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt ht1]
      · rfl
  exact hcard.symm.trans (Finset.card_range p)

lemma lin_pair_symm {p : ℕ} (hp : p.Prime) (c A1 A2 : ℤ) (h2 : ¬ (p : ℤ) ∣ A2) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun t : ℕ × ℕ => (p : ℤ) ∣ c + A1 * t.1 + A2 * t.2)).card = p := by
  have hcard : ((Finset.range p ×ˢ Finset.range p).filter
      (fun t : ℕ × ℕ => (p : ℤ) ∣ c + A1 * t.1 + A2 * t.2)).card =
      ((Finset.range p ×ˢ Finset.range p).filter
        (fun t : ℕ × ℕ => (p : ℤ) ∣ c + A2 * t.1 + A1 * t.2)).card := by
    refine Finset.card_bij (fun t _ => (t.2, t.1)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      obtain ⟨e, he⟩ := ht.2
      exact ⟨⟨ht.1.2, ht.1.1⟩, ⟨e, by linear_combination he⟩⟩
    · intro t1 _ t2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨e, he⟩ := ht.2
      refine ⟨(t.2, t.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ht.1.2, ht.1.1⟩, ⟨e, by linear_combination he⟩⟩
  exact hcard.trans (lin_pair hp c A2 A1 h2)

lemma lift_step {p N d : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N)
    (hd : 0 < d) (hpd : p ∣ d) {y : ℕ × ℕ} (hy : y ∈ sol d N) :
    (fib (d * p) d N y).card = p := by
  have hylt := mem_sol.mp hy
  obtain ⟨hy1, hy2, hmod⟩ := hylt
  have hdvd : (d : ℤ) ∣ (F0 y.1 y.2 : ℤ) - (N : ℤ) := by
    have h := (Nat.modEq_iff_dvd).mp hmod
    simpa [neg_sub] using dvd_neg.mpr h
  obtain ⟨c, hc⟩ := hdvd
  have hgrad := grad_not_dvd hp hpN hpd hy
  have hnotboth : ¬ ((p : ℤ) ∣ (Fa y.1 y.2 : ℤ) ∧ (p : ℤ) ∣ (Ft y.1 y.2 : ℤ)) := by
    rintro ⟨h1, h2⟩
    exact hgrad ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let T : Finset (ℕ × ℕ) := (Finset.range p ×ˢ Finset.range p).filter
    (fun t : ℕ × ℕ => (p : ℤ) ∣ c + (Fa y.1 y.2 : ℤ) * t.1 + (Ft y.1 y.2 : ℤ) * t.2)
  have hTcard : T.card = p := by
    change ((Finset.range p ×ˢ Finset.range p).filter
      (fun t : ℕ × ℕ => (p : ℤ) ∣ c + (Fa y.1 y.2 : ℤ) * t.1 + (Ft y.1 y.2 : ℤ) * t.2)).card = p
    by_cases hFa : (p : ℤ) ∣ (Fa y.1 y.2 : ℤ)
    · have hFt : ¬ (p : ℤ) ∣ (Ft y.1 y.2 : ℤ) := fun h => hnotboth ⟨hFa, h⟩
      exact lin_pair_symm hp c _ _ hFt
    · exact lin_pair hp c _ _ hFa
  have hcard : (fib (d * p) d N y).card = T.card := by
    refine Finset.card_bij (fun z _ => (z.1 / d, z.2 / d)) ?_ ?_ ?_
    · intro z hz
      simp only [fib, Finset.mem_filter] at hz
      obtain ⟨hzsol, hz1, hz2⟩ := hz
      have hzlt := mem_sol.mp hzsol
      have hz1' : z.1 % d = y.1 := by rw [hz1, Nat.mod_eq_of_lt hy1]
      have hz2' : z.2 % d = y.2 := by rw [hz2, Nat.mod_eq_of_lt hy2]
      have hz1eq : z.1 = y.1 + d * (z.1 / d) := by
        simpa [hz1'] using (Nat.mod_add_div z.1 d).symm
      have hz2eq : z.2 = y.2 + d * (z.2 / d) := by
        simpa [hz2'] using (Nat.mod_add_div z.2 d).symm
      have ht1 : z.1 / d < p := by
        rw [Nat.div_lt_iff_lt_mul hd]
        calc z.1 < d * p := hzlt.1
          _ = p * d := mul_comm _ _
      have ht2 : z.2 / d < p := by
        rw [Nat.div_lt_iff_lt_mul hd]
        calc z.2 < d * p := hzlt.2.1
          _ = p * d := mul_comm _ _
      obtain ⟨b, hb⟩ := taylor y.1 y.2 d (z.1 / d) (z.2 / d)
      rw [← hz1eq, ← hz2eq] at hb
      have hDvd : ((d * p : ℕ) : ℤ) ∣ (F0 z.1 z.2 : ℤ) - (N : ℤ) := by
        have h := (Nat.modEq_iff_dvd).mp hzlt.2.2
        simpa [neg_sub] using dvd_neg.mpr h
      have hsub : (F0 z.1 z.2 : ℤ) - (N : ℤ) =
          (d : ℤ) * (c + (Fa y.1 y.2 : ℤ) * (z.1 / d : ℕ) + (Ft y.1 y.2 : ℤ) * (z.2 / d : ℕ)) +
            (d : ℤ)^2 * (b : ℤ) := by
        rw [hb]
        push_cast
        linear_combination hc
      have hdb : ((d : ℤ) * (p : ℤ)) ∣ (d : ℤ)^2 * (b : ℤ) := by
        refine ⟨(d / p : ℕ) * b, ?_⟩
        have hde : (d : ℤ) = (p : ℤ) * (d / p : ℕ) := by
          exact_mod_cast (Nat.mul_div_cancel' hpd).symm
        rw [hde]
        ring
      have hDvd' : ((d : ℤ) * (p : ℤ)) ∣ (F0 z.1 z.2 : ℤ) - (N : ℤ) := by
        have := hDvd
        push_cast at this
        exact this
      have hlin : ((d : ℤ) * (p : ℤ)) ∣
          (d : ℤ) * (c + (Fa y.1 y.2 : ℤ) * (z.1 / d : ℕ) + (Ft y.1 y.2 : ℤ) * (z.2 / d : ℕ)) := by
        rw [hsub] at hDvd'
        exact (Int.dvd_add_left hdb).mp hDvd'
      have hpdiv : (p : ℤ) ∣ c + (Fa y.1 y.2 : ℤ) * (z.1 / d : ℕ) + (Ft y.1 y.2 : ℤ) * (z.2 / d : ℕ) :=
        Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd.ne') hlin
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ht1, ht2⟩, hpdiv⟩
    · intro z1 hz1 z2 hz2 heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hq1, hq2⟩ := heq
      have hm1 : z1.1 % d = y.1 % d := (Finset.mem_filter.mp hz1).2.1
      have hm2 : z2.1 % d = y.1 % d := (Finset.mem_filter.mp hz2).2.1
      have hn1 : z1.2 % d = y.2 % d := (Finset.mem_filter.mp hz1).2.2
      have hn2 : z2.2 % d = y.2 % d := (Finset.mem_filter.mp hz2).2.2
      apply Prod.ext
      · calc z1.1 = z1.1 % d + d * (z1.1 / d) := (Nat.mod_add_div _ _).symm
          _ = z2.1 % d + d * (z2.1 / d) := by rw [hm1, hm2, hq1]
          _ = z2.1 := Nat.mod_add_div _ _
      · calc z1.2 = z1.2 % d + d * (z1.2 / d) := (Nat.mod_add_div _ _).symm
          _ = z2.2 % d + d * (z2.2 / d) := by rw [hn1, hn2, hq2]
          _ = z2.2 := Nat.mod_add_div _ _
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨⟨ht1, ht2⟩, htd⟩ := ht
      refine ⟨(y.1 + d * t.1, y.2 + d * t.2), ?_, ?_⟩
      · simp only [fib, Finset.mem_filter]
        refine ⟨mem_sol.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · calc y.1 + d * t.1 < d + d * t.1 := Nat.add_lt_add_right hy1 _
            _ = d * (t.1 + 1) := by ring
            _ ≤ d * p := Nat.mul_le_mul_left d (by omega)
        · calc y.2 + d * t.2 < d + d * t.2 := Nat.add_lt_add_right hy2 _
            _ = d * (t.2 + 1) := by ring
            _ ≤ d * p := Nat.mul_le_mul_left d (by omega)
        · obtain ⟨b, hb⟩ := taylor y.1 y.2 d t.1 t.2
          have hsub : ((F0 (y.1 + d * t.1) (y.2 + d * t.2) : ℕ) : ℤ) - (N : ℤ) =
              (d : ℤ) * (c + (Fa y.1 y.2 : ℤ) * t.1 + (Ft y.1 y.2 : ℤ) * t.2) +
                (d : ℤ)^2 * (b : ℤ) := by
            rw [hb]
            push_cast
            linear_combination hc
          have h1 : ((d : ℤ) * (p : ℤ)) ∣
              (d : ℤ) * (c + (Fa y.1 y.2 : ℤ) * t.1 + (Ft y.1 y.2 : ℤ) * t.2) := by
            obtain ⟨e, he⟩ := htd
            refine ⟨e, ?_⟩
            rw [he]
            ring
          have hdb : ((d : ℤ) * (p : ℤ)) ∣ (d : ℤ)^2 * (b : ℤ) := by
            refine ⟨(d / p : ℕ) * b, ?_⟩
            have hde : (d : ℤ) = (p : ℤ) * (d / p : ℕ) := by
              exact_mod_cast (Nat.mul_div_cancel' hpd).symm
            rw [hde]
            ring
          have hD : ((d * p : ℕ) : ℤ) ∣ (F0 (y.1 + d * t.1) (y.2 + d * t.2) : ℤ) - (N : ℤ) := by
            rw [hsub]
            push_cast
            exact dvd_add h1 hdb
          exact mod_eq_of_dvd_sub hD
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy1]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy2]
      · apply Prod.ext
        · rw [Nat.add_mul_div_left y.1 t.1 hd, Nat.div_eq_of_lt hy1, zero_add]
        · rw [Nat.add_mul_div_left y.2 t.2 hd, Nat.div_eq_of_lt hy2, zero_add]
  exact hcard.trans hTcard

lemma fib_mod (d r N : ℕ) (x : ℕ × ℕ) :
    fib d r N x = fib d r N (x.1 % r, x.2 % r) := by
  ext z
  simp only [fib, Finset.mem_filter]
  constructor <;> rintro ⟨hzsol, hz1, hz2⟩ <;> refine ⟨hzsol, ?_, ?_⟩
  · rw [hz1, Nat.mod_mod]
  · rw [hz2, Nat.mod_mod]
  · rw [hz1, Nat.mod_mod]
  · rw [hz2, Nat.mod_mod]

lemma fib_self {d N : ℕ} (_hd : 0 < d) {y : ℕ × ℕ} (hy : y ∈ sol d N) :
    fib d d N y = {y} := by
  ext z
  simp only [fib, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hzsol, hz1, hz2⟩
    have hzlt := mem_sol.mp hzsol
    have hylt := mem_sol.mp hy
    apply Prod.ext
    · rw [Nat.mod_eq_of_lt hzlt.1, Nat.mod_eq_of_lt hylt.1] at hz1; exact hz1
    · rw [Nat.mod_eq_of_lt hzlt.2.1, Nat.mod_eq_of_lt hylt.2.1] at hz2; exact hz2
  · intro hz
    rw [hz]
    have hylt := mem_sol.mp hy
    exact ⟨hy, by simp [Nat.mod_eq_of_lt hylt.1], by simp [Nat.mod_eq_of_lt hylt.2.1]⟩

lemma fib_empty_of_not_mem {d r N : ℕ} (hr : 0 < r) (hrd : r ∣ d) {y : ℕ × ℕ}
    (hy1 : y.1 < r) (hy2 : y.2 < r) (hy : ¬ y ∈ sol r N) : fib d r N y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [fib, Finset.mem_filter] at hz
  obtain ⟨hzsol, hz1, hz2⟩ := hz
  apply hy
  have hred := red_mem_sol hr hrd hzsol
  have hzy : (z.1 % r, z.2 % r) = y := by
    apply Prod.ext
    · rw [hz1, Nat.mod_eq_of_lt hy1]
    · rw [hz2, Nat.mod_eq_of_lt hy2]
  rwa [hzy] at hred

lemma fib_comp {d D r N : ℕ} (hd : 0 < d) (hrd : r ∣ d) (hdD : d ∣ D) (x : ℕ × ℕ) :
    (fib D r N x).card = ∑ w ∈ fib d r N x, (fib D d N w).card := by
  have hmaps : ∀ z ∈ fib D r N x, (z.1 % d, z.2 % d) ∈ fib d r N x := by
    intro z hz
    simp only [fib, Finset.mem_filter] at hz ⊢
    obtain ⟨hzsol, hz1, hz2⟩ := hz
    refine ⟨red_mem_sol hd hdD hzsol, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ hrd]
      exact hz1
    · rw [Nat.mod_mod_of_dvd _ hrd]
      exact hz2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl ?_
  intro w hw
  congr 1
  ext z
  simp only [fib, Finset.mem_filter]
  obtain ⟨hwsol, hw1, hw2⟩ := Finset.mem_filter.mp hw
  have hwlt := mem_sol.mp hwsol
  constructor
  · rintro ⟨⟨hzsol, hz1, hz2⟩, hzeq⟩
    have hzd1 : z.1 % d = w.1 := congrArg Prod.fst hzeq
    have hzd2 : z.2 % d = w.2 := congrArg Prod.snd hzeq
    refine ⟨hzsol, ?_, ?_⟩
    · rw [hzd1, Nat.mod_eq_of_lt hwlt.1]
    · rw [hzd2, Nat.mod_eq_of_lt hwlt.2.1]
  · rintro ⟨hzsol, hzd1, hzd2⟩
    have hzd1' : z.1 % d = w.1 := by rw [hzd1, Nat.mod_eq_of_lt hwlt.1]
    have hzd2' : z.2 % d = w.2 := by rw [hzd2, Nat.mod_eq_of_lt hwlt.2.1]
    refine ⟨⟨hzsol, ?_, ?_⟩, Prod.ext hzd1' hzd2'⟩
    · rw [← Nat.mod_mod_of_dvd z.1 hrd, hzd1', hw1]
    · rw [← Nat.mod_mod_of_dvd z.2 hrd, hzd2', hw2]

lemma fib_prime_pow_lift {p N a b : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N)
    (ha : 1 ≤ a) {y : ℕ × ℕ} (hy : y ∈ sol (p ^ a) N) :
    (fib (p ^ (a + b)) (p ^ a) N y).card = p ^ b := by
  induction b with
  | zero =>
    simp only [add_zero, pow_zero]
    rw [fib_self (pow_pos hp.pos a) hy, Finset.card_singleton]
  | succ b ih =>
    have hd : 0 < p ^ (a + b) := pow_pos hp.pos _
    have hrd : p ^ a ∣ p ^ (a + b) := pow_dvd_pow p (by omega)
    have hdD : p ^ (a + b) ∣ p ^ (a + (b + 1)) := pow_dvd_pow p (by omega)
    rw [fib_comp hd hrd hdD y]
    have hinner : ∀ w ∈ fib (p ^ (a + b)) (p ^ a) N y,
        (fib (p ^ (a + (b + 1))) (p ^ (a + b)) N w).card = p := by
      intro w hw
      have hwsol : w ∈ sol (p ^ (a + b)) N := (Finset.mem_filter.mp hw).1
      have hpd : p ∣ p ^ (a + b) := dvd_pow_self p (by omega)
      have hstep := lift_step hp hpN hd hpd hwsol
      have hexp : a + (b + 1) = (a + b) + 1 := by omega
      rw [hexp, pow_succ]
      exact hstep
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, ih, smul_eq_mul, pow_succ]

lemma fib_prime_pow_mul {p N a b : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N)
    (ha : 1 ≤ a) (x : ℕ × ℕ) :
    (fib (p ^ (a + b)) (p ^ a) N x).card = p ^ b * (fib (p ^ a) (p ^ a) N x).card := by
  rw [fib_mod (p ^ (a + b)) (p ^ a) N x, fib_mod (p ^ a) (p ^ a) N x]
  by_cases hy : (x.1 % p ^ a, x.2 % p ^ a) ∈ sol (p ^ a) N
  · rw [fib_prime_pow_lift hp hpN ha hy, fib_self (pow_pos hp.pos a) hy, Finset.card_singleton, mul_one]
  · have hzero1 : (fib (p ^ (a + b)) (p ^ a) N (x.1 % p ^ a, x.2 % p ^ a)).card = 0 := by
      rw [fib_empty_of_not_mem (pow_pos hp.pos a) (pow_dvd_pow p (by omega : a ≤ a + b))
        (Nat.mod_lt _ (pow_pos hp.pos a)) (Nat.mod_lt _ (pow_pos hp.pos a)) hy, Finset.card_empty]
    have hzero2 : (fib (p ^ a) (p ^ a) N (x.1 % p ^ a, x.2 % p ^ a)).card = 0 := by
      rw [fib_empty_of_not_mem (pow_pos hp.pos a) (dvd_refl _)
        (Nat.mod_lt _ (pow_pos hp.pos a)) (Nat.mod_lt _ (pow_pos hp.pos a)) hy, Finset.card_empty]
    rw [hzero1, hzero2, mul_zero]

lemma rho_prime_pow {p N b : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N) (hb : 1 ≤ b) :
    rho (p ^ b) N = p ^ (b - 1) * rho p N := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h := fib_comp (d := p) (D := p ^ (c + 1)) (r := 1) (N := N) (x := (0, 0))
    hp.pos (one_dvd p) (dvd_pow_self p (Nat.succ_ne_zero c))
  simp only [fib_one] at h
  have hinner : ∀ w ∈ sol p N, (fib (p ^ (c + 1)) p N w).card = p ^ c := by
    intro w hw
    have hw' : w ∈ sol (p ^ 1) N := by simpa using hw
    have := fib_prime_pow_lift (p := p) (N := N) (a := 1) (b := c) hp hpN (le_refl 1) hw'
    simpa [add_comm] using this
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul] at h
  rw [show c + 1 - 1 = c by omega, rho, rho, h, mul_comm]

lemma fib_new_prime_mul {p r m N : ℕ} (hp : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (hcop : Nat.Coprime (r * m) p) (x : ℕ × ℕ) :
    (fib (r * (m * p)) r N x).card = (fib (r * m) r N x).card * rho p N := by
  have h := card_fib_crt (A := r * m) (B := p) (rA := r) (rB := 1) (N := N) (x := x)
    (Nat.mul_pos hr hm) hp.pos hcop (dvd_mul_right r m) (one_dvd p) (by simp)
  rw [fib_one] at h
  rw [show r * (m * p) = (r * m) * p by ring]
  simpa [rho] using h

lemma fib_shared_mul {p r m N : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N)
    (hr : 0 < r) (hm : 0 < m) (hpr : p ∣ r) (x : ℕ × ℕ) :
    (fib (r * (m * p)) r N x).card = p * (fib (r * m) r N x).card := by
  let a := r.factorization p
  let b := m.factorization p
  let s := r / p ^ a
  let t := m / p ^ b
  have hPr : p ^ a * s = r := Nat.ordProj_mul_ordCompl_eq_self r p
  have hQm : p ^ b * t = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hs : ¬ p ∣ s := Nat.not_dvd_ordCompl hp hr.ne'
  have ht : ¬ p ∣ t := Nat.not_dvd_ordCompl hp hm.ne'
  have hs_pos : 0 < s := Nat.ordCompl_pos p hr.ne'
  have ht_pos : 0 < t := Nat.ordCompl_pos p hm.ne'
  have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hr.ne').mp hpr
  have hps : p.Coprime s := hp.coprime_iff_not_dvd.mpr hs
  have hpt : p.Coprime t := hp.coprime_iff_not_dvd.mpr ht
  have hpst : p.Coprime (s * t) := hps.mul_right hpt
  have hcop1 : Nat.Coprime (p ^ a) s := hps.pow_left a
  have hcop2 : Nat.Coprime (p ^ (a + b)) (s * t) := hpst.pow_left (a + b)
  have hcop3 : Nat.Coprime (p ^ (a + (b + 1))) (s * t) := hpst.pow_left (a + (b + 1))
  have hrm : r * m = p ^ (a + b) * (s * t) := by
    rw [← hPr, ← hQm, pow_add]
    ring
  have hrmp : r * (m * p) = p ^ (a + (b + 1)) * (s * t) := by
    rw [← hPr, ← hQm, show a + (b + 1) = a + b + 1 by omega, pow_succ, pow_add]
    ring
  have hc1 := card_fib_crt (A := p ^ (a + b)) (B := s * t) (rA := p ^ a) (rB := s)
    (N := N) (x := x) (pow_pos hp.pos _) (Nat.mul_pos hs_pos ht_pos) hcop2
    (pow_dvd_pow p (by omega : a ≤ a + b)) (dvd_mul_right s t) hcop1
  have hc2 := card_fib_crt (A := p ^ (a + (b + 1))) (B := s * t) (rA := p ^ a) (rB := s)
    (N := N) (x := x) (pow_pos hp.pos _) (Nat.mul_pos hs_pos ht_pos) hcop3
    (pow_dvd_pow p (by omega : a ≤ a + (b + 1))) (dvd_mul_right s t) hcop1
  have hc1' : (fib (r * m) r N x).card =
      (fib (p ^ (a + b)) (p ^ a) N x).card * (fib (s * t) s N x).card := by
    rw [← hrm, hPr] at hc1
    exact hc1
  have hc2' : (fib (r * (m * p)) r N x).card =
      (fib (p ^ (a + (b + 1))) (p ^ a) N x).card * (fib (s * t) s N x).card := by
    rw [← hrmp, hPr] at hc2
    exact hc2
  have hp1 := fib_prime_pow_mul (p := p) (N := N) (a := a) (b := b) hp hpN ha1 x
  have hp2 := fib_prime_pow_mul (p := p) (N := N) (a := a) (b := b + 1) hp hpN ha1 x
  have hExp : a + (b + 1) = a + b + 1 := by omega
  rw [hExp] at hp2
  rw [hc2', hc1', hp1, hExp, hp2]
  ring

lemma fib_new_prime_pow_mul {p r m N : ℕ} (hp : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (hcop : Nat.Coprime (r * m) p) (b : ℕ) (x : ℕ × ℕ) :
    (fib (r * (m * p ^ b)) r N x).card = (fib (r * m) r N x).card * rho (p ^ b) N := by
  have h := card_fib_crt (A := r * m) (B := p ^ b) (rA := r) (rB := 1) (N := N) (x := x)
    (Nat.mul_pos hr hm) (pow_pos hp.pos b) (hcop.pow_right b)
    (dvd_mul_right r m) (one_dvd _) (by simp)
  rw [fib_one] at h
  rw [show r * (m * p ^ b) = (r * m) * p ^ b by ring]
  simpa [rho] using h

lemma fib_mul_prime_pow {p N r m : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 6 * 577 * N)
    (hr : 0 < r) (hm : 0 < m) (hpm : ¬ p ∣ m) (x : ℕ × ℕ) (b : ℕ) :
    (fib (r * (m * p ^ b)) r N x).card =
      (if p ∣ r then p ^ b else rho (p ^ b) N) * (fib (r * m) r N x).card := by
  by_cases hpr : p ∣ r
  · rw [if_pos hpr]
    induction b with
    | zero => simp
    | succ b ih =>
      have hpow : m * p ^ (b + 1) = (m * p ^ b) * p := by rw [pow_succ]; ring
      rw [hpow]
      have hmpos : 0 < m * p ^ b := Nat.mul_pos hm (pow_pos hp.pos b)
      rw [fib_shared_mul hp hpN hr hmpos hpr x, ih, pow_succ]
      ring
  · rw [if_neg hpr]
    have h1 : p.Coprime r := hp.coprime_iff_not_dvd.mpr hpr
    have h2 : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
    have hcop : Nat.Coprime (r * m) p := (h1.mul_right h2).symm
    rw [fib_new_prime_pow_mul hp hr hm hcop b x]
    ring

lemma beta_mul_prime {p N r m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    beta N r (m * p) = beta N r m * (if p ∣ r then 1 else (rho p N : ℂ) / (p : ℂ)) := by
  unfold beta
  have hnotmem : p ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact fun h => hpm h.2.1
  have hpf : (m * p).primeFactors = m.primeFactors ∪ {p} := by
    rw [Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors]
  rw [hpf, Finset.filter_union, Finset.prod_union]
  · rw [Finset.filter_singleton]
    by_cases hpr : p ∣ r
    · simp [hpr]
    · simp [hpr]
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb
    obtain ⟨rfl, -⟩ := hb
    exact hnotmem ha.1

lemma beta_mul_prime_pow {p N r m b : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (hb : 1 ≤ b) :
    beta N r (m * p ^ b) =
      beta N r m * (if p ∣ r then 1 else (rho p N : ℂ) / (p : ℂ)) := by
  unfold beta
  have hnotmem : p ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact fun h => hpm h.2.1
  have hpf : (m * p ^ b).primeFactors = m.primeFactors ∪ {p} := by
    rw [Nat.primeFactors_mul hm.ne' (pow_ne_zero b hp.ne_zero),
      Nat.primeFactors_prime_pow (by omega : b ≠ 0) hp]
  rw [hpf, Finset.filter_union, Finset.prod_union]
  · rw [Finset.filter_singleton]
    by_cases hpr : p ∣ r
    · simp [hpr]
    · simp [hpr]
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb
    obtain ⟨rfl, -⟩ := hb
    exact hnotmem ha.1

lemma fib_card_complex (N r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hcop : Nat.Coprime (r * m) (6 * 577 * N)) :
    ∀ x ∈ sol r N, ((fib (r * m) r N x).card : ℂ) = (m : ℂ) * beta N r m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    rcases Nat.eq_or_lt_of_le hm with h1 | hgt
    · subst h1
      have hfib : fib (r * 1) r N x = {x} := by
        simpa using fib_self (by omega : 0 < r) hx
      rw [hfib, Finset.card_singleton]
      simp [beta]
    · have hmne : m ≠ 0 := by omega
      have hmne1 : m ≠ 1 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hmne1
      obtain ⟨b, m', hpm', hmb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hmne p hp.ne_one
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with hb | hb
        · exfalso
          rw [hb, pow_zero, one_mul] at hmb
          exact hpm' (hmb ▸ hpdvd)
        · exact hb
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h, mul_zero] at hmb
          exfalso
          exact hmne hmb
        · exact h
      have hm'lt : m' < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpb2 : 2 ≤ p ^ b := by
          calc 2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos hb1
        nlinarith [hm'pos, hpb2, hmb]
      have hm_eq : m = m' * p ^ b := by rw [hmb, mul_comm]
      have hdvd_rm : r * m' ∣ r * m := ⟨p ^ b, by rw [hm_eq]; ring⟩
      have hcop' : Nat.Coprime (r * m') (6 * 577 * N) := hcop.coprime_dvd_left hdvd_rm
      have hpN : ¬ p ∣ 6 * 577 * N := by
        have hpc : p.Coprime (6 * 577 * N) :=
          hcop.coprime_dvd_left (dvd_mul_of_dvd_right hpdvd r)
        exact hp.coprime_iff_not_dvd.mp hpc
      have hFib := fib_mul_prime_pow (p := p) (N := N) (r := r) (m := m') hp hpN
        (by omega : 0 < r) hm'pos hpm' x b
      have hih := ih m' hm'lt (by omega : 1 ≤ m') hcop' x hx
      rw [hm_eq] at *
      rw [hFib]
      push_cast
      rw [hih]
      by_cases hpr : p ∣ r
      · rw [if_pos hpr]
        rw [beta_mul_prime_pow hp hm'pos hpm' hb1, if_pos hpr]
        ring
      · rw [if_neg hpr]
        rw [beta_mul_prime_pow hp hm'pos hpm' hb1, if_neg hpr]
        rw [rho_prime_pow hp hpN hb1]
        push_cast
        have hpb_nat : p ^ b = p * p ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega]
          rw [pow_succ']
        have hpb : (p : ℂ) ^ b = (p : ℂ) * (p : ℂ) ^ (b - 1) := by
          exact_mod_cast hpb_nat
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [hpb]
        field_simp

lemma phase_eq {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (h : ℤ × ℤ) (z : ℕ × ℕ) :
    eC ((((((m : ℤ) * h.1) * (z.1 : ℤ) + ((m : ℤ) * h.2) * (z.2 : ℤ) : ℤ) : ℝ) / ((r * m : ℕ) : ℝ)))
    = eC ((((h.1 * ((z.1 % r : ℕ) : ℤ) + h.2 * ((z.2 % r : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ))) := by
  let B : ℤ := h.1 * ((z.1 % r : ℕ) : ℤ) + h.2 * ((z.2 % r : ℕ) : ℤ)
  let C : ℤ := h.1 * ((z.1 / r : ℕ) : ℤ) + h.2 * ((z.2 / r : ℕ) : ℤ)
  let X : ℤ := h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)
  have hXY : X = B + (r : ℤ) * C := by
    have hz1 : (z.1 : ℤ) = ((z.1 % r : ℕ) : ℤ) + (r : ℤ) * ((z.1 / r : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div z.1 r).symm
    have hz2 : (z.2 : ℤ) = ((z.2 % r : ℕ) : ℤ) + (r : ℤ) * ((z.2 / r : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div z.2 r).symm
    dsimp only [X, B, C]
    rw [hz1, hz2]
    ring
  have hXYr : (X : ℝ) = (B : ℝ) + (r : ℝ) * (C : ℝ) := by
    have := congrArg (fun (t : ℤ) => (t : ℝ)) hXY
    push_cast at this ⊢
    exact this
  have hArg : ((((m : ℤ) * h.1) * (z.1 : ℤ) + ((m : ℤ) * h.2) * (z.2 : ℤ) : ℤ) : ℝ) / ((r * m : ℕ) : ℝ)
      = (B : ℝ) / (r : ℝ) + (C : ℝ) := by
    have hA : ((((m : ℤ) * h.1) * (z.1 : ℤ) + ((m : ℤ) * h.2) * (z.2 : ℤ) : ℤ) : ℝ)
        = (m : ℝ) * (X : ℝ) := by
      dsimp only [X]
      push_cast
      ring
    rw [hA, hXYr]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
  rw [hArg, eC_add, eC_int, mul_one]

theorem sun_hessian_part2 :
    ∀ (N r m : ℕ) (h : ℤ × ℤ),
      1 ≤ r → 1 ≤ m → Nat.Coprime (r * m) (6 * 577 * N) →
      Psi (r * m) N ((m : ℤ) * h.1, (m : ℤ) * h.2) =
        (m : ℂ) * Psi r N h * beta N r m := by
  intro N r m h hr hm hcop
  rw [Psi_eq_sum, Psi_eq_sum]
  have hterm : ∀ z ∈ sol (r * m) N,
      eC ((((((m : ℤ) * h.1) * (z.1 : ℤ) + ((m : ℤ) * h.2) * (z.2 : ℤ) : ℤ) : ℝ) / ((r * m : ℕ) : ℝ)))
      = eC ((((h.1 * ((z.1 % r : ℕ) : ℤ) + h.2 * ((z.2 % r : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ))) :=
    fun z _ => phase_eq (by omega : 0 < r) (by omega : 0 < m) h z
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ z ∈ sol (r * m) N, (z.1 % r, z.2 % r) ∈ sol r N := by
    intro z hz
    exact red_mem_sol (by omega : 0 < r) (dvd_mul_right r m) hz
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_eq : ∀ x ∈ sol r N,
      (sol (r * m) N).filter (fun z => (z.1 % r, z.2 % r) = x) = fib (r * m) r N x := by
    intro x hx
    have hxlt := mem_sol.mp hx
    ext z
    simp only [Finset.mem_filter, fib]
    constructor
    · rintro ⟨hz, hzeq⟩
      have h1 : z.1 % r = x.1 := by simpa using congrArg Prod.fst hzeq
      have h2 : z.2 % r = x.2 := by simpa using congrArg Prod.snd hzeq
      exact ⟨hz, by rw [h1, Nat.mod_eq_of_lt hxlt.1], by rw [h2, Nat.mod_eq_of_lt hxlt.2.1]⟩
    · rintro ⟨hz, hz1, hz2⟩
      exact ⟨hz, Prod.ext (by rw [hz1, Nat.mod_eq_of_lt hxlt.1])
        (by rw [hz2, Nat.mod_eq_of_lt hxlt.2.1])⟩
  have hinner : ∀ x ∈ sol r N,
      (∑ z ∈ (sol (r * m) N).filter (fun z => (z.1 % r, z.2 % r) = x),
        eC ((((h.1 * ((z.1 % r : ℕ) : ℤ) + h.2 * ((z.2 % r : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ))))
      = (m : ℂ) * beta N r m * eC ((((h.1 * (x.1 : ℤ) + h.2 * (x.2 : ℤ) : ℤ) : ℝ) / (r : ℝ))) := by
    intro x hx
    rw [hfib_eq x hx]
    have hconst : ∀ z ∈ fib (r * m) r N x,
        eC ((((h.1 * ((z.1 % r : ℕ) : ℤ) + h.2 * ((z.2 % r : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ)))
        = eC ((((h.1 * (x.1 : ℤ) + h.2 * (x.2 : ℤ) : ℤ) : ℝ) / (r : ℝ))) := by
      intro z hz
      have hzr := (Finset.mem_filter.mp hz).2
      have hxlt := mem_sol.mp hx
      congr 1
      rw [hzr.1, hzr.2, Nat.mod_eq_of_lt hxlt.1, Nat.mod_eq_of_lt hxlt.2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [fib_card_complex N r m hr hm hcop x hx]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  ring

end SunH2
