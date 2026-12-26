import Mathlib

/-! ## Scout chain for L-goldbach-msxx-tent-fourth-moment (added by goldbach-new-scout, 2026-12-26)

This file inlines, verbatim, three verified modules of
`CGandGameEngineLearner/goldbach-proofs` so that the logical chain can be
machine-checked self-containedly against Mathlib:

1. `Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval`
   (sha256 `74d8df197a360778fb49e14c86710485a89d3b2d43a4ac1beca44c63f07d1502`);
2. `Conjectures.Goldbach.MsxxTentBlockMass`
   (sha256 `aaab1b4feb4e87306aa6cea4b3340108d6caa1f281b5d7eaa008be407999d5c8`);
3. `Conjectures.Goldbach.MsxxTentCentralPairs`
   (sha256 `90fb0496de58a2cc5b1fab5e85a9313a3fca877a2157d3a075b900b90107585f`).

It then restates the open target `Conjectures.Goldbach.MsxxTentFourthMoment`
and proves that it implies eventual central-third Goldbach pairs (and hence
eventual Goldbach), using (2) for the lower bound `1/1000 ≤ c x` and (3) for
the implication from the fourth-moment bound to prime pairs.
-/

/- ===== begin: SynthShortIntervalPrimePowerExceptionalRemoval ===== -/
theorem Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval : (letI := Classical.propDecidable;
∀ (n : ℕ), 4 ≤ n → 2 ∣ n →
  let R_lam : ℝ :=
    ∑ a ∈ Finset.Icc 1 (n - 1),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a);
  let R_pri : ℝ :=
    ∑ p ∈ (Finset.Icc 2 (n - 2)).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p)),
      Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ);
  0 ≤ R_lam - R_pri ∧ R_lam - R_pri ≤ 4 * Real.sqrt (n : ℝ) * ((Real.log (n : ℝ)) ^ 3)) := by
  classical
  intro n hn _heven
  let S : Finset ℕ := Finset.Icc 1 (n - 1)
  set f : ℕ → ℝ := fun a =>
    ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) with hf
  let Q0 : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p))
      (fun p => Classical.propDecidable (Nat.Prime p ∧ Nat.Prime (n - p)))
      (Finset.Icc 2 (n - 2))
  let P : Finset ℕ := S.filter (fun a => Nat.Prime a ∧ Nat.Prime (n - a))
  have hPQ0 : P = Q0 := by
    apply Finset.ext
    intro a
    simp only [P, Q0, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, hp, hnp⟩
      have h2a : 2 ≤ a := hp.two_le
      have h2na : 2 ≤ n - a := hnp.two_le
      have ha2' : a ≤ n - 2 := by omega
      exact ⟨⟨h2a, ha2'⟩, hp, hnp⟩
    · rintro ⟨⟨ha2, han2⟩, hp, hnp⟩
      have ha1 : 1 ≤ a := by omega
      have han1 : 1 ≤ n - a := by omega
      exact ⟨⟨ha1, by omega⟩, hp, hnp⟩
  let Qpred : ℕ → Prop := fun m => IsPrimePow m ∧ ¬ Nat.Prime m
  let Q : Finset ℕ := (Finset.Icc 1 n).filter Qpred
  let r := Nat.sqrt n
  let L := Nat.log 2 n
  have hr : 2 ≤ r := Nat.le_sqrt'.mpr (by omega)
  have hL : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  let B : Finset ℕ := Finset.Icc 2 r
  let K : Finset ℕ := Finset.Icc 2 L
  let Rep : Finset (ℕ × ℕ) :=
    (B ×ˢ K).filter (fun pk : ℕ × ℕ => Nat.Prime pk.1 ∧ pk.1 ^ pk.2 ≤ n)
  let V : Finset ℕ := Rep.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
  have hQV : Q ⊆ V := by
    intro m hm
    have hmQ := Finset.mem_filter.mp hm
    have hmIcc := Finset.mem_Icc.mp hmQ.1
    have hmq := hmQ.2
    rcases hmq.1 with ⟨p, k, hp, hk, hpk⟩
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst k
      have hpm1 : p = m := by simpa using hpk
      exact hmq.2 (hpm1 ▸ hpN)
    have hp2 : 2 ≤ p := hpN.two_le
    have hp2sq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
    have hpm : p ^ 2 ≤ m := by
      rw [← hpk]
      exact hp2sq
    have hpn : p ^ 2 ≤ n := hpm.trans hmIcc.2
    have hpr : p ≤ r := Nat.le_sqrt'.mpr hpn
    have h2k : (2 : ℕ) ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    have h2kn : (2 : ℕ) ^ k ≤ n := by
      have hmn : m ≤ n := hmIcc.2
      rw [← hpk] at hmn
      exact h2k.trans hmn
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) h2kn
    have hpairB : p ∈ B := Finset.mem_Icc.mpr ⟨hp2, hpr⟩
    have hpairK : k ∈ K := Finset.mem_Icc.mpr ⟨hk2, hkL⟩
    have hpairRep : (p, k) ∈ Rep := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hpairB, hpairK⟩, hpN, by
        rw [hpk]
        exact hmIcc.2⟩
    exact Finset.mem_image.mpr ⟨(p, k), hpairRep, hpk⟩
  have hBcard : B.card = r - 1 := by
    rw [Nat.card_Icc]
    omega
  have hKcard : K.card = L - 1 := by
    rw [Nat.card_Icc]
    omega
  have hQcard : Q.card ≤ (r - 1) * (L - 1) := by
    calc
      Q.card ≤ V.card := Finset.card_le_card hQV
      _ ≤ Rep.card := Finset.card_image_le
      _ ≤ (B ×ˢ K).card := Finset.card_filter_le _ _
      _ = B.card * K.card := Finset.card_product _ _
      _ = (r - 1) * (L - 1) := by rw [hBcard, hKcard]
  have hQcard_nat : Q.card ≤ r * (L - 1) :=
    hQcard.trans (Nat.mul_le_mul_right (L - 1) (Nat.sub_le r 1))
  have hr_real : (r : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : r ^ 2 ≤ n := Nat.sqrt_le' n
    have hsqR : (r : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
    exact Real.le_sqrt_of_sq_le hsqR
  have hLreal : ((L - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hLpow : (2 : ℕ) ^ L ≤ n := Nat.pow_log_le_self 2 (x := n) (by omega)
    have hLpowR : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hLpow
    have hlog : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have hmono := Real.log_le_log (by positivity) hLpowR
      rwa [Real.log_pow] at hmono
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hhalf : (L : ℝ) / 2 ≤ (L : ℝ) * Real.log 2 := by nlinarith
    have hLle : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    have hsub : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.sub_le L 1
    linarith
  have hQbound : (Q.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hcast : (Q.card : ℝ) ≤ (r : ℝ) * ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast hQcard_nat
    calc
      (Q.card : ℝ) ≤ (r : ℝ) * ((L - 1 : ℕ) : ℝ) := hcast
      _ ≤ Real.sqrt (n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul hr_real hLreal (by positivity) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  let E1 := S.filter Qpred
  let E2 := S.filter (fun a => Qpred (n - a))
  let E := S.filter (fun a => Qpred a ∨ Qpred (n - a))
  have hEunion : E = E1 ∪ E2 := Finset.filter_or Qpred (fun a => Qpred (n - a)) S
  have hE1Q : E1 ⊆ Q := by
    intro a ha
    have h := Finset.mem_filter.mp ha
    have hS := Finset.mem_Icc.mp h.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hS.1, by omega⟩, h.2⟩
  let φ : ℕ → ℕ := fun a => n - a
  have hφS : ∀ a ∈ S, φ a ∈ S := by
    intro a ha
    have h := Finset.mem_Icc.mp ha
    simp only [φ]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hφinjE2 : Set.InjOn φ E2 := by
    intro a ha b hb hab
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
    have hai := Finset.mem_Icc.mp haS
    have hbi := Finset.mem_Icc.mp hbS
    simp only [φ] at hab
    omega
  have hE2image : E2.image φ = E1 := by
    ext b
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      have ha2 := Finset.mem_filter.mp ha
      have hbS : φ a ∈ S := hφS a ha2.1
      have hbq : Qpred (φ a) := ha2.2
      exact Finset.mem_filter.mpr ⟨hbS, hbq⟩
    · intro hb
      have hb2 := Finset.mem_filter.mp hb
      have hbS : b ∈ S := hb2.1
      have hbI := Finset.mem_Icc.mp hbS
      let a := φ b
      have haS : a ∈ S := hφS b hbS
      have hnb : n - a = b := by
        simp only [a, φ]
        omega
      have hqa : Qpred (n - a) := by
        rw [hnb]
        exact hb2.2
      have haE2 : a ∈ E2 := Finset.mem_filter.mpr ⟨haS, hqa⟩
      have haimg : φ a = b := by
        simp only [a, φ]
        omega
      exact Finset.mem_image.mpr ⟨a, haE2, haimg⟩
  have hE2card : E2.card = E1.card := by
    rw [← Finset.card_image_of_injOn hφinjE2, hE2image]
  have hEcard_nat : E.card ≤ 2 * Q.card := by
    rw [hEunion]
    calc
      (E1 ∪ E2).card ≤ E1.card + E2.card := Finset.card_union_le E1 E2
      _ = 2 * E1.card := by rw [hE2card]; ring
      _ ≤ 2 * Q.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hE1Q)
  have hEbound : (E.card : ℝ) ≤ 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hc : (E.card : ℝ) ≤ 2 * (Q.card : ℝ) := by exact_mod_cast hEcard_nat
    calc
      (E.card : ℝ) ≤ 2 * (Q.card : ℝ) := hc
      _ ≤ 2 * (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hQbound (by norm_num)
      _ = 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  have hΛnonneg : ∀ m : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt m :=
    fun m => ArithmeticFunction.vonMangoldt_nonneg (n := m)
  have hΛle : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) := by
    intro m hm1 hmn
    have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log (n := m)
    have hlog : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn)
    exact hle.trans hlog
  have hΛprime : ∀ p : ℕ, Nat.Prime p →
      ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
    fun p hp => ArithmeticFunction.vonMangoldt_apply_prime hp
  have hEsub : E ⊆ S \ P := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hq : Qpred a ∨ Qpred (n - a) := (Finset.mem_filter.mp ha).2
    apply Finset.mem_sdiff.mpr
    refine ⟨haS, ?_⟩
    intro hPmem
    have hpr : Nat.Prime a ∧ Nat.Prime (n - a) := (Finset.mem_filter.mp hPmem).2
    rcases hq with hqa | hqb
    · exact hqa.2 hpr.1
    · exact hqb.2 hpr.2
  have hfP : ∀ a ∈ P,
      f a = Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ) := by
    intro a ha
    have hp : Nat.Prime a ∧ Nat.Prime (n - a) := (Finset.mem_filter.mp ha).2
    have hfa : f a = ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) := by simp [hf]
    rw [hfa, hΛprime a hp.1, hΛprime (n - a) hp.2]
  let Rlam : ℝ := S.sum f
  let Rpri : ℝ := ∑ p ∈ Q0, Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
  have hRlam : Rlam = ∑ a ∈ S, f a := rfl
  have hRpriP : Rpri = ∑ a ∈ P, f a := by
    have hR : Rpri = ∑ p ∈ Q0, Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) := rfl
    rw [hR, ← hPQ0]
    exact Finset.sum_congr rfl fun a ha => (hfP a ha).symm
  have hPsub : P ⊆ S := Finset.filter_subset _ _
  have hsplit : ∑ a ∈ S, f a = ∑ a ∈ P, f a + ∑ a ∈ S \ P, f a := by
    have h := Finset.sum_sdiff hPsub (f := f)
    rw [add_comm] at h
    exact h.symm
  have hzero : ∀ a ∈ (S \ P) \ E, f a = 0 := by
    intro a ha
    have haSP : a ∈ S \ P := (Finset.mem_sdiff.mp ha).1
    have ha_notE : a ∉ E := (Finset.mem_sdiff.mp ha).2
    have haS : a ∈ S := (Finset.mem_sdiff.mp haSP).1
    have ha_notP : a ∉ P := (Finset.mem_sdiff.mp haSP).2
    have haIcc := Finset.mem_Icc.mp haS
    have ha1 : 1 ≤ a := haIcc.1
    have hb1 : 1 ≤ n - a := by omega
    have hfa : f a = ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) := by simp [hf]
    by_contra hfne
    rw [hfa] at hfne
    have hLa : ArithmeticFunction.vonMangoldt a ≠ 0 := by
      intro hz
      apply hfne
      rw [hz, zero_mul]
    have hLb : ArithmeticFunction.vonMangoldt (n - a) ≠ 0 := by
      intro hz
      apply hfne
      rw [hz, mul_zero]
    have hppa : IsPrimePow a := by
      by_contra h
      exact hLa (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    have hppb : IsPrimePow (n - a) := by
      by_contra h
      exact hLb (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    have hq : Qpred a ∨ Qpred (n - a) := by
      by_cases hpa : Nat.Prime a
      · by_cases hpb : Nat.Prime (n - a)
        · exact absurd (Finset.mem_filter.mpr ⟨haS, hpa, hpb⟩) ha_notP
        · exact Or.inr ⟨hppb, hpb⟩
      · exact Or.inl ⟨hppa, hpa⟩
    have haE : a ∈ E := Finset.mem_filter.mpr ⟨haS, hq⟩
    exact ha_notE haE
  have hrest : ∑ a ∈ (S \ P) \ E, f a = 0 := Finset.sum_eq_zero hzero
  have hsplit2 : ∑ a ∈ S \ P, f a = ∑ a ∈ E, f a + ∑ a ∈ (S \ P) \ E, f a := by
    have h := Finset.sum_sdiff hEsub (f := f)
    rw [add_comm] at h
    exact h.symm
  have hD : Rlam - Rpri = ∑ a ∈ E, f a := by
    rw [hRlam, hRpriP]
    have h1 : ∑ a ∈ S, f a - ∑ a ∈ P, f a = ∑ a ∈ S \ P, f a := by
      rw [hsplit]
      ring
    rw [h1, hsplit2, hrest, add_zero]
  have hDnonneg : 0 ≤ Rlam - Rpri := by
    rw [hD]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (hΛnonneg a) (hΛnonneg (n - a))
  have hFbound : ∀ a ∈ E, f a ≤ (Real.log (n : ℝ)) ^ 2 := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have haIcc := Finset.mem_Icc.mp haS
    have ha1 : 1 ≤ a := haIcc.1
    have hb1 : 1 ≤ n - a := by omega
    have hΛa0 : 0 ≤ ArithmeticFunction.vonMangoldt a := hΛnonneg a
    have hΛb0 : 0 ≤ ArithmeticFunction.vonMangoldt (n - a) := hΛnonneg (n - a)
    have hΛa : ArithmeticFunction.vonMangoldt a ≤ Real.log (n : ℝ) :=
      hΛle a ha1 (by omega)
    have hΛb : ArithmeticFunction.vonMangoldt (n - a) ≤ Real.log (n : ℝ) :=
      hΛle (n - a) hb1 (by omega)
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hfa : f a = ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) := by simp [hf]
    rw [hfa]
    have hprod1 : ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) ≤
        Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt (n - a) :=
      mul_le_mul_of_nonneg_right hΛa hΛb0
    have hprod2 : Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt (n - a) ≤
        Real.log (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hΛb hlogn
    have hsq : Real.log (n : ℝ) * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 2 := by ring
    rw [hsq] at hprod2
    exact hprod1.trans hprod2
  have hDupper : Rlam - Rpri ≤ 4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
    rw [hD]
    calc
      ∑ a ∈ E, f a ≤ ∑ a ∈ E, (Real.log (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum hFbound
      _ = (E.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hEbound (sq_nonneg _)
      _ = 4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
  dsimp only [Rlam, Rpri, S, Q0] at hDnonneg hDupper
  exact ⟨hDnonneg, hDupper⟩

/- ===== end: SynthShortIntervalPrimePowerExceptionalRemoval ===== -/

/- ===== begin: MsxxTentBlockMass ===== -/
theorem tentTheta : ∃ X : ℕ, ∀ x ≥ X, (19:ℝ)/100 * x ≤
    ∑ p ∈ (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime, Real.log p := by
  have ht : Filter.Tendsto (fun m : ℕ => Chebyshev.theta m / (m:ℝ))
      Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    ((ht.eventually_const_lt (show (999:ℝ)/1000 < 1 by norm_num)).and
      (ht.eventually_lt_const (show (1:ℝ) < 1001/1000 by norm_num)))
  refine ⟨1000+2*K,?_⟩
  intro x hx
  let a := 65*x/100
  let b := 85*x/100
  have hab : a ≤ b := by unfold a b; omega
  have haK : K ≤ a := by unfold a; omega
  have hap : (0:ℝ) < a := by exact_mod_cast (show 0 < a by unfold a; omega)
  have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by unfold b; omega)
  have ha := (div_lt_iff₀ hap).mp (hK a haK).2
  have hb := (lt_div_iff₀ hbp).mp (hK b (haK.trans hab)).1
  change Chebyshev.theta a < (1001:ℝ)/1000 * a at ha
  change (999:ℝ)/1000 * b < Chebyshev.theta b at hb
  have hu : 100*(a:ℝ) ≤ 65*x := by
    exact_mod_cast (show 100*a ≤ 65*x by unfold a; omega)
  have hl : 85*(x:ℝ) ≤ 100*b+100 := by
    exact_mod_cast (show 85*x ≤ 100*b+100 by unfold b; omega)
  have hx' : (1000:ℝ) ≤ x := by exact_mod_cast (show 1000 ≤ x by omega)
  have hsum := Finset.sum_union (f := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0)
    (Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := a) (c := a) (d := b) le_rfl)
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab] at hsum
  have eh : Finset.Icc (a+1) b = Finset.Ioc a b := by
    ext p
    simp only [Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [eh, Finset.sum_filter]
  simp only [Chebyshev.theta,Nat.floor_natCast,Finset.sum_filter] at ha hb
  linarith only [ha,hb,hu,hl,hx',hsum]




theorem tentDiag (ht : ∃ X : ℕ, ∀ x ≥ X, (19:ℝ)/100 * x ≤
    ∑ p ∈ (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime, Real.log p) :
    ∃ X : ℕ, ∀ x ≥ X, let S := (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime
      ; (x:ℝ)^2/32 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, Real.log p * Real.log q := by
  obtain ⟨N,hN⟩ := ht
  have hv := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show 0 < (1:ℝ)/100 by norm_num)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hv)
  refine ⟨max N M,?_⟩
  intro x hx S
  have hl := hM x (by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_one,Real.rpow_one,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x)] at hl
  have hh : (19:ℝ)/100*x ≤ ∑ p ∈ S, Real.log p := hN x (by omega)
  have he : (x:ℝ)^2/32 ≤ (∑ p ∈ S, Real.log p) * (18/100*x) := by
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (18:ℝ)/100*x by positivity)]
  apply he.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  have hu : Real.log p ≤ 1/100*(x:ℝ) := by
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hpx : p ≤ x := by omega
    have hpp : 0 < p := by omega
    exact (Real.log_le_log (by exact_mod_cast hpp) (by exact_mod_cast hpx)).trans
      ((le_abs_self _).trans hl)
  linarith only [hh,hu, Finset.add_sum_erase S (fun p : ℕ => Real.log p) hp]



private theorem tentRatio (x p q : ℕ) (hx : 10 ≤ x)
    (hp : p ∈ Finset.Icc (65*x/100+1) (85*x/100))
    (hq : q ∈ Finset.Icc (65*x/100+1) (85*x/100)) :
    4 / (25 * (x:ℝ)) ≤
      (max (0:ℝ) (1 - 6 * |(p:ℝ)/(↑(p+q:ℕ):ℝ) - 1/2|))^2 / (↑(p+q:ℕ):ℝ) := by
  rw [Finset.mem_Icc] at hp hq
  have h1 : (13:ℝ)*(p+q:ℕ) ≤ 30*(p:ℝ) := by
    exact_mod_cast (show 13*(p+q) ≤ 30*p by omega)
  have h2 : 30*(p:ℝ) ≤ (17:ℝ)*(p+q:ℕ) := by
    exact_mod_cast (show 30*p ≤ 17*(p+q) by omega)
  have ht : (↑(p+q:ℕ):ℝ) ≤ 2*x := by exact_mod_cast (show p+q ≤ 2*x by omega)
  have ht0 : 0 < (↑(p+q:ℕ):ℝ) := by exact_mod_cast (show 0 < p+q by omega)
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have lo : (13:ℝ)/30 ≤ (p:ℝ)/(↑(p+q:ℕ):ℝ) := (le_div_iff₀ ht0).2 (by linarith)
  have hi : (p:ℝ)/(↑(p+q:ℕ):ℝ) ≤ 17/30 := (div_le_iff₀ ht0).2 (by linarith)
  have hab : |(p:ℝ)/(↑(p+q:ℕ):ℝ) - 1/2| ≤ 1/15 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hw : (3:ℝ)/5 ≤ max (0:ℝ) (1 - 6 * |(p:ℝ)/(↑(p+q:ℕ):ℝ) - 1/2|) :=
    le_max_of_le_right (by linarith)
  exact (le_trans (show 4/(25*(x:ℝ)) ≤ ((3:ℝ)/5)^2/(↑(p+q:ℕ):ℝ) from
    (div_le_div_iff₀ (by positivity) ht0).2 (by linarith))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw 2) ht0.le))

theorem tentNum (hm : ∃ X : ℕ, ∀ x ≥ X,
    let S := (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime
    (x:ℝ)^2/32 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, Real.log p * Real.log q) :
    ∃ X : ℕ, ∀ x ≥ X, (x:ℝ)/200 ≤ ∑ n ∈ (Finset.Ico x (2*x)).filter Even,
      (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j) *
        (max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)) ^ 2) / (n:ℝ) := by
  classical
  obtain ⟨X,hX⟩ := hm
  refine ⟨max X 10, ?_⟩
  intro x hx
  have hx10 : 10 ≤ x := by omega
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  let S := (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime
  let E := (Finset.Ico x (2*x)).filter Even
  let B := fun n : ℕ => (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n)
  let D : Finset (Sigma (fun _ : ℕ => ℕ)) := S.sigma fun p => S.erase p
  let V : Finset (Sigma (fun _ : ℕ => ℕ)) := E.sigma B
  let f : Sigma (fun _ : ℕ => ℕ) → Sigma (fun _ : ℕ => ℕ) := fun z => ⟨z.1+z.2,z.1⟩
  let w (n j : ℕ) := ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j) *
    (max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)) ^ 2 / (n:ℝ)
  let g : Sigma (fun _ : ℕ => ℕ) → ℝ := fun z => w z.1 z.2
  have hsub : D.image f ⊆ V := by
    intro y hy
    obtain ⟨⟨p,q⟩,hd,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hd
    obtain ⟨hneq,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hpi,hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqi,hqp⟩ := Finset.mem_filter.mp hq
    change p ∈ Finset.Icc _ _ at hpi
    change q ∈ Finset.Icc _ _ at hqi
    rw [Finset.mem_Icc] at hpi hqi
    change p.Prime at hpp
    change q.Prime at hqp
    change q ≠ p at hneq
    refine Finset.mem_sigma.mpr ⟨?_,?_⟩
    · change p+q ∈ E
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),
        (hpp.odd_of_ne_two (by omega)).add_odd (hqp.odd_of_ne_two (by omega))⟩
    · change p ∈ B (p+q)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),
        Nat.coprime_self_add_right.mpr ((Nat.coprime_primes hpp hqp).mpr hneq.symm)⟩
  have hinj : Function.Injective f := by
    rintro ⟨p,q⟩ ⟨a,b⟩ h
    have h1 : p+q = a+b := congrArg Sigma.fst h
    have h2 : p = a := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) h
    have h3 : q = b := by omega
    subst a b
    rfl
  let r := 4 / (25 * (x:ℝ))
  have hle : (x:ℝ)^2 / 32 ≤ ∑ z ∈ D, Real.log z.1 * Real.log z.2 := by
    rw [show D = S.sigma (fun p => S.erase p) from rfl, Finset.sum_sigma]
    exact hX x (by omega)
  calc
    (x:ℝ)/200 = ((x:ℝ)^2/32)*r := by unfold r; field_simp; ring
    _ ≤ (∑ z ∈ D, Real.log z.1 * Real.log z.2) * r :=
      mul_le_mul_of_nonneg_right hle (by unfold r; positivity)
    _ ≤ ∑ z ∈ D.image f, g z := by
      rw [Finset.sum_image hinj.injOn, Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      rintro ⟨p,q⟩ hd
      obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hd
      obtain ⟨hpi,hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqi,hqp⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
      change Real.log p * Real.log q * r ≤ w (p+q) p
      unfold w
      rw [Nat.add_sub_cancel_left,ArithmeticFunction.vonMangoldt_apply_prime hpp,
        ArithmeticFunction.vonMangoldt_apply_prime hqp, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (tentRatio x p q hx10 hpi hqi)
        (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    _ ≤ ∑ z ∈ V, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z _ _
      exact div_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      unfold V
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [Finset.sum_div]



open Finset in
private theorem tentDenProd (m : ℕ) (hm : 3 ≤ m) :
    (∏ q ∈ Ico 3 m, (1 + 1 / ((q:ℝ)-2) / (q:ℝ))) =
      2 * ((m:ℝ)-2) / ((m:ℝ)-1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [prod_Ico_succ_top hm, ih]
    have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
    have h0 : (0:ℝ) < m := by linarith
    have h1 : 0 < (m:ℝ)-1 := by linarith
    have h2 : 0 < (m:ℝ)-2 := by linarith
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

open Finset in
private theorem tentDenCount (x d : ℕ) (hx : 2 ≤ x) (hd : 0 < d) :
    ((((Ico x (2*x)).filter Even).filter (fun n => d ∣ n)).card:ℝ) ≤
      2 * (x:ℝ) / (d:ℝ) := by
  have hcard : (((Ico x (2*x)).filter Even).filter (fun n => d ∣ n)).card ≤
      (Icc 1 (2*x/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨h,hdn⟩ := mem_filter.mp hn
      have h' := mem_Ico.mp (mem_filter.mp h).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) (hx.trans h'.1)) hdn) hd,
        Nat.div_le_div_right h'.2.le⟩
    · intro m hm n hn he
      have h := congrArg (fun t : ℕ => t*d) he
      exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
        (h.trans (Nat.div_mul_cancel (mem_filter.mp hn).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr
  exact_mod_cast (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self _ _)

open Finset in
theorem tentDen : ∃ X : ℕ, ∀ x ≥ X, (∑ n ∈ (Finset.Ico x (2*x)).filter Even,
    ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)) ≤
    5 * (x:ℝ) := by
  classical
  refine ⟨2, ?_⟩
  intro x hx
  let D := (Ico x (2*x)).filter Even
  let U := Ico 3 (2*x)
  let w (q : ℕ) := 1 / ((q:ℝ)-2)
  let d (s : Finset ℕ) := ∏ q ∈ s, q
  let v (s : Finset ℕ) := ∏ q ∈ s, w q
  have vpos (s : Finset ℕ) (hs : s ∈ U.powerset) : 0 < v s := by
    apply prod_pos
    intro q hq
    have hq' : 3 ≤ q := (mem_Ico.mp (mem_powerset.mp hs hq)).1
    have hp : (2:ℝ) < q := by exact_mod_cast (show 2 < q by omega)
    exact one_div_pos.mpr (sub_pos.mpr hp)
  have point (n : ℕ) (hn : n ∈ D) :
      (∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)) ≤
        ∑ s ∈ U.powerset, if d s ∣ n then v s else 0 := by
    let T := n.primeFactors.filter (fun q => 2 < q)
    have hT : T ⊆ U := by
      intro q hq
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      exact mem_Ico.mpr ⟨hlt, (Nat.le_of_mem_primeFactors hq).trans_lt
        (mem_Ico.mp (mem_filter.mp hn).1).2⟩
    have hs : T.powerset ⊆ U.powerset.filter (fun s => d s ∣ n) := by
      intro s hs
      have hst := mem_powerset.mp hs
      have hsub : s ⊆ n.primeFactors := hst.trans (filter_subset _ _)
      exact mem_filter.mpr ⟨mem_powerset.mpr (hst.trans hT),
        (prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans (Nat.prod_primeFactors_dvd n)⟩
    calc
      _ = ∏ q ∈ T, (1 + w q) := by
        apply prod_congr rfl
        intro q hq
        have hq' : (2:ℝ) < q := by
          exact_mod_cast (show 2 < q from (mem_filter.mp hq).2)
        have h2 : 0 < (q:ℝ)-2 := sub_pos.mpr hq'
        dsimp [w]
        field_simp
        ring
      _ = ∑ s ∈ T.powerset, v s := prod_one_add T
      _ ≤ ∑ s ∈ U.powerset.filter (fun s => d s ∣ n), v s :=
        sum_le_sum_of_subset_of_nonneg hs (fun s hs _ => (vpos s (mem_filter.mp hs).1).le)
      _ = _ := sum_filter _ _
  have upper (s : Finset ℕ) (hs : s ∈ U.powerset) :
      (∑ n ∈ D, if d s ∣ n then v s else 0) ≤
        2 * (x:ℝ) * ∏ q ∈ s, w q / (q:ℝ) := by
    have hd : 0 < d s := by
      apply prod_pos
      intro q hq
      have hq' : 3 ≤ q := (mem_Ico.mp (mem_powerset.mp hs hq)).1
      omega
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    calc
      _ ≤ 2 * (x:ℝ) / (d s:ℝ) * v s :=
        mul_le_mul_of_nonneg_right (tentDenCount x (d s) hx hd) (vpos s hs).le
      _ = _ := by
        rw [prod_div_distrib]
        dsimp [v, d]
        rw [Nat.cast_prod]
        ring
  have hp : (∏ q ∈ U, (1 + w q / (q:ℝ))) ≤ 2 := by
    have h3 : 3 ≤ 2*x := by omega
    have hr : (3:ℝ) ≤ ((2*x:ℕ):ℝ) := by exact_mod_cast h3
    rw [show (∏ q ∈ U, (1 + w q / (q:ℝ))) = _ from tentDenProd (2*x) h3]
    apply (div_le_iff₀ (by linarith : 0 < ((2*x:ℕ):ℝ)-1)).mpr
    linarith
  calc
    _ ≤ ∑ n ∈ D, ∑ s ∈ U.powerset, if d s ∣ n then v s else 0 := sum_le_sum point
    _ = ∑ s ∈ U.powerset, ∑ n ∈ D, if d s ∣ n then v s else 0 := sum_comm
    _ ≤ ∑ s ∈ U.powerset, 2 * (x:ℝ) * ∏ q ∈ s, w q / (q:ℝ) := sum_le_sum upper
    _ = 2 * (x:ℝ) * ∏ q ∈ U, (1 + w q / (q:ℝ)) := by
      rw [← mul_sum, prod_one_add]
    _ ≤ 2 * (x:ℝ) * 2 := by gcongr
    _ ≤ 5 * (x:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) x]


theorem Conjectures.Goldbach.MsxxTentBlockMass : (by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  exact ∃ x₀ : ℕ, ∀ x ≥ x₀, 1/1000 ≤ c x) := by
  classical
  intro W L A P D c
  obtain ⟨N,hN⟩ := tentNum (tentDiag tentTheta)
  obtain ⟨M,hM⟩ := tentDen
  refine ⟨N+M+2, ?_⟩
  intro x hx
  have ha : (x:ℝ)/200 ≤ ∑ n ∈ D x, A n := hN x (by omega)
  have hp : (∑ n ∈ D x, P n) ≤ 5 * (x:ℝ) := hM x (by omega)
  have hpos : 0 < ∑ n ∈ D x, P n := by
    apply Finset.sum_pos
    · intro n _
      apply Finset.prod_pos
      intro q hq
      have ht : (2:ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2
      exact div_pos (by linarith) (by linarith)
    · by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at ha
      linarith [show (2:ℝ) ≤ x by exact_mod_cast (show 2 ≤ x by omega)]
  exact (le_div_iff₀ hpos).mpr (by linarith only [ha,hp])

/- ===== end: MsxxTentBlockMass ===== -/

/- ===== begin: MsxxTentCentralPairs ===== -/
theorem tentBound (n : ℕ) (hn : 4 ≤ n) (he : 2 ∣ n)
    (h : ¬ ∃ j : ℕ, n < 3*j ∧ 3*j < 2*n ∧ j.Prime ∧ (n-j).Prime) :
    (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
      ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j) *
        (max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)) ^ 2) ≤
      4 * Real.sqrt n * ((Real.log (n:ℝ))^3) := by
  classical
  let S := Finset.Icc 1 (n-1)
  let Q : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p))
      (fun p => Classical.propDecidable (Nat.Prime p ∧ Nat.Prime (n - p)))
      (Finset.Icc 2 (n - 2))
  let F := fun j : ℕ => ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j)
  let W := fun j : ℕ => max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)
  have hq : Q = S.filter (fun j => j.Prime ∧ (n-j).Prime) := by
    ext j
    simp only [Q,S,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_,_⟩,hp,hp'⟩
      exact ⟨⟨by omega,by omega⟩,hp,hp'⟩
    · rintro ⟨_,hp,hp'⟩
      have := hp'.two_le
      exact ⟨⟨hp.two_le,by omega⟩,hp,hp'⟩
  have hpos (j : ℕ) : 0 ≤ F j :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hz (j : ℕ) (hp : j.Prime) (hp' : (n-j).Prime) : W j = 0 := by
    apply max_eq_left
    by_contra! hw
    have hj := abs_le.mp (show |(j:ℝ)/n - 1/2| ≤ |(j:ℝ)/n - 1/2| from le_rfl)
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ := (lt_div_iff₀ hn').mp (show (1:ℝ)/3 < (j:ℝ)/n by linarith [hj.1])
    have h₂ := (div_lt_iff₀ hn').mp (show (j:ℝ)/n < (2:ℝ)/3 by linarith [hj.2])
    exact h ⟨j, by exact_mod_cast (show (n:ℝ) < 3*j by linarith),
      by exact_mod_cast (show (3:ℝ)*j < 2*n by linarith),hp,hp'⟩
  refine le_trans ?_ (Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval n hn he).2
  change (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n), F j * W j^2) ≤
    (∑ j ∈ S, F j) - ∑ j ∈ Q, Real.log (j:ℝ) * Real.log ((n-j:ℕ):ℝ)
  refine le_trans (b := ∑ j ∈ S, F j * W j^2) ?_ ?_
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · exact fun i _ _ => mul_nonneg (hpos i) (sq_nonneg _)
  rw [le_sub_iff_add_le, hq, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i hpi
    rw [hz i hpi.1 hpi.2]
    simp [F, ArithmeticFunction.vonMangoldt_apply_prime hpi.1,
      ArithmeticFunction.vonMangoldt_apply_prime hpi.2]
  · rw [add_zero]
    apply mul_le_of_le_one_right (hpos i)
    have hi : W i ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg ((i:ℝ)/n-1/2)])
    simpa using pow_le_pow_left₀ (show 0 ≤ W i from le_max_left _ _) hi 2



private theorem focusLogSmall (r : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, Real.sqrt k * Real.log k ^ r ≤ (k:ℝ)/10000 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (r:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
    (show 0 < (1:ℝ)/10000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  have hx := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (Real.sqrt_nonneg (k:ℝ))
  nlinarith only [hx,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]



theorem Conjectures.Goldbach.MsxxTentCentralPairs : (by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  exact (∃ x₀ : ℕ, ∀ x ≥ x₀, 1/1000 ≤ c x) →
    (∃ x₀ : ℕ, ∀ x ≥ x₀,
    Real.sqrt x * (∑ n ∈ D x, (A n - c x * P n) ^ 4) ≤ 1) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∃ j : ℕ, n < 3*j ∧ 3*j < 2*n ∧ j.Prime ∧ (n-j).Prime) := by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  intro W L A P D c
  rintro ⟨N,hN⟩ ⟨M,hM⟩
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (focusLogSmall 3)
  refine ⟨max (max N M) (max K (10^32)), ?_⟩
  intro n hn he
  have h4 : 4 ≤ n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have hw : 10^32 ≤ (n:ℝ) := by exact_mod_cast (show 10^32 ≤ n by omega)
  have hs : (10:ℝ)^16 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hP : 1 ≤ P n := by
    apply Finset.one_le_prod₀
    intro q hq
    have ht : (2:ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2
    exact (le_div_iff₀ (by linarith : 0 < (q:ℝ)-2)).mpr (by linarith)
  have hc : 1/1000 ≤ c n := hN n (by omega)
  have hmem : n ∈ D n := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,he⟩
  have hm : Real.sqrt n * (∑ m ∈ D n, (A m - c n * P m)^4) ≤ 1 :=
    hM n (by omega)
  have ht := Finset.single_le_sum (f := fun m => (A m - c n * P m)^4)
    (fun m _ => by positivity) hmem
  by_contra h
  have hu : A n ≤ 1/2500 := by
    apply (div_le_iff₀ hp).mpr
    have hh := tentBound n h4 (even_iff_two_dvd.mp he) h
    exact hh.trans (by linarith only [hK n (by omega)])
  have hd : 1/2000 ≤ c n * P n - A n := by
    nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ c n)]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2000) hd 4
  rw [show c n * P n - A n = -(A n - c n * P n) by ring, show (-(A n - c n * P n))^4 = (A n - c n * P n)^4 by ring] at hb
  have hh := mul_le_mul hs (hb.trans ht) (by positivity) (Real.sqrt_nonneg _)
  linarith only [hm,hh]

/- ===== end: MsxxTentCentralPairs ===== -/

namespace GoldbachNewScout

/-- The open target statement of `L-goldbach-msxx-tent-fourth-moment`
(module `Conjectures.Goldbach.MsxxTentFourthMoment`). -/
def MsxxTentFourthMomentGoal : Prop := by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  exact ∃ x₀ : ℕ, ∀ x ≥ x₀,
    Real.sqrt x * (∑ n ∈ D x, (A n - c x * P n) ^ 4) ≤ 1

/-- The open D2 fourth-moment bound implies eventual central-third Goldbach pairs,
using the verified block-mass lower bound and the verified central-pairs theorem. -/
theorem msxxTentFourthMoment_implies_central_goldbach
    (h : MsxxTentFourthMomentGoal) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∃ j : ℕ, n < 3*j ∧ 3*j < 2*n ∧ j.Prime ∧ (n-j).Prime := by
  unfold MsxxTentFourthMomentGoal at h
  exact Conjectures.Goldbach.MsxxTentCentralPairs Conjectures.Goldbach.MsxxTentBlockMass h

/-- Plain eventual Goldbach form. -/
theorem msxxTentFourthMoment_implies_eventual_goldbach
    (h : MsxxTentFourthMomentGoal) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨n₀, hP⟩ := msxxTentFourthMoment_implies_central_goldbach h
  refine ⟨n₀, ?_⟩
  intro n hn he
  obtain ⟨j, h1, h2, hp, hq⟩ := hP n hn he
  exact ⟨j, n - j, hp, hq, by omega⟩

end GoldbachNewScout
