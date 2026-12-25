import Mathlib

theorem Conjectures.Collatz.ArcSquareExcess : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    let E : ℕ → (ℕ → ℕ) → ℕ := fun K a => ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let M : ℕ → (ℕ → ℕ) → ℕ := fun K x => (Finset.range K).sup x;
    let bulk : ℕ → ℝ → Prop := fun N C =>
      ∀ (K : ℕ) (x a : ℕ → ℕ), N ≤ K → arc K x a → M K x ≤ K ^ 2 →
      100 * E K a ≤ K →
      (K : ℝ) ≤ C * (M K x : ℝ) ^
        ((49284 : ℝ) / 100000 + 16 * (888 / 1000) * (E K a : ℝ) / K);
    ∀ (N : ℕ) (C : ℝ), 0 < N → 0 < C →
      bulk N C → C < (N : ℝ) ^ ((7 : ℝ) / 62500) →
      ∀ (K : ℕ) (x a : ℕ → ℕ), N ≤ K → arc K x a → M K x ≤ K ^ 2 →
      K < 2000 * E K a)) := by
  classical
  intro seg arc E M bulk N C hN hC hbulk hCbound K x a hNK harc hMK
  by_contra hnot
  have h2000 : 2000 * E K a ≤ K := by omega
  have h100 : 100 * E K a ≤ K := by omega
  have hKpos : 0 < K := by omega
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    have hKge : 1 ≤ K := by omega
    exact_mod_cast hKge
  let p : ℝ := 7 / 62500
  have hp_pos : 0 < p := by dsimp only [p]; norm_num
  let e : ℝ := (49284 : ℝ) / 100000 + 16 * (888 / 1000) * (E K a : ℝ) / (K : ℝ)
  have hbulkK : (K : ℝ) ≤ C * (M K x : ℝ) ^ e := hbulk K x a hNK harc hMK h100
  have hEK : (E K a : ℝ) / (K : ℝ) ≤ 1 / 2000 := by
    rw [div_le_iff₀ hKreal]
    have hcast : (2000 : ℝ) * (E K a : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2000
    linarith
  have he_nonneg : 0 ≤ e := by
    have hEreal : (0 : ℝ) ≤ (E K a : ℝ) := by positivity
    have hterm : 0 ≤ 16 * (888 / 1000 : ℝ) * (E K a : ℝ) / (K : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) hEreal) (le_of_lt hKreal)
    dsimp only [e]
    linarith
  have he_le : e ≤ (1 - p) / 2 := by
    have hstep := mul_le_mul_of_nonneg_left hEK (by norm_num : (0 : ℝ) ≤ 16 * (888 / 1000))
    have hstep' : 16 * (888 / 1000 : ℝ) * (E K a : ℝ) / (K : ℝ) ≤
        16 * (888 / 1000 : ℝ) * (1 / 2000) := by
      calc 16 * (888 / 1000 : ℝ) * (E K a : ℝ) / (K : ℝ)
          = 16 * (888 / 1000 : ℝ) * ((E K a : ℝ) / (K : ℝ)) := by ring
        _ ≤ 16 * (888 / 1000 : ℝ) * (1 / 2000) := hstep
    dsimp only [e, p]
    linarith
  have hMKreal : (M K x : ℝ) ≤ (K : ℝ) ^ 2 := by
    have h : ((M K x : ℕ) : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := by exact_mod_cast hMK
    push_cast at h
    exact h
  have hpow1 : (M K x : ℝ) ^ e ≤ ((K : ℝ) ^ 2) ^ e := by
    apply Real.rpow_le_rpow (by positivity) hMKreal he_nonneg
  have hsq : ((K : ℝ) ^ 2) ^ e = (K : ℝ) ^ (2 * e) := by
    rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul (le_of_lt hKreal)]
    norm_num
  have h2e : 2 * e ≤ 1 - p := by
    have h := mul_le_mul_of_nonneg_left he_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * ((1 - p) / 2) = 1 - p := by ring
    rw [h2] at h
    exact h
  have hpow2 : (K : ℝ) ^ (2 * e) ≤ (K : ℝ) ^ (1 - p) := by
    apply Real.rpow_le_rpow_of_exponent_le hK1 h2e
  have hKle2 : (K : ℝ) ≤ C * (K : ℝ) ^ (1 - p) := by
    calc (K : ℝ) ≤ C * (M K x : ℝ) ^ e := hbulkK
      _ ≤ C * ((K : ℝ) ^ 2) ^ e := mul_le_mul_of_nonneg_left hpow1 (le_of_lt hC)
      _ = C * (K : ℝ) ^ (2 * e) := by rw [hsq]
      _ ≤ C * (K : ℝ) ^ (1 - p) := mul_le_mul_of_nonneg_left hpow2 (le_of_lt hC)
  have hdiv : (K : ℝ) / (K : ℝ) ^ (1 - p) ≤ C := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hKreal _)]
    exact hKle2
  have hKp_le : (K : ℝ) ^ p ≤ C := by
    have hsub := Real.rpow_sub hKreal 1 (1 - p)
    have hexp : (1 : ℝ) - (1 - p) = p := by ring
    rw [hexp, Real.rpow_one] at hsub
    rw [← hsub] at hdiv
    exact hdiv
  have hNp_le : (N : ℝ) ^ p ≤ (K : ℝ) ^ p := by
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast hNK
    · exact le_of_lt hp_pos
  have hCge : (N : ℝ) ^ p ≤ C := le_trans hNp_le hKp_le
  have hbound : C < (N : ℝ) ^ p := by simpa only [p] using hCbound
  linarith
