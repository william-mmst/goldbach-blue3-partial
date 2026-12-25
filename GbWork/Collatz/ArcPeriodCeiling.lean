import Mathlib

theorem Conjectures.Collatz.ArcPeriodCeiling : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let cyc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg K x a ∧ x K = x 0 ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i : ℕ, i < K → 1 < x i ∧ a i ≤ 2);
    ∀ (K : ℕ) (x a : ℕ → ℕ), cyc K x a →
      x 0 ≤ 4 ^ K - 3 ^ K ∧ (∃ n : ℕ, 0 < n ∧ n ≤ 2 * K ∧ Tn n (x 0) = x 0))) := by
  classical
  intro T Tn seg cyc K x a hcyc
  rcases hcyc with ⟨hK, hseg, hxK, hinj, hle⟩
  rcases hseg with ⟨hoddall, hstepall⟩
  let L : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, a i
  have Tn_add : ∀ (m n : ℕ) (z : ℕ), Tn (m + n) z = Tn n (Tn m z) := by
    intro m n
    induction n with
    | zero =>
      intro z
      simp [Tn]
    | succ n ih =>
      intro z
      have hmn : m + (n + 1) = (m + n) + 1 := by omega
      have h1 : Tn (m + (n + 1)) z = T (Tn (m + n) z) := by rw [hmn]
      have h2 : Tn (n + 1) (Tn m z) = T (Tn n (Tn m z)) := by simp [Tn]
      rw [h1, h2, ih z]
  have hL_le : ∀ j ≤ K, L j ≤ 2 * j := by
    intro j hj
    dsimp only [L]
    calc ∑ i ∈ Finset.range j, a i ≤ ∑ i ∈ Finset.range j, 2 := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [Finset.mem_range] at hi
          exact (hle i (by omega)).2
      _ = 2 * j := by simp [Nat.mul_comm]
  have hpre : ∀ j ≤ K, ∃ B : ℕ, B ≤ 4 ^ j - 3 ^ j ∧ (0 < j → 0 < B) ∧
      2 ^ (L j) * x j = 3 ^ j * x 0 + B := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨0, by simp, by omega, ?_⟩
      simp [L]
    | succ j ih =>
      intro hj
      have hjK : j ≤ K := by omega
      obtain ⟨B, hBle, hBpos, hBeq⟩ := ih hjK
      have hstepj : 2 ^ a j * x (j + 1) = 3 * x j + 1 := (hstepall j (by omega)).2
      have hLsucc : L (j + 1) = L j + a j := by
        dsimp only [L]
        rw [Finset.sum_range_succ]
      refine ⟨3 * B + 2 ^ (L j), ?_, ?_, ?_⟩
      · have hLj : L j ≤ 2 * j := hL_le j hjK
        have hpow2 : 2 ^ (L j) ≤ 4 ^ j := by
          calc 2 ^ (L j) ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) hLj
            _ = 4 ^ j := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have h3le4 : 3 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
        have hgoal : 3 * (4 ^ j - 3 ^ j) + 4 ^ j = 4 ^ (j + 1) - 3 ^ (j + 1) := by
          have hsub : 4 ^ j - 3 ^ j + 3 ^ j = 4 ^ j := Nat.sub_add_cancel h3le4
          have hpow4 : 4 ^ (j + 1) = 4 ^ j * 4 := by rw [pow_succ]
          have hpow3 : 3 ^ (j + 1) = 3 ^ j * 3 := by rw [pow_succ]
          have hle' : 3 ^ (j + 1) ≤ 4 ^ (j + 1) := Nat.pow_le_pow_left (by norm_num) (j + 1)
          omega
        calc 3 * B + 2 ^ (L j) ≤ 3 * (4 ^ j - 3 ^ j) + 4 ^ j := by omega
          _ = 4 ^ (j + 1) - 3 ^ (j + 1) := hgoal
      · intro _
        positivity
      · rw [hLsucc, pow_add]
        calc 2 ^ (L j) * 2 ^ (a j) * x (j + 1)
            = 2 ^ (L j) * (2 ^ (a j) * x (j + 1)) := by ring
          _ = 2 ^ (L j) * (3 * x j + 1) := by rw [hstepj]
          _ = 3 * (2 ^ (L j) * x j) + 2 ^ (L j) := by ring
          _ = 3 * (3 ^ j * x 0 + B) + 2 ^ (L j) := by rw [hBeq]
          _ = 3 ^ (j + 1) * x 0 + (3 * B + 2 ^ (L j)) := by rw [pow_succ]; ring
  obtain ⟨B, hBle, hBpos, hBeq⟩ := hpre K le_rfl
  have hx0pos : 0 < x 0 := by
    have := (hle 0 hK).1
    omega
  have hBK : 2 ^ (L K) * x 0 = 3 ^ K * x 0 + B := by
    rw [hxK] at hBeq
    exact hBeq
  have hBposK : 0 < B := hBpos hK
  have hge : 3 ^ K ≤ 2 ^ (L K) := by
    by_contra hcon
    have hlt : 2 ^ (L K) < 3 ^ K := by omega
    have hmul : 2 ^ (L K) * x 0 < 3 ^ K * x 0 := Nat.mul_lt_mul_of_pos_right hlt hx0pos
    omega
  have hne : 2 ^ (L K) ≠ 3 ^ K := by
    intro heq
    rw [heq] at hBK
    omega
  have hgt : 3 ^ K < 2 ^ (L K) := by omega
  have hdiff : (2 ^ (L K) - 3 ^ K) * x 0 = B := by
    have h1 : (2 ^ (L K) - 3 ^ K) * x 0 + 3 ^ K * x 0 = 2 ^ (L K) * x 0 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    omega
  have hcoef : 1 ≤ 2 ^ (L K) - 3 ^ K := by omega
  have hx0leB : x 0 ≤ B := by
    calc x 0 = 1 * x 0 := (one_mul _).symm
      _ ≤ (2 ^ (L K) - 3 ^ K) * x 0 := Nat.mul_le_mul_right _ hcoef
      _ = B := hdiff
  have hx0le : x 0 ≤ 4 ^ K - 3 ^ K := le_trans hx0leB hBle
  have Tstep : ∀ i < K, Tn (a i) (x i) = x (i + 1) := by
    intro i hi
    have hodd : x i % 2 = 1 := hoddall i (by omega)
    have hpos : 0 < a i := (hstepall i hi).1
    have ha2 : a i ≤ 2 := (hle i hi).2
    have heq : 2 ^ (a i) * x (i + 1) = 3 * x i + 1 := (hstepall i hi).2
    have hcases : a i = 1 ∨ a i = 2 := by omega
    rcases hcases with ha | ha
    · rw [ha] at heq ⊢
      have hT1 : Tn 1 (x i) = T (x i) := by simp [Tn]
      have hTx : T (x i) = (3 * x i + 1) / 2 := by simp [T, hodd]
      rw [hT1, hTx]
      omega
    · rw [ha] at heq ⊢
      have hT2 : Tn 2 (x i) = T (T (x i)) := by rfl
      have hTx : T (x i) = (3 * x i + 1) / 2 := by simp [T, hodd]
      rw [hT2, hTx]
      have hhalf : (3 * x i + 1) / 2 = 2 * x (i + 1) := by omega
      rw [hhalf]
      have heven : (2 * x (i + 1)) % 2 = 0 := by omega
      have hTz : T (2 * x (i + 1)) = (2 * x (i + 1)) / 2 := by simp [T, heven]
      rw [hTz]
      omega
  have hTnL : ∀ j ≤ K, Tn (L j) (x 0) = x j := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp [L, Tn]
    | succ j ih =>
      intro hj
      have hjK : j ≤ K := by omega
      have hLsucc : L (j + 1) = L j + a j := by
        dsimp only [L]
        rw [Finset.sum_range_succ]
      rw [hLsucc, Tn_add (L j) (a j) (x 0), ih hjK]
      exact Tstep j (by omega)
  have hLpos : 0 < L K := by
    have hK1 : K = (K - 1) + 1 := by omega
    have hsum : L K = L (K - 1) + a (K - 1) := by
      conv_lhs => rw [hK1]
      dsimp only [L]
      rw [Finset.sum_range_succ]
    have ha : 0 < a (K - 1) := (hstepall (K - 1) (by omega)).1
    omega
  have hLle : L K ≤ 2 * K := hL_le K le_rfl
  refine ⟨hx0le, L K, hLpos, hLle, ?_⟩
  rw [hTnL K le_rfl, hxK]
