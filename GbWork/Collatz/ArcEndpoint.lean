import Mathlib

theorem Conjectures.Collatz.ArcEndpoint : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n : ℕ) (x y a : ℕ → ℕ), seg n x a → seg n y a →
      x n < 2 * 3 ^ n → y n < 2 * 3 ^ n → x n = y n)) := by
  classical
  dsimp only
  have key : ∀ (n : ℕ) (x y a : ℕ → ℕ),
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) →
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1) →
      (∀ i : ℕ, i ≤ n → y i % 2 = 1) →
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * y (i + 1) = 3 * y i + 1) →
      (2 : ℤ) ^ (∑ i ∈ Finset.range n, a i) * ((x n : ℤ) - (y n : ℤ)) =
        (3 : ℤ) ^ n * ((x 0 : ℤ) - (y 0 : ℤ)) := by
    intro n
    induction n with
    | zero =>
      intro x y a hx1 hx2 hy1 hy2
      simp
    | succ n ih =>
      intro x y a hx1 hx2 hy1 hy2
      have hIH := ih x y a (fun i hi => hx1 i (by omega)) (fun i hi => hx2 i (by omega))
        (fun i hi => hy1 i (by omega)) (fun i hi => hy2 i (by omega))
      have hxe : 2 ^ a n * x (n + 1) = 3 * x n + 1 := (hx2 n (Nat.lt_succ_self n)).2
      have hye : 2 ^ a n * y (n + 1) = 3 * y n + 1 := (hy2 n (Nat.lt_succ_self n)).2
      have hxez : (2 : ℤ) ^ (a n) * (x (n + 1) : ℤ) = 3 * (x n : ℤ) + 1 := by
        exact_mod_cast hxe
      have hyez : (2 : ℤ) ^ (a n) * (y (n + 1) : ℤ) = 3 * (y n : ℤ) + 1 := by
        exact_mod_cast hye
      have hsub : (2 : ℤ) ^ (a n) * ((x (n + 1) : ℤ) - (y (n + 1) : ℤ)) =
          3 * ((x n : ℤ) - (y n : ℤ)) := by
        linear_combination hxez - hyez
      rw [Finset.sum_range_succ, pow_add, pow_succ]
      calc (2 : ℤ) ^ (∑ i ∈ Finset.range n, a i) * (2 : ℤ) ^ (a n) *
            ((x (n + 1) : ℤ) - (y (n + 1) : ℤ))
          = (2 : ℤ) ^ (∑ i ∈ Finset.range n, a i) *
              ((2 : ℤ) ^ (a n) * ((x (n + 1) : ℤ) - (y (n + 1) : ℤ))) := by ring
        _ = (2 : ℤ) ^ (∑ i ∈ Finset.range n, a i) *
              (3 * ((x n : ℤ) - (y n : ℤ))) := by rw [hsub]
        _ = 3 * ((2 : ℤ) ^ (∑ i ∈ Finset.range n, a i) * ((x n : ℤ) - (y n : ℤ))) := by ring
        _ = 3 * ((3 : ℤ) ^ n * ((x 0 : ℤ) - (y 0 : ℤ))) := by rw [hIH]
        _ = (3 : ℤ) ^ (n + 1) * ((x 0 : ℤ) - (y 0 : ℤ)) := by rw [pow_succ]; ring
  intro n x y a hx hy hxb hyb
  have hmain := key n x y a hx.1 hx.2 hy.1 hy.2
  have h3dvd : (3 : ℤ) ^ n ∣ (2 : ℤ) ^ (∑ i ∈ Finset.range n, a i) *
      ((x n : ℤ) - (y n : ℤ)) := ⟨(x 0 : ℤ) - (y 0 : ℤ), hmain⟩
  have hcop : IsCoprime ((3 : ℤ) ^ n) ((2 : ℤ) ^ (∑ i ∈ Finset.range n, a i)) :=
    (show IsCoprime (3 : ℤ) 2 by exact ⟨1, -1, by norm_num⟩).pow
  have hdvd : (3 : ℤ) ^ n ∣ (x n : ℤ) - (y n : ℤ) :=
    hcop.dvd_of_dvd_mul_left h3dvd
  have hxodd : x n % 2 = 1 := hx.1 n (by omega)
  have hyodd : y n % 2 = 1 := hy.1 n (by omega)
  have hxrepr : (x n : ℤ) = 2 * ((x n / 2 : ℕ) : ℤ) + 1 := by
    have h := Nat.div_add_mod (x n) 2
    omega
  have hyrepr : (y n : ℤ) = 2 * ((y n / 2 : ℕ) : ℤ) + 1 := by
    have h := Nat.div_add_mod (y n) 2
    omega
  have h2dvd : (2 : ℤ) ∣ (x n : ℤ) - (y n : ℤ) :=
    ⟨((x n / 2 : ℕ) : ℤ) - ((y n / 2 : ℕ) : ℤ), by omega⟩
  have hcop2 : IsCoprime (2 : ℤ) ((3 : ℤ) ^ n) :=
    (show IsCoprime (2 : ℤ) 3 by exact ⟨-1, 1, by norm_num⟩).pow_right
  have hmul : (2 * (3 : ℤ) ^ n) ∣ (x n : ℤ) - (y n : ℤ) :=
    hcop2.mul_dvd h2dvd hdvd
  obtain ⟨k, hk⟩ := hmul
  have hxbz : (x n : ℤ) < 2 * (3 : ℤ) ^ n := by
    have h : ((x n : ℕ) : ℤ) < ((2 * 3 ^ n : ℕ) : ℤ) := by exact_mod_cast hxb
    push_cast at h
    exact h
  have hybz : (y n : ℤ) < 2 * (3 : ℤ) ^ n := by
    have h : ((y n : ℕ) : ℤ) < ((2 * 3 ^ n : ℕ) : ℤ) := by exact_mod_cast hyb
    push_cast at h
    exact h
  have hxn0 : (0 : ℤ) ≤ (x n : ℤ) := by positivity
  have hyn0 : (0 : ℤ) ≤ (y n : ℤ) := by positivity
  have hmpos : (0 : ℤ) < 2 * (3 : ℤ) ^ n := by positivity
  have hlow : -(2 * (3 : ℤ) ^ n) < (x n : ℤ) - (y n : ℤ) := by linarith
  have hhigh : (x n : ℤ) - (y n : ℤ) < 2 * (3 : ℤ) ^ n := by linarith
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hk1 : k ≤ -1 := by omega
      have : 2 * (3 : ℤ) ^ n * k ≤ -(2 * (3 : ℤ) ^ n) := by nlinarith
      linarith
    · have hk1 : 1 ≤ k := by omega
      have : 2 * (3 : ℤ) ^ n ≤ 2 * (3 : ℤ) ^ n * k := by nlinarith
      linarith
  have hzero : (x n : ℤ) - (y n : ℤ) = 0 := by rw [hk, hk0]; ring
  have heq : (x n : ℤ) = (y n : ℤ) := by omega
  exact_mod_cast heq
