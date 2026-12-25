import Mathlib

theorem Conjectures.Collatz.EscapeParityCode : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); ∀ k a : ℕ, Set.InjOn (W k) (Set.Ico a (a + 2 ^ k)))) := by
  classical
  intro T Tn W
  have Tn_shift : ∀ (j : ℕ) (x : ℕ), Tn (j + 1) x = Tn j (T x) := by
    intro j
    induction j with
    | zero =>
      intro x
      simp [Tn]
    | succ j ih =>
      intro x
      have h1 : Tn (j + 1 + 1) x = T (Tn (j + 1) x) := by simp [Tn]
      have h2 : Tn (j + 1) (T x) = T (Tn j (T x)) := by simp [Tn]
      rw [h1, h2, ih x]
  have step : ∀ (k u v : ℕ), u % 2 = v % 2 →
      Nat.ModEq (2 ^ k) (T u) (T v) → Nat.ModEq (2 ^ (k + 1)) u v := by
    intro k u v hpar hmod
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu
    · have hv : v % 2 = 0 := by omega
      have hTu : T u = u / 2 := by simp [T, hu]
      have hTv : T v = v / 2 := by simp [T, hv]
      rw [hTu, hTv] at hmod
      have h2 := hmod.mul_left' 2
      have hu2 : 2 * (u / 2) = u := by omega
      have hv2 : 2 * (v / 2) = v := by omega
      rw [hu2, hv2] at h2
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rwa [hpow] at h2
    · have hv : v % 2 = 1 := by omega
      have hTu : T u = (3 * u + 1) / 2 := by simp [T, hu]
      have hTv : T v = (3 * v + 1) / 2 := by simp [T, hv]
      rw [hTu, hTv] at hmod
      have h2 := hmod.mul_left' 2
      have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
      have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
      rw [hu2, hv2] at h2
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow] at h2
      have h3' : 1 + 3 * u ≡ 1 + 3 * v [MOD 2 ^ (k + 1)] := by
        simpa [add_comm] using h2
      have h3 : 3 * u ≡ 3 * v [MOD 2 ^ (k + 1)] := Nat.ModEq.add_left_cancel' 1 h3'
      have hdvd0 := (Nat.modEq_iff_dvd).mp h3
      have hdvd : ((2 : ℤ) ^ (k + 1)) ∣ (3 * (v : ℤ) - 3 * (u : ℤ)) := by
        push_cast at hdvd0
        exact hdvd0
      have hdvd' : ((2 : ℤ) ^ (k + 1)) ∣ 3 * ((v : ℤ) - (u : ℤ)) := by
        have heq : 3 * (v : ℤ) - 3 * (u : ℤ) = 3 * ((v : ℤ) - (u : ℤ)) := by ring
        rwa [heq] at hdvd
      have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) 3 :=
        (show IsCoprime (2 : ℤ) 3 by exact ⟨-1, 1, by norm_num⟩).pow_left
      have hdvd2 : ((2 : ℤ) ^ (k + 1)) ∣ ((v : ℤ) - (u : ℤ)) :=
        hcop.dvd_of_dvd_mul_left hdvd'
      have hdvd2' : (((2 ^ (k + 1) : ℕ)) : ℤ) ∣ (v : ℤ) - (u : ℤ) := by
        push_cast
        exact hdvd2
      exact (Nat.modEq_iff_dvd).mpr hdvd2'
  have key : ∀ (k : ℕ) (x y : ℕ), W k x = W k y → Nat.ModEq (2 ^ k) x y := by
    intro k
    induction k with
    | zero =>
      intro x y hW
      simpa using (Nat.modEq_one : x ≡ y [MOD 1])
    | succ k ih =>
      intro x y hW
      have h0 : (x % 2 = 1) ↔ (y % 2 = 1) := by
        have hmem := congrArg (fun S : Finset ℕ => (0 : ℕ) ∈ S) hW
        simpa [W, Tn] using hmem
      have hpar : x % 2 = y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx
        · have hxnot : x % 2 ≠ 1 := by omega
          have hynot : y % 2 ≠ 1 := fun hy1 => hxnot (h0.mpr hy1)
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
        · have hy1 : y % 2 = 1 := h0.mp hx
          omega
      have hW' : W k (T x) = W k (T y) := by
        ext j
        by_cases hj : j < k
        · have h1 : (j ∈ W k (T x)) ↔ (Tn (j + 1) x % 2 = 1) := by
            simp [W, hj, Tn_shift j x]
          have h2 : (j ∈ W k (T y)) ↔ (Tn (j + 1) y % 2 = 1) := by
            simp [W, hj, Tn_shift j y]
          have h3 : (Tn (j + 1) x % 2 = 1) ↔ (Tn (j + 1) y % 2 = 1) := by
            have hmem := congrArg (fun S : Finset ℕ => (j + 1) ∈ S) hW
            simp only [W, Finset.mem_filter, Finset.mem_range] at hmem
            constructor
            · intro hodd
              exact (hmem.mp ⟨by omega, hodd⟩).2
            · intro hodd
              exact (hmem.mpr ⟨by omega, hodd⟩).2
          rw [h1, h2, h3]
        · have h1 : j ∉ W k (T x) := by simp [W, hj]
          have h2 : j ∉ W k (T y) := by simp [W, hj]
          simp [h1, h2]
      exact step k x y hpar (ih (T x) (T y) hW')
  intro k a x hx y hy hxy
  have hmod : Nat.ModEq (2 ^ k) x y := key k x y hxy
  simp only [Set.mem_Ico] at hx hy
  rcases le_total x y with hle | hle
  · have hdvd : 2 ^ k ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hmod
    have hlt : y - x < 2 ^ k := by omega
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : 2 ^ k ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hlt : x - y < 2 ^ k := by omega
    have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
