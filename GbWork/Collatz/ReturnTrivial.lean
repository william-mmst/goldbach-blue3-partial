import Mathlib

namespace ColAux

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def Tn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k

def K (n x : ℕ) : ℕ := ((Finset.range n).filter (fun i => Tn i x % 2 = 1)).card

lemma T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by simp [T, h]

lemma T_odd {x : ℕ} (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by simp [T, h]

lemma T_two_mul (u : ℕ) : T (2 * u) = u := by
  simp [T]

lemma T_two_mul_add_one (u : ℕ) : T (2 * u + 1) = 3 * u + 2 := by
  have h : (2 * u + 1) % 2 ≠ 0 := by omega
  simp [T, h]
  omega

lemma Tn_zero (x : ℕ) : Tn 0 x = x := rfl

lemma K_zero (x : ℕ) : K 0 x = 0 := by simp [K]

lemma Tn_succ (n x : ℕ) : Tn (n + 1) x = T (Tn n x) := rfl

lemma Tn_succ_left (n x : ℕ) : Tn (n + 1) x = Tn n (T x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change T (Tn (n + 1) x) = T (Tn n (T x))
      rw [ih]

lemma T_add_two_mul (x a : ℕ) :
    T (x + 2 * a) = T x + (if x % 2 = 0 then a else 3 * a) := by
  rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
  · have hx : x = 2 * (x / 2) := by
      have hdm := Nat.div_add_mod x 2
      omega
    have hx' : x + 2 * a = 2 * (x / 2 + a) := by
      omega
    rw [hx', T_two_mul, T_even hpar]
    simp [hpar]
  · have hx : x = 2 * (x / 2) + 1 := by
      have hdm := Nat.div_add_mod x 2
      omega
    have hx' : x + 2 * a = 2 * (x / 2 + a) + 1 := by
      omega
    have hTx : T x = 3 * (x / 2) + 2 := by
      calc
        T x = T (2 * (x / 2) + 1) := congrArg T hx
        _ = 3 * (x / 2) + 2 := T_two_mul_add_one _
    rw [hx', T_two_mul_add_one, hTx]
    simp [hpar]
    ring

lemma K_eq_sum (n x : ℕ) :
    K n x = ∑ i ∈ Finset.range n, if Tn i x % 2 = 1 then 1 else 0 := by
  simp only [K, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma K_succ_first (n z : ℕ) :
    K (n + 1) z = (if z % 2 = 1 then 1 else 0) + K n (T z) := by
  rw [K_eq_sum, K_eq_sum, Finset.sum_range_succ']
  simp only [Tn_zero]
  simp_rw [Tn_succ_left]
  rw [add_comm]
  rfl

lemma K_succ_last (n x : ℕ) :
    K (n + 1) x = K n x + (if Tn n x % 2 = 1 then 1 else 0) := by
  rw [K_eq_sum, K_eq_sum, Finset.sum_range_succ]

lemma bound_aux (n z C : ℕ) (hC : 0 < C) (hz : z < C * 2 ^ n) :
    Tn n z < C * 3 ^ (K n z) := by
  induction n generalizing z C with
  | zero =>
      have hK0 : K 0 z = 0 := by simp [K]
      rw [hK0, Tn_zero]
      simpa using hz
  | succ n ih =>
      rcases Nat.mod_two_eq_zero_or_one z with hpar | hpar
      · have hza : z = 2 * (z / 2) := by
          have hdm := Nat.div_add_mod z 2
          omega
        have hz' : z / 2 < C * 2 ^ n := by
          have hpow : C * 2 ^ (n + 1) = 2 * (C * 2 ^ n) := by
            rw [pow_succ]
            ring
          rw [hpow] at hz
          omega
        have hb := ih (z / 2) C hC hz'
        have hK : K (n + 1) z = K n (T z) := by
          rw [K_succ_first, if_neg (by omega), zero_add]
        have hT : T z = z / 2 := T_even hpar
        rw [Tn_succ_left, hK, hT]
        exact hb
      · have hza : z = 2 * (z / 2) + 1 := by
          have hdm := Nat.div_add_mod z 2
          omega
        have hDpos : 0 < C * 2 ^ n := by positivity
        have hTz : T z = 3 * (z / 2) + 2 := by
          calc
            T z = T (2 * (z / 2) + 1) := congrArg T hza
            _ = 3 * (z / 2) + 2 := T_two_mul_add_one _
        have hz' : T z < (3 * C) * 2 ^ n := by
          rw [hTz]
          have hpow : C * 2 ^ (n + 1) = 2 * (C * 2 ^ n) := by
            rw [pow_succ]
            ring
          have hR : (3 * C) * 2 ^ n = 3 * (C * 2 ^ n) := by ring
          rw [hR]
          rw [hpow] at hz
          omega
        have hb := ih (T z) (3 * C) (by positivity) hz'
        have hK : K (n + 1) z = 1 + K n (T z) := by
          rw [K_succ_first, if_pos hpar]
        rw [Tn_succ_left, hK]
        calc
          Tn n (T z) < (3 * C) * 3 ^ (K n (T z)) := hb
          _ = C * 3 ^ (1 + K n (T z)) := by
            rw [pow_add, pow_one]
            ring

lemma shift_iter (n x a : ℕ) :
    Tn n (x + 2 ^ n * a) = Tn n x + 3 ^ (K n x) * a ∧
    K n (x + 2 ^ n * a) = K n x := by
  induction n generalizing x a with
  | zero =>
      simp [Tn, K_zero]
  | succ n ih =>
      let m : ℕ := if x % 2 = 0 then a else 3 * a
      have hx' : x + 2 ^ (n + 1) * a = x + 2 * (2 ^ n * a) := by
        rw [pow_succ]
        ring
      have hTx' : T (x + 2 ^ (n + 1) * a) = T x + 2 ^ n * m := by
        rw [hx', T_add_two_mul]
        have hm : (if x % 2 = 0 then 2 ^ n * a else 3 * (2 ^ n * a)) = 2 ^ n * m := by
          by_cases h : x % 2 = 0
          · simp [h, m]
          · simp [h, m]
            ring
        exact congrArg (fun t => T x + t) hm
      have hIH := ih (T x) m
      have heven : (x + 2 ^ (n + 1) * a) % 2 = x % 2 := by
        have hp : 2 ^ (n + 1) * a = 2 * (2 ^ n * a) := by
          rw [pow_succ]
          ring
        rw [hp]
        omega
      have hKpart : K (n + 1) (x + 2 ^ (n + 1) * a) = K (n + 1) x := by
        rw [K_succ_first, K_succ_first, heven, hTx', hIH.2]
      constructor
      · rw [Tn_succ_left, hTx', hIH.1]
        have hcoef : 3 ^ (K n (T x)) * m = 3 ^ (K (n + 1) x) * a := by
          rw [K_succ_first]
          by_cases h : x % 2 = 0
          · have h1 : x % 2 ≠ 1 := by omega
            simp [h1, m]
          · have h1 : x % 2 = 1 := by omega
            simp [h1, m, pow_add, pow_one]
            ring
        rw [← Tn_succ_left n x, hcoef]
      · exact hKpart

lemma div_pow_eq (n x : ℕ) : Tn n x / 3 ^ (K n x) = x / 2 ^ n := by
  let q : ℕ := x / 2 ^ n
  let r : ℕ := x % 2 ^ n
  have hx : x = r + 2 ^ n * q := by
    have hdm := Nat.div_add_mod x (2 ^ n)
    dsimp [q, r]
    rw [add_comm]
    exact hdm.symm
  have hKx : K n x = K n r := by
    rw [hx]
    exact (shift_iter n r q).2
  have hTx : Tn n x = Tn n r + 3 ^ (K n r) * q := by
    rw [hx]
    exact (shift_iter n r q).1
  have hrlt : r < 2 ^ n := by
    dsimp [r]
    exact Nat.mod_lt x (by positivity)
  have hb := bound_aux n r 1 (by norm_num) (by simpa using hrlt)
  have hb' : Tn n r < 3 ^ (K n r) := by simpa using hb
  rw [hKx, hTx, Nat.add_mul_div_left (Tn n r) q (by positivity),
    Nat.div_eq_of_lt hb']
  simp [q]

lemma last_odd_mod (n x : ℕ) (hK : 0 < K n x) : Tn n x % 3 ≠ 0 := by
  induction n generalizing x with
  | zero =>
      simp [K] at hK
  | succ n ih =>
      have hlast := K_succ_last n x
      by_cases hodd : Tn n x % 2 = 1
      · have hz : Tn n x = 2 * (Tn n x / 2) + 1 := by
          have hdm := Nat.div_add_mod (Tn n x) 2
          omega
        have hT : T (Tn n x) = 3 * (Tn n x / 2) + 2 := by
          calc
            T (Tn n x) = T (2 * (Tn n x / 2) + 1) := congrArg T hz
            _ = 3 * (Tn n x / 2) + 2 := T_two_mul_add_one _
        rw [Tn_succ, hT]
        omega
      · have hz2 : Tn n x % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (Tn n x) with h | h
          · exact h
          · exact absurd h hodd
        have hKpos : 0 < K n x := by
          have hind : (if Tn n x % 2 = 1 then 1 else 0) = 0 := by simp [hodd]
          rw [hlast, hind] at hK
          omega
        have ihx := ih x hKpos
        have hT : T (Tn n x) = (Tn n x) / 2 := T_even hz2
        rw [Tn_succ, hT]
        intro hdiv
        have hz : Tn n x = 2 * ((Tn n x) / 2) := by
          have hdm := Nat.div_add_mod (Tn n x) 2
          omega
        rw [hz] at ihx
        omega

lemma le_two_T (u : ℕ) : u ≤ 2 * T u := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · have hu : u = 2 * (u / 2) := by
      have hdm := Nat.div_add_mod u 2
      omega
    rw [hu, T_two_mul]
  · have hu : u = 2 * (u / 2) + 1 := by
      have hdm := Nat.div_add_mod u 2
      omega
    have hT : T u = 3 * (u / 2) + 2 := by
      calc
        T u = T (2 * (u / 2) + 1) := congrArg T hu
        _ = 3 * (u / 2) + 2 := T_two_mul_add_one _
    rw [hT]
    omega

lemma T_pos {z : ℕ} (hz : 0 < z) : 0 < T z := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · have hz' : z = 2 * (z / 2) := by
      have hdm := Nat.div_add_mod z 2
      omega
    rw [T_even h]
    omega
  · have hz' : z = 2 * (z / 2) + 1 := by
      have hdm := Nat.div_add_mod z 2
      omega
    have hT : T z = 3 * (z / 2) + 2 := by
      calc
        T z = T (2 * (z / 2) + 1) := congrArg T hz'
        _ = 3 * (z / 2) + 2 := T_two_mul_add_one _
    rw [hT]
    omega

lemma Tn_pos (n x : ℕ) (hx : 0 < x) : 0 < Tn n x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      rw [Tn_succ]
      exact T_pos ih

lemma T_ne_self_pos {z : ℕ} (hz : 0 < z) : T z ≠ z := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · have hz' : z = 2 * (z / 2) := by
      have hdm := Nat.div_add_mod z 2
      omega
    rw [T_even h]
    omega
  · have hz' : z = 2 * (z / 2) + 1 := by
      have hdm := Nat.div_add_mod z 2
      omega
    have hT : T z = 3 * (z / 2) + 2 := by
      calc
        T z = T (2 * (z / 2) + 1) := congrArg T hz'
        _ = 3 * (z / 2) + 2 := T_two_mul_add_one _
    rw [hT]
    omega

lemma Tn_two_one : Tn 2 1 = 1 := by
  change T (T 1) = 1
  rw [show T 1 = 2 by simpa using T_two_mul_add_one 0]
  exact T_two_mul 1

lemma Tn_two_two : Tn 2 2 = 2 := by
  change T (T 2) = 2
  rw [T_two_mul 1]
  exact T_two_mul_add_one 0

lemma band_aux (n x : ℕ) (hx : x ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1))) :
    (K n x = 0 ∧ Tn n x = 1) ∨
      (0 < K n x ∧ 3 ^ (K n x) < Tn n x ∧ Tn n x < 2 * 3 ^ (K n x) ∧ Tn n x % 3 ≠ 0) := by
  have hxI := Finset.mem_Ico.mp hx
  have hlo : 2 ^ n ≤ x := hxI.1
  have hhi : x < 2 ^ (n + 1) := hxI.2
  have hxdiv : x / 2 ^ n = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hlo
    · have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]
        ring
      rw [h2] at hhi
      simpa using hhi
  have hq := div_pow_eq n x
  rw [hxdiv] at hq
  by_cases hK : K n x = 0
  · left
    refine ⟨hK, ?_⟩
    rw [hK] at hq
    simpa using hq
  · right
    have hKpos : 0 < K n x := by omega
    have hDpos : 0 < 3 ^ (K n x) := by positivity
    have hy_ge : 3 ^ (K n x) ≤ Tn n x := by
      have h1 : 1 ≤ Tn n x / 3 ^ (K n x) := by omega
      have h2 := (Nat.le_div_iff_mul_le hDpos).mp h1
      simpa using h2
    have hy_lt : Tn n x < 2 * 3 ^ (K n x) := by
      have h1 : Tn n x / 3 ^ (K n x) < 2 := by omega
      have h2 := (Nat.div_lt_iff_lt_mul hDpos).mp h1
      simpa using h2
    have hmod := last_odd_mod n x hKpos
    have hstrict : 3 ^ (K n x) < Tn n x := by
      have hpowmod : 3 ^ (K n x) % 3 = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK
        rw [hk, pow_succ]
        omega
      omega
    exact ⟨hKpos, hstrict, hy_lt, hmod⟩

end ColAux

open ColAux



theorem Conjectures.Collatz.ReturnTrivial : (by
  classical
  exact ((let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ¬ ∃ x k : ℕ, x > 2 ∧ k > 0 ∧ Tn k x = x) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; ∀ n r : ℕ, A n r = 0))) := by
  classical
  dsimp only
  intro H n r
  let P : ℕ → ℕ → Bool := fun r y => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a => Tn a y = y)).card)
  let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y))
  change ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => Y r (Tn n x) = true)).card = 0
  rw [Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro x hxI hY
  have hxI' := Finset.mem_Ico.mp hxI
  have hxpos : 0 < x := by
    have hlo : 2 ^ n ≤ x := hxI'.1
    have hpow : 0 < 2 ^ n := by positivity
    omega
  have hypos : 0 < Tn n x := Tn_pos n x hxpos
  have hY1 := hY
  change (P r (Tn 2 (Tn n x)) && !(P r (T (Tn n x)))) = true at hY1
  rw [Bool.and_eq_true] at hY1
  have hP2 : P r (Tn 2 (Tn n x)) = true := hY1.1
  have hP1false : P r (T (Tn n x)) = false := by
    have h2 := hY1.2
    cases hb : P r (T (Tn n x))
    · rfl
    · simp [hb] at h2
  have hP2prop : 0 < Tn 2 (Tn n x) ∧ 0 < ((Finset.Icc 1 r).filter (fun a => Tn a (Tn 2 (Tn n x)) = Tn 2 (Tn n x))).card := of_decide_eq_true hP2
  have hpos2 : 0 < T (T (Tn n x)) := hP2prop.1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hP2prop.2
  rw [Finset.mem_filter] at ha
  have haI := Finset.mem_Icc.mp ha.1
  have haeq : Tn a (Tn 2 (Tn n x)) = Tn 2 (Tn n x) := ha.2
  have hx0le2 : T (T (Tn n x)) ≤ 2 := by
    by_contra hgt
    exact H ⟨T (T (Tn n x)), a, by omega, by omega, haeq⟩
  have hr2 : 2 ≤ r := by
    by_contra hr
    have ha1 : a = 1 := by omega
    rw [ha1] at haeq
    exact T_ne_self_pos hpos2 haeq
  have hP_one : P r 1 = true := by
    change decide (0 < 1 ∧ 0 < ((Finset.Icc 1 r).filter (fun a => Tn a 1 = 1)).card) = true
    rw [decide_eq_true_eq]
    constructor
    · norm_num
    · apply Finset.card_pos.mpr
      refine ⟨2, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨by norm_num, hr2⟩, Tn_two_one⟩
  have hP_two : P r 2 = true := by
    change decide (0 < 2 ∧ 0 < ((Finset.Icc 1 r).filter (fun a => Tn a 2 = 2)).card) = true
    rw [decide_eq_true_eq]
    constructor
    · norm_num
    · apply Finset.card_pos.mpr
      refine ⟨2, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨by norm_num, hr2⟩, Tn_two_two⟩
  have hTy_ne1 : T (Tn n x) ≠ 1 := by
    intro h
    rw [h] at hP1false
    rw [hP_one] at hP1false
    contradiction
  have hTy_ne2 : T (Tn n x) ≠ 2 := by
    intro h
    rw [h] at hP1false
    rw [hP_two] at hP1false
    contradiction
  have hx0small : T (T (Tn n x)) = 1 ∨ T (T (Tn n x)) = 2 := by omega
  have hz4 : T (Tn n x) = 4 := by
    rcases hx0small with h01 | h02
    · rcases Nat.mod_two_eq_zero_or_one (T (Tn n x)) with hp | hp
      · have hz_eq : T (Tn n x) = 2 * ((T (Tn n x)) / 2) := by
          have hdm := Nat.div_add_mod (T (Tn n x)) 2
          omega
        have hTz : T (T (Tn n x)) = (T (Tn n x)) / 2 := T_even hp
        have hz2 : T (Tn n x) = 2 := by omega
        exact absurd hz2 hTy_ne2
      · have hz_eq : T (Tn n x) = 2 * ((T (Tn n x)) / 2) + 1 := by
          have hdm := Nat.div_add_mod (T (Tn n x)) 2
          omega
        have hTz : T (T (Tn n x)) = 3 * ((T (Tn n x)) / 2) + 2 := by
          calc
            T (T (Tn n x)) = T (2 * ((T (Tn n x)) / 2) + 1) := congrArg T hz_eq
            _ = 3 * ((T (Tn n x)) / 2) + 2 := T_two_mul_add_one _
        omega
    · rcases Nat.mod_two_eq_zero_or_one (T (Tn n x)) with hp | hp
      · have hz_eq : T (Tn n x) = 2 * ((T (Tn n x)) / 2) := by
          have hdm := Nat.div_add_mod (T (Tn n x)) 2
          omega
        have hTz : T (T (Tn n x)) = (T (Tn n x)) / 2 := T_even hp
        omega
      · have hz_eq : T (Tn n x) = 2 * ((T (Tn n x)) / 2) + 1 := by
          have hdm := Nat.div_add_mod (T (Tn n x)) 2
          omega
        have hTz : T (T (Tn n x)) = 3 * ((T (Tn n x)) / 2) + 2 := by
          calc
            T (T (Tn n x)) = T (2 * ((T (Tn n x)) / 2) + 1) := congrArg T hz_eq
            _ = 3 * ((T (Tn n x)) / 2) + 2 := T_two_mul_add_one _
        have hz1 : T (Tn n x) = 1 := by omega
        exact absurd hz1 hTy_ne1
  have hy8 : Tn n x = 8 := by
    rcases Nat.mod_two_eq_zero_or_one (Tn n x) with hp | hp
    · have hy_eq : Tn n x = 2 * ((Tn n x) / 2) := by
        have hdm := Nat.div_add_mod (Tn n x) 2
        omega
      have hTy : T (Tn n x) = (Tn n x) / 2 := T_even hp
      omega
    · have hy_eq : Tn n x = 2 * ((Tn n x) / 2) + 1 := by
        have hdm := Nat.div_add_mod (Tn n x) 2
        omega
      have hTy : T (Tn n x) = 3 * ((Tn n x) / 2) + 2 := by
        calc
          T (Tn n x) = T (2 * ((Tn n x) / 2) + 1) := congrArg T hy_eq
          _ = 3 * ((Tn n x) / 2) + 2 := T_two_mul_add_one _
      omega
  have hband := band_aux n x hxI
  rcases hband with ⟨hK0, hy1⟩ | ⟨hKpos, hstrict, hy_lt, hmod⟩
  · omega
  · have h3lt : 3 ^ (K n x) < 8 := by omega
    have h8lt : 8 < 2 * 3 ^ (K n x) := by omega
    rcases Nat.lt_or_ge (K n x) 2 with hlt | hge
    · have hK01 : K n x = 0 ∨ K n x = 1 := by omega
      rcases hK01 with h0 | h1
      · rw [h0] at h8lt
        norm_num at h8lt
      · rw [h1] at h8lt
        norm_num at h8lt
    · have h9 : 9 ≤ 3 ^ (K n x) := by
        simpa using pow_le_pow_right₀ (show 1 ≤ (3 : ℕ) by norm_num) hge
      omega
