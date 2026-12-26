import Mathlib
theorem Conjectures.Collatz.ScaleEnvelope : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); ∀ r : ℕ, (∀ x : ℕ, 2 < x → P r x = true → x ≤ H r) ∧ (0 < H r → 2 < H r ∧ P r (H r) = true) ∧ D r ≤ 2 * r)) := by
  classical
  intro T U P H D r
  have cap (x : ℕ) (h : P r x = true) : 0 < r ∧ x < 3^r := by
    obtain ⟨hx,ht⟩ := of_decide_eq_true h
    obtain ⟨p,hp⟩ := Finset.card_pos.mp ht
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hr⟩ := Finset.mem_Icc.mp ha
    have bound (n : ℕ) : ∃ m : ℕ, m % 2 = 1 ∧ m*x ≤ 2^n*U n x ∧
        2^n*U n x + 2^n ≤ m*x + 3^n := by
      induction n with
      | zero => exact ⟨1,rfl,by simp [U],by simp [U]⟩
      | succ n ih =>
        obtain ⟨m,hm,hl,hu⟩ := ih
        have eq : 2^(n+1)*U (n+1) x = 2^n*(2*T (U n x)) := by rw [pow_succ,mul_assoc]
        by_cases hb : U n x % 2 = 0
        · refine ⟨m,hm,?_⟩
          have step : 2*T (U n x) = U n x := by dsimp [T]; rw [if_pos hb]; omega
          rw [eq,step,pow_succ,pow_succ]
          exact ⟨hl,by linarith only [hu, Nat.zero_le (3^n), Nat.pow_le_pow_left (by decide : 2 ≤ 3) n]⟩
        · refine ⟨3*m,by omega,?_⟩
          have step : 2*T (U n x) = 3*U n x+1 := by dsimp [T]; rw [if_neg hb]; omega
          rw [eq,step,pow_succ,pow_succ]
          constructor <;> linarith only [hl,hu,Nat.zero_le (2^n)]
    obtain ⟨m,hm,hl,hu⟩ := bound p
    change U p x = x at he
    rw [he] at hl hu
    have le := Nat.le_of_mul_le_mul_right hl hx
    have ev := Nat.even_pow.mpr (show Even 2 ∧ p ≠ 0 from ⟨by decide, by omega⟩)
    rw [Nat.even_iff] at ev
    have low := Nat.mul_le_mul_right x (show m+1 ≤ 2^p by omega)
    rw [add_mul,one_mul] at low
    have pos : 0 < 2^p := by positivity
    exact ⟨by omega,lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hr)⟩
  have attained (h : 0 < H r) : 2 < H r ∧ P r (H r) = true := by
    let s := (Finset.Icc 3 (6^r)).filter (fun z => P r z = true)
    have hs : s.Nonempty := by
      by_contra e
      change 0 < s.sup (fun z => z) at h
      simp [Finset.not_nonempty_iff_eq_empty.mp e] at h
    obtain ⟨u,hu,e⟩ := Finset.exists_mem_eq_sup s hs (fun z => z)
    change H r = u at e
    rw [e]
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,(Finset.mem_filter.mp hu).2⟩
  refine ⟨?_,attained,?_⟩
  · intro x hx h
    have h6 := Nat.pow_le_pow_left (by decide : 3 ≤ 6) r
    exact Finset.le_sup (f := fun z => z) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx,le_trans (cap x h).2.le h6⟩,h⟩)
  · change Nat.log 3 (4*H r) ≤ 2*r
    by_cases h : 0 < H r
    · have ⟨hr,hu⟩ := cap _ (attained h).2
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by positivity)
      calc
        _ < 9*3^r := by omega
        _ = 3^(2+r) := (pow_add 3 2 r).symm
        _ ≤ 3^(2*r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    · simp [Nat.eq_zero_of_not_pos h]
private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)
private def colK (n x : ℕ) : ℕ := (colW n x).card
private lemma shift_aux :
    ∀ n x a : ℕ, colW n (x + 2 ^ n * a) = colW n x ∧ colTn n (x + 2 ^ n * a) = colTn n x + 3 ^ (colK n x) * a
  | 0, x, a => by
    have h0 : ∀ y, colW 0 y = ∅ := fun y => by simp [colW]
    simp [colK, colTn, h0]
  | n + 1, x, a => by
    have hpow : x + 2 ^ (n + 1) * a = x + 2 ^ n * (2 * a) := by ring
    obtain ⟨hW, hT⟩ := shift_aux n x (2 * a)
    rw [← hpow] at hW hT
    have hT' : colTn n (x + 2 ^ (n + 1) * a) = colTn n x + 2 * (3 ^ colK n x * a) := by rw [hT]; ring
    have hpar : colTn n (x + 2 ^ (n + 1) * a) % 2 = colTn n x % 2 := by rw [hT']; omega
    have hW1 : colW (n + 1) (x + 2 ^ (n + 1) * a) = colW (n + 1) x := by
      ext i
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n (x + 2 ^ (n + 1) * a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [← hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn n (x + 2 ^ (n + 1) * a)) = colT (colTn n x) + 3 ^ colK (n + 1) x * a
    have hnotmem : n ∉ colW n x := by simp [colW]
    have hWsucc : colW (n + 1) x = if colTn n x % 2 = 1 then insert n (colW n x) else colW n x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hK : colK (n + 1) x = colK n x := by unfold colK; rw [hWsucc, if_neg (by omega)]
      rw [hK, if_pos (by rw [hpar]; exact hev), if_pos hev, hT']; omega
    · have hK : colK (n + 1) x = colK n x + 1 := by
        unfold colK; rw [hWsucc, if_pos (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hK, if_neg (by rw [hpar]; exact hev), if_neg hev, hT', pow_succ]
      have hmul : 3 * (colTn n x + 2 * (3 ^ colK n x * a)) + 1 =
          (3 * colTn n x + 1) + 2 * (3 ^ colK n x * 3 * a) := by ring
      rw [hmul]; omega
private lemma rem_lt : ∀ n b : ℕ, b < 2 ^ n → colTn n b < 3 ^ (colK n b)
  | 0, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0
    have h0 : colW 0 0 = ∅ := by simp [colW]
    simp [colK, h0, colTn]
  | n + 1, b, hb => by
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hbn : b / 2 ^ n ≤ 1 := by
      have : b < 2 ^ n * 2 := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (show b < 2 ^ n * 2 by omega))
    have hrem : b % 2 ^ n < 2 ^ n := Nat.mod_lt b (Nat.pow_pos (by decide))
    have hsplit : b = b % 2 ^ n + 2 ^ n * (b / 2 ^ n) := by
      have := Nat.div_add_mod b (2 ^ n); omega
    obtain ⟨hW, hT⟩ := shift_aux n (b % 2 ^ n) (b / 2 ^ n)
    rw [← hsplit] at hW hT
    have hKeq : colK n b = colK n (b % 2 ^ n) := congrArg Finset.card hW
    have hlt0 : colTn n (b % 2 ^ n) < 3 ^ (colK n b) := by
      rw [hKeq]; exact rem_lt n (b % 2 ^ n) hrem
    have hlt2 : colTn n b < 2 * 3 ^ (colK n b) := by
      rw [hT, ← hKeq]
      have hmul : 3 ^ colK n b * (b / 2 ^ n) ≤ 3 ^ colK n b * 1 := Nat.mul_le_mul_left _ hbn
      omega
    have hnotmem : n ∉ colW n b := by simp [colW]
    have hWsucc : colW (n + 1) b = if colTn n b % 2 = 1 then insert n (colW n b) else colW n b := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change colT (colTn n b) < 3 ^ colK (n + 1) b
    unfold colT
    by_cases hev : colTn n b % 2 = 0
    · have hK : colK (n + 1) b = colK n b := by unfold colK; rw [hWsucc, if_neg (by omega)]
      rw [hK, if_pos hev]; omega
    · have hK : colK (n + 1) b = colK n b + 1 := by
        unfold colK; rw [hWsucc, if_pos (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hK, if_neg hev, pow_succ]; omega
private lemma quotient_eq (n x : ℕ) : colTn n x / 3 ^ (colK n x) = x / 2 ^ n := by
  have hrem : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.pow_pos (by decide))
  have hsplit : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := by
    have := Nat.div_add_mod x (2 ^ n); omega
  obtain ⟨hW, hT⟩ := shift_aux n (x % 2 ^ n) (x / 2 ^ n)
  rw [← hsplit] at hW hT
  have hKeq : colK n x = colK n (x % 2 ^ n) := congrArg Finset.card hW
  have hlt : colTn n (x % 2 ^ n) < 3 ^ colK n x := by
    rw [hKeq]; exact rem_lt n (x % 2 ^ n) hrem
  rw [hT, ← hKeq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, zero_add]
private lemma mod3_ne_zero (x : ℕ) : ∀ n : ℕ, 0 < colK n x → colTn n x % 3 ≠ 0
  | 0, hk => by
    have h0 : colW 0 x = ∅ := by simp [colW]
    simp [colK, h0] at hk
  | n + 1, hk => by
    have hnotmem : n ∉ colW n x := by simp [colW]
    have hWsucc : colW (n + 1) x = if colTn n x % 2 = 1 then insert n (colW n x) else colW n x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change colT (colTn n x) % 3 ≠ 0
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hK : colK (n + 1) x = colK n x := by unfold colK; rw [hWsucc, if_neg (by omega)]
      rw [if_pos hev]
      have ih := mod3_ne_zero x n (by omega)
      omega
    · rw [if_neg hev]
      omega
theorem Conjectures.Collatz.ReturnBand : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n x : ℕ, x ∈ I n → (K n x = 0 ∧ Tn n x = 1) ∨ (0 < K n x ∧ 3 ^ (K n x) < Tn n x ∧ Tn n x < 2 * 3 ^ (K n x) ∧ Tn n x % 3 ≠ 0))) := by
  dsimp only
  intro n x hx
  have hmem := Finset.mem_Ico.mp hx
  have h2pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have h2p1 : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
  have hdiv : x / 2 ^ n = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (show x < 2 ^ n * 2 by omega))
    · exact (Nat.le_div_iff_mul_le h2pos).mpr (by omega)
  have hq : colTn n x / 3 ^ colK n x = 1 := (quotient_eq n x).trans hdiv
  have h3pos : 0 < 3 ^ colK n x := Nat.pow_pos (by decide)
  have hlo : 3 ^ colK n x ≤ colTn n x := by
    have := (Nat.le_div_iff_mul_le h3pos).mp (by omega : 1 ≤ colTn n x / 3 ^ colK n x)
    omega
  have hhi : colTn n x < 2 * 3 ^ colK n x := by
    have hlt2 : colTn n x / 3 ^ colK n x < 2 := by omega
    have := Nat.lt_mul_of_div_lt hlt2 h3pos
    omega
  change (colK n x = 0 ∧ colTn n x = 1) ∨
    (0 < colK n x ∧ 3 ^ colK n x < colTn n x ∧ colTn n x < 2 * 3 ^ colK n x ∧ colTn n x % 3 ≠ 0)
  by_cases hk0 : colK n x = 0
  · left
    rw [hk0, pow_zero] at hlo hhi
    exact ⟨hk0, by omega⟩
  · right
    have hkpos : 0 < colK n x := by omega
    have hm3 : colTn n x % 3 ≠ 0 := mod3_ne_zero x n hkpos
    have h3dvd : 3 ∣ 3 ^ colK n x := dvd_pow_self 3 (by omega)
    have hne : colTn n x ≠ 3 ^ colK n x := by
      intro heq
      rw [heq] at hm3
      exact hm3 (Nat.mod_eq_zero_of_dvd h3dvd)
    exact ⟨hkpos, by omega, hhi, hm3⟩
private def rwT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def rwTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => rwT y) k
private def rwW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => rwTn i x % 2 = 1)
private lemma rwTn_succ_shift : ∀ j x : ℕ, rwTn (j + 1) x = rwTn j (rwT x)
  | 0, _ => rfl
  | j + 1, x => by
    change rwT (rwTn (j + 1) x) = rwT (rwTn j (rwT x))
    rw [rwTn_succ_shift j x]
private lemma parity_step (k u v : ℕ) (hpar : u % 2 = v % 2)
    (hmod : Nat.ModEq (2 ^ k) (rwT u) (rwT v)) : Nat.ModEq (2 ^ (k + 1)) u v := by
  have h2 : Nat.ModEq (2 ^ (k + 1)) (2 * rwT u) (2 * rwT v) := by
    have hm := hmod.mul_left' 2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hm
    exact hm
  unfold rwT at h2
  by_cases hu : u % 2 = 0
  · have hv : v % 2 = 0 := hpar.symm.trans hu
    rw [if_pos hu, if_pos hv] at h2
    have hu2 : 2 * (u / 2) = u := by omega
    have hv2 : 2 * (v / 2) = v := by omega
    rw [hu2, hv2] at h2
    exact h2
  · have hv : v % 2 ≠ 0 := by omega
    rw [if_neg hu, if_neg hv] at h2
    have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
    have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
    rw [hu2, hv2] at h2
    have h3 : Nat.ModEq (2 ^ (k + 1)) (3 * u) (3 * v) := Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (show Nat.Coprime 2 3 by decide).pow_left (k + 1)
    exact Nat.ModEq.cancel_left_of_coprime hcop h3
private lemma mod_of_code_eq : ∀ k u v : ℕ, rwW k u = rwW k v → Nat.ModEq (2 ^ k) u v
  | 0, u, v, _ => Nat.modEq_one
  | k + 1, u, v, hW => by
    have hpar : u % 2 = v % 2 := by
      have h0 : (0 ∈ rwW (k + 1) u) ↔ (0 ∈ rwW (k + 1) v) := by rw [hW]
      have hu0 : (0 ∈ rwW (k + 1) u) ↔ u % 2 = 1 := by
        unfold rwW; rw [Finset.mem_filter, Finset.mem_range]; simp [rwTn]
      have hv0 : (0 ∈ rwW (k + 1) v) ↔ v % 2 = 1 := by
        unfold rwW; rw [Finset.mem_filter, Finset.mem_range]; simp [rwTn]
      rw [hu0, hv0] at h0
      omega
    have hWt : rwW k (rwT u) = rwW k (rwT v) := by
      ext j
      simp only [rwW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hp⟩
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ rwW (k + 1) u := by
          simp only [rwW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [rwTn_succ_shift]; exact hp⟩
        rw [hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [rwTn_succ_shift] at hp'
        exact hp'
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ rwW (k + 1) v := by
          simp only [rwW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [rwTn_succ_shift]; exact hp⟩
        rw [← hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [rwTn_succ_shift] at hp'
        exact hp'
    exact parity_step k u v hpar (mod_of_code_eq k (rwT u) (rwT v) hWt)
private lemma return_word_inj (n : ℕ) :
    Set.InjOn (rwW n) (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Set ℕ) := by
  intro u hu v hv heq
  have hmod : Nat.ModEq (2 ^ n) u v := mod_of_code_eq n u v heq
  have hu' := Finset.mem_Ico.mp hu
  have hv' := Finset.mem_Ico.mp hv
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  change u % 2 ^ n = v % 2 ^ n at hmod
  have hu_eq : u = 2 ^ n + u % 2 ^ n := by
    have hdiv : u / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have := (Nat.div_add_mod u (2 ^ n)).symm
    rw [hdiv, mul_one] at this
    exact this
  have hv_eq : v = 2 ^ n + v % 2 ^ n := by
    have hdiv : v / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have := (Nat.div_add_mod v (2 ^ n)).symm
    rw [hdiv, mul_one] at this
    exact this
  omega
private lemma return_word_image (n : ℕ) :
    (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (rwW n) = (Finset.range n).powerset := by
  have hsub : (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (rwW n) ⊆ (Finset.range n).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard1 : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (rwW n)).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn (return_word_inj n), Nat.card_Ico, pow_succ]
    omega
  have hcard2 : (Finset.range n).powerset.card = 2 ^ n := by
    rw [Finset.card_powerset, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2])
theorem Conjectures.Collatz.ReturnWord : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); ∀ n : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range n → ∃! x : ℕ, x ∈ I n ∧ W n x = s)) := by
  classical
  dsimp only
  intro n s hs
  have hmem : s ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (rwW n) := by
    rw [return_word_image n]
    exact Finset.mem_powerset.mpr hs
  rcases Finset.mem_image.mp hmem with ⟨x, hxI, hxW⟩
  refine ⟨x, ⟨hxI, hxW⟩, ?_⟩
  rintro y ⟨hyI, hyW⟩
  exact return_word_inj n hyI hxI (hyW.trans hxW.symm)
open Finset
theorem Conjectures.Collatz.ReturnPeak : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); ∀ M p : ℕ, 2 < M → 0 < p → Tn p M = M → (∀ i : ℕ, i < p → Tn i M ≤ M) → let d := Nat.log 3 (4 * M); ∃ y : ℕ, 3 ^ d < y ∧ y < 2 * 3 ^ d ∧ y % 3 ≠ 0 ∧ ∀ r : ℕ, p ≤ r → Y r y = true)) := by
  intro T U P Y M p hM hp he bound d
  have add (i j x : ℕ) : U (i+j) x = U j (U i x) := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg T ih
  have reduce (i) : U (p+i) M = U i M := by rw [add,he]
  have maxM (i : ℕ) : U i M ≤ M := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h : i < p
      · exact bound i h
      · rw [← Nat.add_sub_of_le (le_of_not_gt h),reduce]
        exact ih _ (by omega)
  let z := U (p-1) M
  have ez : T z = M := by
    change U (p-1+1) M = M
    rwa [Nat.sub_add_cancel hp]
  have zM : 3*z + 1 = 2*M := by
    have := maxM (p-1)
    change z ≤ M at this
    dsimp [T] at ez
    split at ez <;> omega
  have nz (i : ℕ) : U i M % 3 ≠ 0 := by
    induction i with
    | zero => change M % 3 ≠ 0; omega
    | succ i ih =>
      change T (U i M) % 3 ≠ 0
      dsimp [T]; split <;> omega
  have low : 3^d ≤ 4*M := Nat.pow_log_le_self 3 (by omega)
  have high : 4*M < 3^d*3 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have ds : 0 < d := Nat.log_pos (by decide) (by omega)
  have md : 3^d % 3 = 0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero ds.ne'
    rw [ha,pow_succ,Nat.mul_mod_left]
  have pick : ∃ i, M < 2 * U i M ∧ 3^d < 4 * U i M ∧ 4 * U i M < 2*3^d := by
    by_cases h : 4*M < 2*3^d
    · refine ⟨0,?_⟩
      change M < 2*M ∧ 3^d < 4*M ∧ _
      have a : M % 3 ≠ 0 := nz 0
      exact ⟨by omega,by omega,h⟩
    · exact ⟨p-1,show M < 2*z ∧ 3^d < 4*z ∧ 4*z < 2*3^d by omega⟩
  obtain ⟨i,big,l,u⟩ := pick
  refine ⟨4*U i M,l,u,by have := nz i; omega,?_⟩
  intro r hr
  have dbl (w : ℕ) : T (2*w) = w := by dsimp [T]; split <;> omega
  have first : T (4*U i M) = 2*U i M := by rw [show 4*U i M = 2*(2*U i M) by omega,dbl]
  have pos : P r (U i M) = true := by
    simp only [P,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc]
    exact ⟨by omega,p,⟨hp,hr⟩,by rw [← add, Nat.add_comm,reduce]⟩
  have neg : P r (2 * U i M) = false := by
    by_contra! h
    have h' : P r (2*U i M) = true := by simpa using h
    simp only [P,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc] at h'
    obtain ⟨_,k,⟨hk,_⟩,e⟩ := h'
    have hq : U (1 + (k-1)) (2*U i M) = 2*U i M := by rwa [show 1+(k-1) = k by omega]
    rw [add] at hq
    change U (k-1) (T (2 * U i M)) = _ at hq
    rw [dbl,← add] at hq
    exact big.not_ge (hq ▸ maxM _)
  change (P r (T (T (4*U i M))) && !(P r (T (4*U i M)))) = true
  rw [first,dbl,pos,neg]
  rfl
namespace Esythium.ScaleProfilePrimitives
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2
def U (n x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ v => T v) n
lemma U_add (a b x : ℕ) : U (a+b) x = U b (U a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih
lemma T_double (v : ℕ) : T (2*v) = v := by simp [T]
lemma U_dbl (k v : ℕ) : U k (2^k*v) = v := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [show k+1=1+k by omega,U_add]
    change U k (T (2^(1+k)*v))=v
    simpa [pow_add, Nat.mul_assoc, T_double] using ih
def pre (L b v : ℕ) := 2^(L-b)*((2^b*v-1)/3)
def P (r y : ℕ) : Bool :=
  decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a => U a y=y)).card)
def Y (r y : ℕ) : Bool := P r (U 2 y) && !(P r (T y))
def I (n : ℕ) := Finset.Ico (2^n : ℕ) (2^(n+1))
def A (n r : ℕ) := ((I n).filter (fun x => Y r (U n x)=true)).card
lemma U_positive {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < U i x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    change 0 < T (U i x)
    unfold T; split <;> omega
end Esythium.ScaleProfilePrimitives
namespace Esythium.ScaleProfileResearch
open Esythium.ScaleProfilePrimitives
def good (b v : ℕ) : Prop := (2^b*v) % 9=4 ∨ (2^b*v) % 9=7
def digits (v : ℕ) : ℕ×ℕ :=
  match v % 9 with
  | 1 => (2,4) | 2 => (1,3) | 4 => (2,6)
  | 5 => (3,5) | 7 => (4,6) | _ => (1,5)
lemma digits_ok (v : ℕ) (hv : v % 3≠0) :
    1 ≤ (digits v).1 ∧ (digits v).1 ≤ 4 ∧ (digits v).1 < (digits v).2 ∧ (digits v).2 ≤ 6 ∧
    good (digits v).1 v ∧ good (digits v).2 v := by
  have hv9 : v % 9=1 ∨ v % 9=2 ∨ v % 9=4 ∨ v % 9=5 ∨ v % 9=7 ∨ v % 9=8 := by omega
  rcases hv9 with h|h|h|h|h|h <;> norm_num [digits,h,good] <;> omega
lemma six_period (a h v : ℕ) (hh : good a v) : good (6*h+a) v := by
  induction h with
  | zero => simpa using hh
  | succ h ih =>
    change (2^(6*(h+1)+a)*v) % 9=4 ∨ (2^(6*(h+1)+a)*v) % 9=7
    change (2^(6*h+a)*v) % 9=4 ∨ (2^(6*h+a)*v) % 9=7 at ih
    rw [show 6*(h+1)+a=(6*h+a)+6 by omega,pow_add]
    rw [show 2^(6*h+a)*2^6*v = 64*(2^(6*h+a)*v) by ring]
    omega
def expo (v t : ℕ) : ℕ := 6*(t/2)+(if t % 2=0 then (digits v).1 else (digits v).2)
lemma expo_ok {s t v : ℕ} (hs : 3 ≤ s) (ht : t ≤ s) (hv : v % 3≠0) :
    1 ≤ expo v t ∧ expo v t ≤ 4*s ∧ good (expo v t) v := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:= digits_ok v hv
  unfold expo; split
  · exact ⟨by omega,by omega,six_period _ _ _ h5⟩
  · exact ⟨by omega,by omega,six_period _ _ _ h6⟩
lemma expo_inj {v : ℕ} (hv : v % 3≠0) : Function.Injective (expo v) := by
  obtain ⟨h1,h2,h3,h4,_,_⟩:= digits_ok v hv
  intro a b he
  unfold expo at he
  split at he <;> split at he <;> omega
lemma pre_good {L b v : ℕ} (hL : 6 ≤ L) (hb : 1 ≤ b) (hbl : b ≤ L)
    (hmod : (2^b*v) % 9=4 ∨ (2^b*v) % 9=7) :
    1  ≤  pre L b v ∧ pre L b v % 3 ≠ 0 ∧ U L (pre L b v)=v ∧
    3 * pre L b v + 2^(L-b) = 2^L*v ∧
    3 * (pre L b v - 1)  ≥  2^L*(v-1) := by
  let z := 2^b*v
  let u := (z-1)/3
  have hu : 3*u+1=z := by dsimp [u,z]; omega
  have hup : 0 < u := by dsimp [u,z]; omega
  have hum : u % 3=1 ∨ u % 3=2 := by dsimp [u,z]; omega
  have hsplit : z=2*(2^(b-1)*v) := by
    dsimp [z]
    nth_rewrite 1 [show b=1+(b-1) by omega]
    simp [pow_add,Nat.mul_assoc]
  have hodd : u % 2=1 := by omega
  have hTu : T u=2^(b-1)*v := by unfold T; split <;> omega
  have hpow : 2^(L-b)*2^b=(2:ℕ)^L := by rw [←pow_add];congr 1;omega
  have hpar : pre L b v=2^(L-b)*u := rfl
  have hxpos : 0 < pre L b v := hpar ▸ Nat.mul_pos (by positivity) hup
  have hunit : pre L b v % 3 ≠0 := by
    rw [hpar,Nat.mul_mod]
    have hn : ¬3 ∣ (2:ℕ)^(L-b) := by
      exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    have hne : (2:ℕ)^(L-b) % 3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn
    have cases2 : (2:ℕ)^(L-b) % 3=1 ∨ (2:ℕ)^(L-b) % 3=2 := by omega
    rcases cases2 with hh|hh <;> rcases hum with hm|hm <;> rw [hh,hm] <;> decide
  have hiter : U L (pre L b v)=v := by
    rw [hpar,show L=(L-b)+b by omega,U_add]
    rw [show L-b+b-b=L-b by omega,U_dbl]
    rw [show b=1+(b-1) by omega,U_add]
    change U (b-1) (T u)=v
    rw [hTu,U_dbl]
  have hid : 3*pre L b v +2^(L-b)=2^L*v := by
    calc
      _ = 2^(L-b)*(3*u+1) := by rw [hpar];ring
      _ = 2^L*v := by rw [hu];dsimp [z];rw [←Nat.mul_assoc,hpow]
  have hlow : 3*(pre L b v-1) ≥ 2^L*(v-1) := by
    have hm : 2^(L-b)  ≤  (2:ℕ)^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hk : 3  ≤  (2:ℕ)^(L-1) := by
      exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (2:ℕ)^L=2*2^(L-1) := by
      nth_rewrite 1 [show L=1+(L-1) by omega];simp [pow_add]
    have hv : 0 < v := by
      cases v with
      | zero => simp at hmod
      | succ v => omega
    have hsub : 2^L*(v-1) + 2^L = 2^L*v := by
      rw [←Nat.mul_succ,show (v-1).succ=v by omega]
    omega
  exact ⟨hxpos,hunit,hiter,hid,hlow⟩
def branch (s v : ℕ) : Finset ℕ :=
  (Finset.range (s+1)).image (fun t => pre (4*s) (expo v t) v)
lemma branchFacts {v s : ℕ} (hs : 3 ≤ s) (hv : v % 3≠0) :
    (branch s v).card=s+1 ∧ ∀ x∈branch s v,
    1 ≤ x ∧ x % 3≠0 ∧ U (4*s) x=v ∧ 3*x ≤ 2^(4*s)*v ∧ 2^(4*s)*(v-1) ≤ 3*(x-1) := by
  have HH (t : ℕ) (ht : t < s+1) := by
    have ops := expo_ok hs (show t ≤ s by omega) hv
    exact pre_good (L:=4*s) (v:=v) (by omega) ops.1 ops.2.1 ops.2.2
  constructor
  · unfold branch; rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha':=Finset.mem_range.mp ha
      have hb':=Finset.mem_range.mp hb
      have e1:=(HH a ha').2.2.2.1
      have e2:=(HH b hb').2.2.2.1
      dsimp at hab
      have peq : (2:ℕ)^(4*s-expo v a) = 2^(4*s-expo v b) := by omega
      have eq' := Nat.pow_right_injective (by decide : 1 < 2) peq
      have aa := (expo_ok hs (show a ≤ s by omega) hv).2.1
      have bb := (expo_ok hs (show b ≤ s by omega) hv).2.1
      exact expo_inj hv (by omega)
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1,h2,h3,h4,h5⟩ := HH t (Finset.mem_range.mp ht)
    exact ⟨h1,h2,h3,(Nat.le_add_right _ _).trans h4.le,h5⟩
lemma profileForest {s y : ℕ} (hs : 3 ≤ s) (hy : y % 3≠0) (d : ℕ) :
    ∃ S : Finset ℕ, S.card=(s+1)^d ∧ ∀ x∈S,
      1 ≤ x ∧ x % 3≠0 ∧ U ((4*s)*d) x=y ∧
      3^d*x  ≤  2^((4*s)*d)*y ∧ 2^((4*s)*d)*(y-1)  ≤  3^d*(x-1) := by
  induction d with
  | zero =>
    refine ⟨{y},by simp,?_⟩
    intro x hx
    simpa [Finset.mem_singleton.mp hx,U,hy] using (show 1 ≤ y ∧ y % 3≠0 from ⟨by omega,hy⟩)
  | succ d ih =>
    obtain ⟨S,hcard,hS⟩:=ih
    let S' := S.biUnion (branch s)
    refine ⟨S',?_,?_⟩
    · dsimp [S']
      rw [Finset.card_biUnion]
      · calc
          _ = ∑ _v ∈ S, (s+1) := Finset.sum_congr rfl (fun v hv => (branchFacts hs (hS v hv).2.1).1)
          _ = (s+1)^(d+1) := by simp [hcard,pow_succ,Nat.mul_comm]
      · intro v hv w hw hne
        apply Finset.disjoint_left.mpr
        intro x hx h'x
        exact hne (((branchFacts hs (hS v hv).2.1).2 x hx).2.2.1.symm.trans
          (((branchFacts hs (hS w hw).2.1).2 x h'x).2.2.1))
    · intro x hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      obtain ⟨vp,vm,vo,vu,vl⟩:=hS v hv
      obtain ⟨xp,xm,xo,xu,xl⟩:=(branchFacts hs vm).2 x hx
      refine ⟨xp,xm,?_,?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_comm,U_add,xo,vo]
      · rw [pow_succ (3:ℕ) d,Nat.mul_succ (4*s) d,pow_add]
        calc
          _ = 3^d*(3*x) := by ring
          _  ≤  3^d*(2^(4*s)*v) := Nat.mul_le_mul_left _ xu
          _ = 2^(4*s)*(3^d*v) := by ring
          _  ≤  2^(4*s)*(2^(4*s*d)*y) := Nat.mul_le_mul_left _ vu
          _ = _ := by ring
      · rw [pow_succ (3:ℕ) d,Nat.mul_succ (4*s) d,pow_add]
        calc
          _ = 2^(4*s)*(2^(4*s*d)*(y-1)) := by ring
          _  ≤  2^(4*s)*(3^d*(v-1)) := Nat.mul_le_mul_left _ vl
          _ = 3^d*(2^(4*s)*(v-1)) := by ring
          _  ≤  3^d*(3*(x-1)) := Nat.mul_le_mul_left _ xl
          _ = _ := by ring
lemma profileCount {s d y n r : ℕ} (hs : 3 ≤ s) (hy : y % 3≠0)
    (hylo : 3^d < y) (hyhi : y < 2*3^d) (hn : 4*s*d ≤ n) (hY : Y r y=true) :
    (s+1)^d ≤ A n r := by
  obtain ⟨S,hcard,hS⟩:=profileForest hs hy d
  let L := 4*s*d
  let k := n-L
  have hs' : k+L=n := by dsimp [k,L];omega
  have hpad : 2^k*2^L=(2:ℕ)^n := by rw [←pow_add,hs']
  let Pad := fun x : ℕ => 2^k*x
  have hinj : Function.Injective Pad := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^k) h
  have sub : S.image Pad ⊆ (I n).filter (fun x => Y r (U n x)=true) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,ho,hu,hl⟩:=hS x hx
    have hlo : 2^L ≤ x-1 := by
      apply Nat.le_of_mul_le_mul_left (c:=3^d) _ (by positivity)
      calc
        _ = 2^L*3^d := by ring
        _  ≤  2^L*(y-1) := Nat.mul_le_mul_left _ (by omega)
        _  ≤  _ := hl
    have hhi : x < 2*2^L := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
      calc
        _  ≤  2^L*y := hu
        _ < 2^L*(2*3^d) := Nat.mul_lt_mul_of_pos_left hyhi (by positivity)
        _ = _ := by ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_⟩
    · simpa [Pad,hpad] using (Nat.mul_le_mul_left (2^k) (show 2^L ≤ x by omega))
    · calc Pad x < 2^k*(2*2^L) := Nat.mul_lt_mul_of_pos_left hhi (by positivity)
           _ = 2^(n+1) := by rw [pow_succ,←hpad];ring
    · dsimp [Pad]
      rw [←hs',U_add,U_dbl]
      rw [ho]
      exact hY
  calc
    (s+1)^d = S.card := hcard.symm
    _ = (S.image Pad).card := (Finset.card_image_of_injective S hinj).symm
    _  ≤  _ := Finset.card_le_card sub
theorem lower_from_endpoint {n r d y : ℕ} (hd : 0 < d) (hn : 12*d ≤ n)
    (hylo : 3^d < y) (hyhi : y < 2*3^d) (hy : y % 3≠0) (hY : Y r y=true) :
    n^d  ≤  A n r*(4*d)^d := by
  let s := n/(4*d)
  have hL : 0 < 4*d := by omega
  have hs : 3 ≤ s := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have hh : s*(4*d)  ≤  n := Nat.div_mul_le_self n (4*d)
  have cap : 4*s*d  ≤  n := by nlinarith only [hh]
  have hh' := profileCount hs hy hylo hyhi cap hY
  have next : n < (s+1)*(4*d) := by simpa [s,Nat.mul_comm] using Nat.lt_mul_div_succ n hL
  calc
    _  ≤  ((s+1)*(4*d))^d := Nat.pow_le_pow_left next.le _
    _ = (s+1)^d*(4*d)^d := mul_pow .. 
    _  ≤  _ := Nat.mul_le_mul_right _ hh'
end Esythium.ScaleProfileResearch
namespace Esythium.ScaleProfileResearch
open Esythium.ScaleProfilePrimitives
open Finset
def words (n x : ℕ) : Finset ℕ := (range n).filter (fun i => U i x % 2 = 1)
def H (r : ℕ) : ℕ := ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
def D (r : ℕ) : ℕ := Nat.log 3 (4 * H r)
def starts (n r : ℕ) := (I n).filter (fun x => Y r (U n x) = true)
lemma env (r : ℕ) : (∀ x : ℕ, 2 < x → P r x = true → x  ≤  H r) ∧
    (0 < H r → 2 < H r ∧ P r (H r) = true) ∧ D r  ≤  2 * r :=
  Conjectures.Collatz.ScaleEnvelope r
lemma pb {r y : ℕ} : P r y = true ↔ 0 < y ∧ ∃ p, 1  ≤  p ∧ p  ≤  r ∧ U p y = y := by
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hy,hh⟩; rcases Finset.card_pos.mp hh with ⟨p,hp⟩
    rcases mem_filter.mp hp with ⟨h0,h1⟩
    exact ⟨hy,p,(mem_Icc.mp h0).1,(mem_Icc.mp h0).2,h1⟩
  · rintro ⟨hy,p,hp,hr,he⟩; exact ⟨hy,Finset.card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hr⟩,he⟩⟩⟩
lemma y_info {r y : ℕ} (hy : Y r y = true) : P r (U 2 y) = true ∧ P r (T y) = false := by
  simpa [Y] using hy
lemma one_or_two {r : ℕ} (hr : 2  ≤  r) : P r 1 = true ∧ P r 2 = true := by
  constructor <;> apply pb.mpr
  · exact ⟨by decide,2,by decide,hr,by decide⟩
  · exact ⟨by decide,2,by decide,hr,by decide⟩
lemma first_nontrivial_or_eight {r y : ℕ} (hy : Y r y = true) :
    2 < U 2 y ∨ y = 8 := by
  by_cases zz : 2 < U 2 y
  · exact Or.inl zz
  right
  obtain ⟨hc,hf⟩ := y_info hy
  obtain ⟨hp,p,hp1,hpr,he⟩ := pb.mp hc
  have hr : 2  ≤  r := by
    by_contra! hh
    have hp' : p=1 := by omega
    rw [hp'] at he
    change T (U 2 y) = U 2 y at he
    generalize h : U 2 y = z at he hp
    unfold T at he; split at he <;> omega
  have t : T y ≠ 1 ∧ T y ≠ 2 := by
    constructor
    · intro hh; rw [hh,(one_or_two hr).1] at hf; contradiction
    · intro hh; rw [hh,(one_or_two hr).2] at hf; contradiction
  have small : T (T y)  ≤  2 := by change ¬ 2 < T (T y) at zz; omega
  have pos : 0 < T (T y) := hp
  have four : T y = 4 := by
    generalize h : T y = z at t small pos ⊢
    unfold T at small pos
    by_cases hz : z % 2=0 <;> simp [hz] at small pos <;> omega
  unfold T at four; split at four <;> omega
lemma wordBand {n x : ℕ} (hx : x ∈ I n) :
    ((words n x).card = 0 ∧ U n x = 1) ∨
    (0 < (words n x).card ∧ 3^(words n x).card < U n x ∧
      U n x < 2*3^(words n x).card ∧ U n x % 3 ≠ 0) := Conjectures.Collatz.ReturnBand n x hx
lemma not_eight {n x : ℕ} (hx : x ∈ I n) : U n x ≠ 8 := by
  intro eq
  rcases wordBand hx with ⟨_,hh⟩ | ⟨hk,hl,hu,_⟩
  · omega
  · rw [eq] at hl hu
    by_cases h : 2  ≤  (words n x).card
    · have h9 := Nat.pow_le_pow_right (by decide : 0 < 3) h
      norm_num at h9; omega
    · have he : (words n x).card = 1 := by omega
      rw [he] at hu; norm_num at hu
lemma wordLimits {n r x : ℕ} (hx : x ∈ starts n r) :
    0 < (words n x).card ∧ (words n x).card  ≤  D r := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have hbig : 2 < U 2 (U n x) := (first_nontrivial_or_eight hy).resolve_right (not_eight hx)
  obtain ⟨hper,_⟩ := y_info hy
  have zcap : U 2 (U n x)  ≤  H r := (env r).1 _ hbig hper
  have step (y : ℕ) : y  ≤  2*T y := by unfold T; split <;> omega
  have cap : U n x  ≤  4*H r := by
    have a:=step (U n x); have b:=step (T (U n x))
    change T (T (U n x))  ≤  H r at zcap
    omega
  rcases wordBand hx with ⟨_,h1⟩ | ⟨hk,hl,hu,_⟩
  · rw [h1] at hbig
    exact False.elim ((by decide : ¬2 < U 2 1) hbig)
  · exact ⟨hk,Nat.le_log_of_pow_le (by decide) (hl.le.trans cap)⟩
lemma no_count {n r : ℕ} (h : D r = 0) : A n r = 0 := by
  change (starts n r).card = 0
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr (by intro x hx; obtain ⟨hp,hh⟩:=wordLimits hx; omega)
lemma highTarget {r : ℕ} (hd : 0 < D r) : ∃ y, 3^(D r) < y ∧ y < 2*3^(D r) ∧ y % 3≠0 ∧ Y r y=true := by
  have posH : 0 < H r := by
    by_contra! hh
    have z : H r=0 := by omega
    simp [D,z] at hd
  obtain ⟨hh,hp⟩ := (env r).2.1 posH
  obtain ⟨hp0,p,hp1,hpr,hback⟩ := pb.mp hp
  have bound (i : ℕ) (_ : i < p) : U i (H r)  ≤  H r := by
    by_cases lo : U i (H r)  ≤  2
    · omega
    apply (env r).1 _ (by omega) (pb.mpr ⟨U_positive hp0 _,p,hp1,hpr,?_⟩)
    calc U p (U i (H r)) = U (i+p) (H r) := (U_add i p _).symm
         _ = U (p+i) (H r) := by rw [Nat.add_comm]
         _ = U i (H r) := by rw [U_add,hback]
  obtain ⟨y,hy0,hy1,hy2,hy3⟩ := Conjectures.Collatz.ReturnPeak (H r) p hh hp1 hback bound
  exact ⟨y,hy0,hy1,hy2,hy3 r hpr⟩
end Esythium.ScaleProfileResearch
namespace Esythium.ScaleProfileResearch
open Esythium.ScaleProfilePrimitives Finset
lemma count_le_dyadic (n r : ℕ) : A n r  ≤  2^n := by
  calc A n r  ≤  (I n).card := card_le_card (filter_subset _ _)
       _ = _ := by simp [I,pow_succ]; omega
lemma weightedCount {n r : ℕ} {t : ℝ} (ht : 0  ≤  t) (hu : t  ≤  1) :
    t^(D r) * (A n r:ℝ)  ≤  (1+t)^n := by
  classical
  let S := starts n r
  have inside (x : ℕ) : words n x ⊆ range n := filter_subset _ _
  have inj : Set.InjOn (words n) S := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    obtain ⟨v,hv,uniq⟩ := Conjectures.Collatz.ReturnWord n (words n a) (inside a)
    exact (uniq a ⟨ha',rfl⟩).trans (uniq b ⟨hb',hab.symm⟩).symm
  calc
    _ = ∑ _x ∈ S,t^(D r) := by simp [S,starts,A,nsmul_eq_mul,mul_comm]
    _  ≤  ∑ x ∈ S,t^(words n x).card := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_of_le_one ht hu (wordLimits hx).2
    _ = ∑ v ∈ S.image (words n),t^v.card :=
      (sum_image (f:=fun v : Finset ℕ => t^v.card) inj).symm
    _  ≤  ∑ v ∈ (range n).powerset,t^v.card := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg ht _)
      intro v hv
      rcases mem_image.mp hv with ⟨x,_,rfl⟩
      exact mem_powerset.mpr (inside x)
    _ = _ := by simpa using (prod_one_add (f:=fun _ : ℕ => t) (range n)).symm
lemma exp_bound {n d : ℕ} {t : ℝ} (ht : 0  ≤  t) (htd : (n:ℝ)*t=d) :
    (1+t)^n  ≤  (4:ℝ)^d := by
  calc
    _  ≤  (Real.exp t)^n := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp t]
    _ = Real.exp ((n:ℝ)*t) := by rw [Real.exp_nat_mul]
    _ = Real.exp ((d:ℝ)*1) := by rw [htd,mul_one]
    _ = (Real.exp 1)^d := Real.exp_nat_mul 1 d
    _  ≤  _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      linarith [Real.exp_one_lt_three]
theorem upperFull {n r : ℕ} (hd : 0 < D r) (h2 : D r  ≤  2*n) :
    A n r * (D r)^(D r)  ≤  (4*n)^(D r) := by
  let d:=D r
  change A n r * d^d  ≤  (4*n)^d
  by_cases dn : d  ≤  n
  · have nd : 0 < n := Nat.lt_of_lt_of_le hd dn
    have ndR : (0:ℝ) < n := by exact_mod_cast nd
    let t : ℝ := d/n
    have h0 : 0  ≤  t := by dsimp [t];positivity
    have h1 : t  ≤  1 := (div_le_one ndR).2 (by exact_mod_cast dn)
    have hdn : (n:ℝ)*t=d := by dsimp [t];field_simp
    have bound : t^d*(A n r:ℝ)  ≤  (4:ℝ)^d :=
      (weightedCount (n:=n) (r:=r) h0 h1).trans (exp_bound h0 hdn)
    have power : (n:ℝ)^d*t^d=(d:ℝ)^d := by rw [←mul_pow,hdn]
    have ar : (A n r:ℝ)*(d:ℝ)^d  ≤  ((4:ℝ)*n)^d := by
      calc
        _ = (t^d*(A n r:ℝ))*(n:ℝ)^d := by rw [←power];ring
        _  ≤  (4:ℝ)^d*(n:ℝ)^d := mul_le_mul_of_nonneg_right bound (pow_nonneg ndR.le _)
        _ = _ := (mul_pow ..).symm
    exact_mod_cast ar
  · calc
      A n r * d^d  ≤  (2:ℕ)^d*d^d :=
        Nat.mul_le_mul_right _ ((count_le_dyadic n r).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = (2*d)^d := (mul_pow ..).symm
      _  ≤  _ := Nat.pow_le_pow_left (by dsimp [d];omega) _
end Esythium.ScaleProfileResearch
theorem Conjectures.Collatz.ScaleProfile : by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); ∀ n r : ℕ, let d := D r; (d = 0 → A n r = 0) ∧ (0 < d → d ≤ 2 * n → A n r * d ^ d ≤ (4 * n) ^ d) ∧ (0 < d → 12 * d ≤ n → n ^ d ≤ A n r * (4 * d) ^ d)) := by
  intro T₀ U₀ P₀ Y₀ I₀ A₀ H₀ D₀ n r d
  exact ⟨Esythium.ScaleProfileResearch.no_count,
    fun hd hh => Esythium.ScaleProfileResearch.upperFull hd hh,
    fun hd hn => by
      obtain ⟨y,hy1,hy2,hunit,hY⟩:=Esythium.ScaleProfileResearch.highTarget (r:=r) hd
      exact Esythium.ScaleProfileResearch.lower_from_endpoint hd hn hy1 hy2 hunit hY⟩
namespace LingzeCensus
def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def U (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def I (n : ℕ) := Finset.Ico (2^n) (2^(n+1))
def W (n x : ℕ) := (Finset.range n).filter fun i => U i x % 2 = 1
def K (n x : ℕ) := (W n x).card
lemma turn (l : ℕ) :
    ∃ c : ℤ, (2:ℤ)^(2*3^l) = 1 + 3^(l+1)*(1+3*c) := by
  induction l with
  | zero => exact ⟨0, by norm_num⟩
  | succ l ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c + 3^l*(1+3*c)^2 + (3^l)^2*(1+3*c)^3, ?_⟩
    rw [show 2*3^(l+1) = 2*3^l*3 from by ring, pow_mul, h, pow_succ (3:ℤ) (l+1),
      pow_succ (3:ℤ) l]
    ring
lemma unitturn (u : ℤ) (hu : u % 3 ≠ 0) (l : ℕ) :
    ∃ i : ℕ, i < 2*3^l ∧ (2:ℤ)^i ≡ u [ZMOD 3^(l+1)] := by
  induction l with
  | zero =>
    by_cases hv : u % 3 = 1
    · refine ⟨0, by decide, ?_⟩
      change (2:ℤ)^0 % (3^1) = u % (3^1)
      norm_num [hv]
    · refine ⟨1, by decide, ?_⟩
      change (2:ℤ)^1 % (3^1) = u % (3^1)
      norm_num
      omega
  | succ l ih =>
    obtain ⟨i, hi, e⟩ := ih
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp e
    obtain ⟨c,hc⟩ := turn l
    let a := 1+3*c
    let M := (3:ℤ)^(l+1)
    let v := (2:ℤ)^i
    change u - v = M * d at hd
    change (2:ℤ)^(2*3^l) = 1 + M * a at hc
    have hv : v % 3 ≠ 0 := by
      have dv : 3 ∣ u - v := ⟨3^l*d, by rw [hd]; unfold M;ring⟩
      omega
    have cases' : 3 ∣ d ∨ 3 ∣ d-v ∨ 3 ∣ d-2*v := by
      have dd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      have vv : v % 3 = 1 ∨ v % 3 = 2 := by omega
      simp only [Int.dvd_iff_emod_eq_zero]
      rw [Int.sub_emod d v 3, Int.sub_emod d (2*v) 3, Int.mul_emod 2 v 3]
      rcases dd with h|h|h <;> rcases vv with g|g <;> norm_num [h,g]
    rw [pow_succ (3:ℕ) l, ← mul_assoc, pow_succ (3:ℤ) (l+1)]
    rcases cases' with h | h | h
    · obtain ⟨w,hw⟩ := h
      exact ⟨i,by omega,Int.modEq_iff_dvd.mpr ⟨w, by rw [show (2:ℤ)^i = v from rfl,hd,hw];ring⟩⟩
    · obtain ⟨w,hw⟩ := h
      refine ⟨i + 2*3^l,by omega,Int.modEq_iff_dvd.mpr ⟨w - v*c,?_⟩⟩
      rw [pow_add,hc]
      change u - v * (1+M*a) = M*3*_
      unfold a
      linear_combination hd + M * hw
    · obtain ⟨w,hw⟩ := h
      refine ⟨i + 2*3^l*2,by omega,Int.modEq_iff_dvd.mpr
        ⟨w - 2*v*c - v*3^l*a^2,?_⟩⟩
      rw [pow_add, pow_mul (2:ℤ) (2*3^l) 2,hc]
      change u - v * (1+M*a)^2 = M*3*_
      unfold a
      have hM : M = 3^l*3 := pow_succ _ _
      rw [hM] at hd ⊢
      linear_combination hd + 3^l*3 * hw
@[simp] lemma uz (x : ℕ) : U 0 x = x := rfl
lemma us (i x : ℕ) : U (i+1) x = T (U i x) := rfl
lemma join (i j x : ℕ) : U (i+j) x = U j (U i x) := by
  induction j with
  | zero => rfl
  | succ j h => rw [← Nat.add_assoc,us,us j,h]
lemma ws (i x : ℕ) : W (i+1) x =
    if U i x % 2 = 1 then insert i (W i x) else W i x := by
  unfold W
  rw [Finset.range_add_one,Finset.filter_insert]
lemma ks (i x : ℕ) : K (i+1) x = if U i x % 2 = 1 then K i x + 1 else K i x := by
  have h : i ∉ W i x := by simp [W]
  unfold K
  rw [ws]
  split <;> simp only [Finset.card_insert_of_notMem h]
lemma tp (x z : ℕ) : T (x+2*z) = T x + (if x % 2=1 then 3*z else z) := by
  unfold T
  split_ifs <;> omega
lemma shift (i x q : ℕ) : U i (x + 2^i*q) = U i x + 3^(K i x)*q := by
  induction i generalizing q with
  | zero => simp [K,W]
  | succ i ih =>
    rw [us,us i x,ks,pow_succ 2, mul_assoc,ih,mul_left_comm (3^K i x) 2 q,tp]
    split <;> ring
lemma block (i x v : ℕ) :
    (2^i*v ≤ x → 3^K i x*v ≤ U i x) ∧ (x < 2^i*v → U i x < 3^K i x*v) := by
  induction i generalizing v with
  | zero => simp [K,W]
  | succ i ih =>
    rw [us,ks,pow_succ 2,mul_assoc]
    obtain ⟨lo,hi⟩ := ih (2*v)
    rw [show 3^K i x * (2*v) = 2 * (3^K i x * v) by ring] at lo hi
    by_cases parity : U i x % 2 = 1
    · rw [ite_eq_left parity, pow_succ 3, show 3^K i x * 3 * v = 3 * (3^K i x * v) by ring]
      unfold T
      rw [ite_eq_right (by omega)]
      constructor <;> intro h
      · specialize lo h; omega
      · specialize hi h; omega
    · rw [ite_eq_right parity]
      unfold T
      rw [ite_eq_left (by omega)]
      constructor <;> intro h
      · specialize lo h; omega
      · specialize hi h; omega
lemma zeros (j a : ℕ) : U j (2^j * a) = a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' 2 j,mul_assoc, Nat.add_comm j 1,join]
    change U j (T (2*(2^j*a))) = a
    have aux (n : ℕ) : T (2*n) = n := by unfold T; simp
    rw [aux,ih]
lemma oneOdd (i j s a : ℕ) (e : 3*s + 2^i = 2^(i+1+j)*a) :
    U (i+1+j) s = a := by
  induction i generalizing s with
  | zero =>
    rw [pow_zero,zero_add,pow_add,pow_one,mul_assoc] at e
    have ts : T s = 2^j*a := by unfold T; split <;> omega
    rw [zero_add,join,us,uz,ts,zeros]
  | succ i ih =>
    rw [show i+1+1+j = 1+(i+1+j) by omega,pow_add 2 1 (i+1+j),pow_one,mul_assoc,pow_succ' 2 i] at e
    have se : s % 2 = 0 := by omega
    rw [show i+1+1+j=1+(i+1+j) by omega, join,us,uz]
    apply ih
    unfold T
    rw [ite_eq_left se]
    omega
lemma locate (n x l : ℕ) (h : l < K n x) :
    ∃ i < n, K i x = l ∧ U i x % 2 = 1 := by
  induction n with
  | zero => simp [K,W] at h
  | succ n ih =>
    by_cases early : l < K n x
    · obtain ⟨i,h1,h2,h3⟩ := ih early
      exact ⟨i, by omega, h2, h3⟩
    rw [ks] at h
    split at h
    · exact ⟨n, by omega,by omega,by assumption⟩
    · omega
lemma invert (x y i : ℕ) (e : U i x = U i y)
    (same : ∀ j < i, U j x % 2 = 1 ↔ U j y % 2 = 1) : x=y := by
  induction i with
  | zero => exact e
  | succ i ih =>
    apply ih _ (fun j h => same j (by omega))
    have := same i (by omega)
    rw [us,us] at e
    unfold T at e
    split_ifs at e <;> omega
lemma reconnect (x y i j : ℕ) (hi : U i x % 2 = 1) (hj : U j y % 2 = 1)
    (e : W (i+1) x = W (j+1) y) (f : i=j → U (i+1) x = U (j+1) y) : x=y := by
  have mi : i ∈ W (i+1) x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩
  have mj : j ∈ W (j+1) y := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj⟩
  rw [e] at mi
  rw [← e] at mj
  have a := Finset.mem_range.mp (Finset.mem_filter.mp mi).1
  have b := Finset.mem_range.mp (Finset.mem_filter.mp mj).1
  have ij : i=j := by omega
  subst j
  apply invert _ _ _ (f rfl)
  intro k hk
  have z : k ∈ W (i+1) x ↔ k ∈ W (i+1) y := by rw [e]
  simpa only [W,Finset.mem_filter,Finset.mem_range,hk,true_and] using z
lemma sizes (n x i l : ℕ) (hin : x ∈ I n) (hin' : i < n)
    (hl : K i x = l) (hi : U i x % 2 = 1) :
    ¬ 3 ∣ U (i+1) x ∧
    3^(l+1)*2^(n-(i+1)) < U (i+1) x ∧
    U (i+1) x < 3^(l+1)*2^(n-(i+1)+1) := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hin
  have hu : ¬ 3 ∣ U (i+1) x := by
    rw [us]
    unfold T
    rw [ite_eq_right (by omega)]
    omega
  have ke : K (i+1) x = l+1 := by rw [ks,hl,ite_eq_left hi]
  have lo := (block (i+1) x (2^(n-(i+1)))).1 (by rw [← pow_add,show i+1+(n-(i+1))=n by omega]; exact h1)
  have up := (block (i+1) x (2^(n-(i+1)+1))).2
    (by rw [← pow_add,show i+1+(n-(i+1)+1)=n+1 by omega]; exact h2)
  rw [ke] at up lo
  refine ⟨hu,lt_of_le_of_ne lo ?_,up⟩
  intro e
  apply hu
  rw [← e,pow_succ' 3,mul_assoc]
  exact dvd_mul_right _ _
lemma adjust (l c a k t : ℕ) (hk : k = 2*3^l) (hc : c < 3^l) (ha : ¬ 3 ∣ a)
    (pos : 0 < a) :
    ∃ i q : ℕ, i < k ∧ 3*(c+3^l*q) + 2^i = 2^(k+t)*a := by
  let D := 2^(k+t)*a
  have hd : ¬ 3 ∣ D := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with u|u
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow u)
    · exact ha u
  have hv : ((D:ℤ)-3*c) % 3 ≠ 0 := by omega
  obtain ⟨i,hi,hw⟩ := unitturn _ hv l
  rw [← hk] at hi
  have hm : 2^i+3*c ≡ D [MOD 3^(l+1)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    simpa using hw.add_right (3*(c:ℤ))
  have ule : 2^i ≤ D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ k+t by omega)).trans
      (Nat.le_mul_of_pos_right _ pos)
  have m : 3*c ≡ D - 2^i [MOD 3^(l+1)] := by
    simpa using (Nat.ModEq.sub_right (Nat.le_add_right (2^i) (3*c)) ule hm)
  have he : (D-2^i) % 3^(l+1) = 3*c := by
    exact (show (D-2^i) % 3^(l+1) = (3*c) % 3^(l+1) from m.symm).trans
      (Nat.mod_eq_of_lt (by rw [pow_succ' 3];omega))
  let q := (D-2^i) / 3^(l+1)
  have hg : 3*c + (3*3^l)*q = D-2^i := by
    unfold q
    conv_lhs => lhs; rw [← he]
    rw [← pow_succ' 3, Nat.mod_add_div]
  refine ⟨i,q,hi,?_⟩
  change _ = D
  rw [mul_add,← mul_assoc,hg,Nat.sub_add_cancel ule]
lemma gapBound (l c a k t n i q : ℕ) (ht : t ≤ n) (hi : i < k)
    (e : 3*(c + 3^l*q) + 2^i = 2^(k+t)*a)
    (hc : c < 3^l)
    (lo : 3^(l+1)*2^(n-t) < a)
    (up : a < 3^(l+1)*2^(n-t+1)) :
    2^(n+k) ≤ q ∧ q < 2^(n+k+1) := by
  have eq : 3*c + 3^(l+1)*q + 2^i = 2^(k+t)*a := by
    rw [pow_succ' 3, mul_assoc,← mul_add,e]
  have lower := Nat.mul_le_mul_left (2^(k+t)) (Nat.succ_le_of_lt lo)
  have upper := Nat.mul_lt_mul_of_pos_left up (by positivity : 0 < 2^(k+t))
  rw [Nat.mul_succ, mul_left_comm,← pow_add,show k+t+(n-t)=n+k by omega] at lower
  rw [mul_left_comm,← pow_add,show k+t+(n-t+1)=n+k+1 by omega] at upper
  have ep := Nat.pow_lt_pow_right (by decide : 1 < 2) (show i < k+t by omega)
  constructor
  · by_contra! h
    have h' := Nat.mul_le_mul_left (3^(l+1)) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    have mc : 3*c < 3^(l+1) := by rw [pow_succ' 3]; omega
    omega
  · by_contra! h
    have h' := Nat.mul_le_mul_left (3^(l+1)) h
    rw [← eq] at upper
    exact (not_lt_of_ge (h'.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))) upper
lemma splice (n h b x i l k : ℕ) (hb : b < 2^h) (hx : x ∈ I n)
    (hi : i < n) (hl : K i x = l) (ho : U i x % 2 = 1)
    (he : K h b = l) (hk : k = 2 * 3^l) :
    ∃ z ∈ I (n+h+k), z % (2^h) = b ∧ U (h+(k+(i+1))) z = U (i+1) x := by
  let c := U h b
  have hc : c < 3^l := by
    have tmp := (block h b 1).2 (by simpa using hb)
    simpa only [c,he,mul_one] using tmp
  obtain ⟨hu,lo,up⟩ := sizes n x i l hx hi hl ho
  obtain ⟨j,q,hj,e⟩ := adjust l c (U (i+1) x) k (i+1) hk hc hu (by omega)
  obtain ⟨ql,qu⟩ := gapBound l c _ k (i+1) n j q hi hj e hc lo up
  refine ⟨b+2^h*q,Finset.mem_Ico.mpr ⟨?_,?_⟩,?_,?_⟩
  · rw [show n+h+k=h+(n+k) by omega,pow_add]
    exact (Nat.mul_le_mul_left _ ql).trans (Nat.le_add_left _ _)
  · rw [show n+h+k+1=h+(n+k+1) by omega,pow_add]
    calc
      _ < 2^h*(q+1) := by rw [Nat.mul_succ];omega
      _ ≤ _ := Nat.mul_le_mul_left _ qu
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [join,shift,he]
    let r := k+(i+1)-(j+1)
    have sp : k+(i+1) = j+1+r := by unfold r; omega
    rw [sp] at e ⊢
    exact oneOdd j r _ _ e
lemma transfer (n h b : ℕ) (hb : b < 2^h) (w : ℕ → ℕ) :
    let l := K h b
    let N := n+h+2*3^l
    (∑ x ∈ (I n).filter (fun x => l < K n x), w (U n x)) ≤
      Nat.choose n (l+1) * (∑ z ∈ (I N).filter (fun z => z % (2^h) = b), w (U N z)) := by
  classical
  intro l N
  let k := 2*3^l
  let A := (I n).filter (fun x => l < K n x)
  let B := (I N).filter (fun z => z % (2^h) = b)
  let S := (Finset.range n).powersetCard (l+1)
  have step (x : ℕ) (hx : x ∈ A) :
      ∃ i z, i < n ∧ K i x = l ∧ U i x % 2 = 1 ∧ z ∈ B ∧ U (h+(k+(i+1))) z = U (i+1) x := by
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,he,ho⟩ := locate n x l hl
    obtain ⟨z,hz,hb',hf⟩ := splice n h b x i l k hb hm hi he ho rfl rfl
    exact ⟨i,z,hi,he,ho,Finset.mem_filter.mpr ⟨hz,hb'⟩,hf⟩
  choose! i z hs using step
  let encode (x : ℕ) := (W (i x+1) x, z x)
  let eval (p : Finset ℕ × ℕ) := w (U N p.2)
  have inj : Set.InjOn encode A := by
    intro x hx y hy e
    obtain ⟨h1,h2⟩ : W (i x+1) x = W (i y+1) y ∧ z x = z y := Prod.mk.inj e
    obtain ⟨_,_,hox,_,fx⟩ := hs x hx
    obtain ⟨_,_,hoy,_,fy⟩ := hs y hy
    apply reconnect x y _ _ hox hoy h1
    intro hij
    rw [← fx,← fy,hij,h2]
  have sub : A.image encode ⊆ S ×ˢ B := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi,he,ho,hz,_⟩ := hs x hx
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,hz⟩
    · exact (Finset.filter_subset _ _).trans (Finset.range_mono hi)
    · change K (i x+1) x = l+1
      rw [ks,he,ite_eq_left ho]
  change (∑ x ∈ A, w (U n x)) ≤ Nat.choose n (l+1) * (∑ z ∈ B, w (U N z))
  calc
    _ = ∑ p ∈ A.image encode, eval p := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hi,_,_,_,he⟩ := hs x hx
      change w (U n x) = w (U N (z x))
      let r := n-(i x+1)
      have a : N = h+(k+(i x+1))+r := by change n+h+k=_;unfold r;omega
      have t : i x+1+r = n := by unfold r;omega
      rw [a,join,he,← join,t]
    _ ≤ ∑ p ∈ S ×ˢ B, eval p := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
    _ = _ := by
      rw [Finset.sum_product]
      simp only [eval,Finset.sum_const,S,Finset.card_powersetCard,Finset.card_range,smul_eq_mul]
end LingzeCensus
theorem Conjectures.Collatz.CensusPrefixTransfer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n h b : ℕ, b < 2 ^ h → ∀ w : ℕ → ℕ, let l := K h b; let N := n + h + 2 * 3 ^ l; (∑ x ∈ (I n).filter (fun x => l < K n x), w (Tn n x)) ≤ Nat.choose n (l + 1) * (∑ z ∈ (I N).filter (fun z => z % (2 ^ h) = b), w (Tn N z)))) := by
  exact LingzeCensus.transfer
namespace CensusTwoRowsProof
open Finset
open Esythium.ScaleProfilePrimitives
open Esythium.ScaleProfileResearch
def JJ (v : ℕ) : ℕ := 9 ^ v
def hh (v : ℕ) : ℕ := JJ v - 3 ^ (v + 1)
def RR (v a : ℕ) : ℕ :=
  ((I (JJ v)).filter (fun x => x % (2 ^ hh v) = a ∧ Y (JJ v) (U (JJ v) x) = true)).card
def FF (v a : ℕ) : ℕ := (v + 2) * (3 ^ v) ^ (v + 1) * (1 + RR v a)
def VV (v a : ℕ) : Prop := a < 2 ^ (hh v) ∧ a % 2 = 1 ∧ (words (hh v) a).card = v
lemma choose_le_pow (n j : ℕ) : Nat.choose n j ≤ n ^ j := by
  exact Nat.choose_le_pow n j
lemma pow_low_bound (n v : ℕ) (hn : 0 < n) :
    ((I n).filter (fun x => (words n x).card ≤ v)).card ≤ (v + 1) * n ^ v := by
  let L := (I n).filter (fun x => (words n x).card ≤ v)
  let P : Finset (Finset ℕ) := (Finset.range n).powerset.filter (fun s => s.card ≤ v)
  have inj : Set.InjOn (words n) (L : Set ℕ) := by
    intro x hx y hy hxy
    have hxI : x ∈ I n := (Finset.mem_filter.mp hx).1
    have hyI : y ∈ I n := (Finset.mem_filter.mp hy).1
    have hsub : words n x ⊆ Finset.range n := Finset.filter_subset _ _
    obtain ⟨z, hz, huniq⟩ := Conjectures.Collatz.ReturnWord n (words n x) hsub
    exact (huniq x ⟨hxI, rfl⟩).trans (huniq y ⟨hyI, hxy.symm⟩).symm
  have hcard : L.card ≤ P.card := by
    calc L.card = (L.image (words n)).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ P.card := by
        apply Finset.card_le_card
        intro s hs
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            (Finset.mem_filter.mp hx).2⟩
  have hP : P.card = ∑ j ∈ Finset.range (v + 1), Nat.choose n j := by
    have hEq : P = (Finset.range (v + 1)).biUnion
        (fun j => (Finset.range n).powersetCard j) := by
      ext s
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hs, hc⟩
        exact ⟨s.card, by omega, hs, rfl⟩
      · rintro ⟨j, hj, hs, rfl⟩
        exact ⟨hs, by omega⟩
    rw [hEq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j hj
      simpa using Finset.card_powersetCard j (Finset.range n)
    · intro j hj k hk hjk
      apply Finset.disjoint_left.mpr
      intro s hs hsk
      rw [Finset.mem_powersetCard] at hs hsk
      exact hjk (hs.2.symm.trans hsk.2)
  have hsum : (∑ j ∈ Finset.range (v + 1), Nat.choose n j) ≤
      ∑ _j ∈ Finset.range (v + 1), n ^ v := by
    apply Finset.sum_le_sum
    intro j hj
    have hjv : j ≤ v := by simpa using (Finset.mem_range.mp hj)
    calc Nat.choose n j ≤ n ^ j := choose_le_pow n j
      _ ≤ n ^ v := Nat.pow_le_pow_right hn hjv
  calc L.card ≤ P.card := hcard
    _ = ∑ j ∈ Finset.range (v + 1), Nat.choose n j := hP
    _ ≤ ∑ _j ∈ Finset.range (v + 1), n ^ v := hsum
    _ = (v + 1) * n ^ v := by simp
lemma transferN (v a : ℕ) (hv2 : 2 ≤ v) (hva : (words (hh v) a).card = v) :
    3 ^ v + hh v + 2 * 3 ^ ((words (hh v) a).card) = JJ v := by
  unfold hh JJ at hva ⊢
  rw [hva]
  have hpow : 3 ^ (v + 1) = 3 * 3 ^ v := by rw [pow_succ]; ring
  have h9 : 9 ^ v = 3 ^ (2 * v) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, pow_mul]
  have hle : 3 ^ (v + 1) ≤ 9 ^ v := by
    rw [h9]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  omega
lemma K_words (n x : ℕ) : LingzeCensus.K n x = (words n x).card := rfl
lemma sum_filter_indicator (S : Finset ℕ) (q Q : ℕ → Prop)
    [DecidablePred q] [DecidablePred Q] :
    (∑ x ∈ S.filter q, (if Q x then (1 : ℕ) else 0)) =
      (S.filter (fun x => q x ∧ Q x)).card := by
  classical
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hq : q x <;> by_cases hQ : Q x <;> simp [hq, hQ]
lemma A_le_F (v a : ℕ) (hv2 : 2 ≤ v) (ha : VV v a) :
    A (3 ^ v) (JJ v) ≤ FF v a := by
  classical
  let n := 3 ^ v
  let h := hh v
  let r := JJ v
  let good := (I n).filter (fun x => Y r (U n x) = true)
  let low := good.filter (fun x => (words n x).card ≤ v)
  let high := good.filter (fun x => ¬ ((words n x).card ≤ v))
  have hcardgood : good.card = low.card + high.card := by
    exact (Finset.card_filter_add_card_filter_not (s := good)
      (p := fun x => (words n x).card ≤ v)).symm
  have hlow : low.card ≤ (v + 1) * n ^ v := by
    calc low.card ≤ ((I n).filter (fun x => (words n x).card ≤ v)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [low, good, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩
      _ ≤ (v + 1) * n ^ v := pow_low_bound n v (by positivity)
  let w : ℕ → ℕ := fun z => if Y r z = true then 1 else 0
  have hk : LingzeCensus.K h a = v := by
    change (words h a).card = v
    exact ha.2.2
  have hN : n + h + 2 * 3 ^ (LingzeCensus.K h a) = r := by
    rw [hk]
    simpa [n, h, r, ha.2.2] using transferN v a hv2 ha.2.2
  have htrans := LingzeCensus.transfer n h a ha.1 w
  dsimp only at htrans
  have hLsum : (∑ x ∈ (LingzeCensus.I n).filter
      (fun x => LingzeCensus.K h a < LingzeCensus.K n x), w (LingzeCensus.U n x)) =
      high.card := by
    have hk' : LingzeCensus.K h a = v := hk
    rw [hk']
    have hset : (LingzeCensus.I n).filter
        (fun x => v < LingzeCensus.K n x) =
        (I n).filter (fun x => v < (words n x).card) := rfl
    rw [hset]
    have hw : (∑ x ∈ (I n).filter (fun x => v < (words n x).card),
        w (LingzeCensus.U n x)) =
        ∑ x ∈ (I n).filter (fun x => v < (words n x).card),
          (if Y r (U n x) = true then (1 : ℕ) else 0) := rfl
    rw [hw, sum_filter_indicator]
    have hsetEq : (I n).filter (fun x => v < (words n x).card ∧
        Y r (U n x) = true) = high := by
      ext x
      simp only [high, good, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hv, hY⟩
        exact ⟨⟨hx, hY⟩, Nat.not_le.mpr hv⟩
      · rintro ⟨⟨hx, hY⟩, hv⟩
        exact ⟨hx, Nat.lt_of_not_le hv, hY⟩
    rw [hsetEq]
  have hRsum : (∑ z ∈ (LingzeCensus.I (n + h + 2 * 3 ^ (LingzeCensus.K h a))).filter
      (fun z => z % (2 ^ h) = a), w (LingzeCensus.U (n + h + 2 * 3 ^ (LingzeCensus.K h a)) z)) =
      RR v a := by
    rw [hN]
    have hw : (∑ z ∈ (LingzeCensus.I r).filter (fun z => z % (2 ^ h) = a),
        w (LingzeCensus.U r z)) =
        ∑ z ∈ (I r).filter (fun z => z % (2 ^ h) = a),
          (if Y r (U r z) = true then (1 : ℕ) else 0) := rfl
    rw [hw, sum_filter_indicator]
    rfl
  rw [hLsum, hRsum] at htrans
  rw [hk] at htrans
  have hhigh : high.card ≤ n ^ (v + 1) * RR v a := by
    calc high.card ≤ Nat.choose n (v + 1) * RR v a := htrans
      _ ≤ n ^ (v + 1) * RR v a := Nat.mul_le_mul_right _ (choose_le_pow n (v + 1))
  have hAeq : A n r = good.card := rfl
  have hn1 : 1 ≤ n := by
    have : 0 < n := by dsimp [n]; positivity
    omega
  have hpowmono : n ^ v ≤ n ^ (v + 1) := Nat.pow_le_pow_right (by positivity) (Nat.le_succ v)
  have hlow2 : low.card ≤ (v + 2) * n ^ (v + 1) := by
    calc low.card ≤ (v + 1) * n ^ v := hlow
      _ ≤ (v + 1) * n ^ (v + 1) := Nat.mul_le_mul_left _ hpowmono
      _ ≤ (v + 2) * n ^ (v + 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right (n ^ (v + 1)) (by omega : v + 1 ≤ v + 2)
  have hhigh2 : high.card ≤ (v + 2) * n ^ (v + 1) * RR v a := by
    calc high.card ≤ n ^ (v + 1) * RR v a := hhigh
      _ ≤ (v + 2) * n ^ (v + 1) * RR v a := by
        calc n ^ (v + 1) * RR v a = 1 * (n ^ (v + 1) * RR v a) := by rw [one_mul]
          _ ≤ (v + 2) * (n ^ (v + 1) * RR v a) :=
            Nat.mul_le_mul_right _ (by omega : 1 ≤ v + 2)
          _ = (v + 2) * n ^ (v + 1) * RR v a := by rw [Nat.mul_assoc]
  calc A (3 ^ v) (JJ v) = good.card := hAeq
    _ = low.card + high.card := hcardgood
    _ ≤ (v + 2) * n ^ (v + 1) + (v + 2) * n ^ (v + 1) * RR v a :=
      by omega
    _ = FF v a := by unfold FF n; ring
lemma D_le_two (r : ℕ) : D r ≤ 2 * r := by
  exact (Conjectures.Collatz.ScaleEnvelope r).2.2
lemma lower_profile (n r : ℕ) (hd : 0 < D r) (hn : 12 * D r ≤ n) :
    n ^ (D r) ≤ A n r * (4 * D r) ^ (D r) := by
  have h := Conjectures.Collatz.ScaleProfile n r
  exact h.2.2 hd hn
lemma Y_mono {r r' y : ℕ} (hr : r ≤ r') (hy : Y r y = true) : Y r' y = true := by
  obtain ⟨h2, ht⟩ := y_info hy
  obtain ⟨hpos2, a, ha1, har, haeq⟩ := pb.mp h2
  have h2' : P r' (U 2 y) = true :=
    pb.mpr ⟨hpos2, a, ha1, le_trans har hr, haeq⟩
  have htf : P r' (T y) = false := by
    by_contra hne
    have ht' : P r' (T y) = true := by
      cases h : P r' (T y) <;> simp_all
    obtain ⟨hposz, b, hb1, hbr, hbeq⟩ := pb.mp ht'
    let z := T y
    have hzeq : z = T y := rfl
    have haT : U a (T z) = T z := by
      dsimp [z]
      change U a (U 2 y) = U 2 y
      exact haeq
    have hbz : U b z = z := hbeq
    have hper : U a z = z := by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hbz' : U b' (T z) = z := by
        have h1 := (U_add 1 b' z).symm
        rw [show 1 + b' = b' + 1 by omega] at h1
        exact h1.trans hbz
      calc U a z = U a (U b' (T z)) := by rw [hbz']
        _ = U (b' + a) (T z) := (U_add b' a (T z)).symm
        _ = U (a + b') (T z) := by rw [Nat.add_comm]
        _ = U b' (U a (T z)) := U_add a b' (T z)
        _ = U b' (T z) := by rw [haT]
        _ = z := hbz'
    have hptrue : P r (T y) = true := pb.mpr ⟨hposz, a, ha1, har, hper⟩
    rw [hptrue] at ht
    contradiction
  simp [Y, h2', htf]
lemma A_mono {n r r' : ℕ} (hr : r ≤ r') : A n r ≤ A n r' := by
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, Y_mono hr hx.2⟩
end CensusTwoRowsProof
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch
theorem Conjectures.Collatz.CensusTwoRows : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); let F : ℕ → ℕ → ℕ := fun t b => (t + 2) * (3 ^ t) ^ (t + 1) * (1 + R t b); ∀ t s b c : ℕ, 2 ≤ t → 2 * t + 3 ≤ s → V t b → V s c → let d := D (J t); let E := Nat.log 3 (F s c); d ≤ E ∧ (12 * E ≤ 3 ^ t → (3 ^ t) ^ d ≤ F t b * (4 * d) ^ d))) := by
  classical
  dsimp only
  intro t s b c ht hts hb hc
  let d := D (CensusTwoRowsProof.JJ t)
  let E := Nat.log 3 (CensusTwoRowsProof.FF s c)
  change d ≤ E ∧ (12 * E ≤ 3 ^ t → (3 ^ t) ^ d ≤ CensusTwoRowsProof.FF t b * (4 * d) ^ d)
  have hb' : CensusTwoRowsProof.VV t b := hb
  have hc' : CensusTwoRowsProof.VV s c := hc
  have hs2 : 2 ≤ s := by omega
  have hfirst : d ≤ E := by
    by_cases hd0 : d = 0
    · rw [hd0]
      exact Nat.zero_le E
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd2 : d ≤ 2 * CensusTwoRowsProof.JJ t := CensusTwoRowsProof.D_le_two _
    have h12 : 12 * d ≤ 3 ^ s := by
      have hJ : 24 * CensusTwoRowsProof.JJ t ≤ 27 * CensusTwoRowsProof.JJ t := by
        have : 0 ≤ 3 * CensusTwoRowsProof.JJ t := Nat.zero_le _
        omega
      have h1 : 12 * d ≤ 24 * CensusTwoRowsProof.JJ t := by omega
      have h2 : 27 * CensusTwoRowsProof.JJ t = 3 ^ (2 * t + 3) := by
        unfold CensusTwoRowsProof.JJ
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
        rw [pow_add]
        rw [pow_mul]
        norm_num
        ring
      have h3 : 3 ^ (2 * t + 3) ≤ 3 ^ s :=
        Nat.pow_le_pow_right (by decide : 0 < 3) hts
      omega
    have hlow := CensusTwoRowsProof.lower_profile (3 ^ s) (CensusTwoRowsProof.JJ t) hdpos h12
    have hAm1 : A (3 ^ s) (CensusTwoRowsProof.JJ t) ≤
        A (3 ^ s) (CensusTwoRowsProof.JJ s) :=
      CensusTwoRowsProof.A_mono (by
        unfold CensusTwoRowsProof.JJ
        exact Nat.pow_le_pow_right (by decide : 0 < 9) (by omega))
    have hAm2 : A (3 ^ s) (CensusTwoRowsProof.JJ s) ≤
        CensusTwoRowsProof.FF s c := CensusTwoRowsProof.A_le_F s c hs2 hc'
    have hstep : (3 ^ s) ^ d ≤ CensusTwoRowsProof.FF s c * (4 * d) ^ d :=
      le_trans hlow (Nat.mul_le_mul_right _ (le_trans hAm1 hAm2))
    have hpow12 : (12 * d) ^ d ≤ (3 ^ s) ^ d :=
      Nat.pow_le_pow_left h12 d
    have hmul : 3 ^ d * (4 * d) ^ d ≤ CensusTwoRowsProof.FF s c * (4 * d) ^ d := by
      calc 3 ^ d * (4 * d) ^ d = (12 * d) ^ d := by
            calc 3 ^ d * (4 * d) ^ d = (3 * (4 * d)) ^ d := (mul_pow 3 (4 * d) d).symm
              _ = (12 * d) ^ d := by rw [show 3 * (4 * d) = 12 * d by ring]
        _ ≤ (3 ^ s) ^ d := hpow12
        _ ≤ CensusTwoRowsProof.FF s c * (4 * d) ^ d := hstep
    have hposfac : 0 < (4 * d) ^ d := by positivity
    have h3d : 3 ^ d ≤ CensusTwoRowsProof.FF s c :=
      Nat.le_of_mul_le_mul_right hmul hposfac
    exact Nat.le_log_of_pow_le (by decide : 1 < 3) h3d
  refine ⟨hfirst, ?_⟩
  intro hE
  have hdE : d ≤ E := hfirst
  have h12t : 12 * d ≤ 3 ^ t := le_trans (Nat.mul_le_mul_left 12 hdE) hE
  by_cases hd0 : d = 0
  · rw [hd0]
    have hFpos : 1 ≤ CensusTwoRowsProof.FF t b := by
      unfold CensusTwoRowsProof.FF CensusTwoRowsProof.RR
      have h1 : 0 < (t + 2) * (3 ^ t) ^ (t + 1) * (1 + ((I (CensusTwoRowsProof.JJ t)).filter
          (fun x => x % (2 ^ CensusTwoRowsProof.hh t) = b ∧
            Y (CensusTwoRowsProof.JJ t) (U (CensusTwoRowsProof.JJ t) x) = true)).card) := by
        positivity
      exact h1
    simpa using hFpos
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hlow := CensusTwoRowsProof.lower_profile (3 ^ t) (CensusTwoRowsProof.JJ t) hdpos h12t
    have hA := CensusTwoRowsProof.A_le_F t b ht hb'
    exact le_trans hlow (Nat.mul_le_mul_right _ hA)
namespace SparseProof
open Finset
open Esythium.ScaleProfilePrimitives
open Esythium.ScaleProfileResearch
def JJ (t : ℕ) : ℕ := 9 ^ t
def hh (t : ℕ) : ℕ := JJ t - 3 ^ (t + 1)
def RR (t b : ℕ) : ℕ :=
  ((I (JJ t)).filter (fun x => x % (2 ^ hh t) = b ∧
    Y (JJ t) (U (JJ t) x) = true)).card
def FF (t b : ℕ) : ℕ := (t + 2) * (3 ^ t) ^ (t + 1) * (1 + RR t b)
def VV (t b : ℕ) : Prop :=
  b < 2 ^ (hh t) ∧ b % 2 = 1 ∧ (words (hh t) b).card = t
noncomputable def QQ (j : ℕ) : ℝ := Real.log (1 + (A j j : ℝ))
lemma three_pow_le_nine (t : ℕ) (ht : 1 ≤ t) : 3 ^ (t + 1) ≤ 9 ^ t := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
lemma J_eq (t : ℕ) (ht : 2 ≤ t) : JJ t = hh t + 3 ^ (t + 1) := by
  change 9 ^ t = (9 ^ t - 3 ^ (t + 1)) + 3 ^ (t + 1)
  have h := three_pow_le_nine t (by omega)
  omega
lemma le_two_T (y : ℕ) : y ≤ 2 * T y := by
  unfold T
  split <;> omega
lemma pow_two_mul_le_U (k y : ℕ) : y ≤ 2 ^ k * U k y := by
  induction k generalizing y with
  | zero => simp [U]
  | succ k ih =>
      have h := le_two_T (U k y)
      calc y ≤ 2 ^ k * U k y := ih y
        _ ≤ 2 ^ k * (2 * T (U k y)) := Nat.mul_le_mul_left _ h
        _ = 2 ^ (k + 1) * U (k + 1) y := by
          rw [pow_succ]
          change 2 ^ k * (2 * T (U k y)) = 2 ^ k * 2 * T (U k y)
          ring
lemma parity_shift (h b i : ℕ) (hi : i < h) :
    U i (b + 2 ^ h) % 2 = U i b % 2 := by
  have hp : 2 ^ h = 2 ^ i * 2 ^ (h - i) := by
    rw [← pow_add]
    congr 1
    omega
  have hs := LingzeCensus.shift i b (2 ^ (h - i))
  change LingzeCensus.U i (b + 2 ^ i * 2 ^ (h - i)) =
    LingzeCensus.U i b + 3 ^ LingzeCensus.K i b * 2 ^ (h - i) at hs
  rw [hp]
  change U i (b + 2 ^ i * 2 ^ (h - i)) = U i b + 3 ^ (words i b).card * 2 ^ (h - i) at hs
  rw [hs]
  have he : 2 ^ (h - i) = 2 * 2 ^ (h - i - 1) := by
    conv_lhs => rw [show h - i = (h - i - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [he]
  have : 3 ^ (words i b).card * (2 * 2 ^ (h - i - 1)) =
      2 * (3 ^ (words i b).card * 2 ^ (h - i - 1)) := by ring
  rw [this]
  omega
lemma hh_ge (t : ℕ) (ht : 2 ≤ t) : t ≤ hh t := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases h2 : 2 ≤ t
      · have hle := ih h2
        unfold hh JJ at hle ⊢
        have hpow : 3 ^ (t + 1 + 1) = 3 * 3 ^ (t + 1) := by rw [pow_succ]; ring
        have h9 : 9 ^ (t + 1) = 9 * 9 ^ t := by rw [pow_succ]; ring
        have hsub : 3 ^ (t + 1) ≤ 9 ^ t := three_pow_le_nine t (by omega)
        have hsub2 : 3 ^ (t + 1 + 1) ≤ 9 ^ (t + 1) := three_pow_le_nine (t + 1) (by omega)
        omega
      · have ht1 : t = 0 ∨ t = 1 := by omega
        rcases ht1 with rfl | rfl
        · omega
        · norm_num [hh, JJ]
lemma exists_VV (t : ℕ) (ht : 2 ≤ t) : ∃ b, VV t b := by
  classical
  let h := hh t
  have hth : t ≤ h := hh_ge t ht
  have hsub : Finset.range t ⊆ Finset.range h :=
    Finset.range_mono hth
  obtain ⟨b0, hb0, huniq⟩ :=
    Conjectures.Collatz.ReturnWord h (Finset.range t) hsub
  have hb0I := hb0.1
  have hb0W : words h b0 = Finset.range t := by
    ext i
    have hmem := congrArg (fun S : Finset ℕ => i ∈ S) hb0.2
    rw [words]
    simp only [Finset.mem_filter, Finset.mem_range] at hmem ⊢
    simpa [U, T] using hmem
  let b := b0 % 2 ^ h
  have hb_lt : b < 2 ^ h := Nat.mod_lt _ (by positivity)
  have hb0_eq : b0 = b + 2 ^ h := by
    have hdiv : b0 / 2 ^ h = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using (Finset.mem_Ico.mp hb0I).1
      · have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
        exact (by simpa [h2] using (Finset.mem_Ico.mp hb0I).2)
    have hdm := Nat.div_add_mod b0 (2 ^ h)
    rw [hdiv, mul_one] at hdm
    dsimp [b]
    omega
  have hW : words h b = words h b0 := by
    ext i
    simp only [words, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hp⟩
      refine ⟨hi, ?_⟩
      change U i b0 % 2 = 1
      rw [hb0_eq, parity_shift h b i hi]
      exact hp
    · rintro ⟨hi, hp⟩
      refine ⟨hi, ?_⟩
      change U i b % 2 = 1
      have hp' : U i (b + 2 ^ h) % 2 = 1 := by
        simpa [hb0_eq] using hp
      rwa [parity_shift h b i hi] at hp'
  have hcard : (words h b).card = t := by
    rw [hW, hb0W]
    simp
  have hbodd : b % 2 = 1 := by
    have h0 : (0 : ℕ) ∈ words h b0 := by
      rw [hb0W]
      exact Finset.mem_range.mpr (by omega : 0 < t)
    rw [words] at h0
    have h0m := Finset.mem_filter.mp h0
    have hb0odd : b0 % 2 = 1 := by simpa [U] using h0m.2
    have hpow2 : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hb_eq2 : b = b0 - 2 ^ h := by
      omega
    omega
  exact ⟨b, hb_lt, hbodd, hcard⟩
lemma endpoint_lower (t b x : ℕ) (ht : 2 ≤ t) (hb : VV t b)
    (hx : x ∈ I (JJ t)) (hmod : x % (2 ^ hh t) = b) :
    3 ^ t ≤ U (JJ t) x := by
  let h := hh t
  let L := 3 ^ (t + 1)
  let J := JJ t
  let q := x / 2 ^ h
  have hJL : J = h + L := J_eq t ht
  have hxI := Finset.mem_Ico.mp hx
  have hxsplit : x = b + 2 ^ h * q := by
    have hdm := Nat.div_add_mod x (2 ^ h)
    rw [hmod] at hdm
    dsimp [q]
    omega
  have hb_lt : b < 2 ^ h := hb.1
  have hq : 2 ^ L ≤ q := by
    by_contra hlt
    have hqle : q + 1 ≤ 2 ^ L := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ h) hqle
    have hxge : 2 ^ J ≤ x := hxI.1
    have hpow : 2 ^ J = 2 ^ h * 2 ^ L := by
      rw [← pow_add]
      exact congrArg (fun z : ℕ => 2 ^ z) hJL
    have hxlt : x < 2 ^ h * (q + 1) := by
      rw [hxsplit, Nat.mul_add, Nat.mul_one]
      omega
    omega
  have hs := LingzeCensus.shift h b q
  change LingzeCensus.U h (b + 2 ^ h * q) =
    LingzeCensus.U h b + 3 ^ LingzeCensus.K h b * q at hs
  have hK : LingzeCensus.K h b = t := by
    change (words h b).card = t
    exact hb.2.2
  rw [hK] at hs
  have hUhx : U h x = U h b + 3 ^ t * q := by
    rw [hxsplit]
    exact hs
  have hpow3 : 0 < 3 ^ t := by positivity
  have hUh_ge : 3 ^ t * 2 ^ L ≤ U h x := by
    rw [hUhx]
    have : 3 ^ t * 2 ^ L ≤ 3 ^ t * q := Nat.mul_le_mul_left _ hq
    omega
  have hJx : U J x = U L (U h x) := by
    rw [hJL]
    exact U_add h L x
  have hbound := pow_two_mul_le_U L (U h x)
  rw [← hJx] at hbound
  have h2pos : 0 < 2 ^ L := by positivity
  have hle : 3 ^ t * 2 ^ L ≤ 2 ^ L * U J x := by
    calc 3 ^ t * 2 ^ L ≤ U h x := hUh_ge
      _ ≤ 2 ^ L * U J x := hbound
  have hcomm : 2 ^ L * 3 ^ t ≤ 2 ^ L * U J x := by
    rwa [Nat.mul_comm (3 ^ t) (2 ^ L)] at hle
  exact Nat.le_of_mul_le_mul_left hcomm h2pos
lemma Y_le_four (r y : ℕ) (hy : Y r y = true) : y ≤ 4 * U 2 y := by
  have hinfo := y_info hy
  have hper := pb.mp hinfo.1
  have h1 := le_two_T y
  have h2 := le_two_T (T y)
  change y ≤ 4 * U 2 y
  calc y ≤ 2 * T y := h1
    _ ≤ 2 * (2 * T (T y)) := Nat.mul_le_mul_left 2 h2
    _ = 4 * U 2 y := by
      change 2 * (2 * T (T y)) = 4 * T (T y)
      ring
lemma RR_zero_of_bound (B t b : ℕ)
    (hB : ∀ x p : ℕ, 1 ≤ x → 0 < p → U p x = x → x ≤ B)
    (ht : 2 ≤ t) (hb : VV t b) (hbig : 4 * B < 3 ^ t) :
    RR t b = 0 := by
  classical
  rw [RR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hcond
  obtain ⟨hmod, hY⟩ := hcond
  have hlow := endpoint_lower t b x ht hb hx hmod
  have hY4 := Y_le_four (JJ t) (U (JJ t) x) hY
  have hinfo := y_info hY
  obtain ⟨hpos, a, ha1, har, haeq⟩ := pb.mp hinfo.1
  have hper : U a (U 2 (U (JJ t) x)) = U 2 (U (JJ t) x) := haeq
  have hleB : U 2 (U (JJ t) x) ≤ B :=
    hB (U 2 (U (JJ t) x)) a (by omega) (by omega) hper
  omega
lemma le_three_pow (n : ℕ) : n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : 0 < 3 ^ n := by positivity
      calc n + 1 ≤ 3 ^ n + 1 := by omega
        _ ≤ 3 ^ n + 2 * 3 ^ n := by omega
        _ = 3 ^ (n + 1) := by rw [pow_succ]; ring
lemma add_two_le_three_pow (v : ℕ) (hv : 2 ≤ v) : v + 2 ≤ 3 ^ v := by
  induction v with
  | zero => omega
  | succ v ih =>
      by_cases hv2 : 2 ≤ v
      · have ih' := ih hv2
        have hp : 0 < 3 ^ v := by positivity
        calc v + 1 + 2 = v + 3 := by omega
          _ = (v + 2) + 1 := by omega
          _ ≤ 3 ^ v + 1 := Nat.add_le_add_right ih' 1
          _ ≤ 3 ^ v + 2 * 3 ^ v := by omega
          _ = 3 ^ (v + 1) := by rw [pow_succ]; ring
      · have hv1 : v = 1 := by omega
        subst hv1
        norm_num
lemma cube_le_three_pow (t : ℕ) (ht : 3 ≤ t) : t ^ 3 ≤ 3 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht2 : t = 2
      · subst ht2
        norm_num
      · have ht3 : 3 ≤ t := by omega
        have ih' := ih ht3
        have hpoly : (t + 1) ^ 3 ≤ 3 * t ^ 3 := by
          nlinarith [sq_nonneg (t : ℤ), sq_nonneg ((t : ℤ) - 3),
            mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 3 by omega)
              (show (0 : ℤ) ≤ (t : ℤ) - 3 by omega)]
        calc (t + 1) ^ 3 ≤ 3 * t ^ 3 := hpoly
          _ ≤ 3 * 3 ^ t := Nat.mul_le_mul_left 3 ih'
          _ = 3 ^ (t + 1) := by rw [pow_succ]; ring
lemma log_FF_le (v a : ℕ) (ε : ℝ) (hv : 2 ≤ v) (hR : Real.log (1 + (RR v a : ℝ)) ≤
    (1 / 19 + ε) * (v : ℝ) ^ 2 * Real.log 3) :
    Real.log (FF v a : ℝ) ≤ (20 / 19 + ε) * (v : ℝ) ^ 2 * Real.log 3 +
      2 * (v : ℝ) * Real.log 3 := by
  have hFFpos : (0 : ℝ) < FF v a := by
    unfold FF RR
    positivity
  have h12 : (0 : ℝ) < 1 + (RR v a : ℝ) := by positivity
  have h32 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  have hlog : Real.log (FF v a : ℝ) =
      Real.log ((v + 2 : ℕ) : ℝ) + Real.log (((3 ^ v : ℕ) ^ (v + 1) : ℕ) : ℝ) +
        Real.log (1 + (RR v a : ℝ)) := by
    unfold FF
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hv2le : v + 2 ≤ 3 ^ v := add_two_le_three_pow v hv
  have hlogv : Real.log ((v + 2 : ℕ) : ℝ) ≤ (v : ℝ) * Real.log 3 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((v + 2 : ℕ) : ℝ))
      (by exact_mod_cast hv2le : ((v + 2 : ℕ) : ℝ) ≤ ((3 ^ v : ℕ) : ℝ))
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hlog3 : Real.log ((((3 ^ v : ℕ) ^ (v + 1)) : ℕ) : ℝ) =
      ((v : ℝ) + 1) * (v : ℝ) * Real.log 3 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog, hlog3]
  have hcoef : (1 : ℝ) / 19 + ε + 1 = 20 / 19 + ε := by ring
  nlinarith only [hlogv, hR, hcoef, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
lemma log_lower_of_rows (t b d : ℕ)
    (hrows : (3 ^ t) ^ d ≤ FF t b * (4 * d) ^ d) :
    (d : ℝ) * (Real.log ((3 ^ t : ℕ) : ℝ) - Real.log (4 * (d : ℝ))) ≤
      Real.log (FF t b : ℝ) := by
  have hFFpos : (0 : ℝ) < FF t b := by
    unfold FF RR
    positivity
  have h4pos : (0 : ℝ) < (4 * (d : ℝ)) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hd]; norm_num
    · exact pow_pos (by positivity) d
  have hleR : (((3 ^ t) ^ d : ℕ) : ℝ) ≤ ((FF t b * (4 * d) ^ d : ℕ) : ℝ) := by
    exact_mod_cast hrows
  push_cast at hleR
  have hlog := Real.log_le_log (by positivity) hleR
  simp only [Real.log_pow] at hlog
  rw [Real.log_mul hFFpos.ne' h4pos.ne'] at hlog
  rw [Real.log_pow] at hlog
  have hlog3t : Real.log ((3 ^ t : ℕ) : ℝ) = (t : ℝ) * Real.log 3 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hlog3t]
  linarith only [hlog]
lemma D_mono {r s : ℕ} (hrs : r ≤ s) : D r ≤ D s := by
  unfold D H
  apply Nat.log_mono_right
  apply Nat.mul_le_mul_left
  apply Finset.sup_le
  intro z hz
  obtain ⟨hzI, hPz⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz3, hz6⟩ := Finset.mem_Icc.mp hzI
  have hP' : P s z = true := by
    obtain ⟨hzpos, a, ha1, har, haeq⟩ := pb.mp hPz
    exact pb.mpr ⟨hzpos, a, ha1, le_trans har hrs, haeq⟩
  have hz6' : z ≤ 6 ^ s :=
    le_trans hz6 (Nat.pow_le_pow_right (by decide : 0 < 6) hrs)
  exact Finset.le_sup (f := fun z => z)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz3, hz6'⟩, hP'⟩)
noncomputable def LL (t b : ℕ) : ℝ := Real.log (1 + (RR t b : ℝ))
open Filter Topology
lemma log_FF_le_K (v a : ℕ) (K : ℝ) (hv : 2 ≤ v) (hR : LL v a ≤
    K * (v : ℝ) ^ 2 * Real.log 3) :
    Real.log (FF v a : ℝ) ≤ (K + 1) * (v : ℝ) ^ 2 * Real.log 3 +
      2 * (v : ℝ) * Real.log 3 := by
  have hFFpos : (0 : ℝ) < FF v a := by unfold FF RR; positivity
  have hlog : Real.log (FF v a : ℝ) =
      Real.log ((v + 2 : ℕ) : ℝ) + Real.log (((3 ^ v : ℕ) ^ (v + 1) : ℕ) : ℝ) +
        Real.log (1 + (RR v a : ℝ)) := by
    unfold FF
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hv2le : v + 2 ≤ 3 ^ v := add_two_le_three_pow v hv
  have hlogv : Real.log ((v + 2 : ℕ) : ℝ) ≤ (v : ℝ) * Real.log 3 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((v + 2 : ℕ) : ℝ))
      (by exact_mod_cast hv2le : ((v + 2 : ℕ) : ℝ) ≤ ((3 ^ v : ℕ) : ℝ))
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hlog3 : Real.log ((((3 ^ v : ℕ) ^ (v + 1)) : ℕ) : ℝ) =
      ((v : ℝ) + 1) * (v : ℝ) * Real.log 3 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog, hlog3]
  unfold LL at hR
  nlinarith only [hlogv, hR, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
namespace CycleTail
private lemma three : 0 < Real.log 3 := Real.log_pos (by norm_num)
private lemma power_loss {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop, 0 < t ∧ Real.log (C*t^2) ≤ ε*t := by
  have a : Filter.Tendsto (fun t : ℝ => Real.log C/t) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have b : Filter.Tendsto (fun t : ℝ => Real.log t/t) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have q : Filter.Tendsto (fun t : ℝ => Real.log C/t+2*(Real.log t/t)) Filter.atTop (nhds 0) := by
    simpa using a.add (b.const_mul 2)
  filter_upwards [eventually_gt_atTop (0:ℝ),q.eventually_le_const pe] with t pt r
  refine ⟨pt,?_⟩
  rw [Real.log_mul pc.ne' (by positivity),Real.log_pow]
  push_cast
  rw [←mul_div_assoc,←add_div] at r
  exact (div_le_iff₀ pt).mp r
lemma inverse {c ε : ℝ} (pc : 0 < c) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in Filter.atTop, 0 < j ∧ ∀ (d : ℕ) (Q : ℝ), 12*d ≤ j →
      (d:ℝ)*(Real.log j - Real.log (4*d)) ≤ Q →
      Real.log 3*Q ≤ c*(Real.log j)^2 →
      ((d:ℝ)+1)*Real.log 3 ≤ (c+ε)*Real.log j := by
  have ht : Filter.Tendsto (fun j : ℕ => Real.log j) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u := three
  have loss := power_loss (C:=4*c/(Real.log 3)^2) (ε:=ε/2/(c+ε/2))
    (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually loss,
    ht.eventually (Filter.eventually_ge_atTop (Real.log 3/(ε/2)))] with j pj h k
  have pt := h.1
  have late := (div_le_iff₀ (by positivity)).mp k
  refine ⟨pj,?_⟩
  intro d Q dj lowerQ upperQ
  rcases eq_or_ne d 0 with z|nz
  · rw [z,Nat.cast_zero]
    linarith only [u,late,mul_pos pc pt]
  have pd : 0 < d := Nat.pos_of_ne_zero nz
  have a := Real.log_le_log (by positivity : (0:ℝ) < 3*(4*d))
    (show (3:ℝ)*(4*d) ≤ j by
      linarith only [show (12:ℝ)*d ≤ j by exact_mod_cast dj])
  rw [Real.log_mul (by norm_num) (by positivity)] at a
  have b := (mul_le_mul_of_nonneg_left lowerQ u.le).trans upperQ
  have rough : 4*(d:ℝ) ≤ 4*c/(Real.log 3)^2*(Real.log j)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [b,mul_le_mul_of_nonneg_left a
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) u.le)]
  have fine := (Real.log_le_log (by positivity) rough).trans h.2
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at fine
  have paid : (d:ℝ)*Real.log 3 ≤ (c+ε/2)*Real.log j := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log j-Real.log (4*d) by linarith only [a,u])
    linarith only [b,mul_le_mul_of_nonneg_right fine pt.le]
  linarith only [paid,late]
end CycleTail
lemma H_mono {r s : ℕ} (hrs : r ≤ s) : H r ≤ H s := by
  unfold H
  apply Finset.sup_le
  intro z hz
  obtain ⟨hzI, hPz⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz3, hz6⟩ := Finset.mem_Icc.mp hzI
  have hP' : P s z = true := by
    obtain ⟨hzpos, a, ha1, har, haeq⟩ := pb.mp hPz
    exact pb.mpr ⟨hzpos, a, ha1, le_trans har hrs, haeq⟩
  have hz6' : z ≤ 6 ^ s :=
    le_trans hz6 (Nat.pow_le_pow_right (by decide : 0 < 6) hrs)
  exact Finset.le_sup (f := fun z => z)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz3, hz6'⟩, hP'⟩)
lemma card_powerset_low (n v : ℕ) (hn : 0 < n) :
    ((Finset.range n).powerset.filter (fun s => s.card ≤ v)).card ≤ (v + 1) * n ^ v := by
  let P : Finset (Finset ℕ) :=
    (Finset.range n).powerset.filter (fun s => s.card ≤ v)
  have hEq : P = (Finset.range (v + 1)).biUnion
      (fun j => (Finset.range n).powersetCard j) := by
    ext s
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨s.card, by omega, hs, rfl⟩
    · rintro ⟨j, hj, hs, rfl⟩
      exact ⟨hs, by omega⟩
  have hcard : P.card = ∑ j ∈ Finset.range (v + 1), Nat.choose n j := by
    rw [hEq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j hj
      simpa using Finset.card_powersetCard j (Finset.range n)
    · intro j hj k hk hjk
      apply Finset.disjoint_left.mpr
      intro s hs hsk
      rw [Finset.mem_powersetCard] at hs hsk
      exact hjk (hs.2.symm.trans hsk.2)
  rw [hcard]
  calc (∑ j ∈ Finset.range (v + 1), Nat.choose n j)
      ≤ ∑ _j ∈ Finset.range (v + 1), n ^ v := by
        apply Finset.sum_le_sum
        intro j hj
        have hjv : j ≤ v := by simpa using (Finset.mem_range.mp hj)
        calc Nat.choose n j ≤ n ^ j := Nat.choose_le_pow n j
          _ ≤ n ^ v := Nat.pow_le_pow_right hn hjv
    _ = (v + 1) * n ^ v := by simp
lemma U_succ_left (k x : ℕ) : U (k + 1) x = U k (T x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change T (U (k + 1) x) = T (U k (T x))
      rw [ih]
lemma parity_step (k u v : ℕ) (hpar : u % 2 = v % 2)
    (hmod : Nat.ModEq (2 ^ k) (T u) (T v)) : Nat.ModEq (2 ^ (k + 1)) u v := by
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
lemma words_mod : ∀ (k u v : ℕ), words k u = words k v → Nat.ModEq (2 ^ k) u v := by
  intro k
  induction k with
  | zero =>
      intro u v _
      simpa using (Nat.modEq_one : u ≡ v [MOD 1])
  | succ k ih =>
      intro u v hW
      have h0 : (u % 2 = 1) ↔ (v % 2 = 1) := by
        have hmem := congrArg (fun S : Finset ℕ => (0 : ℕ) ∈ S) hW
        have hu0 : (0 : ℕ) ∈ words (k + 1) u ↔ u % 2 = 1 := by
          rw [words, Finset.mem_filter]
          constructor
          · rintro ⟨_, h⟩
            simpa [U] using h
          · intro h
            exact ⟨Finset.mem_range.mpr (by omega), by simpa [U] using h⟩
        have hv0 : (0 : ℕ) ∈ words (k + 1) v ↔ v % 2 = 1 := by
          rw [words, Finset.mem_filter]
          constructor
          · rintro ⟨_, h⟩
            simpa [U] using h
          · intro h
            exact ⟨Finset.mem_range.mpr (by omega), by simpa [U] using h⟩
        rw [← hu0, ← hv0]
        exact Iff.of_eq hmem
      have hpar : u % 2 = v % 2 := by
        rcases Nat.mod_two_eq_zero_or_one u with hu | hu
        · have hxnot : u % 2 ≠ 1 := by omega
          have hynot : v % 2 ≠ 1 := fun hv1 => hxnot (h0.mpr hv1)
          rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> omega
        · have hv1 : v % 2 = 1 := h0.mp hu
          omega
      have hW' : words k (T u) = words k (T v) := by
        ext j
        have hmem := congrArg (fun S : Finset ℕ => (j + 1) ∈ S) hW
        simp only [words, Finset.mem_filter, Finset.mem_range] at hmem
        simp only [U_succ_left] at hmem
        simp only [words, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hp⟩
          exact ⟨hj, (hmem.mp ⟨by omega, hp⟩).2⟩
        · rintro ⟨hj, hp⟩
          exact ⟨hj, (hmem.mpr ⟨by omega, hp⟩).2⟩
      exact parity_step k u v hpar (ih (T u) (T v) hW')
lemma diff_lt_pow_two {a b L : ℕ} (h1 : 2 ^ L ≤ a) (h2 : b < 2 * 2 ^ L) (hle : a ≤ b) :
    b - a < 2 ^ L := by
  rw [two_mul] at h2
  omega
lemma quotient_mem_I (t b x : ℕ) (ht : 2 ≤ t) (hb : VV t b)
    (hx : x ∈ I (JJ t)) (hmod : x % (2 ^ hh t) = b) :
    x / 2 ^ hh t ∈ I (3 ^ (t + 1)) := by
  let h := hh t
  let L := 3 ^ (t + 1)
  let J := JJ t
  let q := x / 2 ^ h
  have hJL : J = h + L := J_eq t ht
  have hxI := Finset.mem_Ico.mp hx
  have hxsplit : x = b + 2 ^ h * q := by
    have hdm := Nat.div_add_mod x (2 ^ h)
    rw [hmod] at hdm
    dsimp [q]
    omega
  have hb_lt : b < 2 ^ h := hb.1
  have hpowJ : 2 ^ J = 2 ^ h * 2 ^ L := by
    rw [← pow_add]
    exact congrArg (fun z : ℕ => 2 ^ z) hJL
  change q ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1))
  rw [Finset.mem_Ico]
  change 2 ^ L ≤ q ∧ q < 2 ^ (L + 1)
  constructor
  · by_contra hlt
    have hqle : q + 1 ≤ 2 ^ L := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ h) hqle
    have hxlt : x < 2 ^ h * (q + 1) := by
      rw [hxsplit, Nat.mul_add, Nat.mul_one]
      omega
    have hxge : 2 ^ h * 2 ^ L ≤ x := by
      rw [← hpowJ]
      exact hxI.1
    omega
  · by_contra hge
    have hqge : 2 ^ (L + 1) ≤ q := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ h) hqge
    have hxge : 2 ^ h * 2 ^ (L + 1) ≤ x := by
      rw [hxsplit]
      have : 2 ^ h * 2 ^ (L + 1) ≤ 2 ^ h * q := hmul
      omega
    have hpowJ1 : 2 ^ (J + 1) = 2 ^ h * 2 ^ (L + 1) := by
      rw [pow_succ, hpowJ]
      ring
    have hxlt : x < 2 ^ (J + 1) := hxI.2
    omega
lemma Uh_formula (t b x : ℕ) (hb : VV t b)
    (hx : x ∈ I (JJ t)) (hmod : x % (2 ^ hh t) = b) :
    U (hh t) x = U (hh t) b + 3 ^ t * (x / 2 ^ hh t) := by
  let h := hh t
  let q := x / 2 ^ h
  have hxsplit : x = b + 2 ^ h * q := by
    have hdm := Nat.div_add_mod x (2 ^ h)
    rw [hmod] at hdm
    dsimp [q]
    omega
  have hs := LingzeCensus.shift h b q
  change LingzeCensus.U h (b + 2 ^ h * q) =
    LingzeCensus.U h b + 3 ^ LingzeCensus.K h b * q at hs
  have hK : LingzeCensus.K h b = t := by
    change (words h b).card = t
    exact hb.2.2
  rw [hK] at hs
  have hqeq : (b + 2 ^ h * q) / 2 ^ h = q := by
    rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ h), Nat.div_eq_of_lt hb.1, zero_add]
  rw [hxsplit]
  rw [hqeq]
  change U h (b + 2 ^ h * q) = U h b + 3 ^ t * q
  exact hs
lemma suffix_endpoint_lower (t b x : ℕ) (ht : 2 ≤ t) (hb : VV t b)
    (hx : x ∈ I (JJ t)) (hmod : x % (2 ^ hh t) = b) :
    3 ^ (t + (words (3 ^ (t + 1)) (U (hh t) x)).card) ≤ U (JJ t) x := by
  let h := hh t
  let L := 3 ^ (t + 1)
  let J := JJ t
  let q := x / 2 ^ h
  have hJL : J = h + L := J_eq t ht
  have hqI := quotient_mem_I t b x ht hb hx hmod
  have hqge : 2 ^ L ≤ q := (Finset.mem_Ico.mp hqI).1
  have hform := Uh_formula t b x hb hx hmod
  have hzge : 2 ^ L * 3 ^ t ≤ U h x := by
    rw [hform]
    have h1 : 2 ^ L * 3 ^ t ≤ 3 ^ t * q := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hqge
    exact h1.trans (Nat.le_add_left _ _)
  have hblk := (LingzeCensus.block L (U h x) (3 ^ t)).1 hzge
  have hK : LingzeCensus.K L (U h x) = (words L (U h x)).card := rfl
  rw [hK] at hblk
  have hpow : 3 ^ (words L (U h x)).card * 3 ^ t = 3 ^ (t + (words L (U h x)).card) := by
    rw [Nat.mul_comm, ← pow_add]
  have hUL : U J x = U L (U h x) := by
    rw [hJL]
    exact U_add h L x
  change 3 ^ (words L (U h x)).card * 3 ^ t ≤ U L (U h x) at hblk
  rw [← hUL] at hblk
  rwa [← hpow]
lemma index_forward (c : ℝ) (hc : 0 ≤ c)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      ∃ b : ℕ, VV t b ∧ LL t b ≤ (c + ε) * (t : ℝ) ^ 2 * Real.log 3) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      Real.log (1 + (H j : ℝ)) ≤ ((1 + c) / 2 + ε) * Real.log (j : ℝ) := by
  classical
  intro ε he
  let e0 : ℝ := ε / 16
  have he0 : 0 < e0 := by positivity
  obtain ⟨Nrow, hrow⟩ := hL e0 he0
  let cp : ℝ := 1 + c + 2 * e0
  have hcp : 0 < cp := by dsimp [cp]; nlinarith
  have hinv := CycleTail.inverse (c := cp) (ε := ε / 4) hcp (by positivity)
  rw [Filter.eventually_atTop] at hinv
  obtain ⟨J0, hJ0⟩ := hinv
  obtain ⟨V0, hV0⟩ := exists_nat_ge (2 / e0)
  obtain ⟨M0, hM0⟩ := exists_nat_ge (108 * cp)
  let T0 := max (max (max Nrow V0) (max J0 M0)) 3
  have hTrow : Nrow ≤ T0 := by dsimp [T0]; omega
  have hTV : V0 ≤ T0 := by dsimp [T0]; omega
  have hTJ : J0 ≤ T0 := by dsimp [T0]; omega
  have hTM : M0 ≤ T0 := by dsimp [T0]; omega
  have hT3 : 3 ≤ T0 := by dsimp [T0]; omega
  have hd_bound : ∀ t : ℕ, T0 ≤ t →
      (D (JJ t) : ℝ) ≤ (1 + c + ε / 2) * (t : ℝ) := by
    intro t htT
    have htrow : Nrow ≤ t := le_trans hTrow htT
    have ht2 : 2 ≤ t := by omega
    have ht3 : 3 ≤ t := le_trans hT3 htT
    have htV : (2 / e0) ≤ (t : ℝ) :=
      le_trans (by exact_mod_cast hV0) (by exact_mod_cast le_trans hTV htT)
    have htV' : 2 ≤ e0 * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left htV he0.le
      field_simp [he0.ne'] at this
      linarith only [this]
    obtain ⟨bt, hbtV, hbtL⟩ := hrow t htrow
    have hlogFt := log_FF_le_K t bt (c + e0) ht2 hbtL
    have hQt : Real.log (FF t bt : ℝ) ≤ cp * (t : ℝ) ^ 2 * Real.log 3 := by
      have htpos : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have h2v : 2 * (t : ℝ) * Real.log 3 ≤ e0 * (t : ℝ) ^ 2 * Real.log 3 := by
        have := mul_le_mul_of_nonneg_right htV' (by positivity : (0 : ℝ) ≤ (t : ℝ) * Real.log 3)
        nlinarith only [this]
      dsimp [cp]
      nlinarith only [hlogFt, h2v]
    have hcoarse : D (JJ t) ≤ 9 * cp * t ^ 2 := by
      let s := 2 * t + 3
      have hsrow : Nrow ≤ s := by omega
      obtain ⟨bs, hbsV, hbsL⟩ := hrow s hsrow
      have hs2 : 2 ≤ s := by omega
      have hsV' : 2 ≤ e0 * (s : ℝ) := by
        have hsge : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show t ≤ s by omega)
        have hm := mul_le_mul_of_nonneg_left hsge he0.le
        nlinarith only [htV', hm]
      have hlogFs := log_FF_le_K s bs (c + e0) hs2 hbsL
      have hQs : Real.log (FF s bs : ℝ) ≤ cp * (s : ℝ) ^ 2 * Real.log 3 := by
        have h2v : 2 * (s : ℝ) * Real.log 3 ≤ e0 * (s : ℝ) ^ 2 * Real.log 3 := by
          have := mul_le_mul_of_nonneg_right hsV' (by positivity : (0 : ℝ) ≤ (s : ℝ) * Real.log 3)
          nlinarith only [this]
        dsimp [cp]
        nlinarith only [hlogFs, h2v]
      let Es := Nat.log 3 (FF s bs)
      have hElog : (Es : ℝ) * Real.log 3 ≤ Real.log (FF s bs : ℝ) := by
        have hpow : 3 ^ Es ≤ FF s bs := Nat.pow_log_le_self 3 (by unfold FF RR; positivity)
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((3 ^ Es : ℕ) : ℝ))
          (by exact_mod_cast hpow : ((3 ^ Es : ℕ) : ℝ) ≤ (FF s bs : ℝ))
        simpa [Nat.cast_pow, Real.log_pow] using h
      have hEs : (Es : ℝ) ≤ cp * (s : ℝ) ^ 2 := by
        have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
        exact le_of_mul_le_mul_right (hElog.trans hQs) hl3
      have hdE : D (JJ t) ≤ Es := by
        by_cases hd0 : D (JJ t) = 0
        · rw [hd0]; exact Nat.zero_le _
        have hdpos : 0 < D (JJ t) := Nat.pos_of_ne_zero hd0
        have hd2 : D (JJ t) ≤ 2 * JJ t :=
          (Conjectures.Collatz.ScaleEnvelope (JJ t)).2.2
        have hJ27 : 27 * JJ t = 3 ^ (2 * t + 3) := by
          unfold JJ
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
          rw [pow_add, pow_mul]
          norm_num
          ring
        have h12s : 12 * D (JJ t) ≤ 3 ^ s := by
          have hsge : 3 ^ (2 * t + 3) ≤ 3 ^ s :=
            Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
          have h1 : 12 * D (JJ t) ≤ 24 * JJ t := by omega
          have h2 : 24 * JJ t ≤ 27 * JJ t := by
            have : 0 ≤ 3 * JJ t := Nat.zero_le _
            omega
          omega
        have hlow := CensusTwoRowsProof.lower_profile (3 ^ s) (JJ t) hdpos h12s
        have hAm1 : A (3 ^ s) (JJ t) ≤ A (3 ^ s) (JJ s) :=
          CensusTwoRowsProof.A_mono (by
            unfold JJ
            exact Nat.pow_le_pow_right (by decide : 0 < 9) (by omega))
        have hAm2 : A (3 ^ s) (JJ s) ≤ CensusTwoRowsProof.FF s bs :=
          CensusTwoRowsProof.A_le_F s bs hs2 hbsV
        have hstep : (3 ^ s) ^ D (JJ t) ≤
            CensusTwoRowsProof.FF s bs * (4 * D (JJ t)) ^ D (JJ t) :=
          le_trans hlow (Nat.mul_le_mul_right _ (le_trans hAm1 hAm2))
        have hpow12 : (12 * D (JJ t)) ^ D (JJ t) ≤ (3 ^ s) ^ D (JJ t) :=
          Nat.pow_le_pow_left h12s _
        have hmul : 3 ^ D (JJ t) * (4 * D (JJ t)) ^ D (JJ t) ≤
            CensusTwoRowsProof.FF s bs * (4 * D (JJ t)) ^ D (JJ t) := by
          calc 3 ^ D (JJ t) * (4 * D (JJ t)) ^ D (JJ t) =
                (12 * D (JJ t)) ^ D (JJ t) := by
                calc _ = (3 * (4 * D (JJ t))) ^ D (JJ t) :=
                      (mul_pow 3 (4 * D (JJ t)) (D (JJ t))).symm
                  _ = (12 * D (JJ t)) ^ D (JJ t) := by
                      rw [show 3 * (4 * D (JJ t)) = 12 * D (JJ t) by ring]
            _ ≤ (3 ^ s) ^ D (JJ t) := hpow12
            _ ≤ CensusTwoRowsProof.FF s bs * (4 * D (JJ t)) ^ D (JJ t) := hstep
        have hposfac : 0 < (4 * D (JJ t)) ^ D (JJ t) := by
          rcases Nat.eq_zero_or_pos (D (JJ t)) with hz | hp
          · rw [hz]; norm_num
          · exact pow_pos (by positivity) _
        exact Nat.le_log_of_pow_le (by decide : 1 < 3)
          (Nat.le_of_mul_le_mul_right hmul hposfac)
      have hs3 : s ≤ 3 * t := by dsimp [s]; omega
      have hEsNat : (Es : ℝ) ≤ cp * (3 * (t : ℝ)) ^ 2 := by
        have hsr : (s : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hs3
        have hsq : (s : ℝ) ^ 2 ≤ (3 * (t : ℝ)) ^ 2 := by
          nlinarith only [hsr, sq_nonneg ((s : ℝ) - 3 * (t : ℝ))]
        have hc0 : 0 ≤ cp := hcp.le
        nlinarith only [hEs, hsq, hc0]
      have hdR : (D (JJ t) : ℝ) ≤ 9 * cp * (t : ℝ) ^ 2 := by
        have hdER : (D (JJ t) : ℝ) ≤ (Es : ℝ) := by exact_mod_cast hdE
        nlinarith only [hdER, hEsNat]
      exact_mod_cast hdR
    have h12 : 12 * D (JJ t) ≤ 3 ^ t := by
      have htM : (108 * cp : ℝ) ≤ (t : ℝ) :=
        le_trans (by exact_mod_cast hM0) (by exact_mod_cast le_trans hTM htT)
      have hcube := cube_le_three_pow t ht3
      have hcoarseR : (D (JJ t) : ℝ) ≤ 9 * cp * (t : ℝ) ^ 2 := by exact_mod_cast hcoarse
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hreal : (12 : ℝ) * (D (JJ t) : ℝ) ≤ ((3 ^ t : ℕ) : ℝ) := by
        have hcubeR : (t : ℝ) ^ 3 ≤ ((3 ^ t : ℕ) : ℝ) := by exact_mod_cast hcube
        calc (12 : ℝ) * (D (JJ t) : ℝ) ≤ 12 * (9 * cp * (t : ℝ) ^ 2) := by nlinarith only [hcoarseR]
          _ = (108 * cp) * (t : ℝ) ^ 2 := by ring
          _ ≤ (t : ℝ) * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_right htM (by positivity)
          _ = (t : ℝ) ^ 3 := by ring
          _ ≤ ((3 ^ t : ℕ) : ℝ) := hcubeR
      exact_mod_cast hreal
    have hrows2 : (3 ^ t) ^ D (JJ t) ≤ FF t bt * (4 * D (JJ t)) ^ D (JJ t) := by
      by_cases hd0 : D (JJ t) = 0
      · rw [hd0]
        simp only [pow_zero, mul_one]
        have hpos : 0 < FF t bt := by unfold FF RR; positivity
        omega
      · have hdpos : 0 < D (JJ t) := Nat.pos_of_ne_zero hd0
        have hlow := CensusTwoRowsProof.lower_profile (3 ^ t) (JJ t) hdpos h12
        have hA := CensusTwoRowsProof.A_le_F t bt ht2 hbtV
        exact le_trans hlow (Nat.mul_le_mul_right _ hA)
    have hlogjt : Real.log ((3 ^ t : ℕ) : ℝ) = (t : ℝ) * Real.log 3 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    have hupperQ : Real.log 3 * Real.log (FF t bt : ℝ) ≤
        cp * (Real.log ((3 ^ t : ℕ) : ℝ)) ^ 2 := by
      rw [hlogjt]
      have hl3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
      have hmul := mul_le_mul_of_nonneg_left hQt hl3
      nlinarith only [hmul]
    have hlowQ : (D (JJ t) : ℝ) *
        (Real.log ((3 ^ t : ℕ) : ℝ) - Real.log (4 * (D (JJ t) : ℝ))) ≤
          Real.log (FF t bt : ℝ) := by
      have hl := log_lower_of_rows t bt (D (JJ t)) hrows2
      linarith only [hl, hlogjt]
    have hjge : J0 ≤ 3 ^ t := le_trans (le_trans hTJ htT) (le_three_pow t)
    have hinv_t := (hJ0 (3 ^ t) hjge).2 (D (JJ t)) (Real.log (FF t bt : ℝ)) h12 hlowQ hupperQ
    rw [hlogjt] at hinv_t
    have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hcalc : ((D (JJ t) : ℝ) + 1) * Real.log 3 ≤
        ((cp + ε / 4) * (t : ℝ)) * Real.log 3 := by
      calc ((D (JJ t) : ℝ) + 1) * Real.log 3 ≤ (cp + ε / 4) * ((t : ℝ) * Real.log 3) := hinv_t
        _ = ((cp + ε / 4) * (t : ℝ)) * Real.log 3 := by ring
    have hdiv : ((D (JJ t) : ℝ) + 1) ≤ (cp + ε / 4) * (t : ℝ) :=
      le_of_mul_le_mul_right hcalc hl3pos
    have hcoef : cp + ε / 4 = 1 + c + 3 * ε / 8 := by dsimp [cp, e0]; ring
    rw [hcoef] at hdiv
    have hdlin : (D (JJ t) : ℝ) ≤ (1 + c + ε / 2) * (t : ℝ) := by
      have hε0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hle1 : (D (JJ t) : ℝ) ≤ (D (JJ t) : ℝ) + 1 := by linarith
      have h3e : 3 * ε / 8 ≤ ε / 2 := by nlinarith
      nlinarith only [hle1, hdiv, h3e, hε0]
    exact hdlin
  let Kc : ℝ := (1 + c + ε / 2) * Real.log 3 + Real.log 3
  have hKnon : 0 ≤ Kc := by dsimp [Kc]; positivity
  have htend : Filter.Tendsto (fun j : ℕ => Real.log (j : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := htend.eventually (Filter.eventually_ge_atTop (2 * Kc / ε))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨Nlog, hNlog⟩ := hev
  let N := max (9 ^ T0) Nlog
  refine ⟨N, ?_⟩
  intro j hj
  have hj9 : 9 ^ T0 ≤ j := le_trans (le_max_left _ _) hj
  have hjlog : 2 * Kc / ε ≤ Real.log (j : ℝ) := hNlog j (le_trans (le_max_right _ _) hj)
  have hjpos : 0 < j := by
    have : 0 < 9 ^ T0 := by positivity
    omega
  let t := Nat.log 9 j + 1
  have htT : T0 ≤ t := by
    have hlog9 : T0 ≤ Nat.log 9 j := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 9)
      exact hj9
    dsimp [t]
    omega
  have hdt := hd_bound t htT
  have hJle : j ≤ 9 ^ t := by
    have hlt : j < 9 ^ t := Nat.lt_pow_succ_log_self (by decide : 1 < 9) j
    omega
  have hHle : H j ≤ H (9 ^ t) := H_mono hJle
  have hlogH : Real.log (1 + (H j : ℝ)) ≤
      Real.log (1 + (H (9 ^ t) : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (by omega : 1 + H j ≤ 1 + H (9 ^ t))
  have hHpow : Real.log (1 + (H (9 ^ t) : ℝ)) ≤
      ((D (9 ^ t) : ℝ) + 1) * Real.log 3 := by
    have hpowlt : 4 * H (9 ^ t) < 3 ^ (D (9 ^ t) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
    have hle1 : 1 + H (9 ^ t) ≤ 3 ^ (D (9 ^ t) + 1) := by
      by_cases hz : H (9 ^ t) = 0
      · rw [hz]
        norm_num
        exact Nat.one_le_pow _ _ (by decide : 0 < 3)
      · have hp : 0 < H (9 ^ t) := Nat.pos_of_ne_zero hz
        omega
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((1 + H (9 ^ t) : ℕ) : ℝ))
      (by exact_mod_cast hle1 : ((1 + H (9 ^ t) : ℕ) : ℝ) ≤ ((3 ^ (D (9 ^ t) + 1) : ℕ) : ℝ))
    push_cast at h
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have htbound : (t : ℝ) ≤ Real.log (j : ℝ) / Real.log 9 + 1 := by
    have hpowlog : (Nat.log 9 j : ℝ) ≤ Real.log (j : ℝ) / Real.log 9 := by
      have hpow : 9 ^ Nat.log 9 j ≤ j := Nat.pow_log_le_self 9 hjpos.ne'
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((9 ^ Nat.log 9 j : ℕ) : ℝ))
        (by exact_mod_cast hpow : ((9 ^ Nat.log 9 j : ℕ) : ℝ) ≤ (j : ℝ))
      have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num : (1 : ℝ) < 9)
      have hlog9 : Real.log ((9 ^ Nat.log 9 j : ℕ) : ℝ) =
          (Nat.log 9 j : ℝ) * Real.log 9 := by
        rw [Nat.cast_pow, Real.log_pow]
        push_cast
        ring
      rw [hlog9] at hlog
      exact (le_div_iff₀ hl9).mpr hlog
    have htlog : (t : ℝ) = (Nat.log 9 j : ℝ) + 1 := by dsimp [t]; push_cast; ring
    rw [htlog]
    linarith only [hpowlog]
  have hlog9eq : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have htlin : (t : ℝ) * Real.log 3 ≤ Real.log (j : ℝ) / 2 + Real.log 3 := by
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have h := mul_le_mul_of_nonneg_left htbound hl3.le
    have hdiv : Real.log (j : ℝ) / Real.log 9 = Real.log (j : ℝ) / (2 * Real.log 3) := by rw [hlog9eq]
    rw [hdiv] at h
    have hsimp : Real.log 3 * (Real.log (j : ℝ) / (2 * Real.log 3) + 1) =
        Real.log (j : ℝ) / 2 + Real.log 3 := by
      field_simp [hl3.ne']
    nlinarith only [h, hsimp]
  have hcoefnon : 0 ≤ 1 + c + ε / 2 := by positivity
  have hstep1 : Real.log (1 + (H (9 ^ t) : ℝ)) ≤
      (1 + c + ε / 2) * (Real.log (j : ℝ) / 2 + Real.log 3) + Real.log 3 := by
    have hdR : (D (9 ^ t) : ℝ) ≤ (1 + c + ε / 2) * (t : ℝ) := by
      simpa [JJ] using hdt
    have hmul := mul_le_mul_of_nonneg_left htlin (by positivity : 0 ≤ 1 + c + ε / 2)
    have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hmulD := mul_le_mul_of_nonneg_right hdR hl3pos.le
    nlinarith only [hHpow, hmulD, hmul]
  have hmain : Real.log (1 + (H j : ℝ)) ≤
      ((1 + c) / 2 + ε) * Real.log (j : ℝ) := by
    have hconst : Kc ≤ (ε / 2) * Real.log (j : ℝ) := by
      have := (div_le_iff₀ he).mp hjlog
      linarith only [this]
    have hlogjnon : 0 ≤ Real.log (j : ℝ) := by
      have := le_trans (by positivity : 0 ≤ 2 * Kc / ε) hjlog
      linarith
    have hstep1' : Real.log (1 + (H (9 ^ t) : ℝ)) ≤
        ((1 + c) / 2 + ε / 4) * Real.log (j : ℝ) + Kc := by
      have hEq : ((1 + c) / 2 + ε / 4) * Real.log (j : ℝ) + Kc =
          (1 + c + ε / 2) * (Real.log (j : ℝ) / 2 + Real.log 3) + Real.log 3 := by
        dsimp [Kc]
        ring
      rwa [hEq]
    have hmid : Real.log (1 + (H j : ℝ)) ≤
        ((1 + c) / 2 + ε / 4) * Real.log (j : ℝ) + Kc := hlogH.trans hstep1'
    have hlast : ((1 + c) / 2 + ε / 4) * Real.log (j : ℝ) + Kc ≤
        ((1 + c) / 2 + ε) * Real.log (j : ℝ) := by
      nlinarith only [hconst, hlogjnon, he]
    exact hmid.trans hlast
  exact hmain
lemma index_backward (c : ℝ) (hc : 0 ≤ c)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      Real.log (1 + (H j : ℝ)) ≤ ((1 + c) / 2 + ε) * Real.log (j : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∀ b : ℕ, VV t b →
      LL t b ≤ (c + ε) * (t : ℝ) ^ 2 * Real.log 3 := by
  classical
  intro ε he
  let εH : ℝ := ε / 16
  have hεH : 0 < εH := by positivity
  let δ : ℝ := 3 * εH
  have hδ : 0 < δ := by positivity
  obtain ⟨NH, hNH⟩ := hH εH hεH
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  obtain ⟨T1, hT1⟩ := exists_nat_ge ((Real.log 4 / Real.log 3) / εH)
  let m : ℝ := ε / 2 - δ
  have hm : 0 < m := by dsimp [m, δ, εH]; linarith
  obtain ⟨T2, hT2⟩ := exists_nat_ge ((c + δ) / m)
  obtain ⟨T3, hT3⟩ := exists_nat_ge (2 * (c + δ + 1) / (ε * Real.log 3))
  let T := max (max NH T1) (max (max T2 T3) 3)
  have hTN : NH ≤ T := by dsimp [T]; omega
  have hTT1 : T1 ≤ T := by dsimp [T]; omega
  have hTT2 : T2 ≤ T := by dsimp [T]; omega
  have hTT3 : T3 ≤ T := by dsimp [T]; omega
  have hT3le : 3 ≤ T := by dsimp [T]; omega
  refine ⟨T, ?_⟩
  intro t htT b hb
  have ht2 : 2 ≤ t := by omega
  have ht3 : 3 ≤ t := le_trans hT3le htT
  let J := JJ t
  let h := hh t
  let L := 3 ^ (t + 1)
  have hJL : J = h + L := J_eq t ht2
  have hJpow : (9 : ℕ) ^ t = J := rfl
  have hJlog : Real.log (J : ℝ) = 2 * (t : ℝ) * Real.log 3 := by
    dsimp [J, JJ]
    rw [Nat.cast_pow]
    change Real.log ((9 : ℝ) ^ t) = 2 * (t : ℝ) * Real.log 3
    rw [Real.log_pow]
    have h9log : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h9log]
    ring
  have hJge : NH ≤ J := by
    have htN : NH ≤ t := le_trans hTN htT
    have htJ : t ≤ J := by
      dsimp [J, JJ]
      exact le_trans (le_three_pow t) (Nat.pow_le_pow_left (by norm_num : 3 ≤ 9) t)
    omega
  have hHbound := hNH J hJge
  have hD_bound : (D J : ℝ) ≤ (1 + c + δ) * (t : ℝ) := by
    by_cases hz : H J = 0
    · have hD0 : D J = 0 := by dsimp [D]; rw [hz]; simp
      rw [hD0]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hcoef : 0 ≤ 1 + c + δ := by positivity
      exact mul_nonneg hcoef ht0
    · have hHpos : 0 < H J := Nat.pos_of_ne_zero hz
      have hDlog : (D J : ℝ) * Real.log 3 ≤ Real.log (4 * (H J : ℝ)) := by
        have hpow : 3 ^ D J ≤ 4 * H J := Nat.pow_log_le_self 3 (by positivity)
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((3 ^ D J : ℕ) : ℝ))
          (by exact_mod_cast hpow : ((3 ^ D J : ℕ) : ℝ) ≤ ((4 * H J : ℕ) : ℝ))
        push_cast at h
        rw [Real.log_pow] at h
        norm_num at h
        exact h
      have hlog4H : Real.log (4 * (H J : ℝ)) = Real.log 4 + Real.log (H J : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity : (H J : ℝ) ≠ 0)]
      have hlogHle : Real.log (H J : ℝ) ≤ Real.log (1 + (H J : ℝ)) := by
        apply Real.log_le_log (by positivity)
        linarith only [hHpos]
      have hK : Real.log (1 + (H J : ℝ)) ≤ ((1 + c) / 2 + εH) * (2 * (t : ℝ) * Real.log 3) := by
        simpa [hJlog] using hHbound
      have hT1r : Real.log 4 / Real.log 3 ≤ εH * (t : ℝ) := by
        have hle : (Real.log 4 / Real.log 3) / εH ≤ (T1 : ℝ) := by exact_mod_cast hT1
        have hT1t : (T1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans hTT1 htT
        have hmul : Real.log 4 / Real.log 3 ≤ (T1 : ℝ) * εH := by
          have := mul_le_mul_of_nonneg_right hle hεH.le
          rwa [div_mul_cancel₀ _ hεH.ne'] at this
        have hmul2 : (T1 : ℝ) * εH ≤ (t : ℝ) * εH :=
          mul_le_mul_of_nonneg_right hT1t hεH.le
        exact hmul.trans (by simpa [mul_comm] using hmul2)
      have hmul4 : Real.log 4 ≤ εH * (t : ℝ) * Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hT1r hl3.le
        field_simp [hl3.ne'] at this
        linarith only [this]
      have htotal : (D J : ℝ) * Real.log 3 ≤
          ((1 + c + 3 * εH) * (t : ℝ)) * Real.log 3 := by
        rw [hlog4H] at hDlog
        have hcoef2 : (1 + c + 3 * εH) = (1 + c + 2 * εH) + εH := by ring
        rw [hcoef2]
        nlinarith only [hDlog, hlogHle, hK, hmul4]
      have hdiv := le_of_mul_le_mul_right htotal hl3
      dsimp [δ] at hdiv ⊢
      linarith only [hdiv]
  let W := D J - t
  have hWle : (W : ℝ) ≤ (c + δ) * (t : ℝ) := by
    have hDr : (D J : ℝ) ≤ (1 + c + δ) * (t : ℝ) := hD_bound
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
    by_cases hDt : t ≤ D J
    · have hWcast : (W : ℝ) = (D J : ℝ) - (t : ℝ) := by
        dsimp [W]
        rw [Nat.cast_sub hDt]
      rw [hWcast]
      nlinarith only [hDr]
    · have hW0 : W = 0 := by dsimp [W]; omega
      rw [hW0]
      have hcoef : 0 ≤ c + δ := by positivity
      exact mul_nonneg hcoef ht0
  let Aset := (I J).filter (fun x => x % (2 ^ h) = b ∧ Y J (U J x) = true)
  have hRR : RR t b = Aset.card := rfl
  have hYupper : ∀ x ∈ Aset, U J x ≤ 4 * H J := by
    intro x hx
    obtain ⟨hxI, hmod, hY⟩ := Finset.mem_filter.mp hx
    have hlow := endpoint_lower t b x ht2 hb hxI hmod
    have hY4 := Y_le_four J (U J x) hY
    have hinfo := y_info hY
    have h9le : 9 ≤ 3 ^ t := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) ht2
      norm_num at this ⊢
      exact this
    have hU2pos : 0 < U 2 (U J x) := (pb.mp hinfo.1).1
    have hU2gt : 2 < U 2 (U J x) := by
      have hsum : 9 ≤ 4 * U 2 (U J x) := le_trans h9le (le_trans hlow hY4)
      omega
    have hU2H := (Conjectures.Collatz.ScaleEnvelope J).1 (U 2 (U J x)) hU2gt hinfo.1
    exact le_trans hY4 (Nat.mul_le_mul_left 4 hU2H)
  let f := fun x => words L (U h x)
  have hsub : Aset.image f ⊆
      (Finset.range L).powerset.filter (fun S => S.card ≤ W) := by
    intro S hS
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hxI, hmod, hY⟩ := Finset.mem_filter.mp hxA
    have hlow := suffix_endpoint_lower t b x ht2 hb hxI hmod
    have hyup := hYupper x hxA
    have hDpow : 4 * H J < 3 ^ (D J + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
    have hDge : t ≤ D J := by
      by_contra hlt
      have hpowlt : 3 ^ (t + (words L (U h x)).card) < 3 ^ (D J + 1) :=
        lt_of_le_of_lt (le_trans hlow hyup) hDpow
      have hexp : t + (words L (U h x)).card < D J + 1 :=
        Nat.pow_lt_pow_iff_right (by decide : 1 < 3) |>.mp hpowlt
      omega
    have hKle : (words L (U h x)).card ≤ W := by
      have hpowlt : 3 ^ (t + (words L (U h x)).card) < 3 ^ (D J + 1) :=
        lt_of_le_of_lt (le_trans hlow hyup) hDpow
      have hexp : t + (words L (U h x)).card < D J + 1 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpowlt
      dsimp [W]
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hKle⟩
  have hinj : Set.InjOn f (Aset : Set ℕ) := by
    intro x hx x' hx' hcode
    obtain ⟨hxI, hmod, hY⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx'I, hmod', hY'⟩ := Finset.mem_filter.mp hx'
    let q := x / 2 ^ h
    let q' := x' / 2 ^ h
    have hzmod : Nat.ModEq (2 ^ L) (U h x) (U h x') := by
      exact words_mod L (U h x) (U h x') hcode
    have hform := Uh_formula t b x hb hxI hmod
    have hform' := Uh_formula t b x' hb hx'I hmod'
    change U h x = U h b + 3 ^ t * q at hform
    change U h x' = U h b + 3 ^ t * q' at hform'
    rw [hform, hform'] at hzmod
    have hzmul : 3 ^ t * q ≡ 3 ^ t * q' [MOD 2 ^ L] :=
      Nat.ModEq.add_left_cancel' (U h b) hzmod
    have hcop : Nat.Coprime (2 ^ L) (3 ^ t) :=
      ((show Nat.Coprime 2 3 by decide).pow_left L).pow_right t
    have hqmod : q ≡ q' [MOD 2 ^ L] :=
      Nat.ModEq.cancel_left_of_coprime hcop hzmul
    have hqI := quotient_mem_I t b x ht2 hb hxI hmod
    have hqI' := quotient_mem_I t b x' ht2 hb hx'I hmod'
    have hqq : q = q' := by
      have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      rcases le_total q q' with hle | hle
      · have hdvd : 2 ^ L ∣ q' - q := (Nat.modEq_iff_dvd' hle).mp hqmod
        have hlt : q' - q < 2 ^ L := by
          have h1 := (Finset.mem_Ico.mp hqI).1
          have h2 := (Finset.mem_Ico.mp hqI').2
          rw [h2L] at h2
          exact diff_lt_pow_two h1 h2 hle
        have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hdvd : 2 ^ L ∣ q - q' := (Nat.modEq_iff_dvd' hle).mp hqmod.symm
        have hlt : q - q' < 2 ^ L := by
          have h1 := (Finset.mem_Ico.mp hqI).2
          have h2 := (Finset.mem_Ico.mp hqI').1
          rw [h2L] at h1
          exact diff_lt_pow_two h2 h1 hle
        have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    have hxsplit : x = b + 2 ^ h * q := by
      have hdm := Nat.div_add_mod x (2 ^ h)
      rw [hmod] at hdm
      dsimp [q]
      omega
    have hx'split : x' = b + 2 ^ h * q' := by
      have hdm := Nat.div_add_mod x' (2 ^ h)
      rw [hmod'] at hdm
      dsimp [q']
      omega
    rw [hxsplit, hx'split, hqq]
  have hcount : RR t b ≤ (W + 1) * L ^ W := by
    rw [hRR]
    calc Aset.card = (Aset.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range L).powerset.filter (fun S => S.card ≤ W)).card :=
        Finset.card_le_card hsub
      _ ≤ (W + 1) * L ^ W := card_powerset_low L W (by positivity)
  have hLpos : 0 < L := by positivity
  have hlogL : Real.log (L : ℝ) = ((t : ℝ) + 1) * Real.log 3 := by
    dsimp [L]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hT2r : (c + δ) / m ≤ (t : ℝ) := by
    exact le_trans (by exact_mod_cast hT2) (by exact_mod_cast le_trans hTT2 htT)
  have hT3r : 2 * (c + δ + 1) / (ε * Real.log 3) ≤ (t : ℝ) := by
    exact le_trans (by exact_mod_cast hT3) (by exact_mod_cast le_trans hTT3 htT)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hlogW : Real.log ((W : ℝ) + 2) ≤ (ε / 2) * (t : ℝ) ^ 2 * Real.log 3 := by
    have hlogle : Real.log ((W : ℝ) + 2) ≤ (W : ℝ) + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (W : ℝ) + 2 by positivity)
      linarith only [this]
    have hlin : (W : ℝ) + 1 ≤ (c + δ) * (t : ℝ) + 1 := by linarith only [hWle]
    have hquad : (c + δ) * (t : ℝ) + 1 ≤ (ε / 2) * (t : ℝ) ^ 2 * Real.log 3 := by
      have hmul := (div_le_iff₀ (by positivity : 0 < ε * Real.log 3)).mp hT3r
      have h1 : (c + δ) * (t : ℝ) + 1 ≤ (c + δ + 1) * (t : ℝ) := by nlinarith only [ht1]
      have h2 : (c + δ + 1) * (t : ℝ) ≤ ((ε * Real.log 3) / 2) * (t : ℝ) ^ 2 := by
        nlinarith only [hmul, ht1]
      nlinarith only [h1, h2]
    linarith only [hlogle, hlin, hquad]
  have hWlog : (W : ℝ) * Real.log (L : ℝ) ≤ (c + ε / 2) * (t : ℝ) ^ 2 * Real.log 3 := by
    have hml := (div_le_iff₀ hm).mp hT2r
    have hmul := mul_le_mul_of_nonneg_left hml hm.le
    field_simp [hm.ne'] at hmul
    have hmul' : c + δ ≤ m * (t : ℝ) := by simpa [mul_comm] using hmul
    have hstep : (c + δ) * ((t : ℝ) + 1) ≤ (c + ε / 2) * (t : ℝ) := by
      dsimp [m] at hmul'
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      nlinarith only [hmul', ht0]
    calc (W : ℝ) * Real.log (L : ℝ) = (W : ℝ) * (((t : ℝ) + 1) * Real.log 3) := by rw [hlogL]
      _ ≤ ((c + δ) * (t : ℝ)) * (((t : ℝ) + 1) * Real.log 3) := by
          apply mul_le_mul_of_nonneg_right hWle
          positivity
      _ = (c + δ) * ((t : ℝ) + 1) * (t : ℝ) * Real.log 3 := by ring
      _ ≤ (c + ε / 2) * (t : ℝ) * (t : ℝ) * Real.log 3 := by
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ (t : ℝ) * Real.log 3)
          nlinarith only [this]
      _ = (c + ε / 2) * (t : ℝ) ^ 2 * Real.log 3 := by ring
  have hRlog : LL t b ≤ Real.log ((((W + 1) * L ^ W + 1 : ℕ) : ℝ)) := by
    dsimp [LL]
    have hleNat : 1 + RR t b ≤ (W + 1) * L ^ W + 1 := by omega
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((1 + RR t b : ℕ) : ℝ))
      (by exact_mod_cast hleNat : ((1 + RR t b : ℕ) : ℝ) ≤
        (((W + 1) * L ^ W + 1 : ℕ) : ℝ))
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hfinal_log : Real.log ((((W + 1) * L ^ W + 1 : ℕ) : ℝ)) ≤
      Real.log ((W : ℝ) + 2) + (W : ℝ) * Real.log (L : ℝ) := by
    have hcast : (((W + 1) * L ^ W + 1 : ℕ) : ℝ) = ((W : ℝ) + 1) * (L : ℝ) ^ W + 1 := by
      push_cast
      ring
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity : L ≠ 0))
    have hpos : (0 : ℝ) < ((W : ℝ) + 1) * (L : ℝ) ^ W + 1 := by positivity
    have hpowpos : (0 : ℝ) < (L : ℝ) ^ W := by positivity
    have hle : ((W : ℝ) + 1) * (L : ℝ) ^ W + 1 ≤ ((W : ℝ) + 2) * (L : ℝ) ^ W := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ W := one_le_pow₀ hL1 (n := W)
      nlinarith only [h1]
    have h := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) hpowpos.ne', Real.log_pow] at h
    simpa [hcast] using h
  calc LL t b ≤ Real.log ((((W + 1) * L ^ W + 1 : ℕ) : ℝ)) := hRlog
    _ ≤ Real.log ((W : ℝ) + 2) + (W : ℝ) * Real.log (L : ℝ) := hfinal_log
    _ ≤ (ε / 2) * (t : ℝ) ^ 2 * Real.log 3 + (c + ε / 2) * (t : ℝ) ^ 2 * Real.log 3 :=
      by nlinarith only [hlogW, hWlog]
    _ = (c + ε) * (t : ℝ) ^ 2 * Real.log 3 := by ring
end SparseProof
theorem Conjectures.Collatz.CensusPrefixIndex : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let L : ℕ → ℕ → ℝ := fun t b => Real.log (1 + (R t b : ℝ)); ∀ c : ℝ, 0 ≤ c → (((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∃ b : ℕ, V t b ∧ L t b ≤ ((c + ε) * (t : ℝ) ^ 2 * Real.log 3)) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log (1 + (H j : ℝ)) ≤ ((1 + c) / 2 + ε) * Real.log (j : ℝ))) ∧ ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∀ b : ℕ, V t b → L t b ≤ ((c + ε) * (t : ℝ) ^ 2 * Real.log 3)) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log (1 + (H j : ℝ)) ≤ ((1 + c) / 2 + ε) * Real.log (j : ℝ)))))) := by
  classical
  dsimp only
  intro c hc
  constructor
  · constructor
    · intro h
      exact SparseProof.index_forward c hc h
    · intro h
      intro ε he
      obtain ⟨N, hN⟩ := SparseProof.index_backward c hc h ε he
      refine ⟨max N 3, fun t ht => ?_⟩
      have htN : N ≤ t := le_trans (le_max_left _ _) ht
      have ht3 : 3 ≤ t := le_trans (le_max_right N 3) ht
      have ht2 : 2 ≤ t := by omega
      obtain ⟨b, hb⟩ := SparseProof.exists_VV t ht2
      exact ⟨b, hb, hN t htN b hb⟩
  · constructor
    · intro hall
      apply SparseProof.index_forward c hc
      intro ε he
      obtain ⟨N, hN⟩ := hall ε he
      refine ⟨max N 2, fun t ht => ?_⟩
      have htN : N ≤ t := le_trans (le_max_left _ _) ht
      have ht2 : 2 ≤ t := le_trans (le_max_right N 2) ht
      obtain ⟨b, hb⟩ := SparseProof.exists_VV t ht2
      exact ⟨b, hb, hN t htN b hb⟩
    · intro h
      exact SparseProof.index_backward c hc h