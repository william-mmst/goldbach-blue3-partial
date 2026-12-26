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
open Finset
namespace Itinerary
theorem recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a i r))
    (step : ∀ i x, d * U (i+1) x =
      a i (U i x % d) * U i x + b i (U i x % d))
    {n x y : ℕ} (word : ∀ i < n, U i x % d = U i y % d) :
    U 0 x ≡ U 0 y [MOD d^n] := by
  suffices aux : ∀ k i : ℕ, i+k ≤ n → U i x ≡ U i y [MOD d^k] from
    aux n 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro i hi
    have h := (ih (i+1) (by omega)).mul_left' d
    rw [step,step,word i (by omega),← pow_succ'] at h
    exact Nat.ModEq.cancel_left_of_coprime ((unit _ _).pow_left _)
      (Nat.ModEq.add_right_cancel' _ h)
def code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x % 2 = 1)
theorem binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x % 2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : code U n x = code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z % 2 = 0 then 1 else 3) * U i z + U i z % 2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x % 2 = U i y % 2 := by
    have e : i ∈ code U n x ↔ i ∈ code U n y := by rw [eq]
    simp only [code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h
end Itinerary
open Real
private lemma binaryMoment {s : Finset ℕ} (t : ℕ) (f : ℕ → Finset ℕ)
    (inside : ∀ x ∈ s, f x ⊆ range t) (inj : Set.InjOn f s)
    (b : ℝ) (hb : 0 ≤ b) : (∑ x ∈ s, b^(f x).card) ≤ (1+b)^t := by
  calc
    _ = ∑ v ∈ s.image f, b^v.card :=
      (sum_image (f := fun v => b^v.card) inj).symm
    _ ≤ ∑ v ∈ (range t).powerset, b^v.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hb _)
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_powerset.mpr (inside x hx)
    _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ => b) (range t)).symm
private lemma radicalRate :
    1 < (1 + √3) / √2 ∧ ((1 + √3) / √2)^20 < (2:ℝ)^19 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : √3 ≤ 17321 / 10000 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),a]
    norm_num
  constructor
  · rw [one_lt_div (by positivity)]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sqrt_nonneg 3])
  · have e : ((1+√3)/√2)^2 = 2+√3 := by
      rw [div_pow,b]
      nlinarith
    rw [show 20 = 2*10 from rfl, pow_mul, e]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (add_le_add_right hc 2) 10)
    norm_num
private lemma comparePowers (t w : ℕ) (h : 2^t < 4 * 3^w) : (√2)^t ≤ 2 * (√3)^w := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
    pow_right_comm (√3),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num
  exact_mod_cast h.le
private lemma tailBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ t : ℕ, (((Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (W t x))).card : ℝ) ≤ 4 * r ^ t)) := by
  intro T U O W
  refine ⟨(1 + √3) / √2,radicalRate.1,radicalRate.2,?_⟩
  intro t
  let S := (Icc 1 (2^t)).filter (fun x : ℕ => 2^t < 4*3^(W t x))
  have inj : Set.InjOn (O t) S := by
    intro x hx y hy he
    have h := Itinerary.binary U (fun _ => rfl) (fun _ _ => rfl) t (x := x) (y := y) he
    have a := mem_Icc.mp (mem_filter.mp hx).1
    have b := mem_Icc.mp (mem_filter.mp hy).1
    apply h.eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  have moment := binaryMoment t (O t) (fun _ _ => filter_subset _ _) inj (√3) (by positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change S.card * (√2)^t ≤ _
  calc
    _ = ∑ _x ∈ S, (√2)^t := by simp
    _ ≤ ∑ x ∈ S, 2 * (√3)^(O t x).card :=
      sum_le_sum fun x hx => comparePowers _ _ (mem_filter.mp hx).2
    _ = 2 * ∑ x ∈ S, (√3)^(O t x).card := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul (by norm_num) moment (by positivity) (by positivity)
open Finset
private lemma trajectoryBounds (T : ℕ → ℕ) (U : ℕ → ℕ → ℕ)
    (branch : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (start : ∀ x, U 0 x = x) (step : ∀ j x, U (j+1) x = T (U j x))
    (n x : ℕ) :
    let k := ((range n).filter fun i => U i x % 2 = 1).card
    3^k * x ≤ 2^n * U n x ∧ 2^n * (2*U n x + 1) ≤ 3^k * (2*x + 2^n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    let s := (range n).filter fun i => U i x % 2 = 1
    let m := 3^s.card
    have hm : 1 ≤ m := by unfold m; exact Nat.one_le_pow _ _ (by decide)
    have hd := Nat.mul_le_mul_left (2^n) hm
    have a : m*x ≤ 2^n*U n x := ih.1
    have b : 2^n*(2*U n x+1) ≤ m*(2*x+2^n) := ih.2
    have mem : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
    by_cases h : U n x % 2 = 1
    · have e : 2 * T (U n x) = 3*U n x+1 := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card+1 := by
        rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem mem]
      dsimp only
      rw [f,pow_succ,pow_succ,step]
      change m*3*x ≤ _ ∧ _ ≤ m*3*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e,Nat.zero_le (2^n)]
    · have e : 2 * T (U n x) = U n x := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card := by
        rw [range_add_one,filter_insert,ite_eq_right h]
      dsimp only
      rw [f,pow_succ,step]
      change m*x ≤ _ ∧ _ ≤ m*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e]
theorem Conjectures.Collatz.PeakPoints : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let per : ℕ → Prop := fun x => ∃ k : ℕ, k > 0 ∧ Tn k x = x; ∃ r c : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < c ∧ ∀ t : ℕ, ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ per x) → (s.card : ℝ) ≤ c * r ^ t)) := by
  intro T U per
  obtain ⟨r, hr, rate, tail⟩ := tailBound
  let c := 4*r/(r-1)
  have rp : 0 < r := by linarith
  have cp : 0 < c := div_pos (by positivity) (by linarith)
  have eq : c*(r-1) = 4*r := div_mul_cancel₀ _ (by linarith)
  have it (k x) : U k x = T^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change T (U k x) = _
      rw [ih, Function.iterate_succ_apply']
  have perm (k) : Set.BijOn (U k) {x | per x} {x | per x} := by
    have e : {x | per x} = Function.periodicPts T := by
      ext x
      simp only [Set.mem_ofPred_eq,per,it,Function.mem_periodicPts,Function.IsPeriodicPt,
        Function.IsFixedPt]
    rw [e,show U k = T^[k] from funext (it k)]
    exact (Function.bijOn_periodicPts T).iterate k
  have pos (k x) (hp : 0 < x) : 0 < U k x := by
    induction k with
    | zero => exact hp
    | succ k ih =>
      change 0 < (if U k x % 2 = 0 then U k x / 2 else (3*U k x + 1)/2)
      split <;> omega
  refine ⟨r,c,hr,rate,cp,?_⟩
  intro t
  induction t with
  | zero =>
    intro s hs
    have one : s.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have a := hs x hx
      have b := hs y hy
      simp only [pow_zero] at a b
      omega
    rw [pow_zero,mul_one]
    apply le_trans (b := (1:ℝ)) (by exact_mod_cast one)
    exact (le_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  | succ n ih =>
    intro s hs
    let t := n+1
    let W x := ((range t).filter fun i => U i x % 2 = 1).card
    let bad x := 2^t < 4*3^(W x)
    let good := s.filter fun x => ¬ bad x
    have a : ((s.filter bad).card : ℝ) ≤ 4*r^t := by
      apply le_trans _ (tail t)
      norm_cast
      apply card_le_card
      intro x hx
      obtain ⟨h,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs x h).1,(hs x h).2.1⟩,hb⟩
    have b : (good.card : ℝ) ≤ c*r^n := by
      have hp : (good : Set ℕ) ⊆ {x | per x} := fun x h => (hs x (mem_filter.mp h).1).2.2
      rw [← card_image_iff.mpr ((perm t).injOn.mono hp)]
      apply ih
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx',lo⟩ := mem_filter.mp hx
      obtain ⟨p,u,q⟩ := hs x hx'
      refine ⟨pos t x p,?_,(perm t).mapsTo q⟩
      have tr : 2^t*(2*U t x+1) ≤ 3^(W x)*(2*x+2^t) :=
        (trajectoryBounds T U (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) t x).2
      have ub : 4 * 3^(W x) ≤ 2^t := Nat.le_of_not_gt lo
      have e : 2^t*(2*U t x+1) ≤ 2^t*2^t := calc
        _ ≤ _ := tr
        _ ≤ 3^(W x)*(4*2^t) := Nat.mul_le_mul_left _ (by change x ≤ 2^t at u; omega)
        _ = 4*3^(W x)*2^t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ub
      have v := Nat.le_of_mul_le_mul_left e (by positivity)
      rw [show 2^t = 2^n * 2 from pow_succ 2 n] at v
      omega
    rw [← card_filter_add_card_filter_not (s := s) bad, Nat.cast_add]
    have hsum : ((s.filter bad).card : ℝ) + (good.card : ℝ) ≤ 4*r^t + c*r^n := by
      nlinarith only [a,b]
    have hstep : 4*r^t + c*r^n ≤ c*r^(n+1) := by
      unfold t
      rw [pow_succ]
      nlinarith only [congrArg (· * r^n) eq]
    exact le_trans hsum hstep
open Real Filter Finset
namespace CycleTail
private def run (T : ℕ → ℕ) (n x : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun _ y => T y) n
private lemma add (T : ℕ → ℕ) (i j x : ℕ) :
    run T (i+j) x = run T j (run T i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih
private def periodic (T : ℕ → ℕ) (r x : ℕ) : Bool :=
  decide (0 < x ∧ 0 < ((Icc 1 r).filter (fun i => run T i x = x)).card)
private lemma periods {T : ℕ → ℕ} {r x : ℕ} : periodic T r x = true ↔
    0 < x ∧ ∃ i, 0 < i ∧ i ≤ r ∧ run T i x = x := by
  simp only [periodic,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc]
  simp only [and_assoc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
private def layer (T : ℕ → ℕ) (r y : ℕ) :=
  periodic T r (run T 2 y) && !(periodic T r (T y))
private lemma layer_mono {T : ℕ → ℕ} {r s y : ℕ} (h : r ≤ s)
    (inr : layer T r y = true) : layer T s y = true := by
  simp only [layer,Bool.and_eq_true,Bool.not_eq_true'] at inr ⊢
  obtain ⟨pos,a,pa,ar,per⟩ := periods.mp inr.1
  refine ⟨periods.mpr ⟨pos,a,pa,ar.trans h,per⟩, ?_⟩
  by_contra! back
  have back : periodic T s (T y) = true := by
    cases q : periodic T s (T y) with
    | true => rfl
    | false => exact False.elim (back q)
  obtain ⟨py,b,pb,_,ret⟩ := periods.mp back
  change run T a (run T 1 (T y)) = run T 1 (T y) at per
  have cyc : run T a (T y) = T y := by
    calc
      _ = run T (b+a) (T y) := by rw [add,ret]
      _ = run T (1+a+(b-1)) (T y) := by rw [show b+a=1+a+(b-1) by omega]
      _ = T y := by
        rw [add,add T 1 a,per,←add,show 1+(b-1)=b by omega,ret]
  have q : periodic T r (T y) = true := periods.mpr ⟨py,a,pa,ar,cyc⟩
  exact Bool.false_ne_true (inr.2.symm.trans q)
private def count (T : ℕ → ℕ) (n r : ℕ) :=
  ((Ico (2^n) (2^(n+1))).filter fun x => layer T r (run T n x) = true).card
private lemma count_mono {T : ℕ → ℕ} {n r s : ℕ} (h : r ≤ s) :
    count T n r ≤ count T n s := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,a⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,layer_mono h a⟩
private lemma three : 0 < log 3 := Real.log_pos (by norm_num)
private lemma lower {A j d : ℕ} (pj : 0 < j)
    (h : 0 < d → j^d ≤ A*(4*d)^d) :
    (d:ℝ)*(log j - log (4*d)) ≤ log (1+(A:ℝ)) := by
  by_cases pd : d = 0
  · rw [pd,Nat.cast_zero,zero_mul]
    exact Real.log_nonneg (by simp)
  have pos : 0 < d := by omega
  have est : (j:ℝ)^d ≤ (1+A)*(4*(d:ℝ))^d := by
    have t : (j:ℝ)^d ≤ A*(4*(d:ℝ))^d := by exact_mod_cast h pos
    exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have b := Real.log_le_log (by positivity) est
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at b
  linarith only [b]
private lemma power_loss {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ log (C*t^2) ≤ ε*t := by
  have a : Tendsto (fun t : ℝ => log C/t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have b : Tendsto (fun t : ℝ => log t/t) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have q : Tendsto (fun t : ℝ => log C/t+2*(log t/t)) atTop (nhds 0) := by
    simpa using a.add (b.const_mul 2)
  filter_upwards [eventually_gt_atTop (0:ℝ),q.eventually_le_const pe] with t pt r
  refine ⟨pt,?_⟩
  rw [Real.log_mul pc.ne' (by positivity),Real.log_pow]
  push_cast
  rw [←mul_div_assoc,←add_div] at r
  exact (div_le_iff₀ pt).mp r
private lemma inverse {c ε : ℝ} (pc : 0 < c) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < j ∧ ∀ (d : ℕ) (Q : ℝ), 12*d ≤ j →
      (d:ℝ)*(log j - log (4*d)) ≤ Q → log 3*Q ≤ c*(log j)^2 →
      ((d:ℝ)+1)*log 3 ≤ (c+ε)*log j := by
  have ht : Tendsto (fun j : ℕ => log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u := three
  have loss := power_loss (C:=4*c/(log 3)^2) (ε:=ε/2/(c+ε/2))
    (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually loss,
    ht.eventually (eventually_ge_atTop (log 3/(ε/2)))] with j pj h k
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
  have rough : 4*(d:ℝ) ≤ 4*c/(log 3)^2*(log j)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [b,mul_le_mul_of_nonneg_left a
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) u.le)]
  have fine := (Real.log_le_log (by positivity) rough).trans h.2
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at fine
  have paid : (d:ℝ)*log 3 ≤ (c+ε/2)*log j := by
    apply le_of_mul_le_mul_right _ (show 0 < log j-log (4*d) by linarith only [a,u])
    linarith only [b,mul_le_mul_of_nonneg_right fine pt.le]
  linarith only [paid,late]
end CycleTail
namespace CycleTail
private lemma basic {T : ℕ → ℕ} {r x : ℕ} (h : periodic T r x = true) :
    ∃ p : ℕ, 0 < p ∧ p ≤ r ∧ run T p x = x ∧
      ∀ i, 0 < i → i < p → run T i x ≠ x := by
  classical
  obtain ⟨_,a,ha,ar,ret⟩ := periods.mp h
  have witness : ∃ p, 0 < p ∧ run T p x = x := ⟨a,ha,ret⟩
  exact ⟨Nat.find witness,(Nat.find_spec witness).1,(Nat.find_min' witness ⟨ha,ret⟩).trans ar,
    (Nat.find_spec witness).2,fun i hi lt cyc => Nat.find_min witness lt ⟨hi,cyc⟩⟩
private lemma peak {T : ℕ → ℕ} {p x : ℕ} (hx : 1 ≤ x)
    (hp : 0 < p) (ret : run T p x = x) :
    let z := (range p).sup (fun i => run T i x)
    x ≤ z ∧ 1 ≤ z ∧ run T p z = z := by
  intro z
  have xz : x ≤ z := le_sup (f := fun i => run T i x) (mem_range.mpr hp)
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup (range p) (nonempty_range_iff.mpr hp.ne')
    (fun i => run T i x)
  refine ⟨xz,hx.trans xz,?_⟩
  change z = run T i x at eq
  rw [eq,←add,add_comm i,add,ret]
private lemma top {A d j : ℕ} (pj : 0 < j)
    (zero : d=0 → A=0) (profile : 0 < d → A*d^d ≤ (4*j)^d) :
    log (1+(A:ℝ)) ≤ log 2 + (d:ℝ)*log (4*j) := by
  have le : A ≤ (4*j)^d := by
    by_cases z : d = 0
    · rw [zero z];exact Nat.zero_le _
    have pd := Nat.pos_of_ne_zero z
    exact (Nat.le_mul_of_pos_right A (by positivity : 0 < d^d)).trans (profile pd)
  have e : 1 ≤ (4*j)^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have t : (1:ℝ)+A ≤ 2*(4*(j:ℝ))^d := by
    exact_mod_cast (show 1+A ≤ 2*(4*j)^d by omega)
  have u := Real.log_le_log (by positivity) t
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at u
  exact u
private lemma orbit {T : ℕ → ℕ} (pos : ∀ y, 0 < y → 0 < T y)
    {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (ret : run T p x = x)
    (prim : ∀ i, 0 < i → i < p → run T i x ≠ x) :
    let z := (range p).sup (fun i => run T i x)
    ∃ s : Finset ℕ, s.card = p ∧
      ∀ y ∈ s, 1 ≤ y ∧ y ≤ z ∧ ∃ k, 0 < k ∧ run T k y = y := by
  intro z
  let f := fun i => run T i x
  have inj (i j : ℕ) (hj : j < p) (eq : f i = f j) : j ≤ i := by
    by_contra! lt
    apply prim (i+(p-j)) (by omega) (by omega)
    change run T i x = run T j x at eq
    rw [add,eq,←add,show j+(p-j)=p by omega,ret]
  refine ⟨(range p).image f,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    exact le_antisymm (inj j i (mem_range.mp hi) eq.symm) (inj i j (mem_range.mp hj) eq)
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  refine ⟨?_,le_sup hi,p,hp,?_⟩
  · have val (k) : 0 < run T k x := by
      induction k with
      | zero => exact hx
      | succ k ih => exact pos _ ih
    exact val i
  · dsimp [f]
    rw [←add,add_comm i,add,ret]
private lemma sparse {r c a : ℝ} {K : ℕ} (hr : 1 < r) (hc : 0 < c)
    (ha : 0 < a) (gap : a * log r < log 2) (hk : 0 < K) :
    ∃ B : ℕ, ∀ z p : ℕ, 0 < z → 0 < p →
      log z ≤ a * log ((K*p:ℕ):ℝ) →
      (p:ℝ) ≤ c*r^(Nat.log 2 z + 1) → z ≤ B := by
  have pr : 0 < r := by linarith
  obtain ⟨m,hm⟩ := exists_nat_ge
    (a * (log K + log c + log r) / (log 2 - a * log r))
  refine ⟨2^(m+1),?_⟩
  intro z p pz pp level count
  let t := Nat.log 2 z
  have low := Real.log_le_log (by positivity : (0:ℝ) < 2^t)
    (show (2:ℝ)^t ≤ z by exact_mod_cast Nat.pow_log_le_self 2 pz.ne')
  rw [Real.log_pow] at low
  have up := Real.log_le_log (by positivity) count
  rw [Real.log_mul hc.ne' (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at up
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at level
  have le : (t:ℝ) ≤ m := by
    apply le_trans _ hm
    rw [le_div_iff₀ (sub_pos.mpr gap)]
    dsimp [t] at low ⊢
    linarith only [low,level,mul_le_mul_of_nonneg_left up ha.le]
  have tm : t ≤ m := by exact_mod_cast le
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ tm))
private lemma decouple {r : ℝ} (hr : 1 < r) (gap : r^20 < 2^19) :
    ∃ ε : ℝ, 0 < ε ∧ (20/19 + ε + ε)*log r < log 2 := by
  have pr := Real.log_pos hr
  have strict := Real.log_lt_log (by positivity) gap
  rw [Real.log_pow,Real.log_pow] at strict
  norm_num at strict
  have h : 20/19 < log 2/log r := by rw [lt_div_iff₀ pr];linarith
  obtain ⟨a,lo,hi⟩ := exists_between h
  refine ⟨(a-20/19)/2,by linarith,?_⟩
  rw [show 20/19+(a-20/19)/2+(a-20/19)/2 = a by ring]
  exact (lt_div_iff₀ pr).mp hi
end CycleTail
private theorem degreeBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log 3 * Q j ≤ c * (Real.log (j : ℝ)) ^ 2 → ∀ x p : ℕ, 1 ≤ x → 0 < p → 24 * p ≤ j → Tn p x = x → Real.log (x : ℝ) ≤ (c + ε) * Real.log (j : ℝ))) := by
  classical
  intro T Tn P Y I A Q c ε pc pe
  let H := fun r => ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
  let D := fun r => Nat.log 3 (4*H r)
  obtain ⟨N,late⟩ := eventually_atTop.mp (CycleTail.inverse pc pe)
  refine ⟨N,?_⟩
  intro j jN small x p xp pp long per
  have h := Conjectures.Collatz.ScaleEnvelope p
  have dp : 12*D p ≤ j := by
    have le : D p ≤ 2*p := h.2.2
    omega
  have lower : 0 < D p → j^(D p) ≤ A j j*(4*D p)^(D p) := by
    intro pos
    have mono : A j p ≤ A j j := CycleTail.count_mono (T:=T) (n:=j) (r:=p) (s:=j) (by omega)
    exact ((Conjectures.Collatz.ScaleProfile j p).2.2 pos dp).trans
      (Nat.mul_le_mul_right _ mono)
  have u := late j jN
  have bound := u.2 (D p) (Q j) dp (CycleTail.lower u.1 lower) small
  have high : x < 3^(D p+1) := by
    by_cases tiny : x ≤ 2
    · rw [pow_succ]
      have : 0 < 3^D p := by positivity
      omega
    have hit : P p x = true :=
      (CycleTail.periods (T:=T) (r:=p) (x:=x)).mpr ⟨xp,p,pp,le_rfl,per⟩
    have m : x ≤ H p := h.1 x (by omega) hit
    exact lt_of_le_of_lt (show x ≤ 4*H p by omega)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)
  have w := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast xp)
    (show (x:ℝ) ≤ 3^(D p+1) by exact_mod_cast high.le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at w
  exact w.trans bound
theorem Conjectures.Collatz.ScaleCutoff : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); ((∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Tn p x = x → x ≤ B) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log 3 * Q j ≤ ((20 : ℝ) / 19 + ε) * (Real.log (j : ℝ)) ^ 2)))) := by
  classical
  intro T Tn P Y I A Q
  constructor
  · rintro ⟨B,bounded⟩ ε pe
    let D := Nat.log 3 (4*B)
    obtain ⟨N,hn⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop ((1+2*(D:ℝ))*log 3)))
    refine ⟨max 4 N,?_⟩
    intro j hj
    obtain ⟨large,late⟩ := max_le_iff.mp hj
    have pay : (1+2*(D:ℝ))*log 3 ≤ log j := hn j late
    let z := ((Icc 3 (6^j)).filter (fun w => P j w = true)).sup (fun w => w)
    let d := Nat.log 3 (4*z)
    have cap : z ≤ B := by
      apply Finset.sup_le
      intro w hw
      obtain ⟨pos,p,pp,_,ret⟩ := (CycleTail.periods (T:=T) (r:=j) (x:=w)).mp
        (mem_filter.mp hw).2
      exact bounded w p pos pp ret
    have dD : (d:ℝ) ≤ D := by exact_mod_cast Nat.log_mono_right (b:=3) (Nat.mul_le_mul_left 4 cap)
    have pr := Conjectures.Collatz.ScaleProfile j j
    have env := Conjectures.Collatz.ScaleEnvelope j
    have top : Q j ≤ log 2 + (d:ℝ)*log (4*j) :=
      CycleTail.top (A:=A j j) (d:=d) (by omega) pr.1 (fun pos => pr.2.1 pos env.2.2)
    have l4 := Real.log_le_log (by norm_num) (by exact_mod_cast large : (4:ℝ) ≤ j)
    have l2 : log 2 ≤ log j := (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 4)).trans l4
    have l := Real.log_natCast_nonneg j
    have step : Q j ≤ (1+2*(D:ℝ))*log j := by
      rw [Real.log_mul (by norm_num) (by positivity)] at top
      linarith only [top,l2,mul_le_mul_of_nonneg_left l4 (Nat.cast_nonneg (α:=ℝ) d),
        mul_le_mul_of_nonneg_right dD l]
    have t := mul_le_mul_of_nonneg_left step (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    linarith only [t,mul_le_mul_of_nonneg_right pay l,mul_nonneg pe.le (sq_nonneg (log j)),
      sq_nonneg (log j)]
  intro asymp
  obtain ⟨r,c,hr,hgap,hc,thin⟩ := Conjectures.Collatz.PeakPoints
  obtain ⟨ε,pe,gap⟩ := CycleTail.decouple hr hgap
  obtain ⟨N,large⟩ := asymp ε pe
  obtain ⟨n,pass⟩ := degreeBound (20/19+ε) ε (by positivity) pe
  let K := N+n+24
  have pk : 0 < K := by unfold K;omega
  obtain ⟨B,bound⟩ := CycleTail.sparse hr hc (by positivity) gap pk
  refine ⟨B,?_⟩
  intro x u hx hu loop
  have hit : CycleTail.periodic T u x = true :=
    CycleTail.periods.mpr ⟨hx,u,hu,le_rfl,loop⟩
  obtain ⟨p,pp,_,ret,minimal⟩ := CycleTail.basic hit
  let z := (range p).sup (fun i => Tn i x)
  obtain ⟨xz,zp,rz⟩ := CycleTail.peak (T:=T) hx pp ret
  have inc : ∀ y, 0 < y → 0 < T y := by
    intro y hy
    unfold T
    split <;> omega
  obtain ⟨s,card,sub⟩ := CycleTail.orbit inc hx pp ret minimal
  apply xz.trans
  apply bound z p zp pp
  · have le := Nat.le_mul_of_pos_right K pp
    have long : 24*p ≤ K*p := Nat.mul_le_mul_right p (by unfold K;omega)
    have nK : n ≤ K := by unfold K;omega
    have NK : N ≤ K := by unfold K;omega
    exact pass _ (nK.trans le) (large _ (NK.trans le)) z p zp pp long rz
  · rw [← card]
    apply thin
    intro y hy
    obtain ⟨pos,small,cyc⟩ := sub y hy
    exact ⟨pos,small.trans (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le,cyc⟩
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
lemma forward_direction
    (hbound : ∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → U p x = x → x ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      ∃ t b : ℕ, u ≤ t ∧ t ≤ 2 * u ∧ VV t b ∧
        Real.log (1 + (RR t b : ℝ)) ≤ (1 / 19 + ε) * (t : ℝ) ^ 2 * Real.log 3 := by
  classical
  intro ε he
  obtain ⟨B, hB⟩ := hbound
  let N := max 2 (4 * B + 2)
  refine ⟨N, ?_⟩
  intro u hu
  have hu2 : 2 ≤ u := le_trans (le_max_left _ _) hu
  have huB : 4 * B < 3 ^ u := by
    have h1 : 4 * B + 2 ≤ u := le_trans (le_max_right _ _) hu
    have h2 : u ≤ 3 ^ u := le_three_pow u
    omega
  obtain ⟨b, hb⟩ := exists_VV u hu2
  have hR : RR u b = 0 := RR_zero_of_bound B u b hB hu2 hb huB
  refine ⟨u, b, le_rfl, by omega, hb, ?_⟩
  rw [hR]
  norm_num
  positivity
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
lemma reverse_direction
    (hcond : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      ∃ t b : ℕ, u ≤ t ∧ t ≤ 2 * u ∧ VV t b ∧
        Real.log (1 + (RR t b : ℝ)) ≤ (1 / 19 + ε) * (t : ℝ) ^ 2 * Real.log 3) :
    ∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → U p x = x → x ≤ B := by
  classical
  apply (Conjectures.Collatz.ScaleCutoff).mpr
  intro ε he
  let η : ℝ := ε / 8
  have hη : 0 < η := by positivity
  let c : ℝ := 20 / 19 + 2 * η
  have hcpos : 0 < c := by positivity
  obtain ⟨Nc, hC⟩ := hcond η hη
  have hinv := CycleTail.inverse (c := c) (ε := ε / 4) hcpos (by positivity)
  rw [Filter.eventually_atTop] at hinv
  obtain ⟨J0, hJ0⟩ := hinv
  obtain ⟨V0, hV0⟩ := exists_nat_ge (2 / η)
  obtain ⟨M, hM⟩ := exists_nat_ge (300 * c)
  let U0 := max (max Nc V0) (max (max 6 J0) (max M 3))
  have hU0N : Nc ≤ U0 := by dsimp [U0]; omega
  have hU0V : V0 ≤ U0 := by dsimp [U0]; omega
  have hU06 : 6 ≤ U0 := by dsimp [U0]; omega
  have hU0J : J0 ≤ U0 := by dsimp [U0]; omega
  have hU0M : M ≤ U0 := by dsimp [U0]; omega
  have hU03 : 3 ≤ U0 := by dsimp [U0]; omega
  have hrow : ∀ t b : ℕ, U0 ≤ t → VV t b →
      Real.log (1 + (RR t b : ℝ)) ≤ (1 / 19 + η) * (t : ℝ) ^ 2 * Real.log 3 →
      D (JJ t) ≤ ((20 : ℝ) / 19 + ε / 2) * t := by
    intro t b htU hb hRt
    have ht2 : 2 ≤ t := by omega
    have ht6 : 6 ≤ t := by omega
    have hlogF_t := log_FF_le t b η ht2 hRt
    have hηt : 2 ≤ η * (t : ℝ) := by
      have hV0r : 2 / η ≤ (t : ℝ) := le_trans (by exact_mod_cast hV0) (by exact_mod_cast le_trans hU0V htU)
      have := mul_le_mul_of_nonneg_left hV0r hη.le
      field_simp [hη.ne'] at this
      linarith only [this]
    have hQ_t : Real.log (FF t b : ℝ) ≤ c * (t : ℝ) ^ 2 * Real.log 3 := by
      have hlog3pos := Real.log_pos (by norm_num : (1 : ℝ) < 3)
      have htpos : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have h2v : 2 * (t : ℝ) * Real.log 3 ≤ η * (t : ℝ) ^ 2 * Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hηt (by positivity : (0 : ℝ) ≤ (t : ℝ) * Real.log 3)
        nlinarith only [this]
      dsimp [c]
      nlinarith only [hlogF_t, h2v]
    obtain ⟨s, cs, hts, hsu, hcs, hRs⟩ := hC (2 * t + 3) (by omega)
    have hs2 : 2 ≤ s := by omega
    have hsU : U0 ≤ s := by omega
    have hηs : 2 ≤ η * (s : ℝ) := by
      have hV0r : 2 / η ≤ (s : ℝ) := le_trans (by exact_mod_cast hV0) (by exact_mod_cast le_trans hU0V hsU)
      have := mul_le_mul_of_nonneg_left hV0r hη.le
      field_simp [hη.ne'] at this
      linarith only [this]
    have hlogF_s := log_FF_le s cs η hs2 hRs
    have hQ_s : Real.log (FF s cs : ℝ) ≤ c * (s : ℝ) ^ 2 * Real.log 3 := by
      have htpos : (0 : ℝ) ≤ (s : ℝ) := by positivity
      have h2v : 2 * (s : ℝ) * Real.log 3 ≤ η * (s : ℝ) ^ 2 * Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hηs (by positivity : (0 : ℝ) ≤ (s : ℝ) * Real.log 3)
        nlinarith only [this]
      dsimp [c]
      nlinarith only [hlogF_s, h2v]
    let E := Nat.log 3 (FF s cs)
    have hElog : (E : ℝ) * Real.log 3 ≤ Real.log (FF s cs : ℝ) := by
      have hpow : 3 ^ E ≤ FF s cs := Nat.pow_log_le_self 3 (by unfold FF RR; positivity)
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((3 ^ E : ℕ) : ℝ))
        (by exact_mod_cast hpow : ((3 ^ E : ℕ) : ℝ) ≤ (FF s cs : ℝ))
      simpa [Nat.cast_pow, Real.log_pow] using h
    have hE_le : (E : ℝ) ≤ c * (s : ℝ) ^ 2 := by
      have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
      have h := hElog.trans hQ_s
      exact le_of_mul_le_mul_right h hl3
    have hs5nat : s ≤ 5 * t := by omega
    have hs5r : (s : ℝ) ≤ 5 * (t : ℝ) := by exact_mod_cast hs5nat
    have hsq : (s : ℝ) ^ 2 ≤ 25 * (t : ℝ) ^ 2 := by
      nlinarith only [hs5r, sq_nonneg ((s : ℝ) - 5 * (t : ℝ)), sq_nonneg (t : ℝ)]
    have hE25 : (E : ℝ) ≤ 25 * c * (t : ℝ) ^ 2 := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hc0 : 0 ≤ c := hcpos.le
      nlinarith only [hE_le, hsq, hc0]
    have hdE : D (JJ t) ≤ E := by
      by_cases hd0 : D (JJ t) = 0
      · rw [hd0]
        exact Nat.zero_le E
      have hdpos : 0 < D (JJ t) := Nat.pos_of_ne_zero hd0
      have hd2 : D (JJ t) ≤ 2 * JJ t :=
        (Conjectures.Collatz.ScaleEnvelope (JJ t)).2.2
      have h12s : 12 * D (JJ t) ≤ 3 ^ s := by
        have hJ27 : 27 * JJ t = 3 ^ (2 * t + 3) := by
          unfold JJ
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
          rw [pow_add, pow_mul]
          norm_num
          ring
        have h3s : 3 ^ (2 * t + 3) ≤ 3 ^ s :=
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
      have hAm2 : A (3 ^ s) (JJ s) ≤ CensusTwoRowsProof.FF s cs :=
        CensusTwoRowsProof.A_le_F s cs hs2 hcs
      have hstep : (3 ^ s) ^ D (JJ t) ≤
          CensusTwoRowsProof.FF s cs * (4 * D (JJ t)) ^ D (JJ t) :=
        le_trans hlow (Nat.mul_le_mul_right _ (le_trans hAm1 hAm2))
      have hpow12 : (12 * D (JJ t)) ^ D (JJ t) ≤ (3 ^ s) ^ D (JJ t) :=
        Nat.pow_le_pow_left h12s _
      have hmul : 3 ^ D (JJ t) * (4 * D (JJ t)) ^ D (JJ t) ≤
          CensusTwoRowsProof.FF s cs * (4 * D (JJ t)) ^ D (JJ t) := by
        calc 3 ^ D (JJ t) * (4 * D (JJ t)) ^ D (JJ t) =
              (12 * D (JJ t)) ^ D (JJ t) := by
              calc _ = (3 * (4 * D (JJ t))) ^ D (JJ t) :=
                    (mul_pow 3 (4 * D (JJ t)) (D (JJ t))).symm
                _ = (12 * D (JJ t)) ^ D (JJ t) := by
                    rw [show 3 * (4 * D (JJ t)) = 12 * D (JJ t) by ring]
          _ ≤ (3 ^ s) ^ D (JJ t) := hpow12
          _ ≤ CensusTwoRowsProof.FF s cs * (4 * D (JJ t)) ^ D (JJ t) := hstep
      have hposfac : 0 < (4 * D (JJ t)) ^ D (JJ t) := by
        rcases Nat.eq_zero_or_pos (D (JJ t)) with hz | hp
        · rw [hz]; norm_num
        · exact pow_pos (by positivity) _
      have h3d : 3 ^ D (JJ t) ≤ CensusTwoRowsProof.FF s cs :=
        Nat.le_of_mul_le_mul_right hmul hposfac
      exact Nat.le_log_of_pow_le (by decide : 1 < 3) h3d
    have htM : (300 * c : ℝ) ≤ (t : ℝ) := le_trans (by exact_mod_cast hM) (by exact_mod_cast le_trans hU0M htU)
    have hE12 : 12 * E ≤ 3 ^ t := by
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 3 ≤ t)
      have hcube := cube_le_three_pow t (by omega)
      have hcubeR : (t : ℝ) ^ 3 ≤ ((3 ^ t : ℕ) : ℝ) := by exact_mod_cast hcube
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have ht2pos : 0 ≤ (t : ℝ) ^ 2 := by positivity
      have hreal : (12 : ℝ) * (E : ℝ) ≤ ((3 ^ t : ℕ) : ℝ) := by
        calc (12 : ℝ) * (E : ℝ) ≤ 12 * (25 * c * (t : ℝ) ^ 2) := by nlinarith only [hE25]
          _ = (300 * c) * (t : ℝ) ^ 2 := by ring
          _ ≤ (t : ℝ) * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_right htM ht2pos
          _ = (t : ℝ) ^ 3 := by ring
          _ ≤ ((3 ^ t : ℕ) : ℝ) := hcubeR
      exact_mod_cast hreal
    have hdj : 12 * D (JJ t) ≤ 3 ^ t :=
      le_trans (Nat.mul_le_mul_left 12 hdE) hE12
    have hrows2 : (3 ^ t) ^ D (JJ t) ≤ FF t b * (4 * D (JJ t)) ^ D (JJ t) := by
      by_cases hd0 : D (JJ t) = 0
      · rw [hd0]
        simp only [pow_zero, mul_one]
        have hpos : 0 < FF t b := by unfold FF RR; positivity
        omega
      · have hdpos : 0 < D (JJ t) := Nat.pos_of_ne_zero hd0
        have hlow := CensusTwoRowsProof.lower_profile (3 ^ t) (JJ t) hdpos hdj
        have hA := CensusTwoRowsProof.A_le_F t b ht2 hb
        exact le_trans hlow (Nat.mul_le_mul_right _ hA)
    have hlogj : Real.log ((3 ^ t : ℕ) : ℝ) = (t : ℝ) * Real.log 3 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    have hupperQ : Real.log 3 * Real.log (FF t b : ℝ) ≤
        c * (Real.log ((3 ^ t : ℕ) : ℝ)) ^ 2 := by
      rw [hlogj]
      have hl3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
      have hmul := mul_le_mul_of_nonneg_left hQ_t hl3
      nlinarith only [hmul]
    have hlowQ : (D (JJ t) : ℝ) *
        (Real.log ((3 ^ t : ℕ) : ℝ) - Real.log (4 * (D (JJ t) : ℝ))) ≤
          Real.log (FF t b : ℝ) := by
      have hrow := hrows2
      have hl := log_lower_of_rows t b (D (JJ t)) hrow
      have hlogjt := hlogj
      linarith only [hl, hlogjt]
    have hj0 : 0 < 3 ^ t := by positivity
    have hjge : J0 ≤ 3 ^ t := le_trans (le_trans hU0J htU) (by
      have := le_three_pow t
      omega)
    have hinv_t := (hJ0 (3 ^ t) hjge).2 (D (JJ t)) (Real.log (FF t b : ℝ)) hdj hlowQ hupperQ
    rw [hlogj] at hinv_t
    have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hdiv : ((D (JJ t) : ℝ) + 1) ≤ (c + ε / 4) * (t : ℝ) := by
      have hcalc : ((D (JJ t) : ℝ) + 1) * Real.log 3 ≤
          ((c + ε / 4) * (t : ℝ)) * Real.log 3 := by
        calc ((D (JJ t) : ℝ) + 1) * Real.log 3 ≤ (c + ε / 4) * ((t : ℝ) * Real.log 3) := hinv_t
          _ = ((c + ε / 4) * (t : ℝ)) * Real.log 3 := by ring
      exact le_of_mul_le_mul_right hcalc hl3pos
    have hcoef : c + ε / 4 = (20 : ℝ) / 19 + ε / 2 := by dsimp [c, η]; ring
    rw [hcoef] at hdiv
    have hDt : (D (JJ t) : ℝ) ≤ ((20 : ℝ) / 19 + ε / 2) * t := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have : (D (JJ t) : ℝ) ≤ ((D (JJ t) : ℝ) + 1) := by linarith
      linarith only [this, hdiv]
    exact hDt
  let Lconst : ℝ := ((20 : ℝ) / 19 + ε / 2) * (Real.log 4 + 2 * Real.log 3)
  let Cconst : ℝ := Real.log 3 * Real.log 2 +
    2 * ((20 : ℝ) / 19 + ε / 2) * Real.log 3 * Real.log 4
  have hLnon : 0 ≤ Lconst := by dsimp [Lconst]; positivity
  have hCnon : 0 ≤ Cconst := by dsimp [Cconst]; positivity
  let Kreal : ℝ := max 1 (2 * (Lconst + Cconst) / ε)
  have htend : Filter.Tendsto (fun j : ℕ => Real.log (j : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevlog := htend.eventually (Filter.eventually_ge_atTop Kreal)
  rw [Filter.eventually_atTop] at hevlog
  obtain ⟨Nlog, hNlog⟩ := hevlog
  let N := max (9 ^ U0) Nlog
  refine ⟨N, ?_⟩
  intro j hj
  have hjN : Nlog ≤ j := le_trans (le_max_right _ _) hj
  have hj9 : 9 ^ U0 ≤ j := le_trans (le_max_left _ _) hj
  have hjpos : 0 < j := by
    have : 0 < 9 ^ U0 := by positivity
    omega
  let u := Nat.log 9 j + 1
  have huU : U0 ≤ u := by
    have hlog9 : U0 ≤ Nat.log 9 j := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 9)
      exact hj9
    dsimp [u]
    omega
  obtain ⟨t, b, hut, htu, htb, hRt⟩ := hC u (le_trans hU0N huU)
  have htU : U0 ≤ t := le_trans huU hut
  have hDt := hrow t b htU htb hRt
  have hDle : D j ≤ D (JJ t) := D_mono (by
    have hj9u : j < 9 ^ u := Nat.lt_pow_succ_log_self (by decide : 1 < 9) j
    have h9ut : 9 ^ u ≤ 9 ^ t := Nat.pow_le_pow_right (by decide : 0 < 9) hut
    exact le_trans hj9u.le h9ut)
  have hDleR : (D j : ℝ) ≤ D (JJ t) := by exact_mod_cast hDle
  have hzero : D j = 0 → A j j = 0 := by
    intro h
    exact (Conjectures.Collatz.ScaleProfile j j).1 h
  have hprof : 0 < D j → A j j * (D j) ^ (D j) ≤ (4 * j) ^ (D j) := by
    intro h
    exact (Conjectures.Collatz.ScaleProfile j j).2.1 h
      (Conjectures.Collatz.ScaleEnvelope j).2.2
  have htop := CycleTail.top (A := A j j) (d := D j) (pj := hjpos) hzero hprof
  have hlogjpos : 0 < Real.log (j : ℝ) := by
    apply Real.log_pos
    have hjbig : 1 < j := by
      have h3 : 9 ^ 3 ≤ 9 ^ U0 := Nat.pow_le_pow_right (by decide : 0 < 9) hU03
      have h729 : (9 : ℕ) ^ 3 = 729 := by norm_num
      omega
    exact_mod_cast hjbig
  have hLj : Kreal ≤ Real.log (j : ℝ) := hNlog j hjN
  have hL1 : 1 ≤ Real.log (j : ℝ) := le_trans (le_max_left _ _) hLj
  have hL2 : 2 * (Lconst + Cconst) / ε ≤ Real.log (j : ℝ) := le_trans (le_max_right _ _) hLj
  have hlin : Lconst * Real.log (j : ℝ) + Cconst ≤ (ε / 2) * (Real.log (j : ℝ)) ^ 2 := by
    have hL0 : 0 ≤ Real.log (j : ℝ) := by linarith only [hL1]
    have h1 : Lconst * Real.log (j : ℝ) + Cconst ≤ (Lconst + Cconst) * Real.log (j : ℝ) := by
      have hc1 : Cconst ≤ Cconst * Real.log (j : ℝ) := by
        have := mul_le_mul_of_nonneg_left hL1 hCnon
        simpa using this
      nlinarith only [hLnon, hL1, hc1]
    have h2 : Lconst + Cconst ≤ (ε / 2) * Real.log (j : ℝ) := by
      have h := (div_le_iff₀ he).mp hL2
      linarith only [h]
    have h3 : (Lconst + Cconst) * Real.log (j : ℝ) ≤
        ((ε / 2) * Real.log (j : ℝ)) * Real.log (j : ℝ) :=
      mul_le_mul_of_nonneg_right h2 hL0
    nlinarith only [h1, h3]
  have ht_le_log : (t : ℝ) ≤ Real.log (j : ℝ) / Real.log 3 + 2 := by
    have hu_bound : (u : ℝ) ≤ Real.log (j : ℝ) / Real.log 9 + 1 := by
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
      have hulog : (u : ℝ) = (Nat.log 9 j : ℝ) + 1 := by dsimp [u]; push_cast; ring
      rw [hulog]
      linarith only [hpowlog]
    have hlog9eq : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have htr : (t : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast htu
    have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hdiv : Real.log (j : ℝ) / Real.log 9 = Real.log (j : ℝ) / (2 * Real.log 3) := by rw [hlog9eq]
    rw [hdiv] at hu_bound
    have hdouble : 2 * (Real.log (j : ℝ) / (2 * Real.log 3) + 1) =
        Real.log (j : ℝ) / Real.log 3 + 2 := by
      field_simp [hl3pos.ne']
    nlinarith only [htr, hu_bound, hdouble]
  have hQbound : Real.log 3 * QQ j ≤ ((20 : ℝ) / 19 + ε) * (Real.log (j : ℝ)) ^ 2 := by
    have hlog4 : Real.log (4 * (j : ℝ)) = Real.log 4 + Real.log (j : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity : (j : ℝ) ≠ 0)]
    have htop' := htop
    rw [hlog4] at htop'
    have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hDcoef : Real.log 3 * (D j : ℝ) ≤ ((20 : ℝ) / 19 + ε / 2) *
        (Real.log (j : ℝ) + 2 * Real.log 3) := by
      have hDleT : (D j : ℝ) ≤ ((20 : ℝ) / 19 + ε / 2) * t :=
        le_trans hDleR hDt
      have h1 : Real.log 3 * (D j : ℝ) ≤ Real.log 3 * (((20 : ℝ) / 19 + ε / 2) * t) := by
        exact mul_le_mul_of_nonneg_left hDleT hl3pos.le
      have h2 : Real.log 3 * (((20 : ℝ) / 19 + ε / 2) * (t : ℝ)) ≤
          ((20 : ℝ) / 19 + ε / 2) * (Real.log (j : ℝ) + 2 * Real.log 3) := by
        have hcoef : 0 ≤ (20 : ℝ) / 19 + ε / 2 := by positivity
        have h3 : Real.log 3 * (t : ℝ) ≤ Real.log (j : ℝ) + 2 * Real.log 3 := by
          have := mul_le_mul_of_nonneg_left ht_le_log hl3pos.le
          have hsimp : Real.log 3 * (Real.log (j : ℝ) / Real.log 3 + 2) =
              Real.log (j : ℝ) + 2 * Real.log 3 := by
            field_simp [hl3pos.ne']
          rwa [hsimp] at this
        have h3' := mul_le_mul_of_nonneg_left h3 hcoef
        nlinarith only [h3']
      exact h1.trans h2
    have htoplog : Real.log 3 * QQ j ≤ Real.log 3 * Real.log 2 +
        (Real.log 3 * (D j : ℝ)) * (Real.log 4 + Real.log (j : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left htop' hl3pos.le
      calc Real.log 3 * QQ j ≤ Real.log 3 * (Real.log 2 +
          (D j : ℝ) * (Real.log 4 + Real.log (j : ℝ))) := h1
        _ = Real.log 3 * Real.log 2 +
          (Real.log 3 * (D j : ℝ)) * (Real.log 4 + Real.log (j : ℝ)) := by ring
    have hmul2 := mul_le_mul_of_nonneg_right hDcoef (by positivity : 0 ≤ Real.log 4 + Real.log (j : ℝ))
    have hcomb : Real.log 3 * QQ j ≤ Real.log 3 * Real.log 2 +
        (((20 : ℝ) / 19 + ε / 2) * (Real.log (j : ℝ) + 2 * Real.log 3)) *
          (Real.log 4 + Real.log (j : ℝ)) := by
      linarith only [htoplog, hmul2]
    have hfinal : Real.log 3 * Real.log 2 +
        (((20 : ℝ) / 19 + ε / 2) * (Real.log (j : ℝ) + 2 * Real.log 3)) *
          (Real.log 4 + Real.log (j : ℝ)) ≤
        ((20 : ℝ) / 19 + ε) * (Real.log (j : ℝ)) ^ 2 := by
      have hidentity :
          ((20 : ℝ) / 19 + ε) * (Real.log (j : ℝ)) ^ 2 -
            (Real.log 3 * Real.log 2 +
              (((20 : ℝ) / 19 + ε / 2) * (Real.log (j : ℝ) + 2 * Real.log 3)) *
                (Real.log 4 + Real.log (j : ℝ))) =
          (ε / 2) * (Real.log (j : ℝ)) ^ 2 -
            (Lconst * Real.log (j : ℝ) + Cconst) := by
        dsimp [Lconst, Cconst]
        ring
      linarith only [hlin, hidentity]
    exact hcomb.trans hfinal
  change Real.log 3 * QQ j ≤ ((20 : ℝ) / 19 + ε) * (Real.log (j : ℝ)) ^ 2
  exact hQbound
end SparseProof
theorem Conjectures.Collatz.CensusSparseCutoff : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); ((∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Tn p x = x → x ≤ B) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t b : ℕ, u ≤ t ∧ t ≤ 2 * u ∧ V t b ∧ Real.log (1 + (R t b : ℝ)) ≤ ((1 : ℝ) / 19 + ε) * (t : ℝ) ^ 2 * Real.log 3)))) := by
  classical
  dsimp only
  constructor
  · intro hb
    exact SparseProof.forward_direction hb
  · intro hc
    exact SparseProof.reverse_direction hc