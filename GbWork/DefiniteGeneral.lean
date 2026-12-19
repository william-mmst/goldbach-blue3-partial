import Mathlib

/-!
# Definite conic, general `k`: a uniform divisor bound `16 * τ(N)`

**STATUS: VERIFIED.**  `lake env lean GbWork/DefiniteGeneral.lean` exits with 0;
no `sorry`, no axioms.  See `notes_definite_general.md` for the mathematical overview.

Main theorem:
`DefiniteGeneral.add_sq_mul_sq_card_le_sixteen_mul_divisors`:
for `k > 0`, `N ≠ 0` and any finite set `S ⊆ ℤ × ℤ` of solutions of
`v² + k u² = N`, one has `S.card ≤ 16 * τ(N)`; the constant `16` is independent of `k`.

Proof outline formalised in this file:
* `fiber_eq_of_same_root`, `fiber_card_le_four`: solutions with the same residue
  `v/u (mod M)` differ by a unit of `ℤ[√-k]` (`±1`, plus `±i` when `k=1`), giving fibres ≤ 4.
* `primitive_card_le_four_mul_rootCount`: primitive solutions inject into roots of
  `X² = -k` in `ZMod M` with fibres ≤ 4.
* `rootCount_sqfree_le`: for squarefree `d`, the number of roots of `X² = -d` modulo `M`
  is at most `4 * 2^{ω(M)}` (local bounds + CRT via `ZMod.equivPi`).
* `fiber_card_le_sixteen`: splitting solutions by `gcd(u,v)` reduces to primitive ones.
* `sum_two_pow_omega_sqDivisors_le`: `Σ_{g²|N} 2^{ω(N/g²)} ≤ τ(N)` via an injection into
  `N.divisors` (in fact equality holds).
* `sqfree_decomp`, `squarefree_sqfreePart`: write `k = s² d` with `d` squarefree, reducing
  the general case to the squarefree case.
-/

namespace DefiniteGeneral

open scoped BigOperators

/-- Core unit lemma.  Let `(u,v)` and `(u',v')` be integer solutions of `v² + k u² = M`
(`k > 0`, `M > 0`) with `v u' ≡ v' u (mod M)`.  Then they are related by a unit of
`ℤ[√-k]`: by `±1`, and additionally by `±i` in the case `k = 1`. -/
lemma fiber_eq_of_same_root
    {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    {u v u' v' : ℤ}
    (h : v ^ 2 + (k : ℤ) * u ^ 2 = (M : ℤ))
    (h' : v' ^ 2 + (k : ℤ) * u' ^ 2 = (M : ℤ))
    (hD : (M : ℤ) ∣ (v * u' - v' * u)) :
    (u' = u ∧ v' = v) ∨ (u' = -u ∧ v' = -v) ∨
      (k = 1 ∧ ((u' = v ∧ v' = -u) ∨ (u' = -v ∧ v' = u))) := by
  obtain ⟨q, hq⟩ := hD
  -- `D = u v' - v u' = -M q`, `S = v v' + k u u'`.
  set D : ℤ := u * v' - v * u' with hDdef
  set S : ℤ := v * v' + (k : ℤ) * u * u' with hSdef
  have hDq : D = (M : ℤ) * (-q) := by
    rw [hDdef]
    linarith [hq]
  -- Brahmagupta-type identity: S² + k D² = M².
  have hSD : S ^ 2 + (k : ℤ) * D ^ 2 = (M : ℤ) ^ 2 := by
    have hprod : S ^ 2 + (k : ℤ) * D ^ 2 =
        (v ^ 2 + (k : ℤ) * u ^ 2) * (v' ^ 2 + (k : ℤ) * u' ^ 2) := by
      rw [hSdef, hDdef]
      ring
    rw [hprod, h, h']
    ring
  have hSsq : S ^ 2 = (M : ℤ) ^ 2 * (1 - (k : ℤ) * (-q) ^ 2) := by
    have htmp : S ^ 2 = (M : ℤ) ^ 2 - (k : ℤ) * D ^ 2 := by linarith [hSD]
    rw [htmp, hDq]
    ring
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hM2pos : (0 : ℤ) < (M : ℤ) ^ 2 := by positivity
  have hkq_nonneg : 0 ≤ (k : ℤ) * (-q) ^ 2 := by positivity
  have hSnonneg : 0 ≤ S ^ 2 := sq_nonneg S
  have hle1 : 1 - (k : ℤ) * (-q) ^ 2 ≤ 1 := by linarith
  have hge0 : 0 ≤ 1 - (k : ℤ) * (-q) ^ 2 := by
    by_contra hlt
    push Not at hlt
    have : (M : ℤ) ^ 2 * (1 - (k : ℤ) * (-q) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hM2pos hlt
    linarith [hSsq, hSnonneg]
  have hcases : 1 - (k : ℤ) * (-q) ^ 2 = 0 ∨ 1 - (k : ℤ) * (-q) ^ 2 = 1 := by
    omega
  -- Two linear identities obtained by expanding `(v+u√-k)(v'-u'√-k)`.
  have hvS : v * S + (k : ℤ) * u * D = (M : ℤ) * v' := by
    have h1 : v * S + (k : ℤ) * u * D = (v ^ 2 + (k : ℤ) * u ^ 2) * v' := by
      rw [hSdef, hDdef]
      ring
    rw [h1, h]
  have huS : u * S - v * D = (M : ℤ) * u' := by
    have h1 : u * S - v * D = (v ^ 2 + (k : ℤ) * u ^ 2) * u' := by
      rw [hSdef, hDdef]
      ring
    rw [h1, h]
  have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hM)
  rcases hcases with hzero | hone
  · -- `k q² = 1`: only `k = 1`, `q = ±1`, `S = 0`.
    have hkq1 : (k : ℤ) * (-q) ^ 2 = 1 := by linarith
    have hq2ne : (-q) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hkq1
      norm_num at hkq1
    have hq2pos : (0 : ℤ) < (-q) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq2ne)
    have hq2int : (-q) ^ 2 = 1 := by
      have hkge1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hle : (-q) ^ 2 ≤ 1 := by nlinarith
      omega
    have hk1z : (k : ℤ) = 1 := by
      rw [hq2int, mul_one] at hkq1
      exact hkq1
    have hk1 : k = 1 := by exact_mod_cast hk1z
    have hS0 : S = 0 := by
      have hSsq0 : S ^ 2 = 0 := by
        rw [hSsq, hzero]
        ring
      exact sq_eq_zero_iff.mp hSsq0
    have hqv : v' = (-q) * u := by
      have h1 := hvS
      rw [hS0, hk1z, hDq] at h1
      have h2 : (M : ℤ) * ((-q) * u) = (M : ℤ) * v' := by
        rw [← h1]
        ring
      exact (mul_left_cancel₀ hMne h2).symm
    have hqu : u' = q * v := by
      have h1 := huS
      rw [hS0, hDq] at h1
      have h2 : (M : ℤ) * (q * v) = (M : ℤ) * u' := by
        rw [← h1]
        ring
      exact (mul_left_cancel₀ hMne h2).symm
    rcases eq_or_eq_neg_of_sq_eq_sq (-q) (1 : ℤ) (by simpa using hq2int) with hqp | hqn
    · -- `-q = 1`, so `q = -1`: `(u',v') = (-v, u)`.
      have hqeq : q = -1 := by linarith
      have hu' : u' = -v := by rw [hqu, hqeq]; ring
      have hv' : v' = u := by rw [hqv, hqp]; ring
      exact Or.inr (Or.inr ⟨hk1, Or.inr ⟨hu', hv'⟩⟩)
    · -- `-q = -1`, so `q = 1`: `(u',v') = (v, -u)`.
      have hqeq : q = 1 := by linarith
      have hu' : u' = v := by rw [hqu, hqeq]; ring
      have hv' : v' = -u := by rw [hqv, hqn]; ring
      exact Or.inr (Or.inr ⟨hk1, Or.inl ⟨hu', hv'⟩⟩)
  · -- `k q² = 0`, so `q = 0`, `S = ±M` and `(u',v') = ±(u,v)`.
    have hkq0 : (k : ℤ) * (-q) ^ 2 = 0 := by linarith
    have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    have hq2 : (-q) ^ 2 = 0 := (mul_eq_zero.mp hkq0).resolve_left hkz
    have hq0 : q = 0 := by
      have : -q = 0 := sq_eq_zero_iff.mp hq2
      omega
    have hD0 : D = 0 := by rw [hDq, hq0]; ring
    have hSsqM : S ^ 2 = (M : ℤ) ^ 2 := by rw [hSsq, hq0]; ring
    rcases eq_or_eq_neg_of_sq_eq_sq S (M : ℤ) hSsqM with hSM | hSneg
    · -- `S = M`, `D = 0` gives `(u',v') = (u,v)`.
      left
      constructor
      · have h1 := huS
        rw [hD0, mul_zero, sub_zero, hSM] at h1
        have h2 : (M : ℤ) * u = (M : ℤ) * u' := by
          rw [← h1]
          ring
        exact (mul_left_cancel₀ hMne h2).symm
      · have h1 := hvS
        rw [hD0, mul_zero, add_zero, hSM] at h1
        have h2 : (M : ℤ) * v = (M : ℤ) * v' := by
          rw [← h1]
          ring
        exact (mul_left_cancel₀ hMne h2).symm
    · -- `S = -M`, `D = 0` gives `(u',v') = (-u,-v)`.
      right; left
      constructor
      · have h1 := huS
        rw [hD0, mul_zero, sub_zero, hSneg] at h1
        have h2 : (M : ℤ) * (-u) = (M : ℤ) * u' := by
          rw [← h1]
          ring
        exact (mul_left_cancel₀ hMne h2).symm
      · have h1 := hvS
        rw [hD0, mul_zero, add_zero, hSneg] at h1
        have h2 : (M : ℤ) * (-v) = (M : ℤ) * v' := by
          rw [← h1]
          ring
        exact (mul_left_cancel₀ hMne h2).symm

/-- A family of solutions of `v² + k u² = M` with fixed residue `v/u (mod M)`
has at most 4 elements. -/
lemma fiber_card_le_four
    {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.2 ^ 2 + (k : ℤ) * p.1 ^ 2 = (M : ℤ))
    (p0 : ℤ × ℤ) (hp0 : p0 ∈ S)
    (hsame : ∀ p ∈ S, (M : ℤ) ∣ (p.2 * p0.1 - p0.2 * p.1)) :
    S.card ≤ 4 := by
  classical
  let T : Finset (ℤ × ℤ) :=
    insert p0 (insert (-p0.1, -p0.2)
      (insert (p0.2, -p0.1) {(-p0.2, p0.1)}))
  have hsub : S ⊆ T := by
    intro p hp
    have hdiv : (M : ℤ) ∣ (p0.2 * p.1 - p.2 * p0.1) := by
      obtain ⟨q, hq⟩ := hsame p hp
      exact ⟨-q, by linarith [hq]⟩
    have hrel := fiber_eq_of_same_root (k := k) (M := M) hk hM
      (u := p0.1) (v := p0.2) (u' := p.1) (v' := p.2)
      (hmem p0 hp0) (hmem p hp) hdiv
    rcases hrel with h1 | h1 | ⟨_, h1⟩
    · have hp_eq : p = p0 := Prod.ext h1.1 h1.2
      simp [T, hp_eq]
    · rcases h1 with ⟨hu, hv⟩
      have hp_eq : p = (-p0.1, -p0.2) := Prod.ext hu hv
      simp [T, hp_eq]
    · rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hp_eq : p = (p0.2, -p0.1) := Prod.ext hu hv
        simp [T, hp_eq]
      · have hp_eq : p = (-p0.2, p0.1) := Prod.ext hu hv
        simp [T, hp_eq]
  have hTcard : T.card ≤ 4 := by
    have h1 := Finset.card_insert_le p0
      (insert (-p0.1, -p0.2) (insert (p0.2, -p0.1) {(-p0.2, p0.1)}))
    have h2 := Finset.card_insert_le (-p0.1, -p0.2)
      (insert (p0.2, -p0.1) {(-p0.2, p0.1)})
    have h3 := Finset.card_insert_le (p0.2, -p0.1) ({(-p0.2, p0.1)} : Finset (ℤ × ℤ))
    simp only [Finset.card_singleton] at h3
    dsimp [T]
    omega
  exact (Finset.card_le_card hsub).trans hTcard

/-- For a primitive solution of `v² + k u² = M`, `u` is coprime to `M`. -/
lemma gcd_u_M_eq_one
    {k M : ℕ} {u v : ℤ}
    (h : v ^ 2 + (k : ℤ) * u ^ 2 = (M : ℤ))
    (hcop : Nat.Coprime u.natAbs v.natAbs) :
    Nat.Coprime u.natAbs M := by
  by_contra hnc
  have hnc' : ¬ Nat.Coprime u.natAbs M := hnc
  obtain ⟨p, hp, hpu, hpM⟩ :=
    (Nat.Prime.not_coprime_iff_dvd (m := u.natAbs) (n := M)).mp hnc'
  have hpuZ : (p : ℤ) ∣ u := by
    have h1 : (p : ℤ) ∣ (u.natAbs : ℤ) := by exact_mod_cast hpu
    rcases Int.natAbs_eq u with hu | hu
    · rwa [hu]
    · rw [hu]
      exact dvd_neg.mpr h1
  have hpMZ : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast hpM
  have hu2 : (p : ℤ) ∣ u ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left hpuZ u
  have hku2 : (p : ℤ) ∣ (k : ℤ) * u ^ 2 := dvd_mul_of_dvd_right hu2 (k : ℤ)
  have hv2 : (p : ℤ) ∣ v ^ 2 := by
    have hEq : v ^ 2 = (M : ℤ) - (k : ℤ) * u ^ 2 := by linarith [h]
    rw [hEq]
    exact dvd_sub hpMZ hku2
  have hpv : p ∣ v.natAbs := Int.Prime.dvd_pow hp hv2
  exact ((Nat.Prime.not_coprime_iff_dvd (m := u.natAbs) (n := v.natAbs)).mpr
    ⟨p, hp, hpu, hpv⟩) hcop

/-- Roots of `X² = -k` in `ZMod M`, as a finset. -/
noncomputable def rootFinset (k M : ℕ) : Finset (ZMod M) := by
  classical
  by_cases hM : M = 0
  · exact ∅
  · haveI : NeZero M := ⟨hM⟩
    exact Finset.univ.filter (fun r => r ^ 2 = -(k : ZMod M))

/-- Number of roots of `X² = -k` in `ZMod M`. -/
noncomputable def rootCount (k M : ℕ) : ℕ := (rootFinset k M).card

/-- A primitive integer solution `(u,v)` of `v² + k u² = M` gives a root
`v/u` of `X² = -k` in `ZMod M`, and each root has at most four primitive solutions
with that root.  Hence primitive solutions number at most `4 * rootCount k M`. -/
lemma primitive_card_le_four_mul_rootCount
    {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.2 ^ 2 + (k : ℤ) * p.1 ^ 2 = (M : ℤ))
    (hcop : ∀ p ∈ S, Nat.Coprime p.1.natAbs p.2.natAbs) :
    S.card ≤ 4 * rootCount k M := by
  classical
  have hunit : ∀ p ∈ S, IsUnit (p.1 : ZMod M) := by
    intro p hp
    have hc : Nat.Coprime p.1.natAbs M :=
      gcd_u_M_eq_one (k := k) (hmem p hp) (hcop p hp)
    have h1 : IsUnit ((p.1.natAbs : ℕ) : ZMod M) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hc
    rcases Int.natAbs_eq p.1 with hu | hu
    · rw [hu]
      simpa using h1
    · rw [hu]
      simpa using h1.neg
  have hmul_inv : ∀ p ∈ S, (p.1 : ZMod M) * (p.1 : ZMod M)⁻¹ = 1 := by
    intro p hp
    have hu := hunit p hp
    rw [ZMod.mul_inv_eq_gcd]
    have hc := ZMod.val_coe_unit_coprime hu.unit
    have hgcd : Nat.gcd (p.1 : ZMod M).val M = 1 := by
      simpa [IsUnit.unit_spec] using (Nat.coprime_iff_gcd_eq_one.mp hc)
    rw [hgcd]
    simp
  have hinv_mul : ∀ p ∈ S, (p.1 : ZMod M)⁻¹ * (p.1 : ZMod M) = 1 := by
    intro p hp
    rw [mul_comm]
    exact hmul_inv p hp
  let f : ℤ × ℤ → ZMod M := fun p => (p.2 : ZMod M) * (p.1 : ZMod M)⁻¹
  have hf_root : ∀ p ∈ S, f p ∈ rootFinset k M := by
    intro p hp
    have hu : IsUnit (p.1 : ZMod M) := hunit p hp
    have hcast : (p.2 : ZMod M) ^ 2 + (k : ZMod M) * (p.1 : ZMod M) ^ 2 = 0 := by
      have h := congrArg (fun z : ℤ => (z : ZMod M)) (hmem p hp)
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, ZMod.natCast_self] using h
    have hmul := congrArg (fun z : ZMod M => z * ((p.1 : ZMod M)⁻¹) ^ 2) hcast
    rw [zero_mul] at hmul
    have hroot : f p ^ 2 = -(k : ZMod M) := by
      change ((p.2 : ZMod M) * (p.1 : ZMod M)⁻¹) ^ 2 = -(k : ZMod M)
      rw [mul_pow]
      have hcomp : (p.2 : ZMod M) ^ 2 * ((p.1 : ZMod M)⁻¹) ^ 2 +
          (k : ZMod M) * (((p.1 : ZMod M) * (p.1 : ZMod M)⁻¹) ^ 2) = 0 := by
        rw [← hmul]
        ring
      rw [hmul_inv p hp, one_pow, mul_one] at hcomp
      exact eq_neg_of_add_eq_zero_left hcomp
    simp [rootFinset, Nat.ne_of_gt hM, hroot]
  have hfiber : ∀ r ∈ S.image f, (S.filter (fun p => f p = r)).card ≤ 4 := by
    intro r hr
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hr
    refine fiber_card_le_four hk hM (S.filter (fun p => f p = f p0)) ?_ p0 ?_ ?_
    · intro p hp
      exact hmem p (Finset.mem_filter.mp hp).1
    · simp [hp0]
    · intro p hp
      have hpp : p ∈ S := (Finset.mem_filter.mp hp).1
      have hfeq : f p = f p0 := (Finset.mem_filter.mp hp).2
      have hu : IsUnit (p.1 : ZMod M) := hunit p hpp
      have hu0 : IsUnit (p0.1 : ZMod M) := hunit p0 hp0
      -- Cancel the two inverses from `v u⁻¹ = v' u'⁻¹`.
      have hA : (p.2 : ZMod M) =
          (p0.2 : ZMod M) * (p0.1 : ZMod M)⁻¹ * (p.1 : ZMod M) := by
        have h1 := congrArg (fun z : ZMod M => z * (p.1 : ZMod M)) hfeq
        change ((p.2 : ZMod M) * (p.1 : ZMod M)⁻¹) * (p.1 : ZMod M) =
          ((p0.2 : ZMod M) * (p0.1 : ZMod M)⁻¹) * (p.1 : ZMod M) at h1
        rw [mul_assoc, hinv_mul p hpp, mul_one] at h1
        exact h1
      have hB : (p.2 : ZMod M) * (p0.1 : ZMod M) =
          (p0.2 : ZMod M) * (p.1 : ZMod M) := by
        have h1 := congrArg (fun z : ZMod M => z * (p0.1 : ZMod M)) hA
        have hmid : (p0.1 : ZMod M)⁻¹ * (p.1 : ZMod M) * (p0.1 : ZMod M) =
            (p.1 : ZMod M) := by
          rw [mul_assoc ((p0.1 : ZMod M)⁻¹) (p.1 : ZMod M) (p0.1 : ZMod M)]
          rw [mul_comm (p.1 : ZMod M) (p0.1 : ZMod M)]
          rw [← mul_assoc ((p0.1 : ZMod M)⁻¹) (p0.1 : ZMod M) (p.1 : ZMod M)]
          rw [hinv_mul p0 hp0, one_mul]
        calc (p.2 : ZMod M) * (p0.1 : ZMod M)
            = ((p0.2 : ZMod M) * (p0.1 : ZMod M)⁻¹ * (p.1 : ZMod M)) *
                (p0.1 : ZMod M) := h1
          _ = (p0.2 : ZMod M) * ((p0.1 : ZMod M)⁻¹ * (p.1 : ZMod M) *
                (p0.1 : ZMod M)) := by ring
          _ = (p0.2 : ZMod M) * (p.1 : ZMod M) := by rw [hmid]
      have hz : (((p.2 * p0.1 - p0.2 * p.1 : ℤ) : ZMod M)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hB
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hfW : ∀ p ∈ S, f p ∈ S.image f := fun p hp => Finset.mem_image_of_mem f hp
  calc S.card = ∑ r ∈ S.image f, (S.filter (fun p => f p = r)).card :=
        Finset.card_eq_sum_card_fiberwise hfW
    _ ≤ ∑ _r ∈ S.image f, 4 := Finset.sum_le_sum hfiber
    _ = 4 * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 4 * rootCount k M := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro r hr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        exact hf_root p hp

/-- Number of roots of `X² = -k` in a finite commutative ring `R`. -/
noncomputable def rootsCard (R : Type*) [CommRing R] (k : ℕ) : ℕ :=
  Nat.card {r : R // r ^ 2 = -(k : R)}

lemma rootCount_eq_rootsCard (k M : ℕ) (hM : M ≠ 0) :
    rootCount k M = rootsCard (ZMod M) k := by
  classical
  haveI : NeZero M := ⟨hM⟩
  rw [rootCount, rootFinset, rootsCard, Nat.card_eq_fintype_card]
  simp [hM, Fintype.card_subtype]

lemma rootsCard_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (k : ℕ) :
    rootsCard R k = rootsCard S k := by
  classical
  unfold rootsCard
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv ?_
  intro x
  constructor
  · intro h
    have := congrArg e h
    simpa [map_pow, map_neg, map_natCast] using this
  · intro h
    apply e.injective
    simpa [map_pow, map_neg, map_natCast] using h

lemma rootsCard_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] (k : ℕ) :
    rootsCard (∀ i, R i) k = ∏ i, rootsCard (R i) k := by
  classical
  unfold rootsCard
  have hcard : Nat.card {x : (∀ i, R i) // x ^ 2 = -(k : ∀ i, R i)} =
      Nat.card (∀ i, {y : R i // y ^ 2 = -(k : R i)}) := by
    apply Nat.card_congr
    refine
      { toFun := fun x i => ⟨x.1 i, by
          have h := congrFun x.2 i
          simpa [Pi.pow_apply, Pi.neg_apply] using h⟩
        invFun := fun y => ⟨fun i => (y i).1, by
          funext i
          simpa [Pi.pow_apply, Pi.neg_apply] using (y i).2⟩
        left_inv := fun x => by rfl
        right_inv := fun y => by rfl }
  exact hcard.trans Nat.card_pi

/-- Chinese remainder theorem for the root count. -/
lemma rootCount_eq_prod_primeFactors (k M : ℕ) (hM : M ≠ 0) :
    rootCount k M =
      ∏ p : M.primeFactors, rootCount k ((p : ℕ) ^ M.factorization (p : ℕ)) := by
  classical
  haveI : NeZero M := ⟨hM⟩
  haveI hne : ∀ p : M.primeFactors, NeZero ((p : ℕ) ^ M.factorization (p : ℕ)) :=
    fun p => ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [rootCount_eq_rootsCard k M hM]
  have hprod : rootsCard (ZMod M) k =
      ∏ p : M.primeFactors, rootsCard (ZMod ((p : ℕ) ^ M.factorization (p : ℕ))) k := by
    rw [← rootsCard_pi (fun p : M.primeFactors => ZMod ((p : ℕ) ^ M.factorization (p : ℕ))) k]
    exact (rootsCard_eq_of_ringEquiv (ZMod.equivPi M hM).symm k).symm
  rw [hprod]
  apply Finset.prod_congr rfl
  intro p hp
  exact (rootCount_eq_rootsCard k ((p : ℕ) ^ M.factorization (p : ℕ))
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero)).symm

/-- Over a prime field, `X² = -d` has at most two roots. -/
lemma rootsCard_zmod_prime_le_two (p d : ℕ) (hp : p.Prime) :
    rootsCard (ZMod p) d ≤ 2 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  unfold rootsCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hne : (Finset.univ.filter (fun s : ZMod p => s ^ 2 = -(d : ZMod p))).Nonempty
  · obtain ⟨s0, hs0mem⟩ := hne
    have hs0 : s0 ^ 2 = -(d : ZMod p) := (Finset.mem_filter.mp hs0mem).2
    let T : Finset (ZMod p) := {s0, -s0}
    have hsub : (Finset.univ.filter (fun s : ZMod p => s ^ 2 = -(d : ZMod p))) ⊆ T := by
      intro s hs
      have hss : s ^ 2 = -(d : ZMod p) := (Finset.mem_filter.mp hs).2
      have hzero : (s - s0) * (s + s0) = 0 := by
        have h1 : s ^ 2 - s0 ^ 2 = 0 := by rw [hss, hs0]; ring
        rw [show (s - s0) * (s + s0) = s ^ 2 - s0 ^ 2 by ring]
        exact h1
      rcases mul_eq_zero.mp hzero with h | h
      · have hse : s = s0 := sub_eq_zero.mp h
        simp [T, hse]
      · have hse : s = -s0 := eq_neg_of_add_eq_zero_left h
        simp [T, hse]
    calc (Finset.univ.filter (fun s : ZMod p => s ^ 2 = -(d : ZMod p))).card ≤ T.card :=
          Finset.card_le_card hsub
      _ ≤ 2 := by
          dsimp [T]
          have h1 := Finset.card_insert_le s0 ({-s0} : Finset (ZMod p))
          simp only [Finset.card_singleton] at h1
          omega
  · have hempty : (Finset.univ.filter (fun s : ZMod p => s ^ 2 = -(d : ZMod p))) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    simp

/-- For an odd prime `p` not dividing `d`, `X² = -d` has at most two roots modulo `p^e`. -/
lemma rootsCard_zmod_odd_prime_pow_le_two (p d e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hd : ¬ p ∣ d) :
    rootsCard (ZMod (p ^ e)) d ≤ 2 := by
  classical
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let φ : ZMod (p ^ e) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt he)) (ZMod p)
  unfold rootsCard
  let f : {x : ZMod (p ^ e) // x ^ 2 = -(d : ZMod (p ^ e))} →
      {y : ZMod p // y ^ 2 = -(d : ZMod p)} := fun x =>
    ⟨φ x.1, by
      have h := congrArg φ x.2
      simpa [φ, map_pow, map_neg, map_natCast] using h⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hcast : φ x.1 = φ y.1 := congrArg Subtype.val hxy
    let r : ZMod p := φ x.1
    have hmul : (x.1 - y.1) * (x.1 + y.1) = 0 := by
      have hsq : x.1 ^ 2 = y.1 ^ 2 := by rw [x.2, y.2]
      rw [show (x.1 - y.1) * (x.1 + y.1) = x.1 ^ 2 - y.1 ^ 2 by ring, hsq, sub_self]
    have hr_sq : r ^ 2 = -(d : ZMod p) := by
      have h := congrArg φ x.2
      simpa [φ, r, map_pow, map_neg, map_natCast] using h
    have hr_ne : r ≠ 0 := by
      intro h0
      have hneg0 : -(d : ZMod p) = 0 := by simpa [h0] using hr_sq
      exact hd ((ZMod.natCast_eq_zero_iff d p).mp (neg_eq_zero.mp hneg0))
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      exact hp2 hpeq
    have h2r_ne : r + r ≠ 0 := by
      intro hrr
      have h2r : (2 : ZMod p) * r = 0 := by
        rw [two_mul]
        exact hrr
      rcases mul_eq_zero.mp h2r with h2 | hr
      · exact h2ne h2
      · exact hr_ne hr
    have hphi_sum : φ (x.1 + y.1) = r + r := by
      rw [map_add]
      change φ x.1 + φ y.1 = φ x.1 + φ x.1
      rw [hcast]
    have hphi_ne : φ (x.1 + y.1) ≠ 0 := by
      rw [hphi_sum]
      exact h2r_ne
    have hunit : IsUnit (x.1 + y.1) := by
      by_contra hnu
      have hnc : ¬ Nat.Coprime (x.1 + y.1).val (p ^ e) := by
        intro hc
        apply hnu
        rw [← ZMod.natCast_zmod_val (x.1 + y.1)]
        exact (ZMod.isUnit_iff_coprime _ _).mpr hc
      obtain ⟨q, hq, hqv, hqN⟩ :=
        (Nat.Prime.not_coprime_iff_dvd (m := (x.1 + y.1).val) (n := p ^ e)).mp hnc
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqN
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      have hpval : p ∣ (x.1 + y.1).val := by simpa [hqeq] using hqv
      apply hphi_ne
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hpval
    have hxy' : x.1 - y.1 = 0 := by
      have h1 : (x.1 - y.1) * (x.1 + y.1) * ↑(hunit.unit⁻¹) = 0 := by
        rw [hmul, zero_mul]
      rw [mul_assoc, hunit.mul_val_inv, mul_one] at h1
      exact h1
    exact sub_eq_zero.mp hxy'
  exact (Nat.card_le_card_of_injective f hf_inj).trans
    (rootsCard_zmod_prime_le_two p d hp)

/-- Elementary 2-adic lemma: if `a,b` are odd, `2^e` divides `(a-b)(a+b)` (`e ≥ 3`),
and `4` divides `a-b`, then `2^{e-1}` divides `a-b`. -/
lemma int_two_pow_dvd_sub_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) {e : ℕ} (he : 3 ≤ e)
    (h : (2 : ℤ) ^ e ∣ (a - b) * (a + b)) (h4 : (4 : ℤ) ∣ a - b) :
    (2 : ℤ) ^ (e - 1) ∣ a - b := by
  obtain ⟨z, hz⟩ := h4
  let w : ℤ := 2 * z + b
  have hw : Odd w := by
    obtain ⟨k, hk⟩ := hb
    refine ⟨k + z, ?_⟩
    dsimp [w]
    rw [hk]
    ring
  have hab : a + b = 2 * w := by
    dsimp [w]
    linarith [hz]
  have hprod : (a - b) * (a + b) = 8 * (z * w) := by
    rw [hz, hab]
    ring
  rw [hprod] at h
  have heq : e = (e - 3) + 3 := by omega
  have hpow : (2 : ℤ) ^ e = 8 * (2 : ℤ) ^ (e - 3) := by
    rw [heq, pow_add]
    norm_num
    ring
  rw [hpow] at h
  have hzw : (2 : ℤ) ^ (e - 3) ∣ z * w :=
    (mul_dvd_mul_iff_left (by norm_num : (8 : ℤ) ≠ 0)).mp h
  have hcast : ((2 ^ (e - 3) : ℕ) : ℤ) = (2 : ℤ) ^ (e - 3) := by norm_num
  have hzwN : 2 ^ (e - 3) ∣ (z * w).natAbs := by
    rw [← hcast] at hzw
    exact (Int.natCast_dvd).mp hzw
  rw [Int.natAbs_mul] at hzwN
  have hwodd : Odd w.natAbs := hw.natAbs
  have hnot2 : ¬ 2 ∣ w.natAbs := by
    intro h2
    obtain ⟨t, ht⟩ := h2
    obtain ⟨k, hk⟩ := hwodd
    omega
  have hcop : Nat.Coprime (2 ^ (e - 3)) w.natAbs :=
    (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hnot2).symm
  have hzN : 2 ^ (e - 3) ∣ z.natAbs := hcop.dvd_of_dvd_mul_right hzwN
  have hzZ : (2 : ℤ) ^ (e - 3) ∣ z := by
    rw [← hcast]
    exact (Int.natCast_dvd).mpr hzN
  obtain ⟨t, ht⟩ := hzZ
  have hfinalpow : (2 : ℤ) ^ (e - 1) = 4 * (2 : ℤ) ^ (e - 3) := by
    have he2 : e - 1 = (e - 3) + 2 := by omega
    rw [he2, pow_add]
    norm_num
    ring
  refine ⟨t, ?_⟩
  rw [hz]
  calc (4 : ℤ) * z = 4 * ((2 : ℤ) ^ (e - 3) * t) := by rw [ht]
    _ = (4 * (2 : ℤ) ^ (e - 3)) * t := by ring
    _ = (2 : ℤ) ^ (e - 1) * t := by rw [← hfinalpow]

/-- For odd `d` and `e ≥ 3`, `X² = -d` has at most four roots modulo `2^e`. -/
lemma rootsCard_zmod_two_pow_le_four_ge_three (d e : ℕ) (hd : Odd d) (he : 3 ≤ e) :
    rootsCard (ZMod (2 ^ e)) d ≤ 4 := by
  classical
  haveI : NeZero (2 ^ e) := ⟨pow_ne_zero _ (by norm_num)⟩
  unfold rootsCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S : Finset (ZMod (2 ^ e)) :=
    Finset.univ.filter (fun x => x ^ 2 = -(d : ZMod (2 ^ e)))
  change S.card ≤ 4
  let φ2 : ZMod (2 ^ e) →+* ZMod 2 :=
    ZMod.castHom (dvd_pow_self 2 (by omega : e ≠ 0)) (ZMod 2)
  have hodd_of_mem : ∀ z ∈ S, Odd z.val := by
    intro z hz
    have hzroot : z ^ 2 = -(d : ZMod (2 ^ e)) := (Finset.mem_filter.mp hz).2
    have hmap := congrArg φ2 hzroot
    have hd2 : (d : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hd
    have hz2 : (φ2 z) ^ 2 = (1 : ZMod 2) := by
      simpa [φ2, map_pow, map_neg, map_natCast, hd2] using hmap
    have hφeq : φ2 z = (z.val : ZMod 2) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast φ2 z.val
    have hz2' : ((z.val : ZMod 2)) ^ 2 = (1 : ZMod 2) := by rwa [hφeq] at hz2
    have hodd_sq : Odd (z.val ^ 2) :=
      (ZMod.natCast_eq_one_iff_odd (n := z.val ^ 2)).mp (by simpa using hz2')
    exact (Nat.odd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hodd_sq
  have root_dvd : ∀ z ∈ S, ((2 : ℤ) ^ e) ∣ (z.val : ℤ) ^ 2 + (d : ℤ) := by
    intro z hz
    have hzroot : z ^ 2 = -(d : ZMod (2 ^ e)) := (Finset.mem_filter.mp hz).2
    have h0 : (((z.val : ℤ) ^ 2 + (d : ℤ) : ℤ) : ZMod (2 ^ e)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val z, hzroot]
      ring
    have hdvd :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) ^ 2 + (d : ℤ)) (2 ^ e)).mp h0
    simpa using hdvd
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0mem⟩ := hne
    let half : ZMod (2 ^ e) := (2 ^ (e - 1) : ℕ)
    have h2half : (2 : ZMod (2 ^ e)) * half = 0 := by
      dsimp [half]
      rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) by norm_num]
      rw [← Nat.cast_mul]
      have he' : 2 * 2 ^ (e - 1) = 2 ^ e := by
        calc 2 * 2 ^ (e - 1) = 2 ^ ((e - 1) + 1) := by rw [pow_succ]; ring
          _ = 2 ^ e := by congr 1; omega
      rw [he', ZMod.natCast_self]
    have hhalf_add : half + half = 0 := by
      have := h2half
      rwa [two_mul] at this
    have hneg_half : -half = half := (eq_neg_of_add_eq_zero_left hhalf_add).symm
    have hpowcast : (((2 : ℤ) ^ (e - 1)) : ZMod (2 ^ e)) = half := by
      dsimp [half]
      push_cast
      norm_num
    have hhalf_mul : ∀ t : ℤ, half * (t : ZMod (2 ^ e)) = 0 ∨
        half * (t : ZMod (2 ^ e)) = half := by
      intro t
      rcases Int.even_or_odd' t with ⟨s, hs | hs⟩
      · left
        rw [hs]
        push_cast
        calc half * (2 * (s : ZMod (2 ^ e)))
            = ((2 : ZMod (2 ^ e)) * half) * (s : ZMod (2 ^ e)) := by ring
          _ = 0 := by rw [h2half, zero_mul]
      · right
        rw [hs]
        push_cast
        calc half * (2 * (s : ZMod (2 ^ e)) + 1)
            = ((2 : ZMod (2 ^ e)) * half) * (s : ZMod (2 ^ e)) + half := by ring
          _ = half := by rw [h2half, zero_mul, zero_add]
    let T : Finset (ZMod (2 ^ e)) :=
      insert x0 (insert (x0 + half) (insert (-x0) {(-x0 + half)}))
    have hsub : S ⊆ T := by
      intro y hy
      have hxodd : Odd x0.val := hodd_of_mem x0 hx0mem
      have hyodd : Odd y.val := hodd_of_mem y hy
      have hxoddZ : Odd (x0.val : ℤ) := (Int.odd_natCast x0.val).mpr hxodd
      have hyoddZ : Odd (y.val : ℤ) := (Int.odd_natCast y.val).mpr hyodd
      have hxcast : ((x0.val : ℤ) : ZMod (2 ^ e)) = x0 := by
        simpa using ZMod.natCast_zmod_val x0
      have hycast : ((y.val : ℤ) : ZMod (2 ^ e)) = y := by
        simpa using ZMod.natCast_zmod_val y
      have hdiff : (2 : ℤ) ^ e ∣
          ((x0.val : ℤ) - (y.val : ℤ)) * ((x0.val : ℤ) + (y.val : ℤ)) := by
        have h1 := root_dvd x0 hx0mem
        have h2 := root_dvd y hy
        have hsubd := dvd_sub h1 h2
        have hEq : ((x0.val : ℤ) ^ 2 + (d : ℤ)) - ((y.val : ℤ) ^ 2 + (d : ℤ)) =
            ((x0.val : ℤ) - (y.val : ℤ)) * ((x0.val : ℤ) + (y.val : ℤ)) := by ring
        rwa [hEq] at hsubd
      rcases Int.four_dvd_add_or_sub_of_odd hxoddZ hyoddZ with h4sum | h4diff
      · -- `4 ∣ x0.val + y.val`: apply the core lemma to `x0.val` and `-y.val`.
        have h4' : (4 : ℤ) ∣ (x0.val : ℤ) - (-(y.val : ℤ)) := by simpa using h4sum
        have hnegodd : Odd (-(y.val : ℤ)) := hyoddZ.neg
        have hdiff' : (2 : ℤ) ^ e ∣
            ((x0.val : ℤ) - (-(y.val : ℤ))) *
              ((x0.val : ℤ) + (-(y.val : ℤ))) := by
          have hEq : ((x0.val : ℤ) - (-(y.val : ℤ))) *
                ((x0.val : ℤ) + (-(y.val : ℤ))) =
              ((x0.val : ℤ) + (y.val : ℤ)) * ((x0.val : ℤ) - (y.val : ℤ)) := by ring
          rw [hEq, mul_comm]
          exact hdiff
        have hdiv : (2 : ℤ) ^ (e - 1) ∣ (x0.val : ℤ) + (y.val : ℤ) := by
          have hcore := int_two_pow_dvd_sub_of_odd hxoddZ hnegodd he hdiff' h4'
          simpa using hcore
        obtain ⟨t, ht⟩ := hdiv
        have hcast_sum : x0 + y = half * (t : ZMod (2 ^ e)) := by
          calc x0 + y = ((x0.val : ℤ) : ZMod (2 ^ e)) +
                ((y.val : ℤ) : ZMod (2 ^ e)) := by rw [hxcast, hycast]
            _ = (((x0.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod (2 ^ e)) := by push_cast; ring
            _ = ((((2 : ℤ) ^ (e - 1)) * t : ℤ) : ZMod (2 ^ e)) := by rw [ht]
            _ = half * (t : ZMod (2 ^ e)) := by
                  rw [Int.cast_mul]
                  dsimp [half]
                  norm_num
        rcases hhalf_mul t with h0 | hhalf
        · have hxy0 : x0 + y = 0 := by rw [hcast_sum, h0]
          have hyeq : y = -x0 :=
            eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hxy0)
          simp [T, hyeq]
        · have hxyh : x0 + y = half := by rw [hcast_sum, hhalf]
          have hyeq : y = -x0 + half := by linear_combination hxyh
          simp [T, hyeq]
      · -- `4 ∣ x0.val - y.val`.
        have hdiv : (2 : ℤ) ^ (e - 1) ∣ (x0.val : ℤ) - (y.val : ℤ) :=
          int_two_pow_dvd_sub_of_odd hxoddZ hyoddZ he hdiff h4diff
        obtain ⟨t, ht⟩ := hdiv
        have hcast_diff : x0 - y = half * (t : ZMod (2 ^ e)) := by
          calc x0 - y = ((x0.val : ℤ) : ZMod (2 ^ e)) -
                ((y.val : ℤ) : ZMod (2 ^ e)) := by rw [hxcast, hycast]
            _ = (((x0.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod (2 ^ e)) := by push_cast; ring
            _ = ((((2 : ℤ) ^ (e - 1)) * t : ℤ) : ZMod (2 ^ e)) := by rw [ht]
            _ = half * (t : ZMod (2 ^ e)) := by
                  rw [Int.cast_mul]
                  dsimp [half]
                  norm_num
        rcases hhalf_mul t with h0 | hhalf
        · have hxy0 : x0 - y = 0 := by rw [hcast_diff, h0]
          have hyeq : y = x0 := (sub_eq_zero.mp hxy0).symm
          simp [T, hyeq]
        · have hxyh : x0 - y = half := by rw [hcast_diff, hhalf]
          have hyeq : y = x0 + half := by
            have hy' : y = x0 - half := by linear_combination -hxyh
            rw [hy', sub_eq_add_neg, hneg_half]
          simp [T, hyeq]
    have hTcard : T.card ≤ 4 := by
      have h1 := Finset.card_insert_le x0
        (insert (x0 + half) (insert (-x0) {(-x0 + half)}))
      have h2 := Finset.card_insert_le (x0 + half)
        (insert (-x0) {(-x0 + half)})
      have h3 := Finset.card_insert_le (-x0) ({(-x0 + half)} : Finset (ZMod (2 ^ e)))
      simp only [Finset.card_singleton] at h3
      dsimp [T]
      omega
    exact (Finset.card_le_card hsub).trans hTcard
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hSempty]
    simp

/-- For odd `d` and `e ≥ 1`, `X² = -d` has at most four roots modulo `2^e`. -/
lemma rootsCard_zmod_two_pow_le_four (d e : ℕ) (hd : Odd d) (he : 0 < e) :
    rootsCard (ZMod (2 ^ e)) d ≤ 4 := by
  classical
  by_cases h3 : 3 ≤ e
  · exact rootsCard_zmod_two_pow_le_four_ge_three d e hd h3
  · have hle2 : e ≤ 2 := by omega
    haveI : NeZero (2 ^ e) := ⟨pow_ne_zero _ (by norm_num)⟩
    unfold rootsCard
    have hle : Nat.card {r : ZMod (2 ^ e) // r ^ 2 = -(d : ZMod (2 ^ e))} ≤
        Nat.card (ZMod (2 ^ e)) :=
      Nat.card_le_card_of_injective
        (fun x : {r : ZMod (2 ^ e) // r ^ 2 = -(d : ZMod (2 ^ e))} => x.1)
        Subtype.val_injective
    have hcard : Nat.card (ZMod (2 ^ e)) = 2 ^ e := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hcard] at hle
    interval_cases e <;> norm_num at hle ⊢ <;> omega

/-- If `p ∣ d` but `p² ∤ d`, then `X² = -d` has no root modulo `p^e` for `e ≥ 2`. -/
lemma rootsCard_zmod_prime_pow_eq_zero_of_dvd (p d e : ℕ) (hp : p.Prime)
    (hpd : p ∣ d) (hpd2 : ¬ p ^ 2 ∣ d) (he : 2 ≤ e) :
    rootsCard (ZMod (p ^ e)) d = 0 := by
  classical
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold rootsCard
  haveI hEmpty : IsEmpty {r : ZMod (p ^ e) // r ^ 2 = -(d : ZMod (p ^ e))} :=
    ⟨fun x => by
      have hxroot : x.1 ^ 2 = -(d : ZMod (p ^ e)) := x.2
      have h0 : (((x.1.val : ℤ) ^ 2 + (d : ℤ) : ℤ) : ZMod (p ^ e)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val x.1, hxroot]
        ring
      have hxA : ((p : ℤ) ^ e) ∣ (x.1.val : ℤ) ^ 2 + (d : ℤ) := by
        have hdvd :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.1.val : ℤ) ^ 2 + (d : ℤ)) (p ^ e)).mp h0
        simpa using hdvd
      have hxsq : ((p : ℤ) ^ 2) ∣ (x.1.val : ℤ) ^ 2 + (d : ℤ) := by
        apply dvd_trans ?_ hxA
        exact pow_dvd_pow (p : ℤ) he
      have hpdZ : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
      have hpa2 : (p : ℤ) ∣ (x.1.val : ℤ) ^ 2 := by
        have hp_dvd_sq : (p : ℤ) ∣ (p : ℤ) ^ 2 :=
          dvd_pow_self (p : ℤ) (by norm_num : 2 ≠ 0)
        have h1 : (p : ℤ) ∣ (x.1.val : ℤ) ^ 2 + (d : ℤ) :=
          dvd_trans hp_dvd_sq hxsq
        have h2 : (p : ℤ) ∣ (x.1.val : ℤ) ^ 2 + (d : ℤ) - (d : ℤ) := dvd_sub h1 hpdZ
        simpa using h2
      have hpa : (p : ℤ) ∣ (x.1.val : ℤ) := Int.Prime.dvd_pow' hp hpa2
      have hpa2' : ((p : ℤ) ^ 2) ∣ (x.1.val : ℤ) ^ 2 := by
        obtain ⟨t, ht⟩ := hpa
        exact ⟨t ^ 2, by rw [ht]; ring⟩
      have hdZ : ((p : ℤ) ^ 2) ∣ (d : ℤ) := by
        have hsub := dvd_sub hxsq hpa2'
        have hEq : ((x.1.val : ℤ) ^ 2 + (d : ℤ)) - (x.1.val : ℤ) ^ 2 = (d : ℤ) := by ring
        rwa [hEq] at hsub
      have hdN : p ^ 2 ∣ d := by
        have hcast : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by norm_num
        rw [← hcast] at hdZ
        exact (Int.natCast_dvd).mp hdZ
      exact hpd2 hdN⟩
  simp

/-- Local bound for odd primes: for squarefree `d`, a prime `p ≠ 2`, and `e ≥ 1`,
there are at most two roots of `X² = -d` modulo `p^e`. -/
lemma rootCount_prime_pow_le_two (d p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : Squarefree d) (he : 1 ≤ e) :
    rootCount d (p ^ e) ≤ 2 := by
  classical
  have hM : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [rootCount_eq_rootsCard d (p ^ e) hM]
  by_cases hpd : p ∣ d
  · have hnot : ¬ p ^ 2 ∣ d := by
      simpa [sq] using (Nat.squarefree_iff_prime_squarefree.mp hd p hp)
    by_cases he1 : e = 1
    · subst e
      rw [pow_one]
      exact rootsCard_zmod_prime_le_two p d hp
    · have he2 : 2 ≤ e := by omega
      rw [rootsCard_zmod_prime_pow_eq_zero_of_dvd p d e hp hpd hnot he2]
      omega
  · exact rootsCard_zmod_odd_prime_pow_le_two p d e hp hp2 he hpd

/-- Local bound at the prime `2`: for squarefree `d` and `e ≥ 1`, there are at most
four roots of `X² = -d` modulo `2^e`. -/
lemma rootCount_two_pow_le_four (d e : ℕ) (hd : Squarefree d) (he : 1 ≤ e) :
    rootCount d (2 ^ e) ≤ 4 := by
  classical
  have hM : 2 ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [rootCount_eq_rootsCard d (2 ^ e) hM]
  by_cases h2d : 2 ∣ d
  · have hnot : ¬ 2 ^ 2 ∣ d := by
      simpa [sq] using (Nat.squarefree_iff_prime_squarefree.mp hd 2 Nat.prime_two)
    by_cases he1 : e = 1
    · subst e
      have h := rootsCard_zmod_prime_le_two 2 d Nat.prime_two
      rw [pow_one]
      exact le_trans h (by norm_num)
    · have he2 : 2 ≤ e := by omega
      rw [rootsCard_zmod_prime_pow_eq_zero_of_dvd 2 d e Nat.prime_two h2d hnot he2]
      omega
  · have hdodd : Odd d := by
      have hne : ¬ Even d := by rwa [even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mp hne
    exact rootsCard_zmod_two_pow_le_four d e hdodd he

lemma prod_le_two_pow_card_of_le_two (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ p ∈ s, f p ≤ 2) :
    ∏ p ∈ s, f p ≤ 2 ^ s.card := by
  calc ∏ p ∈ s, f p ≤ ∏ _p ∈ s, (2 : ℕ) := Finset.prod_le_prod (fun p hp => h p hp)
    _ = 2 ^ s.card := by simp

lemma prod_le_four_mul_two_pow_card (s : Finset ℕ) (f : ℕ → ℕ)
    (h2 : 2 ∈ s → f 2 ≤ 4)
    (hodd : ∀ p ∈ s, p ≠ 2 → f p ≤ 2) :
    ∏ p ∈ s, f p ≤ 4 * 2 ^ s.card := by
  classical
  by_cases hmem : 2 ∈ s
  · have herase : ∏ p ∈ s.erase 2, f p ≤ 2 ^ (s.erase 2).card :=
      prod_le_two_pow_card_of_le_two (s.erase 2) f
        (fun p hp => hodd p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    have hprod : ∏ p ∈ s, f p = f 2 * ∏ p ∈ s.erase 2, f p :=
      (Finset.mul_prod_erase s f hmem).symm
    rw [hprod]
    calc f 2 * ∏ p ∈ s.erase 2, f p ≤ 4 * 2 ^ (s.erase 2).card :=
          Nat.mul_le_mul (h2 hmem) herase
      _ ≤ 4 * 2 ^ s.card := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Finset.card_erase_le)
  · have hle : ∏ p ∈ s, f p ≤ 2 ^ s.card :=
      prod_le_two_pow_card_of_le_two s f
        (fun p hp => hodd p hp (by
          intro hp2
          exact hmem (hp2 ▸ hp)))
    have hpos : 0 < 2 ^ s.card := pow_pos (by norm_num) _
    omega

/-- **Root count for squarefree `d`**: the number of roots of `X² = -d` modulo `M`
is at most `4 * 2^{ω(M)}`. -/
lemma rootCount_sqfree_le (d M : ℕ) (hd : Squarefree d) (hM : 0 < M) :
    rootCount d M ≤ 4 * 2 ^ M.primeFactors.card := by
  classical
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  rw [rootCount_eq_prod_primeFactors d M hMne]
  have hpos : ∀ p ∈ M.primeFactors, 0 < M.factorization p := by
    intro p hp
    have hmem : p ∈ (M.factorization).support := by simpa using hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have h2 : 2 ∈ M.primeFactors → rootCount d (2 ^ M.factorization 2) ≤ 4 := by
    intro h2mem
    exact rootCount_two_pow_le_four d (M.factorization 2) hd (hpos 2 h2mem)
  have hodd : ∀ p ∈ M.primeFactors, p ≠ 2 →
      rootCount d (p ^ M.factorization p) ≤ 2 := by
    intro p hp hp2
    exact rootCount_prime_pow_le_two d p (M.factorization p)
      (Nat.prime_of_mem_primeFactors hp) hp2 hd (hpos p hp)
  have hle := prod_le_four_mul_two_pow_card M.primeFactors
    (fun p => rootCount d (p ^ M.factorization p)) h2 hodd
  rw [Finset.prod_coe_sort (s := M.primeFactors)
    (f := fun p : ℕ => rootCount d (p ^ M.factorization p))]
  exact hle

/-- The square part of `k`: `∏ p^{v_p(k)/2}`. -/
noncomputable def sqPart (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)

/-- The squarefree part of `k`: `∏ p^{v_p(k) mod 2}`. -/
noncomputable def sqfreePart (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p ^ (k.factorization p % 2)

lemma sqfree_decomp (k : ℕ) (hk : 0 < k) :
    k = sqPart k ^ 2 * sqfreePart k := by
  have hkne : k ≠ 0 := Nat.ne_of_gt hk
  calc k = ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
        Nat.prod_primeFactors_pow_factorization hkne
    _ = ∏ p ∈ k.primeFactors,
          (p ^ (k.factorization p / 2)) ^ 2 * p ^ (k.factorization p % 2) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
    _ = (∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)) ^ 2 *
          ∏ p ∈ k.primeFactors, p ^ (k.factorization p % 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ = sqPart k ^ 2 * sqfreePart k := rfl

lemma factorization_sqfreePart (k q : ℕ) :
    (sqfreePart k).factorization q =
      if q ∈ k.primeFactors then k.factorization q % 2 else 0 := by
  classical
  unfold sqfreePart
  rw [Nat.factorization_prod
    (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ k.primeFactors
  · rw [if_pos hq]
    rw [Finset.sum_eq_single q]
    · rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq)]
      simp
    · intro p hp hpq
      rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp)]
      simp [Finsupp.single_apply, hpq]
    · intro hnot
      exact absurd hq hnot
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp)]
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    simp [Finsupp.single_apply, hpq]

lemma squarefree_sqfreePart (k : ℕ) : Squarefree (sqfreePart k) := by
  have hne0 : sqfreePart k ≠ 0 := by
    unfold sqfreePart
    exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Nat.squarefree_iff_factorization_le_one hne0]
  intro q
  rw [factorization_sqfreePart]
  split_ifs
  · have := Nat.mod_lt (k.factorization q) (by norm_num : 0 < 2)
    omega
  · omega

lemma sqfreePart_pos (k : ℕ) : 0 < sqfreePart k := by
  unfold sqfreePart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma gcd_natCast_dvd_left (u v : ℤ) :
    (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ u := by
  have h : Nat.gcd u.natAbs v.natAbs ∣ u.natAbs := Nat.gcd_dvd_left _ _
  have hZ : (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ (u.natAbs : ℤ) := by exact_mod_cast h
  rcases Int.natAbs_eq u with hu | hu
  · rwa [hu]
  · have hneg : (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ -(u.natAbs : ℤ) := dvd_neg.mpr hZ
    conv_rhs => rw [hu]
    exact hneg

lemma gcd_natCast_dvd_right (u v : ℤ) :
    (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ v := by
  have h : Nat.gcd u.natAbs v.natAbs ∣ v.natAbs := Nat.gcd_dvd_right _ _
  have hZ : (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ (v.natAbs : ℤ) := by exact_mod_cast h
  rcases Int.natAbs_eq v with hv | hv
  · rwa [hv]
  · have hneg : (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ -(v.natAbs : ℤ) := dvd_neg.mpr hZ
    conv_rhs => rw [hv]
    exact hneg

lemma gcd_pos_of_solution {d N : ℕ} {p : ℤ × ℤ} (hN : 0 < N)
    (h : p.2 ^ 2 + (d : ℤ) * p.1 ^ 2 = (N : ℤ)) :
    0 < Nat.gcd p.1.natAbs p.2.natAbs := by
  by_contra hle
  have hg0 : Nat.gcd p.1.natAbs p.2.natAbs = 0 := by omega
  have hu0 : p.1.natAbs = 0 := by
    have hdvd : Nat.gcd p.1.natAbs p.2.natAbs ∣ p.1.natAbs := Nat.gcd_dvd_left _ _
    rw [hg0] at hdvd
    simpa using hdvd
  have hv0 : p.2.natAbs = 0 := by
    have hdvd : Nat.gcd p.1.natAbs p.2.natAbs ∣ p.2.natAbs := Nat.gcd_dvd_right _ _
    rw [hg0] at hdvd
    simpa using hdvd
  have hu : p.1 = 0 := Int.natAbs_eq_zero.mp hu0
  have hv : p.2 = 0 := Int.natAbs_eq_zero.mp hv0
  rw [hu, hv] at h
  norm_num at h
  omega

lemma sq_dvd_of_solution {d N : ℕ} {p : ℤ × ℤ}
    (h : p.2 ^ 2 + (d : ℤ) * p.1 ^ 2 = (N : ℤ)) :
    (Nat.gcd p.1.natAbs p.2.natAbs) ^ 2 ∣ N := by
  let g : ℕ := Nat.gcd p.1.natAbs p.2.natAbs
  have hgu : (g : ℤ) ∣ p.1 := gcd_natCast_dvd_left p.1 p.2
  have hgv : (g : ℤ) ∣ p.2 := gcd_natCast_dvd_right p.1 p.2
  have hu2 : (g : ℤ) ^ 2 ∣ p.1 ^ 2 := by
    obtain ⟨a, ha⟩ := hgu
    exact ⟨a ^ 2, by rw [ha]; ring⟩
  have hv2 : (g : ℤ) ^ 2 ∣ p.2 ^ 2 := by
    obtain ⟨b, hb⟩ := hgv
    exact ⟨b ^ 2, by rw [hb]; ring⟩
  have hdu2 : (g : ℤ) ^ 2 ∣ (d : ℤ) * p.1 ^ 2 :=
    dvd_mul_of_dvd_right hu2 (d : ℤ)
  have hNdiv : (g : ℤ) ^ 2 ∣ (N : ℤ) := by
    have hsum := dvd_add hv2 hdu2
    rwa [h] at hsum
  have hcast : ((g ^ 2 : ℕ) : ℤ) = (g : ℤ) ^ 2 := by norm_num
  rw [← hcast] at hNdiv
  exact (Int.natCast_dvd).mp hNdiv

/-- Fibre bound: solutions with fixed coordinate gcd `g` reduce (by dividing by `g`)
to primitive solutions of `v² + d u² = N / g²`. -/
lemma fiber_card_le_sixteen (d N g : ℕ) (hd : Squarefree d) (hN : 0 < N)
    (hgpos : 0 < g) (hg2 : g ^ 2 ∣ N)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.2 ^ 2 + (d : ℤ) * p.1 ^ 2 = (N : ℤ))
    (hgcd : ∀ p ∈ S, Nat.gcd p.1.natAbs p.2.natAbs = g) :
    S.card ≤ 16 * 2 ^ (N / g ^ 2).primeFactors.card := by
  classical
  have hg2pos : 0 < g ^ 2 := pow_pos hgpos 2
  have hMpos : 0 < N / g ^ 2 := by
    by_contra hle
    have hq0 : N / g ^ 2 = 0 := Nat.eq_zero_of_not_pos hle
    have hdiv : N = g ^ 2 * (N / g ^ 2) := (Nat.mul_div_cancel' hg2).symm
    rw [hq0, mul_zero] at hdiv
    omega
  let a : ℤ × ℤ → ℤ := fun p => p.1 / (g : ℤ)
  let b : ℤ × ℤ → ℤ := fun p => p.2 / (g : ℤ)
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (a p, b p)
  let T : Finset (ℤ × ℤ) := S.image f
  have hgu : ∀ p ∈ S, (g : ℤ) ∣ p.1 := by
    intro p hp
    have h := gcd_natCast_dvd_left p.1 p.2
    rwa [hgcd p hp] at h
  have hgv : ∀ p ∈ S, (g : ℤ) ∣ p.2 := by
    intro p hp
    have h := gcd_natCast_dvd_right p.1 p.2
    rwa [hgcd p hp] at h
  have hqmul1 : ∀ p ∈ S, a p * (g : ℤ) = p.1 := by
    intro p hp
    exact Int.ediv_mul_cancel (hgu p hp)
  have hqmul2 : ∀ p ∈ S, b p * (g : ℤ) = p.2 := by
    intro p hp
    exact Int.ediv_mul_cancel (hgv p hp)
  have hf_inj : Set.InjOn f (S : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    have h1 : a p = a q := congrArg Prod.fst hpq
    have h2 : b p = b q := congrArg Prod.snd hpq
    apply Prod.ext
    · rw [← hqmul1 p hp, ← hqmul1 q hq, h1]
    · rw [← hqmul2 p hp, ← hqmul2 q hq, h2]
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hf_inj
  have hmemT : ∀ q ∈ T, q.2 ^ 2 + (d : ℤ) * q.1 ^ 2 = ((N / g ^ 2 : ℕ) : ℤ) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change (b p) ^ 2 + (d : ℤ) * (a p) ^ 2 = ((N / g ^ 2 : ℕ) : ℤ)
    have hmul : (g : ℤ) ^ 2 * ((b p) ^ 2 + (d : ℤ) * (a p) ^ 2) = (N : ℤ) := by
      have hsq : (g : ℤ) ^ 2 * ((b p) ^ 2 + (d : ℤ) * (a p) ^ 2) =
          (b p * (g : ℤ)) ^ 2 + (d : ℤ) * (a p * (g : ℤ)) ^ 2 := by ring
      rw [hsq, hqmul2 p hp, hqmul1 p hp]
      exact hmem p hp
    have hMcast : (g : ℤ) ^ 2 * ((N / g ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
      have hnat : g ^ 2 * (N / g ^ 2) = N := Nat.mul_div_cancel' hg2
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hnat
      push_cast at hcast
      simpa using hcast
    have hg2ne : (g : ℤ) ^ 2 ≠ 0 := by
      have hposZ : (0 : ℤ) < (g : ℤ) ^ 2 := by exact_mod_cast hg2pos
      omega
    apply mul_left_cancel₀ hg2ne
    rw [hmul, hMcast]
  have hcopT : ∀ q ∈ T, Nat.Coprime q.1.natAbs q.2.natAbs := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change Nat.Coprime (a p).natAbs (b p).natAbs
    have hpa : p.1.natAbs = g * (a p).natAbs := by
      rw [← hqmul1 p hp, Int.natAbs_mul]
      change (a p).natAbs * (g : ℤ).natAbs = g * (a p).natAbs
      rw [Int.natAbs_natCast, mul_comm]
    have hpb : p.2.natAbs = g * (b p).natAbs := by
      rw [← hqmul2 p hp, Int.natAbs_mul]
      change (b p).natAbs * (g : ℤ).natAbs = g * (b p).natAbs
      rw [Int.natAbs_natCast, mul_comm]
    have hgEq : Nat.gcd p.1.natAbs p.2.natAbs = g := hgcd p hp
    have hG : Nat.gcd (a p).natAbs (b p).natAbs = 1 := by
      have hgcdmul : Nat.gcd p.1.natAbs p.2.natAbs =
          g * Nat.gcd (a p).natAbs (b p).natAbs := by
        rw [hpa, hpb, Nat.gcd_mul_left]
      have hEq : g * 1 = g * Nat.gcd (a p).natAbs (b p).natAbs := by
        rw [mul_one]
        exact hgEq.symm.trans hgcdmul
      exact (Nat.mul_left_cancel hgpos hEq).symm
    exact Nat.coprime_iff_gcd_eq_one.mpr hG
  have hprim := primitive_card_le_four_mul_rootCount (k := d) (M := N / g ^ 2)
    (Nat.pos_of_ne_zero hd.ne_zero) hMpos T hmemT hcopT
  have hroot := rootCount_sqfree_le d (N / g ^ 2) hd hMpos
  calc S.card = T.card := hTcard.symm
    _ ≤ 4 * rootCount d (N / g ^ 2) := hprim
    _ ≤ 4 * (4 * 2 ^ (N / g ^ 2).primeFactors.card) :=
          Nat.mul_le_mul_left 4 hroot
    _ = 16 * 2 ^ (N / g ^ 2).primeFactors.card := by ring

/-- Factorization of a product of distinct primes: it is the indicator of the set. -/
lemma factorization_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ S
  · rw [if_pos hq]
    rw [Finset.sum_eq_single q]
    · simp [hS q hq]
    · intro p hp hpq
      have hqp : q ≠ p := fun h => hpq h.symm
      simp [hS p hp, Finsupp.single_apply, hqp]
    · intro hnot
      exact absurd hq hnot
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro p hp
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    simp [hS p hp, Finsupp.single_apply, hpq]

/-- The square-divisor sum is bounded by the divisor count:
`Σ_{g² | N} 2^{ω(N/g²)} ≤ τ(N)`.  (In fact equality holds; the proof below
constructs an injection from `(g, S)` with `S ⊆ primeFactors(N/g²)` into `divisors N`
via `(g,S) ↦ g² · ∏_{p∈S} p`.) -/
lemma sum_two_pow_omega_sqDivisors_le (N : ℕ) (hN : 0 < N) :
    ∑ g ∈ N.divisors.filter (fun g => g ^ 2 ∣ N),
      2 ^ (N / g ^ 2).primeFactors.card ≤ N.divisors.card := by
  classical
  let D : Finset ℕ := N.divisors.filter (fun g => g ^ 2 ∣ N)
  let A : Finset (Σ _ : ℕ, Finset ℕ) :=
    D.sigma (fun g => (N / g ^ 2).primeFactors.powerset)
  have hAcard : A.card = ∑ g ∈ D, 2 ^ (N / g ^ 2).primeFactors.card := by
    dsimp [A]
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.card_powerset]
  have hNne : N ≠ 0 := Nat.ne_of_gt hN
  have hfac : ∀ g S, g ∈ D → S ∈ (N / g ^ 2).primeFactors.powerset → ∀ q,
      (g ^ 2 * ∏ p ∈ S, p).factorization q =
        2 * g.factorization q + (if q ∈ S then 1 else 0) := by
    intro g S hgD hSpow q
    have hg2 : g ^ 2 ∣ N := (Finset.mem_filter.mp hgD).2
    have hgdiv : g ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hgD).1).1
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgdiv hN
    have hSsub : S ⊆ (N / g ^ 2).primeFactors := Finset.mem_powerset.mp hSpow
    have hSprime : ∀ p ∈ S, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
    have hradne : (∏ p ∈ S, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => (hSprime p hp).ne_zero)
    rw [Nat.factorization_mul (pow_ne_zero 2 (Nat.pos_iff_ne_zero.mp hgpos)) hradne]
    rw [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [factorization_prod_primes S hSprime q]
  have hmem_div : ∀ x ∈ A, x.1 ^ 2 * ∏ p ∈ x.2, p ∈ N.divisors := by
    intro x hx
    rcases x with ⟨g, S⟩
    have hx' := Finset.mem_sigma.mp hx
    have hgD : g ∈ D := hx'.1
    have hSpow : S ∈ (N / g ^ 2).primeFactors.powerset := hx'.2
    have hg2 : g ^ 2 ∣ N := (Finset.mem_filter.mp hgD).2
    have hgdiv : g ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hgD).1).1
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgdiv hN
    have hMpos : 0 < N / g ^ 2 := by
      by_contra hle
      have hq0 : N / g ^ 2 = 0 := Nat.eq_zero_of_not_pos hle
      have hdiv : N = g ^ 2 * (N / g ^ 2) := (Nat.mul_div_cancel' hg2).symm
      rw [hq0, mul_zero] at hdiv
      omega
    have hSsub : S ⊆ (N / g ^ 2).primeFactors := Finset.mem_powerset.mp hSpow
    have hSprime : ∀ p ∈ S, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
    have hradne : (∏ p ∈ S, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => (hSprime p hp).ne_zero)
    have hd0 : g ^ 2 * ∏ p ∈ S, p ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero 2 (Nat.pos_iff_ne_zero.mp hgpos)) hradne
    apply Nat.mem_divisors.mpr
    constructor
    · rw [← Nat.factorization_le_iff_dvd hd0 hNne]
      rw [Finsupp.le_def]
      intro q
      have hfacd := hfac g S hgD hSpow q
      have hle_g2 : (g ^ 2).factorization ≤ N.factorization :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.pos_iff_ne_zero.mp hgpos)) hNne).mpr hg2
      have hbase : 2 * g.factorization q ≤ N.factorization q := by
        have h := (Finsupp.le_def.mp hle_g2) q
        simpa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h
      rw [hfacd]
      by_cases hqS : q ∈ S
      · have hqM : q ∈ (N / g ^ 2).primeFactors := hSsub hqS
        have hqdata := Nat.mem_primeFactors.mp hqM
        have hMfacpos : 0 < (N / g ^ 2).factorization q :=
          hqdata.1.factorization_pos_of_dvd (Nat.ne_of_gt hMpos) hqdata.2.1
        have hMfac : (N / g ^ 2).factorization q =
            N.factorization q - 2 * g.factorization q := by
          have h := congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_div hg2)
          simpa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h
        rw [if_pos hqS]
        omega
      · rw [if_neg hqS, add_zero]
        exact hbase
    · exact hNne
  let ψ : (Σ _ : ℕ, Finset ℕ) → ℕ := fun x => x.1 ^ 2 * ∏ p ∈ x.2, p
  have hinj : Set.InjOn ψ (A : Set (Σ _ : ℕ, Finset ℕ)) := by
    intro x hx y hy hxy
    rcases x with ⟨g1, S1⟩
    rcases y with ⟨g2, S2⟩
    have hx' := Finset.mem_sigma.mp hx
    have hy' := Finset.mem_sigma.mp hy
    have hg1D : g1 ∈ D := hx'.1
    have hg2D : g2 ∈ D := hy'.1
    have hS1pow : S1 ∈ (N / g1 ^ 2).primeFactors.powerset := hx'.2
    have hS2pow : S2 ∈ (N / g2 ^ 2).primeFactors.powerset := hy'.2
    have hg1div : g1 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg1D).1).1
    have hg2div : g2 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg2D).1).1
    have hg1pos : 0 < g1 := Nat.pos_of_dvd_of_pos hg1div hN
    have hg2pos : 0 < g2 := Nat.pos_of_dvd_of_pos hg2div hN
    have hg1ne : g1 ≠ 0 := Nat.pos_iff_ne_zero.mp hg1pos
    have hg2ne : g2 ≠ 0 := Nat.pos_iff_ne_zero.mp hg2pos
    have h2g : ∀ q, 2 * g1.factorization q +
        (if q ∈ S1 then 1 else 0) = 2 * g2.factorization q +
          (if q ∈ S2 then 1 else 0) := by
      intro q
      have h := congrArg (fun n : ℕ => n.factorization q) hxy
      change (g1 ^ 2 * ∏ p ∈ S1, p).factorization q =
        (g2 ^ 2 * ∏ p ∈ S2, p).factorization q at h
      rw [hfac g1 S1 hg1D hS1pow q, hfac g2 S2 hg2D hS2pow q] at h
      exact h
    have hparity : ∀ q, (if q ∈ S1 then (1 : ℕ) else 0) =
        (if q ∈ S2 then 1 else 0) := by
      intro q
      have h := h2g q
      by_cases h1 : q ∈ S1 <;> by_cases h2 : q ∈ S2 <;>
        simp [h1, h2] at h ⊢ <;> omega
    have hmemS : ∀ q, q ∈ S1 ↔ q ∈ S2 := by
      intro q
      have hp := hparity q
      by_cases h1 : q ∈ S1 <;> by_cases h2 : q ∈ S2
      · simp [h1, h2]
      · exfalso
        simp [h1, h2] at hp
      · exfalso
        simp [h1, h2] at hp
      · simp [h1, h2]
    have hS : S1 = S2 := Finset.ext hmemS
    have hgfac : ∀ q, g1.factorization q = g2.factorization q := by
      intro q
      have h := h2g q
      have hp := hparity q
      omega
    have hg : g1 = g2 := Nat.eq_of_factorization_eq hg1ne hg2ne hgfac
    subst hg
    subst hS
    rfl
  have hcard_image : (A.image ψ).card = A.card := Finset.card_image_of_injOn hinj
  have hsub : A.image ψ ⊆ N.divisors := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hmem_div x hx
  calc ∑ g ∈ N.divisors.filter (fun g => g ^ 2 ∣ N),
        2 ^ (N / g ^ 2).primeFactors.card
      = ∑ g ∈ D, 2 ^ (N / g ^ 2).primeFactors.card := by rfl
    _ = A.card := hAcard.symm
    _ = (A.image ψ).card := hcard_image.symm
    _ ≤ N.divisors.card := Finset.card_le_card hsub

/-- **Squarefree case**: for squarefree `d > 0`, a finite set of integer solutions of
`v² + d u² = N` has at most `16 * τ(N)` elements. -/
theorem card_le_sixteen_mul_divisors_sqfree (d N : ℕ) (hd : Squarefree d) (hN : 0 < N)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.2 ^ 2 + (d : ℤ) * p.1 ^ 2 = (N : ℤ)) :
    S.card ≤ 16 * N.divisors.card := by
  classical
  let gg : ℤ × ℤ → ℕ := fun p => Nat.gcd p.1.natAbs p.2.natAbs
  let W : Finset ℕ := S.image gg
  have hpos : ∀ p ∈ S, 0 < gg p := fun p hp => gcd_pos_of_solution hN (hmem p hp)
  have hg2 : ∀ p ∈ S, (gg p) ^ 2 ∣ N := fun p hp => sq_dvd_of_solution (hmem p hp)
  have hWsub : W ⊆ N.divisors.filter (fun g => g ^ 2 ∣ N) := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, Nat.ne_of_gt hN⟩, hg2 p hp⟩
    exact Nat.dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) (hg2 p hp)
  have hfiber : ∀ g ∈ W, (S.filter (fun p => gg p = g)).card ≤
      16 * 2 ^ (N / g ^ 2).primeFactors.card := by
    intro g hg
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hg
    refine fiber_card_le_sixteen d N (gg p0) hd hN (hpos p0 hp0) (hg2 p0 hp0)
      (S.filter (fun p => gg p = gg p0)) ?_ ?_
    · intro p hp
      exact hmem p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  calc S.card = ∑ g ∈ W, (S.filter (fun p => gg p = g)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem gg hp)
    _ ≤ ∑ g ∈ W, 16 * 2 ^ (N / g ^ 2).primeFactors.card := Finset.sum_le_sum hfiber
    _ ≤ ∑ g ∈ N.divisors.filter (fun g => g ^ 2 ∣ N),
          16 * 2 ^ (N / g ^ 2).primeFactors.card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hWsub
        intro g hgW hgD
        positivity
    _ = 16 * ∑ g ∈ N.divisors.filter (fun g => g ^ 2 ∣ N),
          2 ^ (N / g ^ 2).primeFactors.card := by
        rw [Finset.mul_sum]
    _ ≤ 16 * N.divisors.card :=
        Nat.mul_le_mul_left 16 (sum_two_pow_omega_sqDivisors_le N hN)

/-- **Main theorem**: for any `k > 0` and `N > 0`, a finite set of integer solutions of
`v² + k u² = N` has at most `16 * τ(N)` elements.  The constant `16` is absolute
(independent of `k`). -/
theorem add_sq_mul_sq_card_le_sixteen_mul_divisors
    (k : ℕ) (hk : 0 < k) (N : ℕ) (hN : N ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.2 ^ 2 + (k : ℤ) * p.1 ^ 2 = (N : ℤ)) :
    S.card ≤ 16 * N.divisors.card := by
  classical
  let s := sqPart k
  let d := sqfreePart k
  have hkdec : k = s ^ 2 * d := sqfree_decomp k hk
  have hdpos : 0 < d := sqfreePart_pos k
  have hdsq : Squarefree d := squarefree_sqfreePart k
  let f : ℤ × ℤ → ℤ × ℤ := fun p => ((s : ℤ) * p.1, p.2)
  let T : Finset (ℤ × ℤ) := S.image f
  have hkZ : (k : ℤ) = (s : ℤ) ^ 2 * (d : ℤ) := by exact_mod_cast hkdec
  have hsZ : (s : ℤ) ≠ 0 := by
    intro hs0
    rw [hs0] at hkZ
    simp at hkZ
    have : (k : ℤ) = 0 := by simpa using hkZ
    have : k = 0 := by exact_mod_cast this
    omega
  have hf_inj : Set.InjOn f (S : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    have h1 : (s : ℤ) * p.1 = (s : ℤ) * q.1 := by simpa [f] using congrArg Prod.fst hpq
    have h2 : p.2 = q.2 := by simpa [f] using congrArg Prod.snd hpq
    exact Prod.ext (mul_left_cancel₀ hsZ h1) h2
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hf_inj
  have hmemT : ∀ q ∈ T, q.2 ^ 2 + (d : ℤ) * q.1 ^ 2 = (N : ℤ) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change p.2 ^ 2 + (d : ℤ) * ((s : ℤ) * p.1) ^ 2 = (N : ℤ)
    calc p.2 ^ 2 + (d : ℤ) * ((s : ℤ) * p.1) ^ 2
        = p.2 ^ 2 + ((s : ℤ) ^ 2 * (d : ℤ)) * p.1 ^ 2 := by ring
      _ = p.2 ^ 2 + (k : ℤ) * p.1 ^ 2 := by rw [← hkZ]
      _ = (N : ℤ) := hmem p hp
  calc S.card = T.card := hTcard.symm
    _ ≤ 16 * N.divisors.card :=
        card_le_sixteen_mul_divisors_sqfree d N hdsq (Nat.pos_of_ne_zero hN) T hmemT

end DefiniteGeneral
