import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

/-!
# 不定型圆锥曲线整数点：平方判别式情形

Blue3 的 δ-分解把计数压到「固定 `(δ, y₁)` 后 `(y₂,y₃)` 满足一个二元二次方程」。
配方后是 `u² − D v² = N'` 型。本文件处理 **`D = k²` 是完全平方** 的情形：

    u² − k² v² = N  ⟺  (u − kv)(u + kv) = N,

于是映射 `(u,v) ↦ u − kv` 在 `N ≠ 0` 时**单射**，解数不超过 `2·τ(|N|)`。
-/

namespace ConicBound

/-- **核心单射性**：`N = u² − k²v² ≠ 0` 时，`u − kv` 决定 `(u,v)`。 -/
theorem sq_sub_sq_inj {k : ℤ} (hk : k ≠ 0) {u v u' v' : ℤ}
    (hN : u ^ 2 - k ^ 2 * v ^ 2 ≠ 0)
    (hd : u - k * v = u' - k * v')
    (h : u ^ 2 - k ^ 2 * v ^ 2 = u' ^ 2 - k ^ 2 * v' ^ 2) :
    u = u' ∧ v = v' := by
  have key1 : (u - k * v) * (u + k * v) = u ^ 2 - k ^ 2 * v ^ 2 := by ring
  have key2 : (u' - k * v') * (u' + k * v') = u' ^ 2 - k ^ 2 * v' ^ 2 := by ring
  have hne : u - k * v ≠ 0 := by
    intro h0
    exact hN (by rw [← key1, h0, zero_mul])
  have hsum : u + k * v = u' + k * v' := by
    have hproof : (u - k * v) * (u + k * v) = (u' - k * v') * (u' + k * v') := by
      rw [key1, key2]
      exact h
    have hne' : u' - k * v' ≠ 0 := by rw [← hd]; exact hne
    rw [hd] at hproof
    exact mul_left_cancel₀ hne' hproof
  have hu : u = u' := by linarith
  have hv : v = v' := by
    have : k * v = k * v' := by linarith
    exact mul_left_cancel₀ hk this
  exact ⟨hu, hv⟩

/-- 推论：解集在 `u − kv` 下的像是**单射**。 -/
theorem sq_sub_sq_injOn {k : ℤ} (hk : k ≠ 0) (N : ℤ) (hN : N ≠ 0) :
    Set.InjOn (fun p : ℤ × ℤ => p.1 - k * p.2)
      {p : ℤ × ℤ | p.1 ^ 2 - k ^ 2 * p.2 ^ 2 = N} := by
  intro p hp q hq heq
  have hp' : p.1 ^ 2 - k ^ 2 * p.2 ^ 2 = N := hp
  have hq' : q.1 ^ 2 - k ^ 2 * q.2 ^ 2 = N := hq
  have hN' : p.1 ^ 2 - k ^ 2 * p.2 ^ 2 ≠ 0 := by rw [hp']; exact hN
  have hEq : p.1 ^ 2 - k ^ 2 * p.2 ^ 2 = q.1 ^ 2 - k ^ 2 * q.2 ^ 2 := by rw [hp', hq']
  obtain ⟨h1, h2⟩ := sq_sub_sq_inj hk hN' heq hEq
  exact Prod.ext h1 h2

/-- **除子界**（平方判别式情形）：`N ≠ 0` 时 `u² − k²v² = N` 的整数解数 ≤ `2·τ(|N|)`。

`g(u,v) = u − kv` 在解集上单射，且取值必整除 `N`；带符号整除子最多 `2·τ(|N|)` 个。 -/
theorem sq_sub_sq_card_le {k : ℤ} (hk : k ≠ 0) (N : ℤ) (hN : N ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ p ∈ S, p.1 ^ 2 - k ^ 2 * p.2 ^ 2 = N) :
    S.card ≤ 2 * N.natAbs.divisors.card := by
  classical
  set g : ℤ × ℤ → ℤ := fun p => p.1 - k * p.2 with hgdef
  have hinj : Set.InjOn g (S : Set (ℤ × ℤ)) := by
    intro a ha b hb h
    have haN : a.1 ^ 2 - k ^ 2 * a.2 ^ 2 = N := hmem a ha
    have hbN : b.1 ^ 2 - k ^ 2 * b.2 ^ 2 = N := hmem b hb
    have hne : a.1 ^ 2 - k ^ 2 * a.2 ^ 2 ≠ 0 := by rw [haN]; exact hN
    have hEq : a.1 ^ 2 - k ^ 2 * a.2 ^ 2 = b.1 ^ 2 - k ^ 2 * b.2 ^ 2 := by rw [haN, hbN]
    obtain ⟨h1, h2⟩ := sq_sub_sq_inj hk hne h hEq
    exact Prod.ext h1 h2
  set T : Finset ℤ :=
    (N.natAbs.divisors.image (fun n : ℕ => (n : ℤ))) ∪
      (N.natAbs.divisors.image (fun n : ℕ => -((n : ℤ)))) with hTdef
  have hNT : N.natAbs ≠ 0 := by
    intro h0
    exact hN (Int.natAbs_eq_zero.mp h0)
  have hmemT : ∀ p ∈ S, g p ∈ T := by
    intro p hp
    have h1 : g p * (p.1 + k * p.2) = N := by
      rw [hgdef]
      rw [show (p.1 - k * p.2) * (p.1 + k * p.2) = p.1 ^ 2 - k ^ 2 * p.2 ^ 2 by ring]
      exact hmem p hp
    have h1' : (g p).natAbs * (p.1 + k * p.2).natAbs = N.natAbs := by
      have := congrArg Int.natAbs h1
      rwa [Int.natAbs_mul] at this
    have hdvd : (g p).natAbs ∣ N.natAbs := ⟨_, h1'.symm⟩
    have hmemd : (g p).natAbs ∈ N.natAbs.divisors := Nat.mem_divisors.mpr ⟨hdvd, hNT⟩
    rcases Int.natAbs_eq (g p) with h | h
    · rw [h]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmemd)
    · rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmemd)
  have hcard : (S.image g).card ≤ T.card := Finset.card_le_card (by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hmemT p hp)
  have hT : T.card ≤ 2 * N.natAbs.divisors.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (N.natAbs.divisors.image (fun n : ℕ => (n : ℤ))).card ≤
        N.natAbs.divisors.card := Finset.card_image_le
    have h2 : (N.natAbs.divisors.image (fun n : ℕ => -((n : ℤ)))).card ≤
        N.natAbs.divisors.card := Finset.card_image_le
    omega
  calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := hcard
    _ ≤ 2 * N.natAbs.divisors.card := hT
/-- **`M^ε` 形式**（平方判别式情形）：接上已核验 cut 模块的 `divisor_bound`，
解数被 `|N|^δ` 控制。

这条就是 Blue3 的 δ-分解里 `D = k²` 那一支需要的输入。 -/
theorem sq_sub_sq_card_le_pow {k : ℤ} (hk : k ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℤ), N ≠ 0 → ∀ S : Finset (ℤ × ℤ),
      (∀ p ∈ S, p.1 ^ 2 - k ^ 2 * p.2 ^ 2 = N) →
      (S.card : ℝ) ≤ C * (N.natAbs : ℝ) ^ δ := by
  obtain ⟨C₀, hC₀, hdiv⟩ :=
    GoldbachPolynomialDivisors.divisor_bound hδ
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro N hN S hmem
  have hNT : N.natAbs ≠ 0 := by
    intro h0; exact hN (Int.natAbs_eq_zero.mp h0)
  have h1 : S.card ≤ 2 * N.natAbs.divisors.card := sq_sub_sq_card_le hk N hN S hmem
  have h2 : (N.natAbs.divisors.card : ℝ) ≤ C₀ * (N.natAbs : ℝ) ^ δ := by
    exact hdiv N.natAbs (Nat.pos_of_ne_zero hNT)
  have h3 : (S.card : ℝ) ≤ 2 * (N.natAbs.divisors.card : ℝ) := by exact_mod_cast h1
  have h4 : (0 : ℝ) ≤ (N.natAbs : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith [h2, h3, h4, hC₀]
/-- **圆锥曲线的配方恒等式**：任意二元二次方程都等价于 `4AC·u² + v² = N′`。

    4AC(2AX+B)² + (4ACY+2AD)² − [4AC(B²−4AE) + 4A²D²]
      = 16A²C · (AX² + BX + CY² + DY + E)

所以 `A ≠ 0, C ≠ 0` 时，原方程 `AX²+BX+CY²+DY+E = 0` 等价于 `4AC·u² + v² = N′`，其中
`u = 2AX+B`、`v = 4ACY+2AD`、`N′ = 4AC(B²−4AE) + 4A²D²`。

- `4AC > 0` → 定型（椭圆）
- `4AC < 0` → 不定型（双曲）
- `4AC` 是完全平方 → 归入 `sq_sub_sq_card_le` 那一支
-/
theorem conic_canonical (A B C D E x y : ℤ) :
    4 * A * C * (2 * A * x + B) ^ 2 + (4 * A * C * y + 2 * A * D) ^ 2
        - (4 * A * C * (B ^ 2 - 4 * A * E) + 4 * A ^ 2 * D ^ 2)
      = 16 * A ^ 2 * C * (A * x ^ 2 + B * x + C * y ^ 2 + D * y + E) := by
  ring_nf

end ConicBound