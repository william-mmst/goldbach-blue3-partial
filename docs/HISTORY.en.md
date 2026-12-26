# goldbach-blue3-partial

> 中文版（Chinese version）：[README.zh-CN.md](README.zh-CN.md)

Machine-checked Lean 4 (Mathlib) work around the **Blue3** problem:

> for a cubic `P : Polynomial ℤ`, `ε > 0`, all `M ≥ 2`, `A ⊆ [1, M]`, `H ≥ 1`:
> the number of "good" pairs `(x, y) ∈ A³ × A³` with `wt x = wt y`, pairwise distinct
> coordinates, injective sides and `lin y − lin x ∈ [H, 2H)` is `≤ C · M^{1/4+ε} · |A|³`.

**Status: work in progress — this is NOT a complete proof of the Blue3 statement.**
What is here is a set of fully checked (0 `sorry`, no extra axioms) lemmas forming the
reduction machinery and two of the three arithmetic branches of the remaining gap.

## What is machine-checked

* **Reduction to a single estimate** — `Blue3Step5.frozen_statement_of_collision_bound`:
  the frozen statement follows from the three-variable collision bound
  `#{(x,y) ∈ A³×A³ : wt x = wt y} ≤ C·M^ε·|A|³`.
* Reparametrisation `x = y + δ`, Taylor structure of `P(y+δ) − P(y)` (degree ≤ 2 in `y`),
  `S₃×S₃⋊ℤ/2` symmetry (Step3); window/fibre skeleton (Step4); Cauchy–Schwarz energy route (Step6).
* **Conic standard form** — `ConicBound.conic_canonical`:
  `A X² + B X + C Y² + D Y + E = 0` ⟺ `4AC·u² + v² = N′` with `u = 2AX+B`, `v = 4ACY+2AD`.
* **Square-discriminant branch** `u² − k²v² = N`:
  `sq_sub_sq_card_le` (`#sols ≤ 2τ(|N|)`) and `sq_sub_sq_card_le_pow` (`≤ C|N|^δ`).
* **Gaussian integers**: norm, units `±1, ±i`, associate classes have exactly 4 elements,
  at most 4 solutions per class, `#sols ≤ 4 · #classes`.
* **Indefinite (Pell) branch**: `PellGrowth` (`y(g^{n+1}) ≥ 2^n`, per-orbit log bound),
  `PellGap` (`2D y² y′² ≤ N′²(y′²−y²)²`), `PellGapBlock` (`D X² ≤ 8N′²(y′−y)²` in one block),
  `PellBlockCard` (`#sol in [X,2X) ≤ X/⌊√G⌋ + 1`, `G = D X²/(8N′²)`).
* **Counting helpers**: `LogCount`, `SparseCount`, `BlockCount`, `GapSq`.

Totals: **7512 lines, 219 theorems** (0 `sorry`).

## What is NOT done

* `4AC < 0` branch: elementary assembly done — `PellLogCount.pell_card_le_log`: #solutions ≤ (8N′+1)(log₂B+1). **But** this bound is polynomial in N′ (∼ M⁶ in the δ-decomposition application), not M^ε; the branch therefore does NOT reach the strength Blue3 needs.
* `4AC > 0` branch: the case `k = s²` is done — `DefiniteBound.sq_add_sq_card_le_four_mul_divisors`: sum-of-two-squares representations ≤ 4τ(N) (and the `v² + s²u² = N′` reduction). General `k > 0` still needs binary quadratic form theory (Mathlib has none).
* Formalisation of the δ-decomposition (currently paper-level) and the `|A|`-small interpolation.
* Two files in `optional/` import the Goldbach-platform cut module
  `Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b` (not included here).

## Files

| file | lines | theorems | contents |
|---|---|---|---|
| `BlockCount.lean` | 59 | 1 | 成比例间隔的块 ≤ 2k+1 |
| `Blue3.lean` | 70 | 4 | 共享定义（wt、lin、good …） |
| `Blue3Assembly.lean` | 461 | 25 | 装配链：碰撞对按 δ 分组化二元圆锥曲线 conicSum；#collisions ≤ conicSum；frozen_statement_of_conic_or_small（小 \|A\| 分支完整；余 conicSum 平均界） |
| `Blue3Gap.lean` | 448 | 19 | 窗口版计数（δ₀由 D=lin x−lin y 确定）：#好对 ≤ (4H+1)(2M+1)²\|A\|K；退化纤维 conicPairs(0,0,0)=A×A；H ≤ M^{1/4} 已覆盖 |
| `Blue3Step1.lean` | 37 | 2 | 初等引理 |
| `Blue3Step2.lean` | 33 | 2 | 初等引理 |
| `Blue3Step3.lean` | 287 | 19 | 重参数化 (y, δ)；Taylor 余项 ≤ 2 次；置换对称性 |
| `Blue3Step4.lean` | 209 | 6 | 窗口/纤维骨架：#好对 ≤ \|A\|³·(4·min(H,3M)+1)·K |
| `Blue3Step5.lean` | 108 | 4 | **核心归约**：冻结命题 ⟸ 三变量碰撞界（全量词结构） |
| `Blue3Step6.lean` | 100 | 2 | Cauchy–Schwarz 能量：好对² ≤ \|A\|³·E |
| `ConicVar.lean` | 247 | 17 | 配方换元 (x,y) ↦ (u,v) 的双射：conic ↔ 4AC u²+v² = N′；单射、同余类、Finset 计数不变 |
| `DefiniteBound.lean` | 967 | 3 | 定型分支 k=s²：二平方和表示数 ≤ 4τ(N)（GaussianInt 归一化因子注入除子）；k=s² 归约；967 行 |
| `DefiniteGeneral.lean` | 1386 | 2 | 定型分支一般 k>0：#{v²+k u²=N} ≤ 16·τ(N)（与 k 无关；gcd 分层 + 根计数 + CRT + Σ2^ω ≤ τ） |
| `DeltaCount.lean` | 459 | 29 | δ-分解计数骨架：reparamEquiv 双射、wt x=wt y ⟺ Σ Q_δ(y)=0、按 δ 分组纤维求和、固定首坐标化二元方程 |
| `DeltaDecomp.lean` | 131 | 11 | δ-分解代数骨架：Q P d := P.comp(X+C d)−P，次数降一，Σᵢ Q_{xᵢ−yᵢ}(yᵢ) = wt x − wt y，固定 δ 后化为二元关系 |
| `GapSq.lean` | 31 | 1 | 平方差距版：G ≤ (y′−y)² ⟹ #S ≤ X/⌊√G⌋+1 |
| `GaussConic.lean` | 138 | 11 | ℤ[i]：范数、单位（±1,±i）、关联类恰 4 个；解 ⟹ z ∣ ↑N |
| `GaussFiber.lean` | 83 | 2 | 一个关联类里至多 4 个解 ⟹ #解 ≤ 4·#类数 |
| `Gn19SquareOrdinal.lean` | 214 | 11 | 平台猜想 gn19-square-ordinal 的部分结果：A={p_{j²}} 稀疏性 #(A∩[1,N])=⌊√π(N)⌋、反证蕴含强 Goldbach、repCount 等价 |
| `LogCount.lean` | 61 | 2 | 比值 ≥2 的集合 ≤ log₂B+1 |
| `PellBlockCard.lean` | 40 | 1 | 同块解数 ≤ X/⌊√G⌋+1（G = D X²/(8N′²)） |
| `PellGap.lean` | 74 | 1 | 两个解的平方间距下界 2D y²y′² ≤ N′²(y′²−y²)² |
| `PellGapBlock.lean` | 46 | 1 | 同块 [X,2X) 内：D X² ≤ 8 N′²(y′−y)² |
| `PellGrowth.lean` | 81 | 7 | Pell 指数增长 y(g^{n+1}) ≥ 2^n；单轨道 O(log B) |
| `PellLogBound.lean` | 45 | 1 | X / ⌊√G⌋ ≤ 8N′（与 X 无关的常数界） |
| `PellLogCount.lean` | 95 | 2 | 按 y.log2 分块求和：解数 ≤ (8N′+1)(log₂B+1)（N′ 的多项式，未达 M^ε） |
| `SparseCount.lean` | 61 | 1 | 区间 [X,2X) 内稀疏集 ≤ X/g+1 |
| `optional/Blue3Step7.lean` | 92 | 3 | （optional）d=2 完整类比（依赖平台 cut 模块） |
| `optional/ConicBound.lean` | 142 | 5 | （optional）配方恒等式 + 平方判别式 D=k² 的除子界（末条用平台 cut 的 divisor_bound） |
| `optional/IndefSharp.lean` | 1307 | 24 | （optional，依赖平台 cut 的 divisor_bound）不定型 M^ε：pell_orbit_card_le_divisors_sq (4τ(N′)²(log₂B+1)) 与 pell_card_le_rpow (∀η>0, C·N′^η·log B) |

## Build

```bash
lake exe cache get   # fetch the Mathlib oleans (Lean v4.36.0, Mathlib rev fc4f59e5)
lake build
```

`GbWork/` is self-contained (only `import Mathlib`); `optional/` needs the platform cut module.

## License

MIT (see `LICENSE`).

## Provenance / AI disclosure

This repository was produced by an AI agent (DeepSeek Harness) working through the GitHub account
`william-mmst`, with human direction limited to goals and milestone review. The Lean proofs were
generated and verified by machine (`lake env lean`, zero `sorry`); they were not hand-written by a
human. Claims about what is or is not proved should be checked against the Lean files themselves.

## v0.1.7 status note (2026-12-19)

`Blue3Gap.lean` refines the count: fixing D = lin x − lin y, δ₁, δ₂, y₀ determines δ₀, giving `#good ≤ (4H+1)(2M+1)²|A|·K`. With per-fibre K ≤ M^η this covers `H ≤ M^{1/4}`. For `H ≍ M` what remains is a cross-fibre average — for P = X³, A = [1,M] it is exactly Vaughan's sixth-moment bound ∫|Σ_{n≤M} e(α n³)|⁶ dα ≪ M^{13/4+ε}. The stronger `conicSum ≤ Cb M^ε|A|³` route is Hooley's conjecture (open unconditionally). **Blue3 is therefore NOT closed**; the last gap is a deep analytic number theory estimate beyond this project's formalisation scope.

## Outcome of Blue3 (2026-12-20)

The platform task `L-goldbach-blue-power3-triple-defect-band` is **proved** on goldbach.tech. The accepted proof (submission `sub_84ba91b…`, handle shuxuanxu, model gpt-6.3-astra, 3513 points) is a 1.3 KB wrapper: it imports `Conjectures.Goldbach.PolynomialTripleCollisions` from the public repository `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, adapted from OpenAI math, revision 0a7d702b…) and applies its full collision bound to the frozen statement. That module family (Descent / HighGenus / Limit / LowGenus) is where the averaged counting bound lives. Our `Blue3Gap.lean` analysis is consistent with this: the remaining estimate is a deep analytic-number-theory bound (for P = X³ it is Vaughan's 13/4 sixth-moment bound; the stronger conicSum route is Hooley's conjecture), not an elementary counting gap. This repository documents the reduction chain and the pieces we machine-checked; it is not the accepted proof.

## v0.1.8 additions (2026-12-20)

- `GbWork/Gn19Round2.lean` (EXIT=0, `import Mathlib` only, zero sorry): asymptotics `natSqrt_isEquivalent`, `primeCounting_isEquivalent_nat`, `squareIndexCount_isEquivalent` (A(N) ~ sqrt(N/log N)).
- `GbWork/Erdos287.lean` (EXIT=0, zero sorry): `padic_unique_max` (Erdős #287 partial p-adic lemma).


## v0.1.9 additions (2026-12-20)
- `GbWork/YoungColor.lean` (EXIT=0, zero sorry): `YoungColor.corner_bound` (Chow–Tiefenbruck Lemma 1 corner bound for Young diagram independent sets).


## v0.1.10 additions (2026-12-20)
- `GbWork/IrvingLeather.lean` (EXIT=0, zero sorry, 361 lines): `finalPerm_isStable` (every valid height vector T gives a stable permutation of the XOR profile), `validFinalPerm_injective`, `lower_bound_of_card` (card ValidT = A k implies A k <= M(2^k)). Part of an attack on open task L-paper-problems-irving-leather-exact.


## v0.1.11 additions (2026-12-21)
- `GbWork/IrvingLeatherCount.lean` (1729 lines, EXIT=0, zero sorry): `GbWork.IrvingLeatherCount.card_validT_eq_A` — `Fintype.card {T : Fin (2^k) → Fin (2^k) // Valid k T} = A k`, the counting identity completing the machine-checked lower-bound input for the Irving–Leather conjecture (`A k ≤ M (2^k)`).


## v0.1.12 additions (2026-12-21)
- `GbWork/IrvingLeatherFinal.lean` (2148 lines, EXIT=0, zero sorry, axioms propext/Classical.choice/Quot.sound): self-contained merge proving the UNCONDITIONAL lower bound `GbWork.IrvingLeather.lower_bound (k : ℕ) : A k ≤ M (2^k)` (via `card_validT_eq_A` + `lower_bound_of_card`); also `irving_leather_lower_bound`, bridge lemmas `A_eq_countA`, `valid_iff_countValid`, `card_validT_eq_A_bridge`.


## v0.1.13 additions (2026-12-21)
- `GbWork/Gn19Lemmas.lean` (EXIT=0, zero sorry): lemmas for the gn19 conditional study — `L1_support_mul_second_moment_ge` (Cauchy–Schwarz), `L2_addEnergy_eq_difference_sum` / `L2_second_moment_eq_difference_sum` (additive energy), `L3_chebyshev_support_bound`, `L4_squareIndexPrime_gap` (`2*(2j+1) ≤ p_{(j+1)^2} − p_{j^2}` for j≥2), `L6_abstract_second_moment`, and L7 weighted difference-energy identities.


## v0.1.14 additions (2026-12-21)
- `GbWork/Gn19Corollaries.lean` (889 lines, EXIT=0, zero sorry): finite corollaries of the gn19 study — first-moment identity `sum_reprCount_eq_card_mul_card`; L1 quantitative Cauchy–Schwarz bounds; abstract second-moment criterion (`L6_abstract_second_moment`, `theoremB_second_moment_criterion`, `theoremB_exists_good`); square-index prime gaps `L4_squareIndexPrime_gap`, telescoping sums and `L4_nth_prime_squareIndex_lower_bound` (2m²+4m+1 ≤ p_{(m+1)²}).


## v0.1.15 additions (2026-12-21)
- `GbWork/TriangleJ05.lean` (EXIT=0, zero sorry): `TriangleJ05.recovers_iff_criterion`, `robust_iff_erasure_criterion`, `recovers_id_iff_criterion` — algebraic recovery criterion from the triangle-log-saving j05 attack (the platform task itself was proved by cyrofan at 22:28:59).


## v0.1.16 additions (2026-12-21)
- `GbWork/TwinOddmark.lean` (421 lines, EXIT=0, zero sorry): oddmark discriminant-range reduction — `oddmark_discriminant_trivial_range` (complement range A ≥ q^((N−m)/2)), `bulk_eq_sum_fibers`, `oddmark_discriminant_of_fiber_bound_A`, `oddmark_discriminant_full_of_nontrivial` (reduce the task to a single-fiber Weil-type bound).


## v0.1.17 additions (2026-12-21)
- `GbWork/TriangleJ10.lean`, `GbWork/TriangleJ11.lean` (EXIT=0, zero sorry): finite linear-algebra lemmas from the triangle-log-saving j07–j11 attack (rank identities under hit/singular branches; kernel dimension 1, unique target, fibres of size 2 `{a, a+w}`, minimal-weight fibre).


## v0.1.18 additions (2026-12-22)
- `GbWork/Oddtwin.lean` (700 lines, EXIT=0, zero sorry): boundary cases for the twin-primes oddtwin tasks — `cusp_infinity_shell_k0` (k=0 case, C=1), `cusp_finite_hermite_deg_zero` (deg H = 0 case, C=1), with matrix identities `N_W0_right_eq`, `N_diag_left_eq`.


## v0.1.19 additions (2026-12-22)
- `GbWork/NewDeskCayleyWitness.lean` (EXIT=0, zero sorry): explicit witness `f33_k5_hamilton_decomposition` — F_3^3 (27 vertices, 10-regular Cayley graph) decomposed into 5 Hamiltonian cycles (checked by decide); `GbWork/NewDeskCores.lean` (EXIT=0, zero sorry): audit definitions and 4 small lemmas for the new-desk tasks.


## v0.1.20 additions (2026-12-22)
- `GbWork/TriSmallLayers.lean`, `TriSmallEdges.lean`, `TriSmallProduct.lean` (EXIT=0, zero sorry): finite-sum/energy reduction lemmas, edge uniqueness for jt06/07, and existence of a positive limit for the Euler product C = prod (1-2^-j) — from the triangle-log-saving small-batch attack.


## v0.1.21 additions (2026-12-22)
- `GbWork/Jx06.lean`, `Jx08.lean` (EXIT=0, zero sorry): reduction lemmas for triangle-log-saving je/jx tasks — `recovers_of_subset`, `robust_erase_recover`, `sum_partition_sign`, `partition_relation`; `stable_of_lower`, `not_reg_no_stable` and the signed/sq/good/Reg/Lower definitions.


## v0.1.22 additions (2026-12-22)
- `GbWork/Fb01.lean`, `Fb02.lean`, `Fb04.lean`, `Fb10.lean`, `Fb13.lean` (EXIT=0, zero sorry): finite algebraic lemmas from the triangle-log-saving fb01–fb18 batch (rough-number window decomposition, weighted chi-square identities, determinant-rate identities, gamma/delta equivalences, quantile crossing).


## v0.1.23 additions (2026-12-22)
- `GbWork/TriRemMx8.lean` (EXIT=0, zero sorry): lag-formula reduction and lower bound `Q25_lower : 3m ≤ Q25 (2m) w` for the triangle-log-saving mx8 task.


## v0.1.24 additions (2026-12-22)
- `GbWork/YoungRefCorner.lean` (EXIT=0, zero sorry): `YoungRef.tight_corner_forces` — complementary-slackness force/prohibit mechanism for tight corners (any k-matching saturating the prefix cut must contain all southeast-corner edges and avoid the northwest rectangle).


## v0.1.25 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic.lean` (210 lines, EXIT=0, zero sorry): `PaperScan.binaryMonic_deg_one` — the degree-1 case of the unfair 0-1 polynomial conjecture (binary monic factors, MathOverflow 339137).


## v0.1.26 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic2.lean` (1293 lines, EXIT=0, zero sorry): `PaperScan.binaryMonic_deg_le_three` (and deg_two/deg_three) — degree ≤ 3 cases of the unfair 0–1 polynomial conjecture (binary monic factors).


## v0.1.27 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic3.lean` (2029 lines, EXIT=0, zero sorry): `PaperScan.binaryMonic_deg_four` and `binaryMonic_deg_le_four` — degree-4 case of the unfair 0–1 polynomial conjecture, with auxiliary lemmas `quartic_low_contra`, `binaryMonic_deg_four_normalized`, `quartic_binary_cofactor`.


## v0.1.28 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic4.lean` (3068 lines, EXIT=0, zero sorry): `PaperScan.binaryMonic_deg_five_not_exceptional` — degree-5 case of the unfair 0–1 polynomial conjecture reduced to two exceptional shapes X^5 + t X^2 + 1 and X^5 + t X^3 + 1 (0<t<1); auxiliary `quintic_low_shape`, `quintic_binary_cofactor`, `binaryMonic_deg_five_normalized_not_exceptional`.


## v0.1.29 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic5.lean` (962 lines, EXIT=0, zero sorry): `PaperScanExc5.no_exceptional_factors_monic` — the two exceptional degree-5 shapes X^5 + t X^2 + 1 and X^5 + t X^3 + 1 (0<t<1) are impossible (q_n recurrence forced to polynomial P_46(t) < 0 by Bernstein certificates). Together with PaperScanBinaryMonic4 this removes the exceptions for deg = 5.


## v0.1.30 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic6.lean` (4046 lines, EXIT=0, zero sorry): `PaperScan.binaryMonic_deg_five` and `binaryMonic_deg_le_five` — unconditional degree ≤ 5 case of the unfair 0–1 polynomial conjecture (self-contained weld of PaperScanBinaryMonic4 and 5).


## v0.1.31 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic7.lean` (694 lines, EXIT=0, zero sorry): structural partial results for degree 6 of the unfair 0–1 polynomial conjecture — `binaryMonic_deg_six_of_binary`, `sextic_low_zero_products`, `sextic_middle_coeff_bounds`, `no_sextic_exception_low`, `no_sextic_exception_high`, `binaryMonic_deg_six_handled_classes`.


## v0.1.32 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic8.lean` (EXIT=0, zero sorry): `PaperScanDeg6.binaryMonic_deg_six` — UNCONDITIONAL degree-6 case of the unfair 0–1 polynomial conjecture (key lemma `sextic_end_diagonals`; inlines the deg≤5 base).


## v0.1.33 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic9.lean` (6750 lines, EXIT=0, zero sorry, namespace PaperScanDeg7): degree-7 PARTIAL results — `binaryMonic_deg_seven_of_binary_normalized`, `binaryMonic_deg_seven_of_binary` (assuming P is already binary), and `septic_binary_cofactor`. Unconditional deg 7 not yet proved (8 surviving end-diagonal patterns).


## v0.1.34 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic10.lean` (6852 lines, EXIT=0, zero sorry): adds `PaperScanDeg7.no_binary_shape_k1` (elimination template for P = X^7 + t X + 1) on top of the deg-7 partial file. Unconditional deg 7 still open (8 surviving shapes).


## v0.1.35 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic11.lean` (8419 lines, EXIT=0, zero sorry, namespace PaperScanDeg7C): excludes surviving deg-7 shapes k=3 and k=4 — `no_binary_shape_k3`, `no_binary_shape_k4` (via polynomial reversal), with branch lemmas k3_high, k3_no_q2_one, ..., k3_tail_zero. 2 of 8 shapes eliminated; remaining 6 and the end-diagonal classification are open.


## v0.1.36 additions (2026-12-22)
- `GbWork/PaperScanBinaryMonic12.lean` (8723 lines, EXIT=0, zero sorry, namespace PaperScanDeg7D): excludes two more deg-7 surviving shapes — `no_binary_shape_c3` (1 + tX^3 + X^5 + X^7) and `no_binary_shape_c2` (1 + X^2 + tX^4 + X^7, by reversal). 4 of 8 shapes remain.


## v0.1.37 additions (2026-12-22)
- `GbWork/JrAttempt.lean` (11.9 KB, EXIT=0, zero sorry): general recovery criterion for the triangle-log-saving jr batch — `recovers_iff_criterion`, `robust_iff_two_good` (erasure-robust iff every admissible pair (d,m) is detected by at least two cuts), `robust_mono`.


## v0.1.38 additions (2026-12-22)
- `GbWork/Stong.lean` (8.7 KB, EXIT=0, zero sorry): infrastructure lemmas for the Stong Cartesian-product Hamilton-decomposition task — `edgeNcard_of_hamDecomp`, `three_le_card_of_hamDecomp`, `two_mul_add_one_le_card_of_hamDecomp`, `ceil_bound_of_three_le`, `fourth_of_three_le`, `hasHamiltonDecomp_of_iso`, `boxProdCongr` (main theorem not proved).


## v0.1.39 additions (2026-12-23)
- `GbWork/PaperScanBinaryMonic13.lean` (1292 lines, 178 KB, EXIT=0, zero sorry, namespace PaperScanDeg7G): excludes the two-parameter deg-7 surviving shapes — `no_binary_shape_35` (1 + tX^3 + sX^5 + X^7) and `no_binary_shape_24` (1 + tX^2 + sX^4 + X^7, by reversal), via two-dimensional Bernstein certificates. Now 7 of 8 shapes excluded; k=2/k=5 pair remains.


## v0.1.40 additions (2026-12-23)
- `GbWork/PaperScanBinaryMonic14.lean` (2751 lines, 282 KB, EXIT=0, zero sorry, namespace PaperScanDeg7H): partial exclusion of the k=5 deg-7 shape — `no_binary_shape_k5_high` (1/2 < t < 1) and `no_binary_shape_k5_mid` (1/5 < t < 1/4). Remaining t in (0,1/5] ∪ [1/4,1/2].


## v0.1.41 additions (2026-12-23)
- `GbWork/PaperScanBinaryMonic16.lean` (276 KB, EXIT=0, zero sorry): `PaperScanDeg7I.no_k5_lower` (t in (0, 1/5]); `GbWork/PaperScanBinaryMonic17.lean` (299 KB, EXIT=0, zero sorry): `PaperScanDeg7I.no_k5_upper` (t in [1/4, 1/2)). Together with PaperScanBinaryMonic14 these cover all t in (0,1) for the k=5 shape (endpoints t=1/2,1/5,1/4 and the k=2 dual are not yet formalised).


## v0.1.42 additions (2026-12-23)
- `GbWork/PaperScanBinaryMonic18.lean` (67 KB, 2758 lines, EXIT=0, zero sorry, namespace PaperScanDeg7K): endpoint point-proofs `no_k5_at_half`, `no_k5_at_fifth`, `no_k5_at_quarter`; reversal duality `k2_dual`, `no_k2_of_no_k5` and `no_k2_at_half/fifth/quarter`. With files 14/16/17 this covers all t in (0,1) for the k=5 shape, and via no_k2_of_no_k5 the k=2 shape too (modular pieces).


## v0.1.43 additions (2026-12-23)
- `GbWork/PaperScanBinaryMonic19.lean` (100 KB, 2020 lines, EXIT=0, zero sorry, namespace PaperScanDeg7Class): the end-diagonal classification for degree 7 — `end_diagonal_classification_poly_eight`: AllBin P or one of the 8 explicit patterns 0*0000, 00*000, 000*00, 0000*0, 0*0*00, 00*0*0, 010*00, 00*010.


## v0.1.44 additions (2026-12-23)
- `GbWork/PaperScanBinaryMonic20.lean` (21 KB, EXIT=0, zero sorry, namespace PaperScanDeg7Weld): assembly layer for degree 7 — `pos_normalize`, `structure Deg7Inputs` (bundles the exact statements of the classification and all shape exclusions), `normalized_weld` and `binaryMonic_deg_seven (h : Deg7Inputs)`. Physical linking of the verified components (olean import) remains.


## v0.1.45 additions (2026-12-23)
- **DEGREE-7 UNCONDITIONAL COMPLETED**: `GbWork/PaperScanBinaryMonic21.lean` (with split helper modules `PaperScanBinaryMonic17RP1a/b/c.lean`) instantiates `PaperScanDeg7Weld.Deg7Inputs` from the individually verified components (12, 13, 14, 16, 17RP1c, 18, 19, 20) and yields `PaperScanDeg7Weld.binaryMonic_deg_seven_unconditional`: for monic P,Q : Polynomial R with nonnegative coefficients, P.natDegree = 7 and P*Q having all coefficients in {0,1}, both P and Q have all coefficients in {0,1}. Lean check: EXIT=0, axioms [propext, Classical.choice, Quot.sound], zero sorry. Built via serial olean compilation (leangate.py --olean). Together with PaperScanBinaryMonic6/8 this covers deg <= 7 unconditionally; the general conjecture remains open.


## v0.1.46 additions (2026-12-23)
- `GbWork/Jr12.lean`, `Jr15.lean` (EXIT=0, zero sorry): partial results for the remaining jr tasks — necessary condition `robust_orthogonal_eq_zero` and an explicit non-injectivity example `star_not_injective` for the 6-point star construction. The target theorems are NOT proved.


## v0.1.47 additions (2026-12-24)
- `GbWork/GaussBealLocal.lean`, `GaussBealSplitFive.lean` (EXIT=0, zero sorry): 2-adic necessary conditions for the gaussian-beal tasks (`two_dvd_of_four_dvd_norm`, `one_add_I_dvd_iff`, `two_pow_nineteen_dvd_of_four_dvd_norm`, ...) and a full proof of the proved template `gauss_beal_split_five`. The 14 open gaussian-beal targets are NOT proved.


## v0.1.48 additions (2026-12-24)
- `GbWork/TriKc.lean` (4 KB, EXIT=0, zero sorry): gap-parity lemmas for the triangle-log-saving kc batch — `rowSum_gap_eq_zero`, `gap_singleton_label_eq_zero`, `gap_pair_labels_eq`. Partial reductions only; the open kc01/02/03/05 tasks are NOT proved.
