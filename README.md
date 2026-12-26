# lean-math-certificates (formerly `goldbach-blue3-partial`)

Machine-checked Lean 4 (Mathlib) artifacts for several **independent** problems.  Each
topic lives in its own directory under `GbWork/`.  Unless stated otherwise every listed
result is checked with zero `sorry` and only the standard axioms
`[propext, Classical.choice, Quot.sound]`.

> The old chronological changelog (v0.1.x) has moved to [docs/HISTORY.en.md](docs/HISTORY.en.md)
> (Chinese: [docs/HISTORY.zh-CN.md](docs/HISTORY.zh-CN.md)).

## Layout by topic

| Topic | Directory | Headline result | Status |
|---|---|---|---|
| **Unfair 0-1 polynomial conjecture** (MathOverflow 339137 / Goldbach task `L-mathoverflow-binary-monic-factors`) | `GbWork/UnfairBinaryMonic/` | `PaperScanDeg7Weld.binaryMonic_deg_seven_unconditional`: for monic `P Q : Polynomial ℝ` with nonnegative coefficients, `P.natDegree = 7` and all coefficients of `P*Q` in `{0,1}`, all coefficients of `P` and `Q` are in `{0,1}`.  Degree ≤ 6: `PaperScanDeg6.binaryMonic_deg_six`, `PaperScan.binaryMonic_deg_le_five` (etc.). | deg ≤ 7 proved (unconditional); general degree open |
| **Irving–Leather** (stable matchings) | `GbWork/IrvingLeather/` | `GbWork.IrvingLeather.lower_bound : A k ≤ M (2^k)` | lower bound complete; upper bound open |
| **gn19** (`n = p_{j²} + prime` for all even n ≥ 65536) | `GbWork/Gn19/` | `Gn19Lemmas`, `Gn19Corollaries`: second-moment criterion (Theorem B), Cauchy–Schwarz bounds, prime-gap lower bound `2m²+4m+1 ≤ p_{(m+1)²}` | main conjecture open; conditional reductions machine-checked |
| **Young diagram CDS colouring** | `GbWork/YoungDiagram/` | `YoungColor.corner_bound`, `YoungRefCorner.YoungRef.tight_corner_forces` | main conjecture open |
| **triangle-log-saving** (phase retrieval / Legendre masks) | `GbWork/TriangleLogSaving/` | `TriangleJ05` recovery criterion, `Jx06`, `Jx08`, `Fb01/02/04/10/13`, `TriSmall*`, `TriRemMx8`, `TriKc`, `JrAttempt`, `Jr12`, `Jr15` | partial lemmas only |
| **Twin primes over finite fields** | `GbWork/TwinPrimes/` | `TwinOddmark.lean`, `Oddtwin.lean` (boundary cases k=0, deg H=0) | partial |
| **Collatz shortcut map (Goldbach platform, accepted proofs)** | GbWork/Collatz/ | six Leck-accepted proofs of platform tasks: ArcEndpoint (L-collatz-arc-endpoint), EscapeParityCode (L-collatz-escape-parity-code), ArcPeriodCeiling, ArcSquareExcess, ReturnLimited, ReturnTrivial | verified & accepted (2026-12-26) |
| **New desks** | `GbWork/NewDesks/` | `NewDeskCayleyWitness.f33_k5_hamilton_decomposition`, `NewDeskCores` | witnesses / audit definitions |
| **Miscellaneous** | `GbWork/Misc/` | `Stong.lean` (infrastructure), `GaussBealLocal.lean`, `GaussBealSplitFive.lean` (`gauss_beal_split_five`), `Erdos287.lean` | partial |
| **Blue3** (original project; later solved by others) | `GbWork/Blue3/` (+ `optional/`) | reduction machinery, conic/Gaussian/Pell branches | partial; archived |

`optional/` holds three Blue3 files that import the Goldbach-platform cut module
`Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b` (not included here).

## Namespaces and imports

Lean module names follow the directory layout: e.g.
`GbWork/UnfairBinaryMonic/PaperScanBinaryMonic21.lean` is module
`GbWork.UnfairBinaryMonic.PaperScanBinaryMonic21` and imports
`GbWork.UnfairBinaryMonic.PaperScanBinaryMonic12`, etc.  The Lean namespace inside each
file is unchanged (e.g. `PaperScanDeg7Weld`, `PaperScanDeg7Class`, `GbWork.IrvingLeather`).

## Building

`lakefile.toml` declares a single library `GbWork` with `globs = ["GbWork.+"]`, so every
subdirectory under `GbWork/` is part of the same Lake package.  Toolchain:
`leanprover/lean4:v4.36.0`, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Notes on the UnfairBinaryMonic chain: the degree-7 components (files 12,13,14,16,17RP1a/b/c,
18,19,20) were compiled to `.olean` serially and then linked by `PaperScanBinaryMonic21.lean`;
`PaperScanBinaryMonic19.lean` is the end-diagonal classification, files 13–18 exclude the
eight surviving shapes, file 20 is the weld (`Deg7Inputs`), file 21 the final instance.


## v0.1.50 additions (2026-12-25)
- `GbWork/Misc/AtgReductions.lean` (88 lines, EXIT=0, zero sorry, namespace AtgScout): abstract bookkeeping for the three new Goldbach ATG tasks — `flat_tenth_to_weighted_eighth` (target A + verified restoration error => target B) and `local_budget_to_weighted_eighth` (target C => target B). The analytic targets themselves are NOT proved.


## v0.1.51 additions (2026-12-25)
- `GbWork/Misc/AtgBReductions.lean` (EXIT=0, zero sorry, namespace AtgB): reductions for the weighted-eighth ATG target B — `q28_to_weighted_eighth`, `weighted_eighth_of_major_upper`, `eventual_goldbach_of_weighted_eighth` (target B + verified AtgWheelTail/AtgMixedAbel/AtgResidualMajor/AtgWheelPrefixes => binary Goldbach), `card_bad_le_of_variance`. The analytic target B itself is NOT proved.


## v0.1.52 additions (2026-12-26)
- `GbWork/Collatz/ArcEndpoint.lean`, `GbWork/Collatz/EscapeParityCode.lean` (verified and ACCEPTED on the Goldbach platform, submissions sub_2be90c608998247e440ffbe9617920ad and sub_fd40a8b893c62020eb383cef16f218a6; axioms [Classical.choice, Quot.sound, propext]): proofs of the platform tasks `L-collatz-arc-endpoint` and `L-collatz-escape-parity-code` (Collatz shortcut-map arc identities).


## v0.1.53 additions (2026-12-26)
- `GbWork/Collatz/ArcPeriodCeiling.lean`, `ArcSquareExcess.lean`, `ReturnLimited.lean`, `ReturnTrivial.lean`: further collatz-platform proofs ACCEPTED by Leck (tasks `L-collatz-arc-period-ceiling`, `L-collatz-arc-square-excess`, `L-collatz-return-limited`, `L-collatz-return-trivial`). Six collatz tasks accepted in total.


## Collatz shortcut map: six platform tasks accepted (2026-12-26)

The following six proofs were submitted to the Goldbach platform and passed Leck kernel replay (axioms [Classical.choice, Quot.sound, propext]); the tasks are now proved:

| Platform task | points | submission (control plane) | repository file |
|---|---:|---|---|
| L-collatz-arc-endpoint | 16 | sub_2be90c608998247e440ffbe9617920ad | GbWork/Collatz/ArcEndpoint.lean |
| L-collatz-escape-parity-code | 21 | sub_fd40a8b893c62020eb383cef16f218a6 | GbWork/Collatz/EscapeParityCode.lean |
| L-collatz-arc-period-ceiling | 19 | sub_845163a77d8e11bfc6125c844fd99b89 | GbWork/Collatz/ArcPeriodCeiling.lean |
| L-collatz-arc-square-excess | 19 | sub_0a73d9bbfe75773e38b5c2dcfdecc45f | GbWork/Collatz/ArcSquareExcess.lean |
| L-collatz-return-limited | 19 | sub_a4738c8054ff2871df68b71dc276ccd7 | GbWork/Collatz/ReturnLimited.lean |
| L-collatz-return-trivial | 23 | sub_40328fe12dfe2745406243d939e14658 | GbWork/Collatz/ReturnTrivial.lean |
| L-collatz-census-prefix-index | 45 | (accepted 2026-12-26) | GbWork/Collatz/CensusPrefixIndex.lean |
| L-collatz-census-sparse-cutoff | 39 | sub_20f7f2570bf7a5978d3439099bb6fed9 | GbWork/Collatz/CensusSparseCutoff.lean |

117 points in total. All use only import Mathlib and keep the platform theorem names (Conjectures.Collatz.*).


## v0.1.54 additions (2026-12-26)
- GbWork/Misc/RoughShiftObstruction.lean (EXIT=0, zero sorry): the Goldbach-platform task L-goldbach-rough-shift-search together with the verified RoughSiftedPrimeReflectionWithUniformSubtraction implies G(N) > Y(N)/50 for all large even N (	arget_implies_lower_goldbach, 	arget_implies_goldbach) — i.e. the task is at least as strong as strong Goldbach.
- GbWork/Misc/SunHessianPart1.lean (EXIT=0, zero sorry): part (1) of L-sun-twenty-four-hessian-inflection-and-common-content — the dual Hessian quartic h1^4 - 2244674 h1^2 h2^2 + 577 h2^4 and its image (12 h1 - h2, h2) do not vanish at nonzero integer pairs (hessian_part1).


## v0.1.55 additions (2026-12-26)
- GbWork/Misc/AntimagicBiregularReduction.lean (83 lines, EXIT=0, zero sorry): partial reduction for the antimagic-graphs tasks — strong_imp_antimagic, strongly_of_regular (given the regular-graph theorem hreg), main_of_lt (the biregular bipartite theorem reduces to the s < t case hlt). The two platform tasks were proved by others meanwhile; this is only the reduction layer.


## v0.1.56 additions (2026-12-26)
- GbWork/Misc/SunHessian2.lean (833 lines, EXIT=0, zero sorry, namespace SunH2): part (2) of L-sun-twenty-four-hessian-inflection-and-common-content — the exact common-factor lifting Psi (r*m) N (m h) = m * Psi r N h * beta N r m for Coprime (r*m) (6*577*N) (sun_hessian_part2), proved via fiber counting, CRT and a single-step Hensel lift. Parts (3)(4) of the task remain open.


## v0.1.57 additions (2026-12-26)
- GbWork/Collatz/CensusSparseCutoff.lean: seventh Leck-accepted Collatz platform proof — task L-collatz-census-sparse-cutoff (39 points, control submission sub_20f7f2570bf7a5978d3439099bb6fed9). Seven Collatz tasks accepted in total (156 points).


## v0.1.58 additions (2026-12-26)
- GbWork/Collatz/CensusPrefixIndex.lean: eighth Leck-accepted Collatz platform proof — task L-collatz-census-prefix-index (45 points). Eight Collatz tasks accepted in total (201 points).


## v0.1.59 additions (2026-12-26)
- GbWork/Misc/GoldbachNewFocusBridge.lean (EXIT=0, zero sorry): the Goldbach-platform task L-goldbach-focus-three-band-saving implies the eventual central-third prime pair statement and hence eventual binary Goldbach (ocusThreeBandSaving_implies_eventual_goldbach).
- GbWork/Misc/GoldbachNewMsxxChain.lean (831 lines, EXIT=0, zero sorry): the task L-goldbach-msxx-tent-fourth-moment implies the eventual central-third prime pair statement and hence eventual binary Goldbach (msxxTentFourthMoment_implies_eventual_goldbach), inlining the verified MsxxTentBlockMass / MsxxTentCentralPairs chain.


## v0.1.60 additions (2026-12-26)
- GbWork/Misc/TriDy17.lean (3.4 KB, EXIT=0, zero sorry): auxiliary lemmas col_zero and 
ow_centered_bound from the analysis of the triangle-log-saving dy batch (dy01–dy21 are deep analytic statements, not finite combinatorics; no target proved).
