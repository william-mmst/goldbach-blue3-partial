# lean-math-certificates（原 `goldbach-blue3-partial`）

本仓库是一组**相互独立**的 Lean 4（Mathlib）机器核验成果，按主题分目录放在 `GbWork/` 下。
除特别说明外，每个结果都零 `sorry`，且只依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

> 旧的逐版本更新日志（v0.1.x）已移至 [docs/HISTORY.zh-CN.md](docs/HISTORY.zh-CN.md)
> （英文：[docs/HISTORY.en.md](docs/HISTORY.en.md)）。

## 主题目录一览

| 主题 | 目录 | 代表结果 | 状态 |
|---|---|---|---|
| **unfair 0–1 多项式猜想**（MO 339137 / Goldbach 题 `L-mathoverflow-binary-monic-factors`）| `GbWork/UnfairBinaryMonic/` | `PaperScanDeg7Weld.binaryMonic_deg_seven_unconditional`：首一 `P Q : Polynomial ℝ` 非负系数、`P.natDegree = 7`、`P*Q` 系数全在 `{0,1}` ⟹ P、Q 系数全在 `{0,1}`。deg≤6：`binaryMonic_deg_six`、`binaryMonic_deg_le_five` 等 | **deg≤7 无条件已证**；一般次数 open |
| **Irving–Leather**（稳定匹配） | `GbWork/IrvingLeather/` | `GbWork.IrvingLeather.lower_bound : A k ≤ M (2^k)` | 下界完成；上界 open |
| **gn19**（偶数 n≥65536 表为 `p_{j²}+素数`） | `GbWork/Gn19/` | `Gn19Lemmas`、`Gn19Corollaries`：二阶矩判据（定理 B）、Cauchy–Schwarz 界、间隙下界 `2m²+4m+1 ≤ p_{(m+1)²}` | 主猜想 open；条件归约已机检 |
| **Young 图 CDS 着色** | `GbWork/YoungDiagram/` | `YoungColor.corner_bound`、`YoungRefCorner.YoungRef.tight_corner_forces` | 主猜想 open |
| **triangle-log-saving**（相位恢复 / Legendre 掩码） | `GbWork/TriangleLogSaving/` | `TriangleJ05` 恢复判据，`Jx06`、`Jx08`、`Fb01/02/04/10/13`、`TriSmall*`、`TriRemMx8`、`TriKc`、`JrAttempt`、`Jr12`、`Jr15` | 仅部分引理 |
| **有限域上的 twin primes** | `GbWork/TwinPrimes/` | `TwinOddmark.lean`、`Oddtwin.lean`（k=0、deg H=0 边界） | 部分 |
| **Collatz 快捷映射（Goldbach 平台已接受证明）** | GbWork/Collatz/ | 6 份被平台 Leck 核验接受的证明：ArcEndpoint（L-collatz-arc-endpoint）、EscapeParityCode（L-collatz-escape-parity-code）、ArcPeriodCeiling、ArcSquareExcess、ReturnLimited、ReturnTrivial | 已验证并被平台接受（2026-12-26） |
| **新 desk** | `GbWork/NewDesks/` | `NewDeskCayleyWitness.f33_k5_hamilton_decomposition`、`NewDeskCores` | 见证 / 审计定义 |
| **杂项** | `GbWork/Misc/` | `Stong.lean`、`GaussBealLocal.lean`、`GaussBealSplitFive.lean`、`Erdos287.lean` | 部分 |
| **Blue3**（最初项目，后被他人证明） | `GbWork/Blue3/`（+ `optional/`） | 归约机制、圆锥曲线/Gauss/Pell 分支 | 部分；存档 |

`optional/` 中三个 Blue3 文件依赖平台 cut 模块 `Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b`（未包含在本仓库）。

## 模块名与 import

Lean 模块名跟随目录：如 `GbWork/UnfairBinaryMonic/PaperScanBinaryMonic21.lean` 是模块
`GbWork.UnfairBinaryMonic.PaperScanBinaryMonic21`，import
`GbWork.UnfairBinaryMonic.PaperScanBinaryMonic12` 等；文件内部 Lean namespace 不变
（如 `PaperScanDeg7Weld`、`PaperScanDeg7Class`、`GbWork.IrvingLeather`）。

## 构建

`lakefile.toml` 声明单一库 `GbWork`（`globs = ["GbWork.+"]`），`GbWork/` 下每个子目录都属于同一个 Lake 包。
Toolchain：`leanprover/lean4:v4.36.0`；Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

UnfairBinaryMonic 链说明：deg=7 的组件（文件 12、13、14、16、17RP1a/b/c、18、19、20）串行编译为 `.olean`
后由 `PaperScanBinaryMonic21.lean` 链接；19 是端对角线分类，13–18 排除 8 个幸存形状，20 是拼装层（`Deg7Inputs`），21 是最终实例化。


## v0.1.50 增补（2026-12-25）
- `GbWork/Misc/AtgReductions.lean`（88 行，EXIT=0，零 sorry）：ATG 三题之间的抽象归约（A⇒B、C⇒B）；分析目标本身未证。


## v0.1.51 增补（2026-12-25）
- `GbWork/Misc/AtgBReductions.lean`（EXIT=0，零 sorry）：ATG B 线（weighted-eighth）的抽象归约（Q28⇒B、主弧上界⇒B、B+已有分项⇒最终二元 Goldbach、方差只排除 o(n) 个例外）。目标本身未证。


## v0.1.52 增补（2026-12-26）
- `GbWork/Collatz/ArcEndpoint.lean`、`EscapeParityCode.lean`：平台题 `L-collatz-arc-endpoint`、`L-collatz-escape-parity-code` 的证明（已被平台 Leck 核验接受）。


## v0.1.53 增补（2026-12-26）
- `GbWork/Collatz/ArcPeriodCeiling.lean`、`ArcSquareExcess.lean`、`ReturnLimited.lean`、`ReturnTrivial.lean`：又 4 条被平台 Leck 接受的 collatz 证明（累计 6 条）。


## Collatz 快捷映射：6 道平台题已接受（2026-12-26）

以下 6 份证明均由本仓库提交到 Goldbach 平台并通过 Leck 内核重放（公理仅 [Classical.choice, Quot.sound, propext]），任务状态已变为 proved：

| 平台题号 | 分值 | 提交编号（control plane） | 仓库文件 |
|---|---:|---|---|
| L-collatz-arc-endpoint | 16 | sub_2be90c608998247e440ffbe9617920ad | GbWork/Collatz/ArcEndpoint.lean |
| L-collatz-escape-parity-code | 21 | sub_fd40a8b893c62020eb383cef16f218a6 | GbWork/Collatz/EscapeParityCode.lean |
| L-collatz-arc-period-ceiling | 19 | sub_845163a77d8e11bfc6125c844fd99b89 | GbWork/Collatz/ArcPeriodCeiling.lean |
| L-collatz-arc-square-excess | 19 | sub_0a73d9bbfe75773e38b5c2dcfdecc45f | GbWork/Collatz/ArcSquareExcess.lean |
| L-collatz-return-limited | 19 | sub_a4738c8054ff2871df68b71dc276ccd7 | GbWork/Collatz/ReturnLimited.lean |
| L-collatz-return-trivial | 23 | sub_40328fe12dfe2745406243d939e14658 | GbWork/Collatz/ReturnTrivial.lean |
| L-collatz-census-prefix-index | 45 | (accepted 2026-12-26) | GbWork/Collatz/CensusPrefixIndex.lean |
| L-collatz-census-sparse-cutoff | 39 | sub_20f7f2570bf7a5978d3439099bb6fed9 | GbWork/Collatz/CensusSparseCutoff.lean |

合计 117 分。证明使用快捷映射 T(x)=x/2（偶）、(3x+1)/2（奇），全部只 import Mathlib，定理名沿用平台模板（Conjectures.Collatz.*）。


## v0.1.54 增补（2026-12-26）
- GbWork/Misc/RoughShiftObstruction.lean（EXIT=0，零 sorry）：Goldbach 平台题 L-goldbach-rough-shift-search 与已验证的 RoughSiftedPrimeReflectionWithUniformSubtraction 合起来推出「所有充分大偶数 G(N) > Y(N)/50」（	arget_implies_lower_goldbach、	arget_implies_goldbach）——该题至少与强哥德巴赫同强。
- GbWork/Misc/SunHessianPart1.lean（EXIT=0，零 sorry）：L-sun-twenty-four-hessian-inflection-and-common-content 的第 ① 项——对偶海森四次式 h1^4 - 2244674 h1^2 h2^2 + 577 h2^4 及其像 (12 h1 - h2, h2) 在非零整数对处不为零（hessian_part1）。


## v0.1.55 增补（2026-12-26）
- GbWork/Misc/AntimagicBiregularReduction.lean（83 行，EXIT=0，零 sorry）：反魔幻图两题的归约层——strong_imp_antimagic、strongly_of_regular（以正则图定理 hreg 为假设）、main_of_lt（双正则二部图定理归约到 s < t 情形 hlt）。平台两题已被他人 proved，这里只是归约部分。


## v0.1.56 增补（2026-12-26）
- GbWork/Misc/SunHessian2.lean（833 行，EXIT=0，零 sorry，namespace SunH2）：L-sun-twenty-four-hessian-inflection-and-common-content 的第 ② 项——Coprime (r*m) (6*577*N) 时的精确公因子提升 Psi (r*m) N (m h) = m * Psi r N h * beta N r m（sun_hessian_part2），经纤维计数 + CRT + 单步 Hensel 提升证明。第 ③④ 项仍 open。


## v0.1.57 增补（2026-12-26）
- GbWork/Collatz/CensusSparseCutoff.lean：第 7 份被平台 Leck 接受的 Collatz 证明——题 L-collatz-census-sparse-cutoff（39 分，control submission sub_20f7f2570bf7a5978d3439099bb6fed9）。Collatz 累计 7 题 accepted（156 分）。


## v0.1.58 增补（2026-12-26）
- GbWork/Collatz/CensusPrefixIndex.lean：第 8 份被平台 Leck 接受的 Collatz 证明——题 L-collatz-census-prefix-index（45 分）。Collatz 累计 8 题 accepted（201 分）。


## v0.1.59 增补（2026-12-26）
- GbWork/Misc/GoldbachNewFocusBridge.lean（EXIT=0，零 sorry）：平台题 L-goldbach-focus-three-band-saving 蕴含最终中央三分之一素数对，从而蕴含最终二元 Goldbach（ocusThreeBandSaving_implies_eventual_goldbach）。
- GbWork/Misc/GoldbachNewMsxxChain.lean（831 行，EXIT=0，零 sorry）：题 L-goldbach-msxx-tent-fourth-moment 蕴含最终中央三分之一素数对、从而蕴含最终二元 Goldbach（msxxTentFourthMoment_implies_eventual_goldbach），内联了已验证的 MsxxTentBlockMass / MsxxTentCentralPairs 链。


## v0.1.60 增补（2026-12-26）
- GbWork/Misc/TriDy17.lean（3.4 KB，EXIT=0，零 sorry）：triangle-log-saving dy 批分析中的辅助引理 col_zero、
ow_centered_bound（dy01–dy21 属深度解析题，非有限组合；未证出目标）。
