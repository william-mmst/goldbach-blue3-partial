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
