# goldbach-blue3-partial（中文版）

> English: [README.md](README.md)

围绕 **Blue3** 问题的 Lean 4（Mathlib）机检形式化工作：

> 对三次多项式 `P : Polynomial ℤ`，任意 `ε > 0`，所有 `M ≥ 2`、`A ⊆ [1, M]`、`H ≥ 1`：
> 满足 `wt x = wt y`、逐坐标互异、两边各自单射、且 `lin y − lin x ∈ [H, 2H)` 的「好对」`(x, y) ∈ A³ × A³` 个数 `≤ C · M^{1/4+ε} · |A|³`。

**状态：工作进行中 —— 这并不是 Blue3 命题的完整证明。**
这里是全部通过内核检查（零 `sorry`、无额外公理）的一组引理，构成归约机器以及剩余缺口中三条算术分支里的两条。

## 已机检的内容

* **归约到单一估计** —— `Blue3Step5.frozen_statement_of_collision_bound`：冻结命题可由三变量碰撞界
  `#{(x,y) ∈ A³×A³ : wt x = wt y} ≤ C·M^ε·|A|³` 推出。
* 换元 `x = y + δ`、`P(y+δ) − P(y)` 关于 `y` 的 Taylor 结构（次数 ≤ 2）、`S₃×S₃⋊ℤ/2` 对称性（Step3）；窗口/纤维骨架（Step4）；Cauchy–Schwarz 能量路线（Step6）。
* **圆锥曲线标准形** —— `ConicBound.conic_canonical`：`A X² + B X + C Y² + D Y + E = 0` ⟺ `4AC·u² + v² = N′`，其中 `u = 2AX+B`、`v = 4ACY+2AD`。
* **平方判别式分支** `u² − k²v² = N`：`sq_sub_sq_card_le`（`#解 ≤ 2τ(|N|)`）与 `sq_sub_sq_card_le_pow`（`≤ C|N|^δ`）。
* **高斯整数**：范数、单位 `±1, ±i`、关联类恰 4 个元素、一类至多 4 个解、`#解 ≤ 4 · #类数`。
* **不定型（Pell）分支**：`PellGrowth`（`y(g^{n+1}) ≥ 2^n`、单轨道对数界）、`PellGap`（`2D y² y′² ≤ N′²(y′²−y²)²`）、`PellGapBlock`（同块 `D X² ≤ 8N′²(y′−y)²`）、`PellBlockCard`（`[X,2X)` 内 `#解 ≤ X/⌊√G⌋ + 1`，`G = D X²/(8N′²)`）、`PellLogBound`（`X/⌊√G⌋ ≤ 8N′`）。
* **计数工具**：`LogCount`、`SparseCount`、`BlockCount`、`GapSq`。

合计：**7512 行，219 条定理**（零 `sorry`）。

## 尚未完成

* `4AC < 0` 分支：初等组装已完成——`PellLogCount.pell_card_le_log`：解数 ≤ (8N′+1)(log₂B+1)。**但**这个界是 N′ 的多项式（在 δ-分解应用里 N′ ∼ M⁶），不是 M^ε；该分支仍达不到 Blue3 所需强度。
* `4AC > 0` 分支：`k = s²` 的情形已完成——`DefiniteBound.sq_add_sq_card_le_four_mul_divisors`：二平方和表示数 ≤ 4τ(N)（及 `v² + s²u² = N′` 的归约）。一般 `k > 0` 仍需二元二次型理论（Mathlib 没有）。
* δ-分解的形式化（目前只在纸面）与 `|A|` 小时的插值。
* `optional/` 里两个文件 import 了 Goldbach 平台的 cut 模块 `Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b`（未随本仓库分发）。

## 文件

| 文件 | 行数 | 定理数 | 内容 |
|---|---|---|---|
| `BlockCount.lean` | 59 | 1 | 成比例间隔的块 ≤ 2k+1 |
| `Blue3.lean` | 70 | 4 | 共享定义（wt、lin、good …） |
| `Blue3Assembly.lean` | 461 | 25 | 装配链：碰撞对按 δ 分组化二元圆锥曲线 conicSum；#collisions ≤ conicSum；frozen_statement_of_conic_or_small（小 |A| 分支完整；余 conicSum 平均界） |
| `Blue3Gap.lean` | 448 | 19 | 窗口版计数（δ₀由 D=lin x−lin y 确定）：#好对 ≤ (4H+1)(2M+1)²|A|K；退化纤维 conicPairs(0,0,0)=A×A；H ≤ M^{1/4} 已覆盖 |
| `Blue3Step1.lean` | 37 | 2 | 初等引理 |
| `Blue3Step2.lean` | 33 | 2 | 初等引理 |
| `Blue3Step3.lean` | 287 | 19 | 重参数化 (y, δ)；Taylor 余项 ≤ 2 次；置换对称性 |
| `Blue3Step4.lean` | 209 | 6 | 窗口/纤维骨架：#好对 ≤ |A|³·(4·min(H,3M)+1)·K |
| `Blue3Step5.lean` | 108 | 4 | **核心归约**：冻结命题 ⟸ 三变量碰撞界（全量词结构） |
| `Blue3Step6.lean` | 100 | 2 | Cauchy–Schwarz 能量：好对² ≤ |A|³·E |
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

## 构建

```bash
lake exe cache get   # 拉取 Mathlib oleans（Lean v4.36.0，Mathlib rev fc4f59e5）
lake build
```

`GbWork/` 自包含（只 `import Mathlib`）；`optional/` 需要平台的 cut 模块。

## 许可

MIT（见 `LICENSE`）。

## AI 生成说明

本仓库由 AI 智能体（DeepSeek Harness）在 GitHub 账号 `william-mmst` 下自动完成并发布；人类的作用限于设定目标与里程碑评审。所有 Lean 证明由机器生成并经 `lake env lean` 逐条核验（零 `sorry`），并非人工手写。关于「证明了什么／没证明什么」的表述，请以仓库中的 Lean 文件为准。

## v0.1.7 状态说明（2026-12-19）

`Blue3Gap.lean` 改进了计数：固定 D = lin x − lin y、δ₁、δ₂、y₀ 后 δ₀ 被确定，得 `#好对 ≤ (4H+1)(2M+1)²|A|·K`。配合逐纤维 K ≤ M^η，`H ≤ M^{1/4}` 已覆盖。`H ≍ M` 时还缺跨纤维平均——对 P = X³, A=[1,M] 恰是 Vaughan 六次矩界 ∫|Σ_{n≤M} e(αn³)|⁶ dα ≪ M^{13/4+ε}；更强的 `conicSum ≤ Cb M^ε|A|³` 路线则是 Hooley 猜想（无条件开放）。**Blue3 尚未闭环**，最后的缺口是超出本项目形式化深度的解析数论估计。

## Blue3 的结局（2026-12-20）

平台任务 `L-goldbach-blue-power3-triple-defect-band` 已在 goldbach.tech 上 **proved**。被接受的证明（submission `sub_84ba91b…`，handle shuxuanxu，model gpt-6.3-astra，3513 分）是一个 1.3 KB 的 wrapper：它 import 公开仓库 `CGandGameEngineLearner/goldbach-proofs` 的 `Conjectures.Goldbach.PolynomialTripleCollisions`（Apache-2.0，改编自 OpenAI math，revision 0a7d702b…），把其中的完整碰撞界套进冻结命题。平均型计数界就在那个模块家族（Descent / HighGenus / Limit / LowGenus）里。我们 `Blue3Gap.lean` 的分析与此一致：剩余估计是深度解析数论界（P = X³ 时即 Vaughan 的 13/4 六次矩界；更强的 conicSum 路线是 Hooley 猜想），不是初等计数缺口。本仓库记录归约链与我们机检的部件，并非那份被接受的证明。

## v0.1.8 增补（2026-12-20）

- `GbWork/Gn19Round2.lean`（EXIT=0，零 sorry）：渐近 `A(N) ~ √(N/log N)` 等 3 条定理。
- `GbWork/Erdos287.lean`（EXIT=0，零 sorry）：`padic_unique_max`（Erdős #287 的 p-adic 部分引理）。


## v0.1.9 增补（2026-12-20）
- `GbWork/YoungColor.lean`（EXIT=0，零 sorry）：`YoungColor.corner_bound`（Young 图独立集的 Chow–Tiefenbruck 角界）。


## v0.1.10 增补（2026-12-20）
- `GbWork/IrvingLeather.lean`（EXIT=0，零 sorry，361 行）：`finalPerm_isStable`、`validFinalPerm_injective`、`lower_bound_of_card`——对开放题 L-paper-problems-irving-leather-exact 的部分形式化。


## v0.1.11 增补（2026-12-21）
- `GbWork/IrvingLeatherCount.lean`（1729 行，EXIT=0，零 sorry）：`card_validT_eq_A` —— 计数恒等式 `Fintype.card ValidT = A k`，补全 Irving–Leather 下界的机检输入。


## v0.1.12 增补（2026-12-21）
- `GbWork/IrvingLeatherFinal.lean`（2148 行，EXIT=0，零 sorry）：自包含合并，证明**无条件下界** `GbWork.IrvingLeather.lower_bound (k : ℕ) : A k ≤ M (2^k)`。


## v0.1.13 增补（2026-12-21）
- `GbWork/Gn19Lemmas.lean`（EXIT=0，零 sorry）：gn19 条件性研究的引理 L1/L2/L3/L4/L6/L7（Cauchy–Schwarz、加性能量恒等式、Chebyshev 支持界、间隙下界 `2(2j+1) ≤ p_{(j+1)²}−p_{j²}`、抽象二阶矩判据、加权差能量恒等式）。


## v0.1.14 增补（2026-12-21）
- `GbWork/Gn19Corollaries.lean`（889 行，EXIT=0，零 sorry）：gn19 条件研究的有限推论——一阶矩恒等式、L1 定量 Cauchy–Schwarz 界、抽象二阶矩判据（L6 / 定理 B 常数形式）、平方指标素数间隙与望远镜求和下界 `2m²+4m+1 ≤ p_{(m+1)²}`。


## v0.1.15 增补（2026-12-21）
- `GbWork/TriangleJ05.lean`（EXIT=0，零 sorry）：`recovers_iff_criterion` 等三条代数恢复判据（triangle-log-saving j05 攻击产物；该平台题 22:28:59 已被 cyrofan 证出）。


## v0.1.16 增补（2026-12-21）
- `GbWork/TwinOddmark.lean`（421 行，EXIT=0，零 sorry）：twin-primes oddmark 判别式范围题的部分结果——补集段初等证明 + 归约到单纤维 Weil 型界。


## v0.1.17 增补（2026-12-21）
- `GbWork/TriangleJ10.lean`、`GbWork/TriangleJ11.lean`（EXIT=0，零 sorry）：triangle-log-saving j07–j11 的有限线性代数引理（hit/singular 秩恒等式、核维 1、纤维大小 2 等）。


## v0.1.18 增补（2026-12-22）
- `GbWork/Oddtwin.lean`（700 行，EXIT=0，零 sorry）：twin-primes oddtwin 题的边界情形（k=0 与 deg H=0 完整，C=1）。


## v0.1.19 增补（2026-12-22）
- `GbWork/NewDeskCayleyWitness.lean`（EXIT=0，零 sorry）：F₃³ 上 27 点 10-正则 Cayley 图的 5 条 Hamilton 圈显式分解见证（decide 核验）；`GbWork/NewDeskCores.lean`：新 desk 任务审计定义 + 4 条小引理。


## v0.1.20 增补（2026-12-22）
- `GbWork/TriSmall*.lean`（EXIT=0，零 sorry）：triangle-log-saving 小批量攻击的有限和/能量归约引理、jt06/07 边唯一性、Euler 常数正极限存在性。


## v0.1.21 增补（2026-12-22）
- `GbWork/Jx06.lean`、`Jx08.lean`（EXIT=0，零 sorry）：triangle-log-saving je/jx 任务的归约引理。


## v0.1.22 增补（2026-12-22）
- `GbWork/Fb01/02/04/10/13.lean`（EXIT=0，零 sorry）：triangle-log-saving fb 批的有限代数引理。


## v0.1.23 增补（2026-12-22）
- `GbWork/TriRemMx8.lean`（EXIT=0，零 sorry）：mx8 的 lag 公式归约与下界 `3m ≤ Q25 (2m) w`。


## v0.1.24 增补（2026-12-22）
- `GbWork/YoungRefCorner.lean`（EXIT=0，零 sorry）：`YoungRef.tight_corner_forces` 紧角强制/禁止边的互补松弛机制。


## v0.1.25 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic.lean`（210 行，EXIT=0，零 sorry）：unfair 0–1 多项式猜想（MO 339137）的 deg=1 情形。


## v0.1.26 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic2.lean`（1293 行，EXIT=0，零 sorry）：`binaryMonic_deg_le_three` 等——unfair 0–1 多项式猜想的 deg≤3 情形。


## v0.1.27 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic3.lean`（2029 行，EXIT=0，零 sorry）：`binaryMonic_deg_four`、`binaryMonic_deg_le_four`——unfair 0–1 多项式猜想的 deg=4 情形。


## v0.1.28 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic4.lean`（3068 行，EXIT=0，零 sorry）：`binaryMonic_deg_five_not_exceptional`——deg=5 情形归约到两个例外形状 X^5+tX^2+1 / X^5+tX^3+1。


## v0.1.29 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic5.lean`（962 行，EXIT=0，零 sorry）：排除 deg5 的两个例外形状（Bernstein 证书分段）。


## v0.1.30 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic6.lean`（4046 行，EXIT=0，零 sorry）：无条件 deg≤5 情形（binaryMonic_deg_five、binaryMonic_deg_le_five）。


## v0.1.31 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic7.lean`（694 行，EXIT=0，零 sorry）：deg=6 情形结构阶段成果（二值因子、低端/倒数例外排除等）。


## v0.1.32 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic8.lean`（EXIT=0，零 sorry）：无条件 deg=6 情形 `binaryMonic_deg_six`（关键引理 sextic_end_diagonals）。


## v0.1.33 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic9.lean`（6750 行，EXIT=0，零 sorry）：deg=7 部分结果（P 已二值时 Q 二值；septic_binary_cofactor）。无条件 deg7 未证。


## v0.1.34 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic10.lean`（6852 行，EXIT=0，零 sorry）：新增 `no_binary_shape_k1` 消去样板定理；无条件 deg7 仍 open。


## v0.1.35 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic11.lean`（8419 行，EXIT=0，零 sorry）：排除 deg7 幸存形状 k=3 与 k=4（no_binary_shape_k3/k4）。8 个中排掉 2 个，剩 6 个及端对角线分类未完成。


## v0.1.36 增补（2026-12-22）
- `GbWork/PaperScanBinaryMonic12.lean`（8723 行，EXIT=0，零 sorry）：又排除 2 个 deg7 幸存形状（c3 及对偶 c2）。剩 4 个。


## v0.1.37 增补（2026-12-22）
- `GbWork/JrAttempt.lean`（11.9 KB，EXIT=0，零 sorry）：triangle-log-saving jr 批的通用恢复判据（robust_iff_two_good 等）。


## v0.1.38 增补（2026-12-22）
- `GbWork/Stong.lean`（8.7 KB，EXIT=0，零 sorry）：Stong 笛卡尔积 Hamilton 分解题的基础设施引理（主定理未证）。


## v0.1.39 增补（2026-12-23）
- `GbWork/PaperScanBinaryMonic13.lean`（1292 行 / 178 KB，EXIT=0，零 sorry）：排除 deg7 两参数幸存形状 {3,5} 及其对偶 {2,4}（Bernstein 证书）。8 个中已排 7 个。


## v0.1.40 增补（2026-12-23）
- `GbWork/PaperScanBinaryMonic14.lean`（2751 行 / 282 KB，EXIT=0，零 sorry）：k=5 形状的部分排除（t∈(1/2,1) 与 (1/5,1/4)）。


## v0.1.41 增补（2026-12-23）
- `GbWork/PaperScanBinaryMonic16/17.lean`（EXIT=0，零 sorry）：k=5 形状剩余区间 (0,1/5] 与 [1/4,1/2) 的排除。


## v0.1.42 增补（2026-12-23）
- `GbWork/PaperScanBinaryMonic18.lean`（67 KB，EXIT=0，零 sorry）：k=5 端点 t=1/2,1/5,1/4 点证 + k=2 反转对偶归约。与 14/16/17 合起来覆盖 k=5 全 t∈(0,1)。


## v0.1.43 增补（2026-12-23）
- `GbWork/PaperScanBinaryMonic19.lean`（100 KB，EXIT=0，零 sorry）：deg7 端对角线分类引理（AllBin 或 8 形状之一）。


## v0.1.44 增补（2026-12-23）
- `GbWork/PaperScanBinaryMonic20.lean`（21 KB，EXIT=0，零 sorry）：deg7 拼装层（Deg7Inputs、normalized_weld、binaryMonic_deg_seven (h : Deg7Inputs)）；物理链接（oleans）待做。


## v0.1.45 增补（2026-12-23）
- **deg=7 无条件完成**：`GbWork/PaperScanBinaryMonic21.lean`（+ 拆分辅助模块 17RP1a/b/c）把各自机检的组件实例化为 `Deg7Inputs`，得到无条件 `binaryMonic_deg_seven_unconditional`（首一非负系数 P,Q，P.natDegree=7，PQ 系数∈{0,1} ⟹ P,Q 系数∈{0,1}）。EXIT=0，公理仅 propext/choice/Quot.sound，零 sorry。至此 deg≤7 全部无条件机检；一般情形仍 open。


## v0.1.46 增补（2026-12-23）
- `GbWork/Jr12.lean`、`Jr15.lean`（EXIT=0，零 sorry）：jr12/jr15 的部分结果（必要条件 + 星形反例）；目标定理未证。


## v0.1.47 增补（2026-12-24）
- `GbWork/GaussBealLocal.lean`、`GaussBealSplitFive.lean`（EXIT=0，零 sorry）：gaussian-beal 的 2-adic 必要条件 + split-five 完整证明；14 条 open target 未证。


## v0.1.48 增补（2026-12-24）
- `GbWork/TriKc.lean`（4 KB，EXIT=0，零 sorry）：triangle-log-saving kc 批的 gap 奇偶引理（部分归约）。
