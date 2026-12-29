# 同步二元测量的 Tsirelson 问题 · v3

本次核验覆盖 2026 年 12 月 29 日手稿指定的五项。表中题面与解答逐项配对。源码位置按原始 ZIP 内的文件和行号给出，避免与[12 月 28 日的旧编号](INDEX-previous.md)混用。旧稿的五环分裂结论保留为 `theorem_5_1_v2`。

| v3 结果 | 手稿源码位置 | 结论 | Lean 接口 |
|---|---|---|---|
| 定理 5.1 | 05_five_projections.tex L36–61 | 只要求满足正权仿射关系的五投影族可逼近。对手稿规定的两类源代数和任意非降阈值，证明式 (5.2) 的逐元比较与下确界相等。 | [`theorem_5_1`](../../SynchronousBinary/Tsirelson/FiveThreshold.lean#L29) · [题面](../../TsirelsonCoreChallenge.lean#L177) · [解答](../../TsirelsonCoreSolution.lean#L185) |
| 推论 7.2 | 07_connes_embeddability.tex L110–117 | 五问二答，独立均匀抽题。有理接受概率满足交换对称，同问时恰好接受相同答案。对全部策略证明 ωq = ωqa < ωqc < 1。 | [`corollary_7_2`](../../SynchronousBinary/Tsirelson/SevenApplications.lean#L15) · [题面](../../TsirelsonCoreChallenge.lean#L189) · [解答](../../TsirelsonCoreSolution.lean#L197) |
| 命题 7.5 | 07_connes_embeddability.tex L278–299 | 有限张量积、空间张量积和近似三种模型均有双向恢复。对任意 ε ≥ 0 保持原空间、状态和所有已知测量，得到式 (7.3) 的误差界。 | [`proposition_7_5`](../../SynchronousBinary/Tsirelson/AffineRecovery.lean#L97) · [题面](../../TsirelsonCoreChallenge.lean#L193) · [解答](../../TsirelsonCoreSolution.lean#L201) |
| 推论 7.6 | 07_connes_embeddability.tex L347–361 | 四问二答的 Q、Qs、Qa、Qc 依次严格包含。后两重各有前三问同步且第四问不同步的见证。 | [`corollary_7_6`](../../SynchronousBinary/Tsirelson/SevenApplications.lean#L21) · [题面](../../TsirelsonCoreChallenge.lean#L203) · [解答](../../TsirelsonCoreSolution.lean#L211) |
| 推论 7.7 | 07_connes_embeddability.tex L406–412 | 用有理 Bell 泛函严格分离一个对易见证与整个 Qa。该泛函等于独立均匀抽题的胜率，十六个问题对上每个答案对的接受概率都在 (0,1)，且 ωq = ωqa < ωqc < 1。 | [`corollary_7_7`](../../SynchronousBinary/Tsirelson/SevenApplications.lean#L33) · [题面](../../TsirelsonCoreChallenge.lean#L209) · [解答](../../TsirelsonCoreSolution.lean#L217) |

## 题面如何对应手稿

### 定理 5.1

[FiveDefinitions](../../SynchronousBinary/Tsirelson/FiveDefinitions.lean) 的 `Allowed` 允许全体迹冯诺依曼代数，也允许固定有限因子的放大超积类。`Space` 自带正、正规化的循环迹，`Normal` 要求忠实性和正规性。保迹映射在忠实源迹下自动单射。[RestrictedDefinitions](../../SynchronousBinary/Tsirelson/RestrictedDefinitions.lean) 给出放大、迹超积和类成员的定义。

`Tests` 中 σ 任意，四个权重和 t 均为正。它只对满足手稿等式的五投影族要求矩阵逼近。Lean 使用从零开始的索引，p、h 分别为 0、1。A、B、D 是对称矩阵的三个独立系数，d 表示菱形标号，c = tₕ − 2tₚ。阈值可以重复。矩阵侧遍历所有非零矩阵尺寸序列和自然数上的自由超滤子。

[试探族的构造](../../SynchronousBinary/Tsirelson/WordShiftLocal.lean) 在请求逼近前逐一证明权重和斜率为正。[角落与放大](../../SynchronousBinary/Tsirelson/FiveModels.lean) 保持固定因子所属的类，无需把超积里的仿射等式逐项提升到坐标上。非因子输入在全体类中用极小迹，在相对类中用同类因子扩张。证明先给出逐元比较，再利用矩阵侧包含、非空性和统一下界比较下确界。五环比较失效只用于[从仿射关系得到分离见证](../../SynchronousBinary/Tsirelson/FiveObstruction.lean)。

### 第 7 节

[BinaryModels](../../SynchronousBinary/Tsirelson/BinaryModels.lean) 的 Q、Qs、Qa、Qc 均为完整概率表。有限张量积使用有限维局部空间，空间模型在希尔伯特张量积的完备化上取单位向量，近似模型对有限维策略取闭包，对易模型使用同一空间上相互对易的两组投影。`true` 表示答案 1。

- **推论 7.2**　从同步分离点出发，在全部概率坐标上做有理分离。将对角项移到另一问题上的边缘概率并对称化，在紧集上用有限罚系数控制不同步策略。等题的接受规则是两答案相等，异题接受概率严格介于 0 与 1。所有胜率均在完整策略集上取上确界。
- **命题 7.5**　`Close` 同时控制两个 1 边缘和联合 11 概率。`ExtensionBound` 在同一对局部空间和同一个向量上延拓，逐一保留原测量。令 δ = ε + 2√ε，L = |c₀| + ∑ᵢ |cᵢ|，误差上界为 δ + 2L (|cᵤ|⁻¹ + |cᵥ|⁻¹) √δ。谱切分在 1/2 处选 0，同样给出两倍界。证明也覆盖 k = 0。
- **推论 7.6**　第一重使用 [Beigi 的两组倾斜测试](https://doi.org/10.22331/q-2021-01-28-389)，参见 [arXiv v2 第 3 节](https://arxiv.org/pdf/2004.11103v2#page=8)。[无限维策略](../../SynchronousBinary/Tsirelson/TiltState.lean) 取公比 1/2，[有限维排除](../../SynchronousBinary/Tsirelson/TiltDimension.lean) 通过平方和与维数比较完成。第二重由五投影递推得到标量和 (5+√5)/2，再在[约化密度算子的有限维特征空间](../../SynchronousBinary/Tsirelson/SpatialEigen.lean) 上用秩排除空间实现。第三重使用正权仿射见证。后两重由命题 7.5 降到四问，若第四问也同步则与四问精确实现冲突。
- **推论 7.7**　严格分离的是一个对易点与整个 Qa。十六个问题对等概率，Bell 系数为接受概率除以 16。两个博弈结论都证明存在性，没有指定分离系数的数值。

## 核验入口

[核心题面](../../TsirelsonCoreChallenge.lean) 有 30 个目标，只导入[独立定义](../../TsirelsonCore.lean)及其基础依赖。`sorry` 只在核心题面标记待证目标。[核心解答](../../TsirelsonCoreSolution.lean) 不导入题面。[v3.json](v3.json) 选出本次五项，[core.json](core.json) 包含全部核心目标。

[扩展题面](../../TsirelsonChallenge.lean)和[扩展解答](../../TsirelsonSolution.lean)按旧工程约定共用数学库，核对 113 个显式接口和 [全部 6547 个公开定理的类型](types.json)。扩展检查与独立核心题面配合使用。[公理审计](Audit.lean) 还遍历库内私有声明。[五项依赖审计](V3Audit.lean) 检查关键证明步骤及定理 5.1 的依赖方向。仅允许 `propext`、`Quot.sound`、`Classical.choice`。

下列命令顺序执行构建与审计、附加 Comparator 库比对与内核重放、只比对五项的独立进程、核心独立进程、核心和扩展独立进程。独立进程需要 Landrun 或显式选择其他受支持的运行器。它从空环境检查 lean4export 导出的闭包，资源需求高于模块重放。

```sh
lake exe cache get
bash verification/tsirelson/check.sh --audit-only
bash verification/tsirelson/check.sh --replay
bash verification/tsirelson/check.sh --v3
bash verification/tsirelson/check.sh --core
bash verification/tsirelson/check.sh
```

[五项独立 Comparator 日志](v3.log) 记录了题面和解答的两次导出及从空环境开始的内核检查。五项均通过。核心 30 项和扩展 6,660 项另经 [Comparator 库比对及内核重放](replay.log)，完整记录见[结果清单](result.json)和[公理审计](audit.log)。运行器为 Landrun，WSL 的 Landlock ABI 3 不支持新版网络和 IPC 限制。Nanoda 按项目配置关闭。

[类型清单检查](validate.py) 和 [索引核对](index.py) 的检查模式均不改写基准。[旧版公开类型清单对照](compatibility.json) 单列旧定理 5.1 的新名称。

## 辅助证明

- 定理 5.1　[`threshold_comparison`](../../SynchronousBinary/Tsirelson/FiveThreshold.lean#L14) · [`transfer`](../../SynchronousBinary/Tsirelson/FiveComparison.lean#L63) · [`compare`](../../SynchronousBinary/Tsirelson/FiveReady.lean#L52) · [`local_data_affine`](../../SynchronousBinary/Tsirelson/WordShiftLocal.lean#L38) · [`from_factor`](../../SynchronousBinary/Tsirelson/FiveComparison.lean#L38) · [`infima_of_comparison`](../../SynchronousBinary/Tsirelson/FiveValues.lean#L87)
- 推论 7.2　[`synchronous_game_of_separation`](../../SynchronousBinary/Tsirelson/BinarySynchronousGame.lean#L63) · [`symmetric_off`](../../SynchronousBinary/Tsirelson/BinaryPenalty.lean#L115) · [`penalize`](../../SynchronousBinary/Tsirelson/BinaryPenalty.lean#L46) · [`sync_rule`](../../SynchronousBinary/Tsirelson/BinarySynchronousGame.lean#L22) · [`finite_value`](../../SynchronousBinary/Tsirelson/BinaryGame.lean#L49) · [`win_strict`](../../SynchronousBinary/Tsirelson/BinaryGame.lean#L85)
- 命题 7.5　[`extend_strategy`](../../SynchronousBinary/Tsirelson/AffineExtension.lean#L98) · [`gram`](../../SynchronousBinary/Tsirelson/AffineSamples.lean#L80) · [`affine_residual`](../../SynchronousBinary/Tsirelson/AffineGram.lean#L65) · [`round_against`](../../SynchronousBinary/Tsirelson/AffineRounding.lean#L64) · [`recover_qa`](../../SynchronousBinary/Tsirelson/AffineRecovery.lean#L80)
- 推论 7.6　[`spatial_witness`](../../SynchronousBinary/Tsirelson/TiltWitness.lean#L18) · [`impossible`](../../SynchronousBinary/Tsirelson/TiltDimension.lean#L111) · [`limit_moments`](../../SynchronousBinary/Tsirelson/FiveFixedPoint.lean#L82) · [`no_irrational`](../../SynchronousBinary/Tsirelson/SpatialEigen.lean#L74) · [`middle_witness`](../../SynchronousBinary/Tsirelson/SpatialIrrational.lean#L95) · [`obstruction`](../../SynchronousBinary/Tsirelson/FiveObstruction.lean#L34) · [`closing_witness`](../../SynchronousBinary/Tsirelson/FourWitness.lean#L25) · [`three_of_split`](../../SynchronousBinary/Tsirelson/SpatialIrrational.lean#L68)
- 推论 7.7　[`game_of_separation`](../../SynchronousBinary/Tsirelson/BinaryBell.lean#L105) · [`rational_bell`](../../SynchronousBinary/Tsirelson/BinaryBell.lean#L40) · [`q_convex`](../../SynchronousBinary/Tsirelson/BinaryConvex.lean#L68) · [`qa_compact`](../../SynchronousBinary/Tsirelson/BinaryGame.lean#L27)

## 手稿版本

原始文件为 `Synchronous_Tsirelson_v3_source.zip`，SHA-256 为 `44698d84956074e24e01aad9d2c9f6de5eefa59eed885e553352fa61ccf817ab`。可运行 `python3 verification/tsirelson/manuscript.py /path/to/Synchronous_Tsirelson_v3_source.zip` 比对版本、编号和每条陈述的摘要。对应信息见 [manuscript.json](manuscript.json) 和 [检查记录](manuscript.log)。页码取自本机 TeX Live 2019 的辅助文件，仅供参考。为兼容该版 LaTeX，排版核对时仅在临时主文件中先释放已占用的 `\C` 命令。原稿源码保持原样。
