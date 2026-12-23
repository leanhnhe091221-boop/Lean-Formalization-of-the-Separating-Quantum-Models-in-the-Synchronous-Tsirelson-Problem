# 同步二元关联的 Lean 形式化

[English](README.md) | 中文

本项目用 Lean 形式化两篇关于同步二元关联的论文。前作证明了四输入时的相等性和八输入时的严格包含。第二篇论文把分离所需的输入数上界从八降到六。因此，二元同步情形只剩下五输入问题。

## 论文与 Lean 声明

| 论文 | 结论 | 对照表 |
| --- | --- | --- |
| [Separating Quantum Models in the Synchronous Tsirelson Problem](docs/paper_four_eight.pdf)（32 页） | $C^s_{qa}(4,2)=C^s_{qc}(4,2)$，$C^s_{qa}(8,2)\subsetneq C^s_{qc}(8,2)$ | [中文](docs/correspondence.zh.md) · [English](docs/correspondence.md) |
| [Six Binary Measurements Separate Synchronous Quantum Models](docs/paper_six.pdf)（36 页） | $C^s_{qa}(6,2)\subsetneq C^s_{qc}(6,2)$，以及三变量 shuffle-word 嵌入猜想的自伴矩阵反例 | [中文](docs/correspondence-six.zh.md) · [English](docs/correspondence-six.md) |

两篇论文各自编号。前作的对照表列出 4 条定义和 32 条结果，包括附录 A、B 的引理。六输入论文的对照表列出 9 条定义和 34 条结果。点击页码查看论文，点击声明名查看 Lean 源码。表中也标明了 Lean 合并证明或改用其他陈述的地方。

## 从主定理开始

两篇论文都先对全部有限维张量积关联取闭包，再对极限关联表施加同步条件，见 [`qa`](SynchronousBinary/SixMomentCriterion.lean#L11)。[`physical_synchrony_iff`](SynchronousBinary/NormalCommutingMomentCorrespondence.lean#L71) 证明，在三种模型中，Lean 的同步条件都等价于双方收到相同输入时必定给出相同答案。

- 前作定理 1.1 对应 [`four_eight_main`](SynchronousBinary/EightQuestionSeparation.lean#L78)。式 (4.14) 中的八个投影见 [`cycleEight`](SynchronousBinary/IntervalWordEightDefinitions.lean#L14)。
- 六输入论文定理 1.1 对应 [`six_question_synchronous_quantum_strict_subset`](SynchronousBinary/SixQuestionSeparation.lean#L58)。[`exists_six_synchronous_separation`](SynchronousBinary/SixQuestionSeparation.lean#L49) 证明存在一个不属于上述闭包的同步对易算子关联。
- 六输入论文由定理 3.3 和 3.4 得到的因子反例见 [`exists_factor_pencil_with_bmv_gap`](ShuffleWord.lean#L29)。[`not_selfAdjointShuffleConjecture`](ShuffleWord.lean#L50) 允许逼近矩阵取任意维数和范数。

| 文件 | 审阅内容 |
| --- | --- |
| [Definitions.lean](SynchronousBinary/Definitions.lean) | 二元关联表、同步条件、投影矩及矩阵逼近 |
| [FiniteTensorStrategyDefinitions.lean](SynchronousBinary/FiniteTensorStrategyDefinitions.lean) | 有限维张量积关联的定义 |
| [CommutingRealizableDefinitions.lean](SynchronousBinary/CommutingRealizableDefinitions.lean) | 对易算子关联的定义 |
| [FourProjectionApproximation.lean](SynchronousBinary/FourProjectionApproximation.lean) | 用有限维矩阵投影逼近任意四个投影的二阶矩 |
| [EightQuestionSeparation.lean](SynchronousBinary/EightQuestionSeparation.lean) | 八输入严格分离与四输入、八输入的合并定理 |
| [SixMomentCriterion.lean](SynchronousBinary/SixMomentCriterion.lean) | 六输入严格分离与六投影矩表不可逼近的等价性 |
| [SixQuestionSeparation.lean](SynchronousBinary/SixQuestionSeparation.lean) | 六输入严格包含、不等及分离见证的存在性 |
| [ShuffleWord.lean](ShuffleWord.lean) | 三变量 BMV 多项式的迹逼近与自伴矩阵反例 |

## 证明范围

四投影证明先由驻点条件和代数无关的权重得到一组关系，用它们估计字空间的维数增长，再通过忠实迹实现、张量范数估计和谱舍入，得到同时逼近全部二阶矩的矩阵投影。定理无需额外的增长假设。

八输入证明先选取有限个投影，使任意阶矩阵投影逼近其矩表的误差都有统一的正下界，再将这一间隔编码到八个投影的矩表中。假设存在矩阵逼近，Lean 在矩阵迹超积中实现这张八投影矩表，再用同一个替代投影比较七投影和八投影的实现。库中还证明，矩表可由矩阵投影逼近当且仅当它能在超有限因子的超幂中实现，且非零角代数中的 POVM 矩也可由矩阵 POVM 逼近。

六输入证明用三个算子的实线性组合的谱分布构造泛函 $J$，使某个迹模型的取值严格超过矩阵模型的上确界。若两个关联集相等，就可以用第六个投影比较前五个投影的仿射组合的正部迹。第 5 节由此推出，固定距离时 $W_{\mathbf d}$ 在两类模型上的上确界相等。再用式 (4.24) 的一致极限 $\pi T W_{\mathbf d(T)}\to J$，就会得到 $J$ 的两个上确界也相等。见 [`clock_transfer`](SynchronousBinary/SixQuestionSeparation.lean#L16) 和 [`six_strict`](SynchronousBinary/SixQuestionSeparation.lean#L38)。

同一个谱分布障碍还给出定理 3.4 的反例。只需有限多个 BMV 多项式，就能使所有自伴矩阵三元组的最大迹误差有统一的正下界。这部分可以单独导入，六输入主定理的证明不依赖它。

## 核验

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令核对前作的主定理。

```sh
lake exe cache get
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

在 Linux 或 WSL 中运行 `bash reproduce.sh quick` 可核对六输入主定理和 shuffle-word 反例。运行 `bash reproduce.sh all` 可复现两篇论文的全部检查，包括四组 Comparator 配置和对照测试。

`SynchronousBinary/` 中有前作的 1,878 个模块和六输入的 257 个模块。另有 5 个 `ShuffleWord` 模块，由单独的脚本构建和检查。四组 Comparator 配置合计 301 个目标。各项检查的范围、允许的公理和历史日志见[中文核验说明](docs/verification.zh.md)。

## 固定的依赖版本

- [lean-toolchain](lean-toolchain) 指定 Lean **4.33.1**。
- [lake-manifest.json](lake-manifest.json) 将 mathlib 固定在 **`0df444a360eaa60ab8c11dca51a86af692955474`**。
- Comparator 的版本为 **`3927ad383f208ae977c340a91c48ac9b497d2097`**。
- lean4export 的版本为 **`15f6055e299ad5b89345e533cc2192f4cc00f659`**。

仓库收录后两项工具的源码、许可证及[本地调整说明](tools/PROVENANCE.md)。复现时无需更新依赖版本。

## 目录

```text
SynchronousBinary/                四输入、八输入和六输入的证明
SynchronousBinary.lean            Lake 库入口
ShuffleWord/ 和 ShuffleWord.lean  定理 3.3 和 3.4 的补充证明
*Challenge.lean / *Solution.lean  四组 Comparator 接口
verification/                     检查程序、配置与核验记录
evidence/                         历史构建日志与源码校验值
tools/                            核验脚本与随附的核验工具
docs/                             两篇论文、双语对照表和核验说明
SHA256SUMS                        当前文件的校验清单
```

[`SHA256SUMS`](SHA256SUMS) 列出当前文件的校验值，包括两篇论文。

前作的[早期源码索引](docs/coverage.md)按 37 个历史标签编排，原始记录见 [coverage.json](verification/coverage.json)。目录组织参考 [explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization)。移植证明的固定版本及来源见 [reference-port.json](verification/reference-port.json) 和[第三方声明](THIRD_PARTY_NOTICES.md)。

## 新版手稿与四输入情形的精确实现

我们在 `main` 分支新增了[新版手稿](docs/paper_four_eight_new.pdf)，同时保留了[旧版手稿](docs/paper_four_eight.pdf)。旧版证明了四输入、二输出的同步对易算子关联可以用有限维张量积策略任意精确地逼近。新版定理 4.1（第 12 页）进一步证明，每个这样的关联都能由有限维张量积策略**精确实现**。因此 $C^s_q(4,2)=C^s_{qa}(4,2)=C^s_{qc}(4,2)$。

[`unified` 分支](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified)收录了[统一版 Lean 源码](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified/unified/Lean)和[核验记录](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified/unified/Verification)。由于 Lean 形式化与新版手稿尚未完全对齐，我们暂未提供完整的说明文档，也未列出新版手稿与 Lean 声明的对照表。我们会尽快完成对齐工作，并将 `unified` 分支合并到 `main`。
