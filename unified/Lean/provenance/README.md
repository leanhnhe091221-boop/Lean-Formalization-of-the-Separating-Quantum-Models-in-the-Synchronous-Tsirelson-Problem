# 源码迁移说明

[路径对照表](modules.tsv) 以原工程为起点列出了 2,169 个实现文件在此目录中的位置。保留原数学声明的命名空间和定理名，文件名也尽量保留，导入路径随主题目录变化。

原来的 `SynchronousBinary.lean` 和 `SynchronousBinary/SixMeasurements.lean` 仅负责汇总导入。其中的数学模块已纳入新导入图。[Supplements](../SynchronousBinary/Internal/Supplements.lean) 将其余 22 个辅助模块及其依赖接入统一核验。旧版的各套题面、解答、独立检查文件和外部比较器代码均留在原工程。

## 定义拆分

为让题面只依赖定义，下列定义保留了原有 Lean 表达式。经过逐文件比对，除导入行、下表列出的定义迁移和两处模块简介外，原有实现正文均保持一致。

| 原文件 | 提取的声明 | 新位置 |
| --- | --- | --- |
| `FiniteTensorCoordinates.lean` | `LocalSpace`、`BipartiteSpace` | [TensorSpaces](../SynchronousBinary/Definitions/TensorSpaces.lean) |
| `NormalizedHilbertSchmidt.lean` | `CMatrix`、`normalizedTrace` | [MatrixTrace](../SynchronousBinary/Definitions/MatrixTrace.lean) |
| `DiffuseTraceDefinitions.lean` | `Diffuse` | [Diffuse](../SynchronousBinary/Definitions/Diffuse.lean) |
| `SixPencilObstruction.lean` | `FiniteModel` 与其实例 | [FiniteModel](../SynchronousBinary/Definitions/FiniteModel.lean) |
| `ShuffleWord/Gap.lean` | `Index`、`content`、`bmv` | [ShuffleWord](../SynchronousBinary/Definitions/ShuffleWord.lean) |
| `ShuffleWord.lean` | `SelfAdjointShuffleConjecture` | [ShuffleWord](../SynchronousBinary/Definitions/ShuffleWord.lean) |

新增的[相关集简写](../SynchronousBinary/Definitions/Correlations.lean)直接打包原工程中已有的谓词。`Challenge` 的项目导入图只涉及 13 个定义模块。`Solution` 覆盖全部 2,176 个库模块，共用的每一条题面都有相同的类型和独立的已完成证明。

[参考形式化来源](reference-port.json)保留原始来源链接和上游摘要，目标路径按新目录更新。版权与依赖说明见[第三方来源](../THIRD_PARTY_NOTICES.md)。
