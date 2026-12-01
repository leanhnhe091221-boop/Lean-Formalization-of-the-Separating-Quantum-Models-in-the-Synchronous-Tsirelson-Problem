# 同步二元相关的 Lean 形式化

[English](README.md) | 中文

本项目形式化论文 *Four and eight binary measurements in the synchronous
Tsirelson problem*。主定理证明：四个问题时，同步二元量子相关闭包与交换算子
相关集合相等；八个问题时，前者严格包含于后者。

发布版覆盖论文源码的 **37 条编号陈述**，包含 **300 个 Comparator 检查目标**
和 **1,878 个证明模块**。四投影逼近定理及四／八问总主定理均有完整证明。
证明源码与已验证工作版本逐字节一致；开发过程中的草稿、日志和编译缓存未打包。

## 从主定理开始

总入口是 [EightQuestionSeparation.lean](SynchronousBinary/EightQuestionSeparation.lean)
中的 `SynchronousBinary.QuantumCorrelations.four_eight_main`。
其中量子闭包指有限维张量积相关的闭包，同步条件施加在最终相关表上。

| 文件 | 审阅内容 |
| --- | --- |
| [Definitions.lean](SynchronousBinary/Definitions.lean) | 二元相关表、同步条件、投影矩及矩阵逼近 |
| [FiniteTensorStrategyDefinitions.lean](SynchronousBinary/FiniteTensorStrategyDefinitions.lean) | 有限维张量积相关的定义 |
| [CommutingRealizableDefinitions.lean](SynchronousBinary/CommutingRealizableDefinitions.lean) | 交换算子相关的定义 |
| [FourProjectionApproximation.lean](SynchronousBinary/FourProjectionApproximation.lean) | 任意四投影迹矩的实际有限矩阵逼近 |
| [EightQuestionSeparation.lean](SynchronousBinary/EightQuestionSeparation.lean) | 八问严格分离与四／八问总主定理 |
| [FourChallenge.lean](FourChallenge.lean)、[FourSolution.lean](FourSolution.lean) | 独立陈述的四投影检查接口及其证明 |

安装 [elan](https://github.com/leanprover/elan) 后，在本目录运行：

```sh
lake exe cache get
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

此入口打印关键定义与完整主定理陈述，并递归审计主定理的公理依赖。
Lean 核验的是形式陈述的证明；与论文的数学对应关系还应结合定义和覆盖表审阅。

## 完整核验

```sh
sh tools/check.sh
python3 tools/comparator_controls.py
```

第一条命令构建证明库、审计全部项目声明，并运行三组 Comparator 检查。
Comparator 比较 challenge 与 solution 的陈述，检查证明依赖，并通过 Lean
默认内核重放导出的证明。第二条命令验证：正确证明被接受，改变陈述及使用
`sorry` 的证明被拒绝。

仅允许 `propext`、`Classical.choice`、`Quot.sound` 三个标准公理。
Challenge 文件有意使用 `sorry` 作为待核对陈述的占位；正式证明库和 Solution
文件不含未完成证明。Challenge 与 Solution 分别检查。

当前核验使用上游的开发运行器，**没有 Landrun 沙箱隔离，也没有启用 Nanoda**；
**执行了 Lean 默认内核重放**。完整首次构建规模较大，压缩包不包含预编译文件。
本次发布验证复用了经过源码核对的缓存，详见
[中文核验说明](docs/verification.zh.md)。

## 证明范围

四投影证明链包含驻点关系、泛型权重、字空间增长、忠实迹实现、张量范数估计、
谱舍入及实际有限矩阵投影逼近。最终定理没有额外假设增长条件或可逼近性。

八投影证明链从有限不可逼近投影族与统一正误差下界出发，完成八投影压缩。
覆盖范围还包括固定超有限因子的超幂、角落 POVM 的矩阵逼近序列，以及使用
同一个替换投影的七／八投影替换与比较。

- [37 条编号陈述的索引](docs/coverage.md)
- [完整机器可读对应表](verification/coverage.json)
- [原始论文源码](Synchronous_Binary_Correlations_Source/main.tex)
- [最终核验记录](verification/result.json)
- [来源与第三方声明](THIRD_PARTY_NOTICES.md)

## 环境与目录

Lean 固定为 **4.33.1**；mathlib 固定为
`0df444a360eaa60ab8c11dca51a86af692955474`。依赖版本保存在
[lean-toolchain](lean-toolchain) 和 [lake-manifest.json](lake-manifest.json)。
Comparator 与 lean4export 的固定源码、许可证和本地调整记录位于
[tools/](tools/PROVENANCE.md)。复现时无需更新依赖版本。

`SynchronousBinary/` 存放正式证明，根目录的 Challenge／Solution 文件提供三组
独立检查接口，`verification/` 存放审计、配置与最终核验记录，`docs/` 存放详细说明。
`SHA256SUMS` 记录发布文件的校验值。

目录说明参考
[explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization)，
移植证明的固定版本及逐文件来源保存在
[reference-port.json](verification/reference-port.json)。
