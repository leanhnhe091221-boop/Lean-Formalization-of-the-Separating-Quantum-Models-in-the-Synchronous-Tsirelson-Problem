# 同步二元相关与 ShuffleWord

从下面两个文件开始。它们给出相同的四条陈述，分别在独立的 Lean 环境中使用。

| 入口 | 用途 |
| --- | --- |
| [Challenge.lean](Challenge.lean) | 只导入定义，四个证明留空。该文件将警告视为错误，Lean 会在四处占位证明上报错。 |
| [Solution.lean](Solution.lean) | 导入全部证明并给出四个结果，最后自动审计公理。它是默认构建目标。 |

## 四个结果

所有问题均有两个答案，记号的参数是问题数。入口定理属于 `SynchronousBinary.Main` 命名空间。

| 定理名 | 数学陈述 | 证明位置 |
| --- | --- | --- |
| `four_binary_equality` | $C_{qc}^s(4,2)=C_{qa}^s(4,2)=C_q^s(4,2)$ | [四问精确实现](SynchronousBinary/Four/Exact/RealizationTheorem.lean) |
| `eight_binary_separation` | $C_{qa}^s(8,2)\subsetneq C_{qc}^s(8,2)$ | [八问严格包含](SynchronousBinary/Eight/EightQuestionSeparation.lean) |
| `six_binary_separation` | $C_{qa}^s(6,2)\subsetneq C_{qc}^s(6,2)$ | [六问严格包含](SynchronousBinary/Six/SixQuestionSeparation.lean) |
| `shuffle_word_counterexample` | 三字母自伴 ShuffleWord 猜想不成立 | [反例及证明](SynchronousBinary/ShuffleWord/Counterexample.lean) |

[相关集定义](SynchronousBinary/Definitions/Correlations.lean)里的 `Cqˢ`、`Cqaˢ`、`Cqcˢ` 分别使用[有限维张量积策略](SynchronousBinary/Definitions/FiniteTensorStrategy.lean)、全部有限维张量积相关表的闭包和[交换算子策略](SynchronousBinary/Definitions/CommutingModel.lean)。三者都施加[同步条件](SynchronousBinary/Definitions/Tables.lean)。特别地，`Cqaˢ` 先取闭包再要求同步。

[ShuffleWord 的定义](SynchronousBinary/Definitions/ShuffleWord.lean)要求在因子中选取三个自伴压缩元，允许任意有限维数的自伴矩阵作逼近，逼近矩阵没有额外的范数上界。第四个结果证明这一猜想的否定。

## 构建与核验

本目录是独立的 Lake 工程。Lean 与 Mathlib 均固定为 4.33.1。首次构建需要取得锁文件指定的第三方依赖，已有依赖时可跳过缓存下载。

```sh
lake exe cache get
lake build
```

查看主定理时，在另一个 Lean 文件中导入 `Solution`。两个入口使用了相同的定理名，不能在同一文件中同时导入。

```lean
import Solution
open SynchronousBinary

#check Main.four_binary_equality
#check Main.eight_binary_separation
#check Main.six_binary_separation
#check Main.shuffle_word_counterexample
#print axioms Main.four_binary_equality
```

完整核验可运行以下命令，需要 Python 3。

```sh
python3 tools/verify.py
```

[核验脚本](tools/verify.py) 比对两份入口的定理名和类型，检查定义与证明的导入范围，构建 `Solution`，确认 `Challenge` 恰好在四个预留证明上失败，重新运行公理审计，再从空环境重放 `Solution` 和全部导入依赖。公理白名单为 `propext`、`Classical.choice`、`Quot.sound`。重放会占用较长时间，完整运行只需执行一次脚本。

也可用 Lean 工具单独执行正向检查。

```sh
lake build Solution
lake env lean -DautoImplicit=false -DwarningAsError=true Solution.lean
lake env leanchecker --fresh --verbose Solution
```

单独运行 `lake env lean Challenge.lean` 应返回失败。默认构建不导入该文件。

本次的[核验记录](provenance/verification.txt)包括两个入口的运行结果和从空环境重放的输出。[输入清单](provenance/SHA256SUMS)记录了 2,178 个 Lean 文件、3 个项目配置文件和核验脚本的 SHA-256 值。可在本目录用 `sha256sum -c provenance/SHA256SUMS` 比对。

## 源码导航

| 目录 | 内容 |
| --- | --- |
| [Definitions](SynchronousBinary/Definitions/) | 两个入口共用的表、物理模型、有限代数及词多项式定义 |
| [Four](SynchronousBinary/Four/) | 四问近似、增长界以及第 4 节的精确实现 |
| [Eight](SynchronousBinary/Eight/) | 八问编码、时钟、核与压缩估计 |
| [Six](SynchronousBinary/Six/) | 六问时钟比较、矩阵铅笔、几何与分析 |
| [ShuffleWord](SynchronousBinary/ShuffleWord/) | 迹矩间隙、谱障碍、因子构造和反例 |
| [Shared](SynchronousBinary/Shared/) | 共享的相关表、迹、投影、刚性和算子分析 |
| [Matrix](SynchronousBinary/Matrix/) | 矩阵估计、谱分析、子代数和超积 |
| [Reference](SynchronousBinary/Reference/) | 原参考形式化中的群、图形、构造和证书 |
| [Internal](SynchronousBinary/Internal/) | 让其他辅助结论也参与默认构建、审计和重放 |

旧模块名可在[路径对照表](provenance/modules.tsv)中查找。定义拆分和来源见[迁移说明](provenance/README.md)与[第三方来源](THIRD_PARTY_NOTICES.md)。
