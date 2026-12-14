# 核验说明

[English](verification.md) · [项目说明](../README.zh.md) · [四输入、八输入对照表](correspondence.zh.md) · [六输入对照表](correspondence-six.zh.md)

## 环境和首次构建

在 Linux 或 WSL 中安装 Bash、Git、Python 3、[elan](https://github.com/leanprover/elan) 和编译工具。`all` 中的对照测试需要 Python 3.9 或以上版本。在仓库根目录运行以下命令。

```sh
sha256sum -c SHA256SUMS --quiet
lake exe cache get
bash reproduce.sh quick
```

第一条命令检查当前文件的字节，第二条下载 mathlib 缓存，可按需省略。[`lean-toolchain`](../lean-toolchain) 固定 Lean 4.33.1，[`lake-manifest.json`](../lake-manifest.json) 锁定 mathlib 和传递依赖。首次运行时 Lake 会下载缺少的依赖。首次编译耗时取决于已有的缓存。`quick` 也需要构建六输入证明所依赖的模块。

## 按结果核验

| 命令 | 范围 |
| --- | --- |
| `bash reproduce.sh quick` | 检查六输入的三个主结论及公理依赖，重放最后的分离模块，并检查和重放全部 5 个 shuffle-word 模块 |
| `bash reproduce.sh shuffle` | 只构建补充证明及其依赖，核对定理 3.4 的陈述、递归检查公理并重放 5 个模块 |
| `bash reproduce.sh six` | 检查六输入主结论，逐一重放 257 个六输入模块，运行六输入 Comparator 配置 |
| `bash reproduce.sh all` | 检查前作和六输入结果，运行四组 Comparator 配置、对照测试和补充证明检查 |

[reproduce.sh](../reproduce.sh) 在 `repro-runs/` 下为每次运行单独保存日志。只核对前作的主定理时，可直接运行

```sh
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

[CheckMain.lean](../verification/CheckMain.lean) 打印关键定义并检查四投影逼近定理及四输入、八输入的合并定理。[CheckSix.lean](../verification/CheckSix.lean) 展开集合的定义，分别核对六输入严格包含、不等和见证存在性三个陈述。两个文件都递归检查公理依赖。

## 全库审计与 Comparator

默认的 `lake build` 构建 [SynchronousBinary](../SynchronousBinary.lean)，其中包含前作的 1,878 个模块和六输入的 257 个模块。[check.sh](../tools/check.sh) 运行 [Audit.lean](../verification/Audit.lean) 后检查下表前三组配置。使用 `--supporting-only` 会跳过第三组。[check-six.sh](../tools/check-six.sh) 加 `--compare` 运行第四组，加 `--replay` 则逐个重放六输入模块。

| 配置 | 检查接口 | 目标数 |
| --- | --- | ---: |
| [comparator.json](../verification/comparator.json) | `Challenge` / `Solution` | 263 |
| [four-chain-comparator.json](../verification/four-chain-comparator.json) | `FourChainChallenge` / `FourChainSolution` | 36 |
| [four-comparator.json](../verification/four-comparator.json) | `FourChallenge` / `FourSolution` | 1 |
| [six-comparator.json](../verification/six-comparator.json) | `SixChallenge` / `SixSolution` | 1 |
| 合计 | | 301 |

前三组 Challenge 文件用 `sorry` 标出待核对的陈述。第四组的 [SixChallenge.lean](../SixChallenge.lean) 由包含关系和见证存在性推出严格包含，[SixSolution.lean](../SixSolution.lean) 直接调用严格包含定理。两个证明都依赖 [`six_strict`](../SynchronousBinary/SixQuestionSeparation.lean#L38)。

Comparator 分别加载两侧的陈述，核对类型与证明依赖，并用 Lean 默认内核重放导出的证明。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。[对照测试](../tools/comparator_controls.py) 要求正确的证明通过，修改陈述或使用 `sorry` 的解答被拒绝。四组配置均使用开发运行器，未启用 Landrun 隔离或 Nanoda。所用工具版本及调整见[工具说明](../tools/PROVENANCE.md)。

## 定理 3.3 和 3.4 的补充证明

[check-shuffle.sh](../tools/check-shuffle.sh) 单独构建 [ShuffleWord.lean](../ShuffleWord.lean) 和 [ShuffleWord/](../ShuffleWord/) 中的四个模块。[CheckShuffle.lean](../verification/CheckShuffle.lean) 用有限集上的最大误差重述定理 3.4，显式量化矩阵维数和自伴三元组，并检查公理依赖。这五个模块由 `leanchecker` 相对于已编译的导入重放，单独计数。执行 `quick` 或 `all` 后，可以在同一个 Lean 文件中写

```lean
import SynchronousBinary.SixMeasurements
import ShuffleWord

#check SynchronousBinary.QuantumCorrelations.six_question_synchronous_quantum_strict_subset
#check SynchronousBinary.Six.not_selfAdjointShuffleConjecture
```

## 历史核验记录

日志分三个阶段。四组 Comparator 配置合计 301 个目标，其中前作检查了 300 个，六输入论文另查了 1 个。各次运行均复用了缓存。相应文件见[日志说明](../evidence/README.md)。

| 记录 | 日志中的结果 | Comparator |
| --- | --- | --- |
| [四输入和八输入，2026-11-29](../verification/result.json) | [`four_eight_main`](../verification/main.log#L58) 通过检查。[递归审计](../verification/check.log#L3107)覆盖 39,065 个声明，其中 20,672 个为定理声明。 | 内核分别接受了 [263](../verification/check.log#L7929)、[36](../verification/check.log#L11084) 和 [1](../verification/check.log#L11302) 个目标。三项[对照测试](../verification/controls.log)均得到预期结果。 |
| [合并后的全库，2026-12-09](../verification/six-result.json) · [摘要](../verification/six-check-summary.txt) | 再次核对[前作主定理](../evidence/six-complete.log#L3798)，审计 [45,173 个声明，其中 25,322 个为定理声明](../evidence/six-complete.log#L3799)。核对[六输入严格包含](../evidence/six-complete.log#L7081)，审计 [6,105 个六输入声明](../evidence/six-complete.log#L7087)，[重放 257 个模块](../evidence/six-complete.log#L7345)。 | 内核接受了 [`SixVerification.six_binary_separation`](../evidence/six-comparator-final.log#L5027)。 |
| [Shuffle words](../evidence/quick.log#L4429) | 复用缓存的 `quick` 检查核对了[因子反例](../evidence/quick.log#L4437)，审计 [124 个声明](../evidence/quick.log#L4440)，[重放 5 个模块](../evidence/quick.log#L4446)。 | 未增加目标。 |

## 历史记录与当前文件的对应关系

- **四输入和八输入。** [原始清单](../verification/verified-inputs-sha256.json)的 1,991 个输入中，1,975 个与当前文件逐字节一致，包括全部 1,878 个证明模块。其余 16 项是已移除的 [13 个旧稿源文件](../verification/source-sha256.json)，以及合并时更新的 `SynchronousBinary.lean`、`lakefile.toml` 和 `verification/Audit.lean`。[早期索引](coverage.md)沿用 37 个源码标签，对照表则按当前 PDF 的 36 个编号条目编排。
- **合并后的全库。** [2,135 个证明模块](../evidence/six-all-project-hashes.txt)和 [268 个核验输入](../evidence/six-proof-inputs.json)的校验值全部吻合，其中包括上述三个更新的文件。两份清单有重叠。记录中的论文校验值对应六输入论文的早期稿件。
- **Shuffle words。** 5 个补充模块与源码包 `six-binary-lean-source-2026-12-14-clean.zip` 中的文件逐字节一致。`quick` 日志记录了检查结果，未列出这 5 个文件的校验值。12 月 9 日的两份清单也未收录这 5 个文件。

[SHA256SUMS](../SHA256SUMS) 覆盖本次发布中除清单自身以外的所有文件，包括两篇 PDF 和 5 个补充模块。[前作对照表](correspondence.zh.md)和[六输入对照表](correspondence-six.zh.md)逐项列出论文的编号陈述、相应的 Lean 声明及证明差异。
