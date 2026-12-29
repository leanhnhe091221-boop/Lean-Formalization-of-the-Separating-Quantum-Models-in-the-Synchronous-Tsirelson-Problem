# 同步 Tsirelson 问题的 Lean 形式化（二元测量）

[![源码完整性](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/integrity.yml/badge.svg?branch=main)](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/integrity.yml)

[English](README.md) | 中文

[论文 PDF（61 页）](docs/paper_tsirelson.pdf) · [论文与 Lean 声明对照表](docs/correspondence-tsirelson.zh.md) · [English correspondence](docs/correspondence-tsirelson.md)

本项目用 Lean 4 形式化 Minbo Gao、Tianshi Yu 和 Lihong Zhi 关于二元测量的主要结果。**每方至多有四个输入时，所有同步对易关联都能在有限维中精确实现。五个输入就能区分三种模型。**

**一键核验**　安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录用 Bash 运行 `bash reproduce.sh quick`。这会构建主定理，核对四输入相等和五输入分离，并检查定理 1.1、1.2 的公理依赖。首次构建需要下载 mathlib 缓存并编译证明。

## 定理 1.1　四输入相等，五输入分离

[论文第 1 页](docs/paper_tsirelson.pdf#page=1)的两个临界情形对应 Lean 中同一个命题 `Dichotomy` 的两个分句。沿以下三处源码即可从定义读到证明。

| 要核对的内容 | 源码位置 | 阅读要点 |
| --- | --- | --- |
| 三个同步关联集的定义 | [`SynchronousBinary/Tsirelson/Definitions.lean` 第 17–27 行](SynchronousBinary/Tsirelson/Definitions.lean#L17-L27) | `Sync`、`Cq`、`Cqa`、`Cqc` |
| 主定理的完整陈述 | [`SynchronousBinary/Tsirelson/Endpoints.lean` 第 72–74 行](SynchronousBinary/Tsirelson/Endpoints.lean#L72-L74) | `Dichotomy` 写出两个输入范围和全部等号、严格包含号 |
| 主定理的证明 | [`SynchronousBinary/Tsirelson/MainTheorems.lean` 第 19–20 行](SynchronousBinary/Tsirelson/MainTheorems.lean#L19-L20) | `theorem_1_1 : Dichotomy`，无需额外假设 |

| 临界情形 | 论文中的结论 | 在 `Dichotomy` 中取值 |
| --- | --- | --- |
| 四输入相等 | $C^s_{\mathrm q}(4,2)=C^s_{\mathrm{qa}}(4,2)=C^s_{\mathrm{qc}}(4,2)$ | [第 73 行](SynchronousBinary/Tsirelson/Endpoints.lean#L73)对 $1\le n\le4$ 成立，取 $n=4$ |
| 五输入分离 | $C^s_{\mathrm q}(5,2)\subsetneq C^s_{\mathrm{qa}}(5,2)\subsetneq C^s_{\mathrm{qc}}(5,2)$ | [第 74 行](SynchronousBinary/Tsirelson/Endpoints.lean#L74)对 $n\ge5$ 成立，取 $n=5$ |

**查看已有核验记录。** [独立题面中的完整陈述](TsirelsonCore.lean#L15-L17)也写出了这两条结论。[核心配置第 25 行](verification/tsirelson/core.json#L25)列有 `TsirelsonCore.theorem_1_1`。[核心重放日志](verification/tsirelson/core-replay.log)记录了这组 30 个目标的陈述比对、公理检查和内核重放结果。

### 三个关联集如何定义

设每方有 $n$ 个输入，回答 $a,b\in\{0,1\}$。Lean 用 [`Table`](SynchronousBinary/Definitions.lean#L11) 中的 `p i j a b` 表示条件概率 $p(a,b\mid i,j)$。`Table` 本身只规定实数数组的类型。[`Sync`](SynchronousBinary/Tsirelson/Definitions.lean#L17) 要求 $a\ne b$ 时 $p(a,b\mid i,i)=0$，即同问必同答。每个二元测量用[一个投影及其补投影](SynchronousBinary/CommutingStrategyDefinitions.lean#L10)表示。

- [`Cq n`](SynchronousBinary/Tsirelson/Definitions.lean#L20) 由[有限维张量积策略](SynchronousBinary/FiniteTensorStrategyDefinitions.lean#L12-L22)精确实现且满足同步条件。双方分别在各自的有限维空间测量，共享张量积空间中的单位向量。
- [`Cqa n`](SynchronousBinary/Tsirelson/Definitions.lean#L23) 先对**所有**有限维张量积关联取闭包，再要求极限表同步。逼近序列中的关联可以不同步。
- [`Cqc n`](SynchronousBinary/Tsirelson/Definitions.lean#L26) 由[对易算子策略](SynchronousBinary/CommutingRealizableDefinitions.lean#L7-L11)实现且满足同步条件。双方在同一个允许无限维的 Hilbert 空间上测量，Alice 的每个投影都与 Bob 的每个投影对易。

### 用 Lean 直接检查四输入和五输入

安装 [elan](https://github.com/leanprover/elan) 后，在项目根目录用 Bash 运行下列命令。首次构建会编译主定理的所有依赖。已有构建时可直接从 `lake env lean` 这一行开始复制，无需改动源文件。

```sh
lake exe cache get
lake build SynchronousBinary.Tsirelson.MainTheorems
lake env lean --stdin <<'LEAN'
import SynchronousBinary.Tsirelson.MainTheorems
open SynchronousBinary.Tsirelson
#print Sync
#print Cq
#print Cqa
#print Cqc
#print Dichotomy
#check (theorem_1_1.1 4 (by decide) (by decide) :
  Cq 4 = Cqa 4 ∧ Cqa 4 = Cqc 4)
#check (theorem_1_1.2 5 (by decide) :
  Cq 5 ⊂ Cqa 5 ∧ Cqa 5 ⊂ Cqc 5)
#print axioms theorem_1_1
LEAN
```

**如何判断结果。** 命令应无报错。两条 `#check` 分别要求 Lean 给出 `Cq 4 = Cqa 4 ∧ Cqa 4 = Cqc 4` 和 `Cq 5 ⊂ Cqa 5 ∧ Cqa 5 ⊂ Cqc 5`，其中 `⊂` 表示严格包含。`#print axioms` 的输出中只应出现下列三条公理中的名称。要自动检查白名单，可运行 `bash verification/tsirelson/check.sh --audit-only`。

### 公理依赖

[公理审计](verification/tsirelson/Audit.lean)和 [Comparator 配置](verification/tsirelson/core.json)仅允许 **`propext`**（命题外延性）、**`Classical.choice`**（经典选择）和 **`Quot.sound`**（等价的元素在商类型中相等）。[随包审计记录](verification/tsirelson/audit.log)显示，两条主定理和其余受检目标均已通过检查，证明不依赖 `sorryAx`、项目自设公理或额外的编译器信任公理。[五项补充结果的逐项日志](verification/tsirelson/v3-audit.log)显示，每项实际依赖的公理恰好都是这三条。

[核心题面](TsirelsonCoreChallenge.lean#L146)用 `sorry` 标出待证命题。[核心解答](TsirelsonCoreSolution.lean#L154)导入[共用定义](TsirelsonCore.lean#L15)和数学证明，不导入题面。要查看证明依赖的公理，请对证明模块或解答模块中的定理运行 `#print axioms`。

### 比对独立题面并重放证明

要核对解答与预先写好的命题是否一致，取得缓存后可在 Linux 或 WSL 下运行以下两行。这是项目中同时覆盖**定理 1.1 和 1.2** 的最小重放配置。

```sh
lake build TsirelsonCoreChallenge TsirelsonCoreSolution
bash verification/tsirelson/replay.sh --core
```

[`Replay.lean`](verification/tsirelson/Replay.lean) 分别读取题面和解答，用 Comparator 比对陈述、检查解答的公理依赖，再由 Lean 内核在既有工程与 mathlib 之上重放论文层证明。[核心重放记录](verification/tsirelson/core-replay.log)覆盖 30 个目标，重放了 974 个模块中的 18,143 条声明。v3 新增的五项是这 30 项的子集。**单独运行 `check.sh --v3` 不会检查定理 1.1 和 1.2。**

## 从论文读到证明

[定理 1.2](docs/paper_tsirelson.pdf#page=2) 给出 Connes 可嵌入性的判据。设 $\mathcal N$ 是具有可分预对偶和忠实正规迹态的有限冯诺依曼代数。它具有 Connes 可嵌入性，当且仅当对**每个** $k \ge 1$，矩阵放大 $M_k(\mathcal N)$ 中任意五个投影的两两乘积迹，都能由同一个矩阵代数中的五个投影在归一化迹下同时逼近。见[五投影测试的完整量词](TsirelsonCore.lean#L119)。 在上面的 `LEAN` 结束标记前加上 `#print PairwiseAmplificationTest`、`#check theorem_1_2` 和 `#print axioms theorem_1_2`（每条命令占一行），即可一并核对定理 1.2。

| 论文 | 独立题面 | 解答 | 数学证明 |
| --- | --- | --- | --- |
| [定理 1.1](docs/paper_tsirelson.pdf#page=1) | [同步关联分类](TsirelsonCoreChallenge.lean#L146) | [`TsirelsonCore.theorem_1_1`](TsirelsonCoreSolution.lean#L154) | [`theorem_1_1`](SynchronousBinary/Tsirelson/MainTheorems.lean#L19) |
| [定理 1.2](docs/paper_tsirelson.pdf#page=2) | [可嵌入性判据](TsirelsonCoreChallenge.lean#L150) | [`TsirelsonCore.theorem_1_2`](TsirelsonCoreSolution.lean#L158) | [`theorem_1_2`](SynchronousBinary/Tsirelson/MainTheorems.lean#L22) |

1. **四输入的精确实现**　[`exact_four`](SynchronousBinary/Tsirelson/Four.lean#L11) 证明任意四投影矩表都能在有限维迹代数中精确实现。结合[从五输入开始的非闭性](SynchronousBinary/Tsirelson/Endpoints.lean#L28)，[分类问题归结为](SynchronousBinary/Tsirelson/Four.lean#L30)证明 `¬ E 5`。这里 [`E n`](SynchronousBinary/Tsirelson/Definitions.lean#L14) 表示迹模型中任意 $n$ 个投影的矩表都可由矩阵逼近。
2. **五输入的分离**　Lean 先证明 [`factor_five_tests`](SynchronousBinary/Tsirelson/MainTheorems.lean#L13)。由此，若 `E 5` 成立，则[对任意 $n$ 都有 `E n`](SynchronousBinary/Tsirelson/FactorImplications.lean#L44)，与 [`not_E_six`](SynchronousBinary/Tsirelson/Endpoints.lean#L35) 矛盾。[六投影不可逼近的见证](SynchronousBinary/SixQuestionSeparation.lean#L53)在库内已有证明。同一个从五投影推广到任意多个投影的论证也给出[可嵌入性判据](SynchronousBinary/Tsirelson/EmbeddingFactor.lean#L67)。
3. **四输入的部分同步分离**　[命题 7.5](SynchronousBinary/Tsirelson/AffineRecovery.lean#L97) 给出恢复缺失测量的方法。[推论 7.6](SynchronousBinary/Tsirelson/SevenApplications.lean#L21) 证明[不加同步限制的四种模型](SynchronousBinary/Tsirelson/BinaryModels.lean#L32)满足 $C_{\mathrm q}\subsetneq C_{\mathrm{qs}}\subsetneq C_{\mathrm{qa}}\subsetneq C_{\mathrm{qc}}$。后两重严格包含各有一个见证，双方在[前三个输入上同步，在第四个输入上有正概率回答不同](SynchronousBinary/Tsirelson/BinaryModels.lean#L74)，因此与定理 1.1 相容。

[论文与 Lean 对照表](docs/correspondence-tsirelson.zh.md)按 2026 年 12 月 29 日的 PDF 编排，涵盖 2 条编号定义、58 条编号结果和 2 条备注。表中逐条标明了 14 条结果在假设、适用范围或个别结论上的差异。例如，[定理 6.1](docs/correspondence-tsirelson.zh.md#sec-6) 假设阈值目标的下确界相等，对应的 Lean 证明从逼近假设出发。部分声明沿用旧编号，如 [`theorem_5_1_v2`](SynchronousBinary/Tsirelson/SplitAssembly.lean#L17) 对应本稿定理 4.5。

## 核验选项与随包记录

### 一键核验与 GitHub Actions

[`reproduce.sh`](reproduce.sh) 提供以下四种模式。它们共用固定的 Lean 工具链和 mathlib 版本。在已经准备好 mathlib 缓存的环境中，可设置 `SKIP_CACHE=1`。

| 命令 | 核验范围 |
| --- | --- |
| `bash reproduce.sh quick` | 默认模式。打印定义，检查定理 1.1 的四输入、五输入特例和定理 1.2 的类型，自动检查两条主定理的公理白名单。 |
| `bash reproduce.sh core` | 独立比对 30 个核心目标的陈述和公理，并在既有依赖之上重放证明模块。 |
| `bash reproduce.sh audit` | 检查类型清单、导入关系、公理和五项补充结果的关键依赖。 |
| `bash reproduce.sh all` | 完成审计、核心和扩展目标比对及论文层的内核重放。独立导出检查另见下表。 |

每次推送都会触发[源码完整性检查](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/integrity.yml)，核对文件摘要、工具链和 mathlib 版本、主定理陈述及核验配置。此检查不编译 Lean。要重新构建证明，可在 [Lean verification](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/lean.yml) 中选择 **Run workflow** 和对应模式。读者也可在本地运行上表中的命令。完整性检查与重新运行 Lean 的结果分别显示。

### 底层核验脚本

在项目根目录运行 `bash verification/tsirelson/check.sh`，按下表选择参数。[核验脚本](verification/tsirelson/check.sh)使用 Bash，清单检查还需要 Python 3。**Windows 用户请在 WSL 中运行核验脚本。** 原生 Windows Python 对路径排序时忽略大小写，即使文件齐全，[导入清单检查](verification/tsirelson/validate.py#L87-L89)也可能报 `Incomplete imports`。

在 Linux 上运行独立 Comparator 进程时，请将 [Landrun](https://github.com/Zouuup/landrun/releases/tag/v0.2.0) 加入 `PATH`，或用 `COMPARATOR_LANDRUN` 指定路径。

| 参数 | 检查范围 |
| --- | --- |
| `--audit-only` | 构建核心与扩展接口，检查导入关系、公开类型和含私有声明在内的公理依赖，并[追踪五项补充结果的关键依赖](verification/tsirelson/V3Audit.lean)。 |
| `--replay` | 完成审计，比对核心与扩展目标，在既有工程和 mathlib 之上重放论文层证明。 |
| `--core` | 启动独立 Comparator 进程，检查[全部 30 个核心目标](verification/tsirelson/core.json)，包括定理 1.1 和 1.2。 |
| `--v3` | 启动独立 Comparator 进程，只检查[五项补充结果](verification/tsirelson/v3.json)，即[定理 5.1](SynchronousBinary/Tsirelson/FiveThreshold.lean#L29)、[推论 7.2](SynchronousBinary/Tsirelson/SevenApplications.lean#L15)、[命题 7.5](SynchronousBinary/Tsirelson/AffineRecovery.lean#L97)、[推论 7.6](SynchronousBinary/Tsirelson/SevenApplications.lean#L21) 和 [7.7](SynchronousBinary/Tsirelson/SevenApplications.lean#L33)。 |
| 无参数 | 完成审计，再依次用独立 Comparator 进程检查核心和[扩展配置](verification/tsirelson/comparator.json)。 |

[v3 核验记录](verification/tsirelson/result.json)显示，公理审计覆盖 18,708 条声明。[完整模块重放](verification/tsirelson/replay.log)先比对 30 个核心目标和 6,660 个扩展目标（113 个显式接口及 6,547 个公开定理），再重放 1,031 个模块中的 18,915 条声明。

[独立进程日志](verification/tsirelson/v3.log)记录了**五项**补充结果的检查过程。lean4export 导出证明及其传递依赖后，Lean 内核从空环境开始重放并接受了这些证明。配置关闭了 Nanoda。这些记录对应 [v3 手稿源码包](verification/tsirelson/manuscript.json)。查找本次随附 PDF 的页码请使用对照表。

## 固定版本与项目目录

- [工具链](lean-toolchain)指定 Lean 4.33.1，[mathlib](lake-manifest.json) 固定在 `0df444a360eaa60ab8c11dca51a86af692955474`。
- [Comparator](tools/comparator) 固定在 `3927ad383f208ae977c340a91c48ac9b497d2097`，[lean4export](tools/lean4export) 固定在 `15f6055e299ad5b89345e533cc2192f4cc00f659`。两项工具的源码均随包提供，详见[本地调整说明](tools/PROVENANCE.md)。

| 路径 | 内容 |
| --- | --- |
| [`docs/`](docs) | 论文和中英文对照表 |
| [`SynchronousBinary/`](SynchronousBinary) | 基础证明，包括六输入分离 |
| [`SynchronousBinary/Tsirelson/`](SynchronousBinary/Tsirelson) | 论文层的 1,027 个模块，见[统一导入文件](SynchronousBinary/Tsirelson.lean) |
| [`verification/tsirelson/`](verification/tsirelson) | [逐项核验索引](verification/tsirelson/INDEX.md)、检查程序、配置及日志 |
| [`MANIFEST.sha256`](MANIFEST.sha256) | 本发行包的文件校验值，含 PDF 与两份对照表 |

## 历史版本

早期工作先证明四输入时可逼近、八输入时严格分离，再将分离所需的输入数降至六。本稿证明了四输入时可精确实现和五输入时严格分离，给出了二元同步情形的完整分类。

- [`legacy-four-six-eight`](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/legacy-four-six-eight) 保留[早期两篇论文及四输入修订稿](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/legacy-four-six-eight/docs)、对应的 Lean 证明、ShuffleWord 反例和当时的核验记录。
- [`unified-2026-12-22`](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified-2026-12-22/unified) 保留 2026 年 12 月 22 日的[统一版 Lean 工程](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified-2026-12-22/unified/Lean)与[核验记录](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified-2026-12-22/unified/Verification)。

## 许可证

本项目的原创代码及配套说明文档采用 [MIT 许可证](LICENSE)。该许可不涵盖论文 PDF。移植的证明和随附工具保留各自的授权条件，详见[移植记录](verification/reference-port.json)和[第三方说明](THIRD_PARTY_NOTICES.md)。
