# 核验说明

[English](verification.md) · [项目说明](../README.zh.md)

## 环境和首次构建

安装 elan 与 Python 3，在仓库根目录运行：

```sh
lake exe cache get
lake build
```

Lean 版本由 `lean-toolchain` 固定为 4.33.1，mathlib 及传递依赖由
`lake-manifest.json` 锁定。复现时保持这些版本不变。
缓存下载命令提供 mathlib 编译产物，不包含本项目的 1,878 个证明模块。
完整首次编译需要较多时间、内存和磁盘空间；后续构建会复用输入匹配的缓存。

## 主定理最短核验入口

```sh
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

检查程序打印相关表、同步条件、矩阵逼近、有限维张量积相关和交换算子相关的
定义，核对完整四投影与四／八问主定理，并递归审计其公理依赖。
仅允许 `propext`、`Classical.choice`、`Quot.sound`。

## 全库审计与 Comparator

```sh
sh tools/check.sh
python3 tools/comparator_controls.py
```

第一条命令依次构建证明库、执行 `verification/Audit.lean` 的全库声明审计、
构建固定版本的 Comparator／lean4export，并运行三组检查：

| 配置 | 独立检查接口 | 目标数 |
| --- | --- | ---: |
| [comparator.json](../verification/comparator.json) | `Challenge` / `Solution` | 263 |
| [four-chain-comparator.json](../verification/four-chain-comparator.json) | `FourChainChallenge` / `FourChainSolution` | 36 |
| [four-comparator.json](../verification/four-comparator.json) | `FourChallenge` / `FourSolution` | 1 |
| 合计 | | 300 |

完整认证不要使用 `--supporting-only`，该选项会跳过独立四投影主定理。
完整运行成功退出，并分别出现三次 `Your solution is okay!` 和 `Lean default kernel accepts the solution`。
需要保存日志时可运行
`sh tools/check.sh > verification/check.local.log 2>&1`，此写法保留失败退出码。

Challenge 文件中的 `sorry` 是待比较陈述的占位，不是证明。
Solution 的依赖图不允许 `sorryAx` 或其他未获准公理。
控制实验要求正确证明被接受、改变陈述被拒绝、未完成证明被拒绝；生成文件
写入忽略的 `verification/controls/` 目录。

## 核验范围

Comparator 比较独立加载的形式陈述，核查依赖，并通过 Lean 默认内核重放导出
证明。它不读取论文，也不自动证明形式定义与论文含义相符；这一层需要审阅
[覆盖索引](coverage.md)、定义和 Challenge 陈述。全库公理审计覆盖的声明范围
大于 300 个选定检查接口。

本项目使用上游 `fake-landrun.sh` 开发运行器，**没有 Landrun 沙箱隔离**；三组
配置均**未启用 Nanoda**。执行的是 Lean 默认内核重放，不能据此声称使用了第二个
独立内核或沙箱核验。[工具来源说明](../tools/PROVENANCE.md) 记录了版本与本地调整。

## 本次发布验证与文件完整性

正式证明、Challenge／Solution、工具源码和依赖锁定文件从工作版本原样复制。
在新发布目录中，临时复制了输入匹配的项目及工具编译产物，并复用已有的固定
依赖缓存，再运行审计与 Comparator。此次验证是**迁移后的缓存构建及新一轮
核验**，不是清空缓存后重新编译每个模块。发布包不包含这些缓存。

[result.json](../verification/result.json) 记录实际结果；对应日志为
[check.log](../verification/check.log)、[main.log](../verification/main.log) 和
[controls.log](../verification/controls.log)。历史进度报告已从发布目录移除。日志中的本地绝对路径替换为可移植占位符，证明输出和通过信息保留原样。

```sh
shasum -a 256 -c SHA256SUMS
```

该命令检查除校验清单本身之外的所有发布文件。
[source-sha256.json](../verification/source-sha256.json) 另行保存 13 个原始论文文件
的校验值。原始文件集中的 `sections/matrix-limits.tex` 被覆盖清单收录，但原始
`main.tex` 没有引用它；发布版保持论文源码原样。
