# Lean 统一工程核验记录

核验日期为 2026-12-22。请先看 verification.txt，再看 final/verify.log 的末尾。

## 结论

- Solution 中四个主定理的公理依赖均只有 propext、Classical.choice 和 Quot.sound。
- 审计覆盖 2,176 个库模块中的 45,955 个声明。leanchecker --fresh --verbose Solution 从空环境重放整个导入图，退出码为 0。
- Challenge 独立于正向证明，按设计只在四个预留证明处失败。

## 文件索引

| 路径 | 内容 |
| --- | --- |
| verification.txt | 环境与核验结果摘要 |
| final/ | 整库与默认构建、导入测试、统一核验原始日志及退出码。verify.log 中构建和独立核验各打印了一次四个主定理的公理依赖 |
| challenge/ | 题面预期失败的 Lean 和 Lake 输出 |
| models/ | 20 个关键声明的迁移前后表达式指纹、实例路径差异和内核定义等价性检查 |
| archive/ | 原源码包解压后的正向与负向测试输出 |
| inputs/ | 配套源码包摘要、2,182 项输入清单、配置和核验脚本的存档副本 |
| baseline/ | 原工程 2,327 个文件的 SHA-256 基线，不含 .git 和 .lake |
| history/ | 调试阶段原始日志。记号和根模块选择问题均已修正。library.exit 的 1 属于该阶段，最终结果见 final/ |
| SHA256SUMS | 本目录其余文件的 SHA-256 清单 |

原始日志保留了当时的本机路径、构建警告及调试输出。未收录临时诊断源码或空的中间文件。
本包整理自已经完成的核验，本次打包未重新运行完整内核重放。

## 复核

在 Verification 目录运行 sha256sum -c SHA256SUMS 可比对记录的完整性。
在配套 Lean 目录运行 sha256sum -c provenance/SHA256SUMS 可检查核验输入。
在已准备好依赖的 Lean 目录运行 python3 tools/verify.py 可重新核验。
