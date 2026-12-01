# AGENTS.md

本仓库用 Lean 4 形式化验证原稿《KMM 体积猜想之线性上界》（`原稿/线性体积上界.md`）的定理 1.2。改动之前先读 [docs/证明分析/证明结构.md](docs/证明分析/证明结构.md)（原稿的论证链与三层划分）与 [docs/spec.md](docs/spec.md)（现行规则）；文档怎么放见 [docs/AGENTS.md](docs/AGENTS.md)。

## 方法

- **只检查，不完善。** 发现的问题如实陈列，不替作者补论证、不提修法；想到的其他证法记进 [另解记录](docs/证明分析/另解记录.md)，不进主线（[决策](.agents/notes/implemented/方法/只检查不完善.md)）。
- **照原稿的论证路径形式化。** 原稿每个数学断言写成一条 Lean 陈述，按原稿顺序推出结论；原稿给了做法的单步照那个做法证。照字面写不出时，在原稿过程上做最小修补并登记（[决策](.agents/notes/implemented/方法/照原稿的论证路径形式化.md)）。
- **推断要登记。** 原稿太模糊、照着写不出时才推断证法；每处推断在注释标明，并登记进 [推断登记](docs/证明分析/推断登记.md)。
- **原稿只读。** `原稿/` 保持作者交付时的原样，勘误、疑问、注释写进 `docs/`。

## 前提

- 证不了的东西写成 `structure` 的字段，主定理以这些结构为前提；不写全局 `axiom`，审计脚本照旧拦。前提的分类与现有字段见 [docs/spec.md](docs/spec.md)〈前提〉。
- 文献定理照原文连同前提陈述，注释写出处（作者、年份、期刊、定理编号）。教科书事实按一般形式陈述；作者在原稿里写了的推导写成定理，不进前提。
- 每组前提要有见证（`PremisesToy.lean`），证明前提彼此不矛盾。
- 每个新定义配上下两个方向的绝对数值界（锚点）。导数一律写成带前提的 `HasDerivAt`。

## 命令

```powershell
lake exe cache get          # 拉 Mathlib 预编译缓存；不拉就 lake build 会从源码编译整个 Mathlib，要几个小时
lake build                  # 编译整个库
lake env lean <文件>.lean    # 单独检查一个文件
pwsh scripts/check.ps1      # 完整检查：编译、审计自测、审计本项目、论证路径检查
```

提交前 `pwsh scripts/check.ps1` 必须通过。审计拦 `sorry`、标准公理以外的公理、`native_decide` 等；论证路径检查确认原稿指定的步骤仍在主定理的依赖闭包里（`scripts/PathAudit.lean`）。

## 代码约定

- Lean 与 Mathlib 的版本由 `lean-toolchain` 和 `lakefile.toml` 锁定（当前 `v4.36.0`），两处一起改；升级算一次单独的决策（[决策](.agents/notes/implemented/环境/锁定Mathlib稳定标签.md)）。
- `LinearVolumeBound/` 下的新文件开头写 `module`、`public import …`、`@[expose] public section`（[决策](.agents/notes/implemented/代码/新文件用模块系统.md)）。
- `LinearVolumeBound.lean` 汇总导入各模块；`LinearVolumeBound/Alt/` 放偏离原稿的旧证法，作交叉验证，不在主链上。
- 陈述里用到 Lean 约定值（`log 0 = 0`、除以 0 得 0、自然数减法截断等）的地方，注释说明为什么不影响结论。

## 布局

```
原稿/                 作者交付的原稿，只读
LinearVolumeBound/    形式化本体；MainTheorem.lean 是主定理
scripts/              完整检查、审计工具（Audit/）、论证路径检查（PathAudit.lean）
docs/                 规格、证明分析、外部验证报告（docs/README.md）
.agents/notes/        决策记录（.agents/notes/README.md）
```

## 决策记录

做了代码与文档讲不清理由的取舍，在同一次改动里写一份决策记录，规矩见 [.agents/notes/README.md](.agents/notes/README.md)。决策本身不改写：要改就新写一份去取代旧的。
