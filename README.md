# KMM 体积猜想之线性上界：Lean 4 形式化验证

本仓库用 [Lean 4](https://lean-lang.org/) 与 [Mathlib](https://github.com/leanprover-community/mathlib4) 形式化验证原稿《KMM 体积猜想之线性上界》的定理 1.2：对双曲纽结 $`K`$，$`L(K)\lt 25000\,V_K`$，以及短版 $`L(K)\lt 34800\,V_K`$。$`L(K)`$ 与 $`V_K`$ 的定义见原稿第 34 行（第 1 节）。

- 作者发表的文章：<https://zhuanlan.zhihu.com/p/2108384038931256669>
- 原稿：[`原稿/线性体积上界.md`](原稿/线性体积上界.md)，保持作者交付时的原样。GitHub 的公式渲染有限制，原稿有些公式在这里显示不全，完整排版请看上面作者发表的文章。
- 外部验证报告：[`docs/报告/外部验证报告.md`](docs/报告/外部验证报告.md)。验证了什么、没验证什么、发现了哪些问题，以报告为准。
- 给非本领域读者的说明：[`docs/证明分析/通俗讲解.md`](docs/证明分析/通俗讲解.md)。

本仓库是独立的外部验证，不是作者文章的一部分。Lean 代码、代码审查与报告初稿由 AI 协助完成。

## 验证了什么

主定理 `main_theorem`（`LinearVolumeBound/MainTheorem.lean`）在 Lean 里证明：**若**一组明确列出的前提成立，**则**定理 1.2 的结论成立。

- 原稿第 3 至 7 节的解析估计与第 8、9 节的纯数值不等式，在 Lean 里照原稿的步骤证明。
- 纽结、有色 Jones 多项式与双曲流形在 Lean 里没有现成的理论。原稿引用的文献定理、教科书事实，以及作者写了结论但本项目没有转写的论证，写成主定理的前提结构（`KnotPremises.lean`），逐字段列在报告里。
- `#print axioms main_theorem` 只列出 Lean 的三条标准公理。前提不会出现在这份清单里，要看报告的前提表。
- `PremisesToy.lean` 给出一组具体数据满足全部前提，说明前提彼此不矛盾。

## 自己复核

需要 [elan](https://github.com/leanprover/elan)（Lean 的版本管理器）与 PowerShell 7（`pwsh`）。

```sh
lake exe cache get        # 下载 Mathlib 的预编译缓存
pwsh scripts/check.ps1    # 编译、审计、论证路径检查，全部通过时最后一行是「全部通过」
```

不先跑 `lake exe cache get` 就编译，会从源码编译整个 Mathlib，要几个小时。

`scripts/check.ps1` 做四件事：编译整个库；用作弊样本确认审计脚本能抓到 `sorry`、多余公理、`native_decide`；审计本项目；检查原稿指定的论证步骤仍在主定理的依赖闭包里。

## 目录

| 位置 | 内容 |
|---|---|
| `原稿/` | 作者交付的原稿，著作权归作者，不在本仓库的 MIT 许可内 |
| `LinearVolumeBound/` | 形式化本体，`MainTheorem.lean` 是主定理 |
| `scripts/` | 完整检查与审计工具 |
| `docs/` | 规格、证明分析、外部验证报告，入口 [`docs/README.md`](docs/README.md) |
| `.agents/notes/` | 形式化过程中的决策记录 |

## 许可

`原稿/` 以外的内容（Lean 代码、脚本、文档）以 [MIT 许可](LICENSE) 发布。`原稿/` 目录下的原稿著作权归作者所有，不在本许可范围内；转载或改编原稿请联系作者。
