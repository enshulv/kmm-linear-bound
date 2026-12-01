# 规格

现在的规则。为什么这样定，见 [决策记录](../.agents/notes/README.md)。

## 范围

- 形式化对象是原稿 `原稿/线性体积上界.md`。原稿的定理 1.1 自述证明未完成，不在范围内。
- 分三层：解析层（原稿第 3 至 7 节）、数值层（第 8、9 节的纯数值不等式）不使用公理；第 2 节与拓扑几何层引用的文献定理、作者未形式化的几何论证，写成主定理的前提结构，不用全局 `axiom`。各层的划分见 [证明分析/证明结构.md](证明分析/证明结构.md)。

## 论证路径

- 本项目只检查不完善：发现的问题如实陈列，不替作者补论证、不提修法；另解没有验证者明确允许不进主线。
- 照原稿的论证路径形式化：原稿每个数学断言写成一条 Lean 陈述，按原稿顺序推出结论；原稿给了做法的单步照那个做法证。更简的证法记进 [证明分析/另解记录.md](证明分析/另解记录.md)，不替换主线，Lean 另解放 `LinearVolumeBound/Alt/`。
- 原作者的准则：忠实翻译原过程，要修改也在原过程的基础上。原稿照字面写不出时，在原稿过程上做最小修补并登记；换做法仍算偏离，要验证者拍板。
- 只有原稿太模糊、照着写不出证明时才推断证法；每处推断在注释标明，并登记进 [证明分析/推断登记.md](证明分析/推断登记.md)，作为检验发现进外部验证报告。

## 阶段与审查

- 阶段划分与四个关键节点见 [从 Λ 往外长分六个阶段](../.agents/notes/implemented/方法/从Λ往外长分六个阶段.md)。关键节点做独立审查；节点之间每轮实现完成后做一轮对抗审查。
- 每阶段完成要满足：`pwsh scripts/check.ps1` 通过（编译、审计自测、审计）；每个新定义有上下两个方向的绝对数值界（锚点）；每个带前提的主定理有见证引理；陈述里用到 Lean 约定值（`log 0 = 0`、负数取 `log |x|`、除以 0 得 0、自然数减法截断、被积函数不可积时积分取 0）的地方注释说明为什么不影响结论。
- 导数一律写成带前提的 `HasDerivAt`，不写无前提的 `deriv` 等式。
- 对抗审查与独立审查必审论证路径一致性；交给审查方的范围说明不得把偏离原稿路径列为不准重报的已知限制。
- 论证路径回归门：`scripts/PathAudit.lean` 的 `pathClaims` 表每行断言「根 `root` 的依赖闭包里含原稿指定的步骤 `step`」，`pwsh scripts/check.ps1` 的最后一步检查它。根必须是 `main_theorem` 或能从它沿断言走到（不在主链上的根列白名单），由门的结构自检强制。对抗审查确认某一步照原稿走之后，把这条加进表里，防止以后无声退回。门只管表里列出的步骤：阶段 5 的步骤钉得细，第 2、4、4′、8、9 节只钉到命题、引理一级，见 [论证路径回归门](../.agents/notes/implemented/方法/论证路径回归门.md)。
- 先写陈述、证明留 `sorry`，编排的 AI 代理对照原稿核过陈述，再填证明。

## 前提（不用全局 `axiom`）

- 证不了的东西写成 `structure` 的字段，主定理以这些结构为前提（「若这些成立，则 ……」）。项目里不写全局 `axiom`，审计脚本照旧拦。
- 文献定理放文献结构（`Sec2Literature`、`Sec3Literature`、`GeomLiterature`，打包为 `LiteraturePremises`）。每个字段对应文献里的一个具体定理，按原文连同前提陈述，注释写出处（作者、年份、期刊、定理编号）。原稿的情形是否满足文献前提，留作 Lean 里要证的义务。
- 前提分六类结构，主定理 `main_theorem` 与 `main_short` 的前提逐字相同：`LiteraturePremises`（文献）、`AuthorArgumentsUnverified`（作者论证未转写）、`Sec2Standard`（第 2 节标准事实）、`AuthorAssertions`（作者断言）、`ConstructionFacts`（构造）、`TheoremPremises`（定理前提）。结构定义都在 `KnotPremises.lean`。
- 标准事实：教科书里的一般结果，按一般形式陈述，注释写「标准事实」与出处。第 8、9 节的是 `GeomStandard`（球冠面积、Gauss–Bonnet、球面三角、三角剖分的面数，以及钻孔与尖点的计数等，放在 `GeomLiterature` 的字段 `std` 里）；第 2 节纽结理论的是 `Sec2Standard`（含 `link_b2 : b2 = nB`）。`GeomStandard` 里少数几条是一般结果对本文数据的直接实例（`cusps_zero`、`cusps_drill`、`drilled_simple`、`reduced_basis` 等）。作者在原稿里写了的推导写成定理，由标准事实照作者的步骤推出（例如由 `cusps_zero`、`cusps_drill` 归纳得 `GeomStandard.cusps_succ`）。作者算出的具体式子不准进标准事实。`irreducible_orientable` 以 $P$ 双曲为条件（`D.hypM D.drillCount → D.irredOrient`），不把本文结论当前提。
- 定理前提：`TheoremPremises`，即定理 1.2 的假设本身（`knot_hyperbolic`：$K$ 是双曲纽结）。
- 构造：`ConstructionFacts`，作者对钻孔、网、剖分、骨架的构造按定义满足的性质（`link_components`、`drilled_length`、`final_systole`、`net_separated`、`support_balls`、`link_is_sphere` 等，另含建模用的 `card_cusp`、`spine_complexity`）。构造的存在由 `KnotData` 的数据预设。
- 作者断言：`AuthorAssertions`，作者写了结论、没写理由、又不是教科书结果的句子（字段 `racah_pow_two`、`cap_overlap_antitone`；定理 `AuthorAssertions.stateSum_bound` 以它为前提）。
- 作者写了论证、本项目尚未转写：`GeomAuthor`（第 8、9 节，27 个字段，每个字段的注释写原稿行号与原文），打包为 `AuthorArgumentsUnverified`。与文献分开放、分开列清单。不需要双曲几何就能证的作者推导要证，不进前提。第 2 节的作者字段 `Sec2Author` 已不存在，其字段分去 `Sec2Standard` 与 `AuthorAssertions`。
- 文献定理的 `dky` 拆为三条文献字段 `tv_thm11`、`tv_thm29`、`tv3_pow`（`Sec2Literature`）加标准事实 `link_b2`；原稿「约去公因子」那一步是定理 `Sec2Literature.dky`。
- 每组前提要有见证：给出一组具体数据满足全部字段（`PremisesToy.lean`），证明前提彼此不矛盾。见证只说明形式上相容，不说明字段忠于文献。与数据无关的纯数学事实（现为 `SphereCapArea`、`LensFacts`）可以作为见证的条件；见证的条件不等于主定理的前提（暂定，见 [决策/阶段与审查.md](决策/阶段与审查.md)〈与纽结数据无关的标准事实〉）。
- 理想剖分的组合约束（`tetFace_edges`、`face_two`）是 `KnotData` 的字段，不在前提结构里；对外报告单列。
- 前提写法下 `#print axioms` 只列 Lean 的标准公理，列不出这些假设。对外报告逐字段列出各前提结构，并说明这一点。

## 不变量

- 原稿保持作者交付时的原样。勘误、疑问、注释写进 `docs/`。
- Lean 与 Mathlib 的版本只由 `lean-toolchain` 和 `lakefile.toml` 决定；改版本要同时改这两处，并重跑 `lake exe cache get`。
