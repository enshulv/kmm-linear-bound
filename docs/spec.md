# 规格

现在的规则。为什么这样定，见 [决策记录](../.agents/notes/README.md)。

## 范围

- 形式化对象是原稿 `原稿/线性体积上界.md`。原稿的定理 1.1 自述证明未完成，不在范围内。
- 分三层：解析层（原稿第 3 至 7 节）、数值层（第 8、9 节的纯数值不等式）不使用公理；第 2 节与拓扑几何层引用的文献定理、作者未形式化的几何论证，写成主定理的前提结构，不用全局 `axiom`。各层的划分见 [证明分析/证明结构.md](证明分析/证明结构.md)。

## 论证路径

- 本项目只检查不完善：发现的问题如实陈列，不替作者补论证、不提修法；另解没有验证者明确允许不进主线。
- 照原稿的论证路径形式化：原稿每个数学断言写成一条 Lean 陈述，按原稿顺序推出结论；原稿给了做法的单步照那个做法证。更简的证法记进 [证明分析/另解记录.md](证明分析/另解记录.md)，不替换主线，Lean 另解放 `LinearVolumeBound/Alt/`。
- 原作者的准则：忠实翻译原过程，要修改也在原过程的基础上。原稿照字面写不出时，在原稿过程上做最小修补并登记；换做法仍算偏离，要验证者拍板。
- 只有原稿太模糊、照着写不出证明时才推断证法；每处推断在注释标明，并登记进 [证明分析/推断登记.md](证明分析/推断登记.md)，由编排的 AI 代理判定归层：检验发现进外部验证报告正文，常规补全进附录（见 [推断登记分两层](../.agents/notes/implemented/方法/推断登记分两层.md)）。

## 阶段与审查

- 阶段划分与四个关键节点见 [从 Λ 往外长分六个阶段](../.agents/notes/implemented/方法/从Λ往外长分六个阶段.md)。关键节点做独立审查；节点之间每轮实现完成后做一轮对抗审查。
- 每阶段完成要满足：`pwsh scripts/check.ps1` 通过（编译、审计自测、审计）；每个新定义有上下两个方向的绝对数值界（锚点）；每个带前提的主定理有见证引理；陈述里用到 Lean 约定值（`log 0 = 0`、负数取 `log |x|`、除以 0 得 0、自然数减法截断、被积函数不可积时积分取 0）的地方注释说明为什么不影响结论。
- 导数一律写成带前提的 `HasDerivAt`，不写无前提的 `deriv` 等式。
- 对抗审查与独立审查必审论证路径一致性；交给审查方的范围说明不得把偏离原稿路径列为不准重报的已知限制。
- 论证路径回归门：`scripts/PathAudit.lean` 的 `pathClaims` 表每行断言「根 `root` 的依赖闭包里含原稿指定的步骤 `step`」，`pwsh scripts/check.ps1` 的最后一步检查它。根必须是 `main_theorem` 或能从它沿断言走到（不在主链上的根列白名单），由门的结构自检强制。对抗审查确认某一步照原稿走之后，把这条加进表里，防止以后无声退回。门只管表里列出的步骤：阶段 5 的步骤钉得细，第 2、4、4′、8、9 节只钉到命题、引理一级，见 [论证路径回归门](../.agents/notes/implemented/方法/论证路径回归门.md)。
- 先写陈述、证明留 `sorry`，编排的 AI 代理对照原稿核过陈述，再填证明。

## 前提（不用全局 `axiom`）

- 证不了的东西写成 `structure` 的字段，主定理以这些结构为前提（「若这些成立，则 ……」）。项目里不写全局 `axiom`，审计脚本照旧拦。
- 文献定理放文献结构（`Sec2Literature`、`Sec3Literature`、`GeomLiterature`，打包为 `LiteraturePremises`）。每个字段对应文献里的一个具体定理，按原文连同前提陈述，注释写出处（作者、年份、期刊、定理编号）。`GeomLiterature` 现有 11 个字段（`std` 加 10 条文献定理），第二批新增 Jørgensen 不等式 `jorgensen_ineq`（照原式）；`margulis_log_three` 对一般子群陈述，Futer–Purcell–Schleimer 定理 1.5(3) 对核整体适用与否待查，见 [证明分析/推断登记.md](证明分析/推断登记.md)〈三〉。原稿的情形是否满足文献前提，留作 Lean 里要证的义务。
- 前提分六类结构，主定理 `main_theorem` 与 `main_short` 的前提逐字相同：`LiteraturePremises`（文献）、`AuthorArgumentsUnverified`（作者论证未转写）、`Sec2Standard`（第 2 节标准事实）、`AuthorAssertions`（作者断言）、`ConstructionFacts`（构造）、`TheoremPremises`（定理前提）。结构定义都在 `KnotPremises.lean`。
- 标准事实：教科书里的一般结果，按一般形式陈述，注释写「标准事实」与出处。第 8、9 节的是 `GeomStandard`（球冠面积、Gauss–Bonnet、球面三角、三角剖分的面数，以及钻孔与尖点的计数等，放在 `GeomLiterature` 的字段 `std` 里）；第 2 节纽结理论的是 `Sec2Standard`（含 `link_b2 : b2 = nB`）。`GeomStandard` 里少数几条是一般结果对本文数据的直接实例（`cusps_zero`、`cusps_drill`、`drilled_simple`、`reduced_basis`，以及引理 8.1 群论里的 `pair_noncomm`、`commute_fix`、`fix_stab_commute`；后三条只按作者套用的元素陈述，一般形式是教科书事实，对外报告称「标准事实在本文用到的实例」，不称一般形式）。`GeomStandard` 现有 31 个字段，第二批新增 11 个：`hur_span`、`infVol_of_index`、`core_euler`、`core_b0`、`core_b3`、`boundary_span`、`pair_noncomm`、`commute_fix`、`fix_stab_commute`、`model_placement`、`deep_vol`。`model_placement` 只取证明链用到的 $\le$ 方向。作者在原稿里写了的推导写成定理，由标准事实照作者的步骤推出（例如由 `cusps_zero`、`cusps_drill` 归纳得 `GeomStandard.cusps_succ`）。作者算出的具体式子不准进标准事实。`irreducible_orientable` 以 $P$ 双曲为条件（`D.hypM D.drillCount → D.irredOrient`），不把本文结论当前提。
- 定理前提：`TheoremPremises`，即定理 1.2 的假设本身（`knot_hyperbolic`：$K$ 是双曲纽结）。
- 构造：`ConstructionFacts`，作者对钻孔、网、剖分、骨架的构造按定义满足的性质（`link_components`、`drilled_length`、`final_systole`、`net_separated`、`support_balls`、`link_is_sphere` 等，另含建模用的 `card_cusp`、`spine_complexity`），共 15 个字段，第二批新增 `pair_conj`（两提升轴的螺旋元共轭，$Y=\gamma X\gamma^{-1}$）与 `top_count`（原为 `GeomAuthor` 字段，每个尖点商截面含 $3n$ 个顶层网点）。构造的存在由 `KnotData` 的数据预设。
- 作者断言：`AuthorAssertions`，作者写了结论、没写理由、又不是教科书结果的句子，共 4 个字段：`racah_pow_two`、`cap_overlap_antitone`（定理 `AuthorAssertions.stateSum_bound` 以前者为前提），以及第二批新增的 `horoball_overlap`（原稿第 704 行括号「否则两扩张极限球相交处两不交换抛物元位移均小于 $\log3$」整段）与 `jorgensen_pair`（同行括号里的极限球计算与规范化）。`jorgensen_pair` 与文献字段 `jorgensen_ineq` 合起来逻辑等价于 `cuspEmbeds 1`；机器检验到的只有迹恒等式 `jorgComm_trace` 与由它推出矛盾的一步，对外报告不写成「Jørgensen 论证已检验」。`horoball_overlap` 之后只剩数值换算被检验（`margulis_embedding`）。两条都以 $P$ 双曲为条件。
- 几何骨架模型（第二批，`KnotData` 的数据与定义）：群 `Γ i`（$\pi_1(M_i)$）是真正的群，在度量空间 `HPt` 上等距作用（`IsIsometricSMul`）、在理想边界 `Bdry` 上作用；有理同调 `H1 i` 是 $\mathbb Q$-向量空间，`hur i` 是 $\pi_1$ 到它的群同态，$b_1$ 定义为 `H1 i` 的维数，核是 `(hur i).ker`；提升轴对 `LiftPair i` 带两条螺旋元 `pairG₁`、`pairG₂`（$X=g_1^n$、$Y=g_2^n$）与公垂中点 `midPt`，位移 `dispFwd`、`dispBwd` 是定义，不是数据。上半空间是独立的坐标模型（`UpperHalfSpace.lean`，距离由 $\cosh d$ 的公式定义），不等同 `HPt`：尖点计算（覆盖带、空球高度、深尖点体积）在坐标里做，两个模型的对应是原稿默认的。按 $i$ 编号的几何给定一律以 `D.hypM i`（$M_i$ 双曲）为条件，共十条（`GeomStandard` 六条、`GeomLiterature` 的 `margulis_log_three`、`margulis_0292`、`AuthorAssertions` 两条），$M_i$ 双曲是本文推出的结论（`s4c_hypM_le`）。引理 8.1 群论与尖点坐标的作者论证写成定理（`Lemma81Group.lean`、`CuspGeometry.lean`、`UpperHalfSpace.lean`），从上述给定推出。
- 作者写了论证、本项目尚未转写：`GeomAuthor`（第 8、9 节，17 个字段，每个字段的注释写原稿行号与原文），打包为 `AuthorArgumentsUnverified`。第二批把原来 27 个字段里的 10 个移走：`b1_ge_cusps`、`lift_noncommuting`、`kernel_infinite_volume`、`displacement_rewrite`、`jorgensen_embedding`、`margulis_embedding`、`band_covered`、`deep_cusp_vol` 改成定理，`model_placement` 进 `GeomStandard`，`top_count` 进 `ConstructionFacts`。剩下的 17 个由第三批转写能转的；判定做不到的三个（`drill_volume_increment`、`lens_isosceles`、`collapse_is_spine`）保留为作者字段，理由见 [决策/阶段与审查.md](决策/阶段与审查.md)。与文献分开放、分开列清单。不需要双曲几何就能证的作者推导要证，不进前提。第 2 节的作者字段 `Sec2Author` 已不存在，其字段分去 `Sec2Standard` 与 `AuthorAssertions`。
- 文献定理的 `dky` 拆为三条文献字段 `tv_thm11`、`tv_thm29`、`tv3_pow`（`Sec2Literature`）加标准事实 `link_b2`；原稿「约去公因子」那一步是定理 `Sec2Literature.dky`。
- 每组前提要有见证：给出一组具体数据满足全部字段（`PremisesToy.lean`，群与度量在 `ToyGroup.lean`），证明前提彼此不矛盾。两个见证 `toyData`（钻孔 0 次）、`toyData₂`（钻孔 2 次）的群取 $\mathrm{SL}(2,\mathbb Z)\times\mathbb Z^3$，度量是离散的（不同点距离 $\log3$），作用是左乘，边界作用是共轭。涉及轴对与钻孔序号的字段在 `toyData` 里空成立；`toyData₂` 里 `pair_noncomm`、`model_placement` 非空成立，`commute_fix`、`fix_stab_commute`、`horoball_overlap`、`jorgensen_pair`、`jorgensen_ineq` 的前件为假。见证只说明形式上相容，不说明字段忠于文献。与数据无关的纯数学事实（现为 `SphereCapArea`、`LensFacts`）可以作为见证的条件；见证的条件不等于主定理的前提（暂定，见 [决策/阶段与审查.md](决策/阶段与审查.md)〈与纽结数据无关的标准事实〉）。
- 理想剖分的组合约束（`tetFace_edges`、`face_two`）是 `KnotData` 的字段，不在前提结构里；对外报告单列。
- 前提写法下 `#print axioms` 只列 Lean 的标准公理，列不出这些假设。对外报告逐字段列出各前提结构，并说明这一点。

## 不变量

- 原稿保持作者交付时的原样。勘误、疑问、注释写进 `docs/`。
- Lean 与 Mathlib 的版本只由 `lean-toolchain` 和 `lakefile.toml` 决定；改版本要同时改这两处，并重跑 `lake exe cache get`。
