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
- 标准事实：教科书里的一般结果，按一般形式陈述，注释写「标准事实」与出处。第 8、9 节的是 `GeomStandard`（球冠面积、Gauss–Bonnet、球面三角、三角剖分的面数，以及钻孔与尖点的计数等，放在 `GeomLiterature` 的字段 `std` 里）；第 2 节纽结理论的是 `Sec2Standard`（含 `link_b2 : b2 = nB`）。`GeomStandard` 里少数几条是一般结果对本文数据的直接实例（`cusps_zero`、`cusps_drill`、`drilled_simple`、`reduced_basis`，以及引理 8.1 群论里的 `pair_noncomm`、`commute_fix`、`fix_stab_commute`；后三条只按作者套用的元素陈述，一般形式是教科书事实，对外报告称「标准事实在本文用到的实例」，不称一般形式）。`GeomStandard` 现有 47 个字段。第二批新增 11 个：`hur_span`、`infVol_of_index`、`core_euler`、`core_b0`、`core_b3`、`boundary_span`、`pair_noncomm`、`commute_fix`、`fix_stab_commute`、`model_placement`、`deep_vol`；`model_placement` 只取证明链用到的 $`\le`$ 方向。第三批新增 16 个：Poincaré 球坐标的 `ball_norm`、`ball_sphere`（`ball_dist` 由第二批的 `poincare_distance` 改名）；双曲元与轴的 `trans_disp`、`trans_disp_eq`、`axis_midpoint`、`centralizer_cyclic`、`stab_parabolic`；极限球几何的 `para_disp`、`horo_lip`、`other_top_height`；立体角与投影的 `core_polar`、`solid_angle_bound`、`solid_angle_le`、`solid_angle_integrable`、`proj_eq_iff`；`dihedral_sum`。`ball_dist`、`ball_norm`、`ball_sphere`、`para_disp` 只对证明链用到的点（网点的邻点提升、网点提升）陈述，是一般形式的本文实例；`other_top_height` 的注释写「标准事实加作者推理」，与 `TopSep` 近乎等价，见 [证明分析/推断登记.md](证明分析/推断登记.md)〈二（续）、第三批〉。作者在原稿里写了的推导写成定理，由标准事实照作者的步骤推出（例如由 `cusps_zero`、`cusps_drill` 归纳得 `GeomStandard.cusps_succ`）。作者算出的具体式子不准进标准事实。`irreducible_orientable` 以 $`P`$ 双曲为条件（`D.hypM D.drillCount → D.irredOrient`），不把本文结论当前提。
- 定理前提：`TheoremPremises`，即定理 1.2 的假设本身（`knot_hyperbolic`：$`K`$ 是双曲纽结）。
- 构造：`ConstructionFacts`，作者对钻孔、网、剖分、骨架的构造按定义满足的性质（`link_components`、`drilled_length`、`final_systole`、`net_separated`、`link_is_sphere` 等，另含建模用的 `card_cusp`、`spine_complexity`），共 43 个字段。第二批新增 `pair_conj`（两提升轴的螺旋元共轭，$`Y=\gamma X\gamma^{-1}`$）与 `top_count`（原为 `GeomAuthor` 字段，每个尖点商截面含 $`3n`$ 个顶层网点）。第三批新增 29 个，删去 `support_balls`（改为定理）：邻点 `nbr_in_cell`、`nbr_pos`、`nbr_mem`、`nbr_inj`、`nbr_pos_coord`；图卡与高度 `chart_isometry`、`horo_pos`、`chart_height`、`region_mem`、`region_decomp`、`compact_maximal`、`top_on_sphere`、`top_lattice_lift`、`nontop_height`、`para_conj`；核心与深部区域 `core_in_ball`、`deep_proj`、`core_measure`、`deep_measure`、`vol_measure`、`core_ae_disjoint`、`core_meas`、`deep_meas`、`deep_ae_disjoint`；非紧胞 `noncompact_cell`（含作者断言的一部分，见推断登记）；骨架 `forest_fin_card`、`forest_fin_finite_tets`、`ideal_tet_selected`、`forest_lift_acyclic`。构造的存在由 `KnotData` 的数据预设。
- 作者断言：`AuthorAssertions`，作者写了结论、没写理由、又不是教科书结果的句子，共 7 个字段：`racah_pow_two`、`cap_overlap_antitone`（定理 `AuthorAssertions.stateSum_bound` 以前者为前提），第三批新增的 `delaunay_center_not_deep`（第 714 行括号，紧胞的外接球心不在深部）、`dihedral_lt_pi`（第 766 行，含「非退化」的作者断言）、`collapse_kills`（第 768 行，真顶点数加含选边的四面体数不超过 $`M`$），以及第二批新增的 `horoball_overlap`（原稿第 704 行括号「否则两扩张极限球相交处两不交换抛物元位移均小于 $`\log3`$」整段）与 `jorgensen_pair`（同行括号里的极限球计算与规范化）。`jorgensen_pair` 与文献字段 `jorgensen_ineq` 合起来逻辑等价于 `cuspEmbeds 1`；机器检验到的只有迹恒等式 `jorgComm_trace` 与由它推出矛盾的一步，对外报告不写成「Jørgensen 论证已检验」。`horoball_overlap` 之后只剩数值换算被检验（`margulis_embedding`）。两条都以 $`P`$ 双曲为条件。
- 几何骨架模型（第二批，`KnotData` 的数据与定义）：群 `Γ i`（$`\pi_1(M_i)`$）是真正的群，在度量空间 `HPt` 上等距作用（`IsIsometricSMul`）、在理想边界 `Bdry` 上作用；有理同调 `H1 i` 是 $`\mathbb Q`$-向量空间，`hur i` 是 $`\pi_1`$ 到它的群同态，$`b_1`$ 定义为 `H1 i` 的维数，核是 `(hur i).ker`；提升轴对 `LiftPair i` 带两条螺旋元 `pairG₁`、`pairG₂`（$`X=g_1^n`$、$`Y=g_2^n`$）与公垂中点 `midPt`，位移 `dispFwd`、`dispBwd` 是定义，不是数据。上半空间是独立的坐标模型（`UpperHalfSpace.lean`，距离由 $`\cosh d`$ 的公式定义），不等同 `HPt`：尖点计算（覆盖带、空球高度、深尖点体积）在坐标里做，两个模型的对应是原稿默认的。按 $`i`$ 编号的几何给定一律以 `D.hypM i`（$`M_i`$ 双曲）为条件，第二批共十条（`GeomStandard` 六条、`GeomLiterature` 的 `margulis_log_three`、`margulis_0292`、`AuthorAssertions` 两条）；第三批新增的 `GeomStandard` 字段（含 `ball_dist`）与 `AuthorAssertions` 的 `delaunay_center_not_deep`、`dihedral_lt_pi` 对 $`P`$ 带同样的条件 `D.hypM D.drillCount`。$`M_i`$ 双曲是本文推出的结论（`s4c_hypM_le`）。引理 8.1 群论与尖点坐标的作者论证写成定理（`Lemma81Group.lean`、`CuspGeometry.lean`、`UpperHalfSpace.lean`），从上述给定推出。
- 第三批的数据与定义：每个尖点有一个全空间高度函数 `horoHeight`（Busemann 函数），`TopSphere` 取整个极限球面 $`\{h=1\}`$，`DeepLift` 用它定义，没有区域稳定性条件；尖点图卡 `cuspChart` 只在区域 `cuspRegion` 里有效。Delaunay 胞 `Cell` 把原稿每个尖点一个的凸包按多边形分块，每块一个胞。网、深部、Delaunay、短元、例外图等原稿的集合与性质（`NetLift`、`DeepLift`、`NetCovers`、`DelaunayExists`、`DelaunaySmall`、`ShortCyclic`、`SupportBalls`、`NetSeparated`、`Systole`、`TopSep`、`DeepDisjoint`、例外图 `excGraph`）是 `KnotData` 上的定义，不是字段。第 9 节第二至五步的作者论证写成定理（`Step4.lean`、`CuspBridge.lean`、`CoreVolume.lean`、`Collapse.lean`），从上述给定推出，全库无 `sorry`。
- 刻画定理与通用定义：`KnotData` 层每个承重定义配一条 `Iff.rfl`（或 `rfl`）刻画定理，右端照原稿写出展开式（`netLift_eq`、`deepLift_eq`、`topSphere_eq`、`netCovers_iff`、`delaunayExists_iff`、`delaunaySmall_iff`、`excGraph_adj_iff`、`shortCyclic_iff`、`supportBalls_iff`、`netSeparated_iff`、`topSep_iff`、`deepDisjoint_iff`、`systole_iff`，共 13 条），定义被改动时它们编译失败。这些定义是 `KnotGenericDefs.lean` 里通用 `…Of` 定义（`NetCoversOf`、`DelaunaySmallOf` 等）在 `KnotData` 字段上的实例；锚点打在通用定义上，验证语义，并实跑变异。
- 作者写了论证、本项目尚未转写：`GeomAuthor`（第 8、9 节，现有 3 个字段，每个字段的注释写原稿行号与原文），打包为 `AuthorArgumentsUnverified`。原来 27 个字段里，第二批移走 10 个：`b1_ge_cusps`、`lift_noncommuting`、`kernel_infinite_volume`、`displacement_rewrite`、`jorgensen_embedding`、`margulis_embedding`、`band_covered`、`deep_cusp_vol` 改成定理，`model_placement` 进 `GeomStandard`，`top_count` 进 `ConstructionFacts`；第三批移走 14 个，全部改成定理：`top_separated`、`net_covers`、`delaunay_small`、`short_elements`、`core_ge_integral`、`top_core_full`、`nbr_norm`、`support_diameter`、`nbr_dist_ge`、`chain_structure`、`chain_length`、`collapse_true_vertices`、`deep_disjoint`、`volume_disjoint`。判定做不到的三个（`drill_volume_increment`、`lens_isosceles`、`collapse_is_spine`）保留为作者字段，理由见 [作者给定的给定、作者论证的转写](../.agents/notes/implemented/形式化/作者给定的给定作者论证的转写.md)；`drill_volume_increment` 作者表示作黑箱引用。与文献分开放、分开列清单。不需要双曲几何就能证的作者推导要证，不进前提。第 2 节的作者字段 `Sec2Author` 已不存在，其字段分去 `Sec2Standard` 与 `AuthorAssertions`。
- 文献定理的 `dky` 拆为三条文献字段 `tv_thm11`、`tv_thm29`、`tv3_pow`（`Sec2Literature`）加标准事实 `link_b2`；原稿「约去公因子」那一步是定理 `Sec2Literature.dky`。
- 每组前提要有见证：给出一组具体数据满足全部字段（`PremisesToy.lean`，群与度量在 `ToyGroup.lean`），证明前提彼此不矛盾。完整见证只有一个 `toyData`（单尖点上半空间模型，`PoincareBall.lean`、`ToyCusp.lean`、`ToyNumeric.lean`）：点空间是高度不低于 $`z_-`$ 的上半空间点，度量是真正的上半空间度量，钻孔 0 次、1 个尖点，$`\Gamma_P=\mathbb Z^2`$ 按尖点格水平平移。`premises_consistent` 全库无 `sorry`、只依赖三条标准公理，以 `SphereCapArea`、`LensFacts` 为条件。钻孔 2 次的 `toyData₂`（$`\mathrm{SL}(2,\mathbb Z)\times\mathbb Z^3`$、离散度量）不再证明满足全部前提，只保留原有锚点，作为钻孔相关字段（`pair_noncomm`、`model_placement` 等）的单项非空见证；旧的离散度量玩具改名 `toyDataDisc`，只承载几条锚点。完整见证里 31 个字段空真（前件在模型上不可能成立），另有一批字段平凡成立（数据取 `True` 或取成字段右端），两份清单在 `PremisesToy.lean` 文件头，对外报告引用。见证只说明形式上相容，不说明字段忠于文献。与数据无关的纯数学事实（现为 `SphereCapArea`、`LensFacts`）可以作为见证的条件；见证的条件不等于主定理的前提（暂定，见 [标准事实作见证条件](../.agents/notes/implemented/形式化/标准事实作见证条件.md)）。
- 理想剖分的组合约束（`tetFace_edges`、`face_two`）是 `KnotData` 的字段，不在前提结构里；对外报告单列。
- 前提写法下 `#print axioms` 只列 Lean 的标准公理，列不出这些假设。对外报告逐字段列出各前提结构，并说明这一点。

## 不变量

- 原稿保持作者交付时的原样。勘误、疑问、注释写进 `docs/`。
- Lean 与 Mathlib 的版本只由 `lean-toolchain` 和 `lakefile.toml` 决定；改版本要同时改这两处，并重跑 `lake exe cache get`。
