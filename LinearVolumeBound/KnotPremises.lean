module

public import LinearVolumeBound.HyperboloidModel
public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.StateSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import LinearVolumeBound.Section9Packing
public import LinearVolumeBound.GeomStandardDefs
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import LinearVolumeBound.UpperHalfSpace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# 纽结数据与主定理的前提结构

本项目没有纽结、有色 Jones 多项式、Turaev–Viro 不变量、双曲流形的定义。一个双曲纽结 $K$ 在原稿证明里出现的
全部对象，由 `KnotData` 的字段承载：多数是不透明数据；第 2 节的理想剖分是组合数据（四面体、边、面及其关联），
状态和 $U_r$ 由剖分数据定义（`KnotData.U`，用 `StateSum.lean` 的 `stateSumOf`）。剖分的两条组合约束 `tetFace_edges`、
`face_two` 是 `KnotData` 的字段，不在下面任何一个前提结构里。关于这些对象的前提分五类：

- 文献定理：原稿引用的文献里的定理，每个字段对应一个具体定理，注释写出处与原稿行号。放在 `Sec2Literature`、
  `Sec3Literature`、`GeomLiterature`，打包为 `LiteraturePremises`。
- 标准事实：教科书里的一般结果（Gauss–Bonnet 公式、直角球面三角形的边角关系、小圆的弧长与测地曲率、球冠面积、
  Euler 公式的推论、晶格覆盖半径与外接圆半径、Poincaré 距离公式、钻孔与尖点的计数等），按一般形式陈述，注释写「标准事实」与一个出处。
  第 8、9 节的标准事实是结构 `GeomStandard`，作为字段 `std` 放在 `GeomLiterature` 里；第 2 节的纽结理论标准事实是 `Sec2Standard`。
  原稿套用它们算出的具体式子（例如透镜面积 $O$）不是前提，写成定理照原稿的步骤推出。
- 定理前提：定理 1.2 的假设本身，即 `TheoremPremises`。
- 构造：作者对钻孔、网、剖分、骨架的构造按定义满足的性质，即 `ConstructionFacts`。构造的存在由 `KnotData` 的数据预设。
- 作者断言：作者写了结论、没写理由、又不是教科书结果的句子，即 `AuthorAssertions`。
- 作者未形式化的论证：作者写了论证、本项目尚未转写的字段，即 `GeomAuthor`，打包为 `AuthorArgumentsUnverified`；
  每个字段的注释写原稿行号与原文。

作者写出了推导、且推导不靠纽结理论与双曲几何的断言，写成定理，从前提照原稿的步骤推出（`Section2.lean`、
`HyperboloidModel.lean`、`Proposition91.lean`）。主定理以这些结构为前提，不用全局 `axiom`。
文献字段哪些核过原文、哪些只核到转述，见〈文献定理〉一节的说明。

## 数据的组织

- 第 2 节：$P_N(K;t)$ 的系数、多色与未约化 Jones 值、对称量子 $6j$-符号的模、理想剖分（四面体数 $T$、边、面、
  四面体的棱与面、面的边）。$U_r(P;q)$ 不是数据，由剖分定义（`KnotData.U`）。$U_r$、Jones 值、$6j$ 都以 $(a,r)$ 为下标，
  $q=e^{2\pi ia/r}$。
- 第 9 节第一步：钻孔序列 $M_0=S^3\setminus K,\ M_1,\ldots,M_j=P$ 的体积、尖点数、所钻测地线长度与管半径。
  $V_K$ 定义为 $M_0$ 的体积（`volK`）。
- 引理 8.1：每次钻孔时测地线的提升轴对与螺旋元 `pairG₁`、`pairG₂`；$\pi_1(M_i)$ 作为 $\mathbb H^3$ 上的等距群 `Γ`，
  有理同调映射 `hur` 与它的核 `kerH`，轴对上的 $A=XY^{-1}$、$B=Y^{-1}AY$ 与位移 `dispFwd`、`dispBwd`。
- 第 9 节第二至五步：尖点、网点、邻点在 Poincaré 球模型里的坐标、核心体积、深尖点体积、剖分计数。
- 定性的中间断言（「顶层极限球间距至少为 $s$」「网覆盖」「Delaunay 分解存在」等）用不透明命题字段表示，
  前提结构只断言它们之间的推出关系；数值部分由第 8、9 节已证的定理接上。
- 第 9 节第二步的顶层网点由数据 `latH`、`latTau` 与腰长确定（`topLattice`），平面覆盖半径 `planarCovSq` 是它的覆盖半径。
- 第 9 节第四步的球面对象：球冠与面积测度是具体定义（`GeomStandardDefs.lean`），透镜的外转角、弧长、测地曲率积分
  与直角三角形的角是数据（`lensExt` 等）。第五步的混合剖分由四面体与它们的角落在哪个顶点（`cornerAt`）表示。

## 约定值

- `laurentEval` 用整数次幂 `t ^ k`，$t=0$ 时 $0^{k}$ 对负 $k$ 按约定取 $0$；本项目只在 $t=e^{i\phi}\ne0$ 处求值。
- `excEdgeCount` 对有序对计数再除以 2，用自然数除法；邻点距离 `nbrDist` 是 `dist`，对称，
  有序对个数为偶数，不截断。
- `jN 0` 与 `LLe` 里的 $2\pi/N$：$N=0$ 时 $2\pi i/0=0$、$2\pi/0=0$；命题 2.1 只对 $N\ge1$ 陈述，`LLe` 只看充分大的 $N$。
- `stepH a 0 = 0`（除以 0）：所有用到 `stepH` 的陈述都要求 $r\ge3$ 或 $r$ 充分大。
- `GeomStandard.ball_dist` 与定理 `KnotData.poincare_distance` 的根号：$\|x\|>1$ 时 `Real.sqrt` 对负数取 0、再除以 0 得 0；`nbr_norm` 给出 $\|x\|\le\tanh s<1$，
  证明链只在这个范围里用它。
- `nbrAngle` 遇零向量时 `InnerProductGeometry.angle` 取 $\pi/2$；`nbr_norm` 给出邻点坐标的模为正，证明链只在这时用它。
- `topLattice` 与 `planar_cover` 里 $\lfloor H/a\rfloor=0$ 时除以 0；`reduced_basis` 与 `row_count_and_spacing`
  给出 $\lfloor H/a\rfloor\ge2$。`planarCovSq` 用 `covRadSq` 的约定值（见 `GeomStandardDefs.lean`），晶格有有限覆盖半径，不起作用。
- `gN`（`Section2.lean`）在 $z=-1$ 处除以 0；它的陈述只在 $|z|<\rho\le1$ 的圆盘上用 $G_N$。

## 两处建模预设

- 原稿第 700 行「故 $j$ 必有限」：钻孔次数 $j$ 是数据 `drillCount`，所以钻孔过程的终止性被数据预设，没有被检验；
  `final_systole` 是构造的终止条件。`drill_count_bound` 只检验同一句话的定量部分 $j\le V_K/(v_3-7/25)$。
- 引理 8.1 只对钻孔时的测地线（$i<j$）陈述，没有写成对一般流形的定理。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Matrix

/-! ### 具体定义 -/

/-- Laurent 多项式 $\sum_kc_kt^k$ 在 $t$ 处的值。 -/
noncomputable def laurentEval (c : ℤ →₀ ℂ) (t : ℂ) : ℂ := c.sum fun k a => a * t ^ k

/-- $q=e^{ih}$，$h=2\pi a/r$（原稿第 83、95 行）。 -/
noncomputable def qOf (a r : ℕ) : ℂ := Complex.exp (Complex.I * (stepH a r : ℂ))

/-- 量子整数 $[N]=(q^N-q^{-N})/(q-q^{-1})$（原稿第 109 行）。 -/
noncomputable def qBracket (q : ℂ) (N : ℕ) : ℂ := (q ^ N - q⁻¹ ^ N) / (q - q⁻¹)

/-- 多色指标集 $\{1,\ldots,m\}^n$，$n=n_B+1$ 个分支，第 0 个分支是 $K$。 -/
def colorBox (nB m : ℕ) : Finset (Fin (nB + 1) → ℕ) := Fintype.piFinset fun _ => Finset.Icc 1 m

/-- 「$a$ 是 $\ge4$ 的 $2$ 的幂」。 -/
def IsPowTwoGe4 (a : ℕ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ a = 2 ^ k

/-- 正则理想四面体体积 $v_3=3\Lambda(\pi/3)$（原稿第 700 行写 $v_3\approx1.0149$）。 -/
noncomputable def v3 : ℝ := 3 * lobachevsky (π / 3)

/-- 腰长：$1$ 或 $2$ 个尖点时 $W=3a$，至少 $3$ 个尖点时 $W=16a/5$（原稿第 702 行）。 -/
noncomputable def waistOf (c : ℕ) : ℝ := if c ≤ 2 then 3 * latA else 16 * latA / 5

/-- 锚点：$t^2$ 系数为 $3$ 的单项式在 $t=2$ 处为 $12$。 -/
theorem laurentEval_single_two : laurentEval (Finsupp.single 2 3) 2 = 12 := by
  unfold laurentEval
  rw [Finsupp.sum_single_index] <;> norm_num

/-- 锚点：$t^{-1}$ 在 $t=2$ 处为 $1/2$（负次幂）。 -/
theorem laurentEval_single_neg_one : laurentEval (Finsupp.single (-1) 1) 2 = 1 / 2 := by
  unfold laurentEval
  rw [Finsupp.sum_single_index] <;> norm_num

/-- 锚点：$a=1$、$r=4$ 时 $h=\pi/2$，$q=i$。 -/
theorem qOf_one_four : qOf 1 4 = Complex.I := by
  have h : stepH 1 4 = π / 2 := by
    unfold stepH
    push_cast
    ring
  unfold qOf
  rw [h, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- 锚点：$q=i$ 时 $[2]=(i^2-i^{-2})/(i-i^{-1})=0$。 -/
theorem qBracket_I_two : qBracket Complex.I 2 = 0 := by
  unfold qBracket
  simp [Complex.inv_I, Complex.I_sq]

/-- 锚点：$q=2$ 时 $[3]=4+1+1/4=21/4$。 -/
theorem qBracket_two_three : qBracket 2 3 = 21 / 4 := by
  unfold qBracket
  norm_num

/-- 锚点：$1<v_3<51/50$。 -/
theorem v3_bounds : 1 < v3 ∧ v3 < 51 / 50 := by
  unfold v3
  constructor <;> linarith [one_third_lt_lobachevsky_pi_div_three, lobachevsky_pi_div_three_lt]

/-- 锚点：$W$ 在 $1$、$2$ 个与 $3$ 个尖点时分别为 $3a$ 与 $16a/5$。 -/
theorem waistOf_values : waistOf 1 = 3 * latA ∧ waistOf 2 = 3 * latA ∧ waistOf 3 = 16 * latA / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [waistOf]

/-- Jørgensen 不等式用的规范化抛物元 $A_l=\begin{pmatrix}1&l\\0&1\end{pmatrix}$，$l\in\mathbb C$。
两个抛物不动点置为 $\infty$ 与 $0$ 后，对应矩阵在 $SL(2,\mathbb C)$ 里，$l$、$m$ 一般是复数（$lm$ 一般不是实数）。 -/
noncomputable def jorgA (l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, l; 0, 1]

/-- 规范化抛物元 $B_m=\begin{pmatrix}1&0\\m&1\end{pmatrix}$，$m\in\mathbb C$。 -/
noncomputable def jorgB (m : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; m, 1]

/-- 换位子 $A_lB_mA_l^{-1}B_m^{-1}$，写成 $A_{-l}$、$B_{-m}$ 的乘积。 -/
noncomputable def jorgComm (l m : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  jorgA l * jorgB m * jorgA (-l) * jorgB (-m)

/-! ### 纽结数据 -/

/-- 一个双曲纽结 $K$ 在原稿第 2、8、9 节的证明里出现的全部对象：不透明数据，加上理想剖分的组合数据与两条组合约束
（`tetFace_edges`、`face_two`）。两条约束是断言，不在前提结构里。状态和 $U_r$ 不是字段，由剖分数据定义
（`KnotData.U`）。钻孔后的外部 $P$ 是 $M_j$（`drillCount = j`），第 2 节的剖分就是第 9 节第五步得到的那个理想剖分。 -/
structure KnotData where
  /-- $P_N(K;t)=\sum_kc_{N,k}t^k$ 的系数（零标架下的约化有色 Jones 多项式，原稿第 31 行）。 -/
  coeffP : ℕ → ℤ →₀ ℂ
  /-- 对称量子 $6j$-符号的模 $|\{6j\}_{e^{ih}}|$，$h=2\pi a/r$，着色 $c$（原稿第 86 行）。与纽结无关。 -/
  sixj : ℕ → ℕ → (Fin 6 → ℕ) → ℝ
  /-- 辅助链环 $B$ 的分支数。 -/
  nB : ℕ
  /-- $P$ 的拓扑理想剖分的四面体数 $T$（原稿第 81 行）。 -/
  T : ℕ
  /-- 理想剖分的边。 -/
  Edge : Type
  [edgeFintype : Fintype Edge]
  /-- 理想剖分的面。 -/
  Face : Type
  [faceFintype : Fintype Face]
  /-- 第 $t$ 个四面体的六条棱，编号同 `faceSum`：四个面是 $(0,1,2)$、$(0,4,5)$、$(1,3,5)$、$(2,3,4)$。 -/
  tetEdge : Fin T → Fin 6 → Edge
  /-- 第 $t$ 个四面体的第 $i$ 个面，面的编号同 `faceEdgeList`。 -/
  tetFace : Fin T → Fin 4 → Face
  /-- 每个面的三条边。 -/
  faceEdge : Face → Fin 3 → Edge
  /-- 四面体第 $i$ 个面位上的三条棱，就是那个面的三条边（相差一个排列）。 -/
  tetFace_edges : ∀ t i, ∃ σ : Equiv.Perm (Fin 3), ∀ j, faceEdge (tetFace t i) (σ j) = tetEdge t (faceEdgeList i j)
  /-- 理想剖分由四面体的面两两粘合而成：每个面恰好是两个四面体面位。 -/
  face_two : ∀ f, Nat.card {p : Fin T × Fin 4 // tetFace p.1 p.2 = f} = 2
  /-- 未约化多色 Jones 多项式在 $q^2$ 处的值 $J_{K\cup B,\mathbf i}(q^2)$；分支 0 是 $K$（原稿第 106 行）。 -/
  Jmulti : ℕ → ℕ → (Fin (nB + 1) → ℕ) → ℂ
  /-- 只给 $K$ 赋色 $N$ 的未约化有色 Jones 值（原稿第 109 行）。 -/
  Junred : ℕ → ℕ → ℕ → ℂ
  /-- $TV_r(S^3\setminus L,q)$，$L=K\cup B$，$q=e^{2\pi ia/r}$：[6] 的 Turaev–Viro 不变量（原稿第 103 行）。 -/
  TVr : ℕ → ℕ → ℂ
  /-- $TV_3$：[6] 定理 2.9 中的因子，其值见 `Sec2Literature.tv3_pow`。 -/
  TV3 : ℂ
  /-- 链环外部的第二 Betti 数 $b_2$，其值见 `Sec2Standard.link_b2`。 -/
  b2 : ℕ
  /-- 钻孔次数 $j$。 -/
  drillCount : ℕ
  /-- $M_i$ 的体积；$M_0=S^3\setminus K$。 -/
  vol : ℕ → ℝ
  /-- $M_i$ 的尖点数。 -/
  cusps : ℕ → ℕ
  /-- 第 $i$ 次钻去的闭测地线长度 $\ell_i$。 -/
  len : ℕ → ℝ
  /-- 第 $i$ 次钻去的闭测地线的最大嵌入管半径 $R_i$。 -/
  tube : ℕ → ℝ
  /-- 「第 $i$ 次钻去的闭测地线是简单的」。 -/
  drillSimple : ℕ → Prop
  /-- 第 $i$ 次钻孔时，该测地线的两条不同提升轴构成的轴对。 -/
  LiftPair : ℕ → Type
  /-- 两轴半距 $r$。 -/
  pairR : ∀ {i : ℕ}, LiftPair i → ℝ
  /-- 螺旋转角 $\theta$。 -/
  pairTheta : ∀ {i : ℕ}, LiftPair i → ℝ
  /-- 两轴夹角之半 $p$。 -/
  pairP : ∀ {i : ℕ}, LiftPair i → ℝ
  /-- 双曲空间 $\mathbb H^3$（各 $M_i$ 的普适覆盖）的点。 -/
  HPt : Type
  [hptMetric : MetricSpace HPt]
  /-- $\pi_1(M_i)$，作为 $\mathbb H^3$ 上的覆盖变换群。 -/
  Γ : ℕ → Type
  [Γgroup : ∀ i, Group (Γ i)]
  [Γact : ∀ i, MulAction (Γ i) HPt]
  [Γiso : ∀ i, IsIsometricSMul (Γ i) HPt]
  /-- $\mathbb H^3$ 的理想边界。 -/
  Bdry : Type
  [Γbdry : ∀ i, MulAction (Γ i) Bdry]
  /-- $H_1(M_i;\mathbb Q)$。 -/
  H1 : ℕ → Type
  [h1Add : ∀ i, AddCommGroup (H1 i)]
  [h1Mod : ∀ i, Module ℚ (H1 i)]
  /-- 有理同调映射 $\pi_1(M_i)\to H_1(M_i;\mathbb Q)$（原稿第 597、599 行）。 -/
  hur : ∀ i, Γ i →* Multiplicative (H1 i)
  /-- 「子群 $H$ 对应的覆盖 $\mathbb H^3/H$ 体积无穷」。 -/
  InfVol : ∀ i, Subgroup (Γ i) → Prop
  /-- 紧核的 $b_0$、$b_2$、$b_3$（$b_1$ 由 `H1` 定义，见 `KnotData.b1`）。 -/
  coreB0 : ℕ → ℕ
  coreB2 : ℕ → ℕ
  coreB3 : ℕ → ℕ
  /-- 两条提升轴上的本原螺旋元 $g_1,g_2$；原稿的 $X=g_1^n$、$Y=g_2^n$。 -/
  pairG₁ : ∀ {i : ℕ}, LiftPair i → Γ i
  pairG₂ : ∀ {i : ℕ}, LiftPair i → Γ i
  /-- 不透明谓词「$\langle A_l,B_m\rangle$ 离散且非初等」（$A_l,B_m$ 见 `jorgA`、`jorgB`，Jørgensen 不等式的适用条件）。 -/
  JorgDisc : ℂ → ℂ → Prop
  /-- 公垂中点 $x$。 -/
  midPt : ∀ {i : ℕ}, LiftPair i → HPt
  /-- 「腰长为 $w$ 的尖点截面可同时嵌入 $P$」。 -/
  cuspEmbeds : ℝ → Prop
  /-- $P$ 的尖点。 -/
  Cusp : Type
  [cuspFintype : Fintype Cusp]
  /-- 顶层平坦晶格基 $(W,0)$、$(\tau,H)$ 的 $H$（原稿第 706 行）。 -/
  latH : Cusp → ℝ
  /-- 同上的 $\tau$。 -/
  latTau : Cusp → ℝ
  /-- 每个尖点商截面的顶层网点数。 -/
  topCount : Cusp → ℕ
  /-- 商流形里的有限网点。 -/
  NetPt : Type
  [netFintype : Fintype NetPt]
  /-- 顶层网点所在的尖点；非顶层网点为 `none`。 -/
  topCusp : NetPt → Option Cusp
  /-- $v$ 的有限邻点（固定 $v$ 的一个提升）。 -/
  Nbr : NetPt → Type
  [nbrFintype : ∀ v, Fintype (Nbr v)]
  /-- 网点 $v$ 取定的提升 $\tilde v\in\mathbb H^3$。 -/
  netBase : NetPt → HPt
  /-- 邻点 $h$ 的提升（与邻点的 Poincaré 坐标 `nbrPos` 对应）。 -/
  nbrPt : ∀ {v : NetPt}, Nbr v → HPt
  /-- 邻点在以 $v$ 为原点的 Poincaré 球模型里的坐标（原稿第 728 行的 $be$、$cf$）。 -/
  nbrPos : ∀ {v : NetPt}, Nbr v → EuclideanSpace ℝ (Fin 3)
  /-- `ballCoord o x`：点 $x$ 在以 $o$ 为原点的 Poincaré 球模型里的坐标（原稿第 728 行「在以 $v$ 为原点的 Poincaré 球模型中」）。 -/
  ballCoord : HPt → HPt → EuclideanSpace ℝ (Fin 3)
  /-- 两个角半径 $\alpha$ 的球冠在冠心角距 $\vartheta$ 时的重叠面积。 -/
  capOverlap : ℝ → ℝ
  /-- 冠心角距 $\vartheta$ 时，两球冠的交集（球面透镜）两个角点处各自的外转角。 -/
  lensExt : ℝ → ℝ
  /-- 同一透镜每段边界小圆弧对其圆心（冠心）的张角。 -/
  lensArc : ℝ → ℝ
  /-- 同一透镜每段边界弧的弧长。 -/
  lensArcLen : ℝ → ℝ
  /-- 同一透镜每段边界弧的测地曲率积分 $\int\kappa_g\,ds$。 -/
  lensArcCurv : ℝ → ℝ
  /-- 直角球面三角形（冠心、透镜角点、两冠心连线的中点）在透镜角点处的角。 -/
  lensHalfCorner : ℝ → ℝ
  /-- 同一直角球面三角形在冠心处的角。 -/
  lensHalfCenter : ℝ → ℝ
  /-- 核心体积 $\operatorname{Vol}(D_v\cap B(v,L))$。 -/
  coreVol : NetPt → ℝ
  /-- 尖点高度 $z_+$ 以上的深部体积。 -/
  deepVol : Cusp → ℝ
  /-- 混合剖分的四面体（商流形里）。 -/
  Tet : Type
  [tetFintype : Fintype Tet]
  /-- 四面体的第 $i$ 个角落在哪个顶点：有限网点（`Sum.inl`）或某个尖点的理想顶点（`Sum.inr`）。 -/
  cornerAt : Tet → Fin 4 → NetPt ⊕ Cusp
  /-- 有限网点 $v$ 的链环（$v$ 周围的球面三角剖分）的顶点数。 -/
  linkVerts : NetPt → ℕ
  /-- 尖点的链环（理想顶点周围的环面三角剖分）的顶点数。 -/
  cuspLinkVerts : Cusp → ℕ
  /-- 「存在 $p$ 个顶点、$f$ 个三角形的二维球面三角剖分」（不透明谓词）。 -/
  IsSphereTriangulation : ℕ → ℕ → Prop
  /-- 「存在 $p$ 个顶点、$f$ 个三角形的环面三角剖分」（不透明谓词）。 -/
  IsTorusTriangulation : ℕ → ℕ → Prop
  /-- 骨架坍缩后几乎单骨架的真顶点数。 -/
  trueVerts : ℕ
  /-- $P$（的紧核）的复杂度 $c(P)$：单 spine 的最少真顶点数（Martelli 的记号）。 -/
  complexity : ℕ
  /-- $c^{\rm alm}(P)$：几乎单 spine 的最少真顶点数。 -/
  complexityAlm : ℕ
  /-- $P$ 的理想剖分的最少四面体数。 -/
  minIdealTets : ℕ
  /-- 「$P$ 不可约可定向」（原稿第 718 行）。 -/
  irredOrient : Prop
  /-- 「$\pi_1(P)$ 可左序」（原稿第 718 行）。 -/
  leftOrd : Prop
  /-- 「$M_i$ 是完备、可定向、有限体积的双曲三维流形」。 -/
  hypM : ℕ → Prop
  /-- 「骨架坍缩所得的多面体是 $P$ 的几乎单 spine，真顶点数为 `trueVerts`」（原稿第 768 行）。 -/
  isSpine : Prop
  /-- 尖点 $c$ 的基准图卡：该尖点的一个顶层极限球放在 $\infty$，顶层高度为 $1$（上半空间模型）。 -/
  cuspChart : Cusp → HPt → (ℝ × ℝ) × ℝ
  /-- 基准极限球附近的区域，图卡在这里有效（桥接构造 `chart_isometry`）。 -/
  cuspRegion : Cusp → Set HPt
  /-- 尖点 $c$ 的高度函数：以该尖点的基准顶层极限球为准、在全空间有定义的上半空间高度（顶层为 $1$）。
  它在 `cuspRegion c` 里就是图卡的高度坐标（`ConstructionFacts.chart_height`）。 -/
  horoHeight : Cusp → HPt → ℝ
  /-- 「距各顶层极限球至少为 $g=-\log z_-$ 的紧区域」的提升（原稿第 714 行）。 -/
  compactLift : Set HPt
  /-- 平移长 $\ell(g)$：$g\in\Gamma_P$ 的最小位移；抛物元为 $0$。 -/
  transLen : Γ drillCount → ℝ
  /-- 「$g$ 是抛物元」（不透明谓词）。 -/
  IsParabolic : Γ drillCount → Prop
  /-- 「$x$ 在双曲元 $g$ 的轴上」（不透明谓词）。 -/
  OnAxis : Γ drillCount → HPt → Prop
  /-- 商流形 $P$ 的 Delaunay 胞（按等变类取代表）。 -/
  Cell : Type
  [cellFintype : Fintype Cell]
  /-- 胞是否紧（原稿第 716 行「紧胞」与「非紧胞」）。 -/
  cellCompact : Cell → Prop
  /-- 胞的空外接球球心。 -/
  cellCenter : Cell → HPt
  /-- 胞的空外接球半径。 -/
  cellRad : Cell → ℝ
  /-- 胞的顶点（落在外接球面上）。 -/
  cellVert : Cell → Set HPt
  /-- 商流形 $P$ 的测度空间（体积可加性用）。 -/
  PSp : Type
  [pMeas : MeasurableSpace PSp]
  /-- $P$ 上的体积测度。 -/
  volP : MeasureTheory.Measure PSp
  /-- 投影 $\mathbb H^3\to P$。 -/
  proj : HPt → PSp
  /-- 核心区域 $D_v\cap B(v,L)$ 在 $P$ 里的像。 -/
  coreRegion : NetPt → Set PSp
  /-- 深部区域（高度超过 $z_+$ 的部分）在 $P$ 里的像。 -/
  deepRegion : Cusp → Set PSp
  /-- $\Omega_v(x)$：$D_v$ 在半径 $x$ 的球面上所占的立体角（原稿第 720 行）。 -/
  solidAngle : NetPt → ℝ → ℝ
  /-- 混合剖分的边。 -/
  MEdge : Type
  [medgeFintype : Fintype MEdge]
  /-- 边的两个端点（有限网点或尖点的理想顶点）。 -/
  edgeEnds : MEdge → (NetPt ⊕ Cusp) × (NetPt ⊕ Cusp)
  /-- 四面体第 $i$ 条棱对应的混合剖分的边。 -/
  tetEdgeM : Tet → Fin 6 → MEdge
  /-- 选中的边集（原稿第 766 行的生成森林）。 -/
  forest : Finset MEdge
  /-- 四面体在第 $i$ 条棱处的二面角（原稿第 766 行）。 -/
  dihedral : Tet → Fin 6 → ℝ

attribute [instance] KnotData.cuspFintype KnotData.netFintype KnotData.nbrFintype KnotData.tetFintype

attribute [instance] KnotData.edgeFintype KnotData.faceFintype

attribute [instance] KnotData.cellFintype KnotData.medgeFintype
attribute [instance] KnotData.pMeas

attribute [instance] KnotData.hptMetric KnotData.Γgroup KnotData.Γact KnotData.Γiso KnotData.Γbdry
  KnotData.h1Add KnotData.h1Mod

/-- 有限网点 $v$ 的邻点数 $k_v$，即 `Nbr v` 的元素个数（原稿第 760 行的 $k_v$）。 -/
def KnotData.kv (D : KnotData) (v : D.NetPt) : ℕ := Fintype.card (D.Nbr v)


/-! ### 与纽结数据无关的通用定义（便于锚定）

`KnotData` 上的计数与谓词都由下面的通用定义取特例得到，锚点打在通用定义上。 -/

/-- $j_N=P_N(e^{2\pi i/N})$，对任意系数族。 -/
noncomputable def jNOf (P : ℕ → ℤ →₀ ℂ) (N : ℕ) : ℂ := laurentEval (P N) (Complex.exp (2 * π * Complex.I / N))

/-- 取 `some` 值的点数。 -/
def topNumOf {ι C : Type} [Fintype ι] (top : ι → Option C) : ℕ :=
  (Finset.univ.filter fun v : ι => (top v).isSome).card

open Classical in
/-- 距离严格小于 $s$ 的无序点对数：有序对计数除以 2。 -/
noncomputable def excEdgeCountOf {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (s : ℝ) : ℕ :=
  (Finset.univ.filter fun e : ι × ι => e.1 ≠ e.2 ∧ d e.1 e.2 < s).card / 2

/-- Margulis 数至少为 $\mu$：两个不交换元素在任一点的位移不能同时小于 $\mu$。 -/
def MargulisAtOf {E X : Type} (comm : E → E → Prop) (disp : E → X → ℝ) (μ : ℝ) : Prop :=
  ∀ (g h : E) (x : X), ¬ comm g h → μ ≤ max (disp g x) (disp h x)

/-- 在一点位移都小于 $\mu$ 的两个元素交换。 -/
def ShortCommuteOf {E X : Type} (comm : E → E → Prop) (disp : E → X → ℝ) (μ : ℝ) : Prop :=
  ∀ (g h : E) (x : X), disp g x < μ → disp h x < μ → comm g h

/-- 命题 2.1 对一个固定的 $a$ 的假设（原稿第 83 至 87 行）：$r\ge r_0$ 的奇数 $r$ 上，偶色状态和中每个可容许着色的
对称量子 $6j$-符号满足 $|\{6j\}_{e^{ih}}|\le C_ar^{b_a}e^{c/h}$。 -/
def SixjBoundAtOf (sixj : ℕ → ℕ → (Fin 6 → ℕ) → ℝ) (c : ℝ) (a : ℕ) (Ca ba : ℝ) (r₀ : ℕ) : Prop :=
  ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ col : Fin 6 → ℕ, Admissible r col →
    sixj a r col ≤ Ca * (r : ℝ) ^ ba * Real.exp (c / stepH a r)

/-- 锚点：$\{1,2\}^2$ 有 4 个元素；越界的着色 $(3,3)$、$(0,0)$ 不在其中。 -/
theorem colorBox_anchor :
    (colorBox 1 2).card = 4 ∧ (fun _ => 3) ∉ colorBox 1 2 ∧ (fun _ => 0) ∉ colorBox 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [colorBox, Fintype.card_piFinset]
  · intro h
    unfold colorBox at h
    have := (Fintype.mem_piFinset.mp h) 0
    simp at this
  · intro h
    unfold colorBox at h
    have := (Fintype.mem_piFinset.mp h) 0
    simp at this

/-- 锚点：$4$ 是，$2$、$6$ 不是「$\ge4$ 的 2 的幂」。 -/
theorem isPowTwoGe4_anchor : IsPowTwoGe4 4 ∧ ¬ IsPowTwoGe4 2 ∧ ¬ IsPowTwoGe4 6 := by
  unfold IsPowTwoGe4
  refine ⟨⟨2, le_refl 2, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [← h] at h4
    norm_num at h4
  · rintro ⟨k, hk, h⟩
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · obtain rfl : k = 2 := by omega
      norm_num at h
    · have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      rw [← h] at h8
      norm_num at h8

/-- 锚点：$P_N\equiv t$ 时 $j_4=e^{2\pi i/4}=i$。 -/
theorem jNOf_anchor : jNOf (fun _ => Finsupp.single 1 1) 4 = Complex.I := by
  have hval : ∀ t : ℂ, laurentEval (Finsupp.single 1 1) t = t := by
    intro t
    unfold laurentEval
    rw [Finsupp.sum_single_index] <;> simp
  have hexp : (2 * (π : ℂ) * Complex.I / ((4 : ℕ) : ℂ)) = ((π / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show laurentEval (Finsupp.single 1 1) (Complex.exp (2 * π * Complex.I / ((4 : ℕ) : ℂ))) = Complex.I
  rw [hval, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- 锚点：3 个点里 2 个取 `some`，计数为 2。 -/
theorem topNumOf_anchor : topNumOf (![some (), none, some ()] : Fin 3 → Option Unit) = 2 := by
  decide

/-- 锚点用的距离：$d(0,1)=d(1,0)=1/10$，其余不同点对为 $1$，对角为 $0$。 -/
noncomputable def anchorDist (i j : Fin 3) : ℝ :=
  if i = j then 0 else if (i : ℕ) + j = 1 then 1 / 10 else 1

/-- 锚点：阈值 $1/2$ 下恰有一对例外点。 -/
theorem excEdgeCountOf_anchor : excEdgeCountOf anchorDist (1 / 2) = 1 := by
  unfold excEdgeCountOf
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  norm_num [anchorDist]

/-- 锚点：阈值取 $1/10$，点对 $(0,1)$ 的距离恰为阈值，不算例外点对（「距离严格小于 $s$」），计数为 $0$。 -/
theorem excEdgeCountOf_boundary_anchor : excEdgeCountOf anchorDist (1 / 10) = 0 := by
  unfold excEdgeCountOf
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  norm_num [anchorDist]

/-- 锚点用的位移：元素 `true` 位移 $1$，`false` 位移 $2$；只有相同元素交换。 -/
def anchorDisp (g : Bool) (_ : Unit) : ℝ := if g then 1 else 2

/-- 锚点：Margulis 数至少为 $2$，不到 $5/2$。 -/
theorem margulisAtOf_anchor :
    MargulisAtOf (fun g h : Bool => g = h) anchorDisp 2 ∧ ¬ MargulisAtOf (fun g h : Bool => g = h) anchorDisp (5 / 2) := by
  constructor
  · intro g h x hne
    cases g <;> cases h <;> first | exact (hne rfl).elim | norm_num [anchorDisp]
  · intro h
    have := h true false () (by norm_num)
    norm_num [anchorDisp] at this

/-- 锚点：阈值 $2$ 下位移小于阈值的只有 `true`，命题成立；阈值 $3$ 下 `true`、`false` 都短而不交换，命题不成立。 -/
theorem shortCommuteOf_anchor :
    ShortCommuteOf (fun g h : Bool => g = h) anchorDisp 2 ∧ ¬ ShortCommuteOf (fun g h : Bool => g = h) anchorDisp 3 := by
  constructor
  · intro g h x hg hh
    cases g <;> cases h <;> simp_all [anchorDisp]
  · intro h
    have := h true false () (by norm_num [anchorDisp]) (by norm_num [anchorDisp])
    simp at this

/-- 锚点：模恒为 $1$ 时 $C_a=1$、$b_a=0$、$c=0$ 的界成立；模恒为 $2$ 时不成立（$r=3$、零着色）。 -/
theorem sixjBoundAtOf_anchor :
    SixjBoundAtOf (fun _ _ _ => 1) 0 4 1 0 3 ∧ ¬ SixjBoundAtOf (fun _ _ _ => 2) 0 4 1 0 3 := by
  have hadm : Admissible 3 (fun _ => 0) := by
    refine ⟨fun e => ⟨⟨0, rfl⟩, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Tri]
    · simp [Tri]
    · simp [Tri]
    · simp [Tri]
    · intro i
      fin_cases i <;> simp [faceSum]
  unfold SixjBoundAtOf
  constructor
  · intro r _ _ _ _
    simp
  · intro h
    have := h 3 le_rfl ⟨1, rfl⟩ (fun _ => 0) hadm
    norm_num at this

/-- 各点在群作用下的轨道之并：$\{\gamma\cdot b_i\}$。 -/
def orbitUnionOf {ι G X : Type} (act : G → X → X) (base : ι → X) : Set X :=
  {x | ∃ (i : ι) (γ : G), x = act γ (base i)}

/-- 距离严格小于 $s$ 的点对连边的图。 -/
def excGraphOf {ι : Type} (d : ι → ι → ℝ) (s : ℝ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun a b => d a b < s

/-- 图的连通分量个数。 -/
noncomputable def chainCountOf {ι : Type} (G : SimpleGraph ι) : ℕ := Nat.card G.ConnectedComponent

open Classical in
/-- 图的第 $i$ 个连通分量的点数（分量按 `Finite.equivFin` 编号）。 -/
noncomputable def chainSizeOf {ι : Type} [Finite ι] (G : SimpleGraph ι) (i : Fin (chainCountOf G)) : ℕ :=
  Nat.card {h : ι // G.connectedComponentMk h = (Finite.equivFin G.ConnectedComponent).symm i}

/-- 「$S$ 的每个点处位移小于 $s$ 的非平凡元至多为某个非 `par` 元 $g$ 与 $g^{-1}$」。 -/
def ShortCyclicOf {G X : Type} [Group G] (act : G → X → X) (d : X → X → ℝ) (S : Set X) (par : G → Prop) (s : ℝ) :
    Prop :=
  ∀ x ∈ S, ∃ g : G, (g ≠ 1 → ¬ par g) ∧ ∀ h : G, h ≠ 1 → d (act h x) x < s → h = g ∨ h = g⁻¹

/-- 「每个基点与它的每个邻点共处于一颗半径至多为 $s$、内部不含 $S$ 的点的球面上」。 -/
def SupportBallsOf {ι X : Type} {N : ι → Type} (d : X → X → ℝ) (base : ι → X) (nbr : ∀ v, N v → X) (S : Set X)
    (s : ℝ) : Prop :=
  ∀ (v : ι) (h : N v), ∃ (c : X) (ρ : ℝ), ρ ≤ s ∧ d c (base v) = ρ ∧ d c (nbr v h) = ρ ∧ ∀ y ∈ S, ρ ≤ d c y

/-- 「不同基点的轨道相距至少 $s$」。 -/
def SeparatedOf {ι G X : Type} (act : G → X → X) (d : X → X → ℝ) (base : ι → X) (s : ℝ) : Prop :=
  ∀ v w : ι, v ≠ w → ∀ γ : G, s ≤ d (base v) (act γ (base w))

/-- 「非平凡、非 `par` 的元素长度至少为 $L$」。 -/
def SystoleOf {G : Type} [One G] (par : G → Prop) (len : G → ℝ) (L : ℝ) : Prop :=
  ∀ g : G, g ≠ 1 → ¬ par g → L ≤ len g

/-- 某个平移之后高度大于 $z$ 的点。 -/
def DeepLiftOf {G X : Type} (act : G → X → X) (h : X → ℝ) (z : ℝ) : Set X :=
  {x | ∃ γ : G, z < h (act γ x)}

/-- 「满足 `outside` 的点离 $S$ 的某点严格小于 $s$」。 -/
def NetCoversOf {X : Type} (S : Set X) (outside : X → Prop) (d : X → X → ℝ) (s : ℝ) : Prop :=
  ∀ x, outside x → ∃ y ∈ S, d x y < s

/-- 两族集合两两的交测度为零。 -/
def NullInterOf {ι κ α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (A : ι → Set α) (B : κ → Set α) :
    Prop :=
  ∀ i k, μ (A i ∩ B k) = 0

/-- 「一族集合的平移像与另一员不同时，两者的点相距至少 $s$」。 -/
def SphereSepOf {ι G X : Type} (act : G → X → X) (sph : ι → Set X) (d : X → X → ℝ) (s : ℝ) : Prop :=
  ∀ (c c' : ι) (γ : G), act γ '' sph c' ≠ sph c → ∀ x ∈ sph c, ∀ y ∈ act γ '' sph c', s ≤ d x y

/-- 「每个紧胞的外接球内部不含 $S$ 的点，胞顶点属于 $S$ 且在球面上」。 -/
def DelaunayExistsOf {T X : Type} (compact : T → Prop) (center : T → X) (rad : T → ℝ) (vert : T → Set X) (S : Set X)
    (d : X → X → ℝ) : Prop :=
  ∀ t, compact t → (∀ y ∈ S, rad t ≤ d (center t) y) ∧ ∀ p ∈ vert t, p ∈ S ∧ d (center t) p = rad t

/-- 「紧胞半径不超过 $s$；非紧胞半径小于 $s$、球心在高度 $z_+$ 时底端高于 $z_-$、内部不含 $S$ 的点」。 -/
def DelaunaySmallOf {T X : Type} (compact : T → Prop) (center : T → X) (rad : T → ℝ) (S : Set X) (d : X → X → ℝ)
    (s zm zp : ℝ) : Prop :=
  ∀ t, (compact t → rad t ≤ s) ∧
    (¬ compact t → rad t < s ∧ zm < zp * Real.exp (-rad t) ∧ ∀ y ∈ S, rad t ≤ d (center t) y)

/-- 锚点用的作用：$\mathbb Z$ 在 $\mathbb R$ 上平移。 -/
def anchorShift (g : Multiplicative ℤ) (x : ℝ) : ℝ := x + ((Multiplicative.toAdd g : ℤ) : ℝ)

/-- 锚点用的距离 $|x-y|$。 -/
def anchorAbsDist (x y : ℝ) : ℝ := |x - y|

/-- 锚点：$0$ 的平移轨道含 $2$，不含 $1/2$。 -/
theorem orbitUnionOf_anchor :
    (2 : ℝ) ∈ orbitUnionOf anchorShift (fun _ : Unit => (0 : ℝ)) ∧
      (1 / 2 : ℝ) ∉ orbitUnionOf anchorShift (fun _ : Unit => (0 : ℝ)) := by
  refine ⟨⟨(), Multiplicative.ofAdd 2, by norm_num [anchorShift]⟩, ?_⟩
  rintro ⟨_, γ, h⟩
  have h1 : (2 * Multiplicative.toAdd γ : ℝ) = 1 := by
    unfold anchorShift at h
    linarith
  have h2 : 2 * Multiplicative.toAdd γ = 1 := by exact_mod_cast h1
  omega

/-- 锚点：距离恰为阈值的点对不连边，小于阈值的连边，自身不连边。 -/
theorem excGraphOf_anchor :
    ¬ (excGraphOf anchorDist (1 / 10)).Adj 0 1 ∧ (excGraphOf anchorDist (1 / 2)).Adj 0 1 ∧
      ¬ (excGraphOf anchorDist (1 / 2)).Adj 0 0 := by
  unfold excGraphOf
  simp only [SimpleGraph.fromRel_adj]
  norm_num [anchorDist]

/-- 锚点：三点完全图连通，一个分量，分量有 $3$ 个点。 -/
theorem chainOf_anchor :
    chainCountOf (⊤ : SimpleGraph (Fin 3)) = 1 ∧ ∀ i, chainSizeOf (⊤ : SimpleGraph (Fin 3)) i = 3 := by
  have hsub : Subsingleton (⊤ : SimpleGraph (Fin 3)).ConnectedComponent :=
    SimpleGraph.subsingleton_connectedComponent_iff.2 SimpleGraph.connected_top.preconnected
  refine ⟨?_, fun i => ?_⟩
  · unfold chainCountOf
    exact Nat.card_eq_one_iff_unique.2 ⟨hsub, ⟨(⊤ : SimpleGraph (Fin 3)).connectedComponentMk 0⟩⟩
  · unfold chainSizeOf
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)]
    simp

/-- 锚点：步长 $1$ 的平移群里，阈值 $3/2$ 时只有 $\pm1$ 短，成立；阈值 $5/2$ 时 $\pm2$ 也短，不成立。 -/
theorem shortCyclicOf_anchor :
    ShortCyclicOf anchorShift anchorAbsDist {0} (fun _ => False) (3 / 2) ∧
      ¬ ShortCyclicOf anchorShift anchorAbsDist {0} (fun _ => False) (5 / 2) := by
  constructor
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨Multiplicative.ofAdd 1, fun _ h => h, fun h hne hd => ?_⟩
    unfold anchorShift anchorAbsDist at hd
    simp only [zero_add, sub_zero] at hd
    rw [abs_lt] at hd
    obtain ⟨h1, h2⟩ := hd
    have h3r : ((-2 : ℤ) : ℝ) < ((Multiplicative.toAdd h : ℤ) : ℝ) := by push_cast; linarith
    have h4r : ((Multiplicative.toAdd h : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : -2 < Multiplicative.toAdd h := Int.cast_lt.mp h3r
    have h4 : Multiplicative.toAdd h < 2 := Int.cast_lt.mp h4r
    have h5 : Multiplicative.toAdd h ≠ 0 := fun e => hne (by rw [← ofAdd_toAdd h, e]; rfl)
    rcases (show Multiplicative.toAdd h = 1 ∨ Multiplicative.toAdd h = -1 by omega) with e | e
    · left
      rw [← ofAdd_toAdd h, e]
    · right
      rw [← ofAdd_toAdd h, e]
      rfl
  · intro hS
    obtain ⟨g, -, hg⟩ := hS 0 rfl
    have key : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| < 5 / 2 →
        n = Multiplicative.toAdd g ∨ n = -Multiplicative.toAdd g := by
      intro n hn hlt
      have hne : Multiplicative.ofAdd n ≠ 1 := fun e => hn (by simpa using congrArg Multiplicative.toAdd e)
      rcases hg (Multiplicative.ofAdd n) hne (by simpa [anchorShift, anchorAbsDist] using hlt) with e | e
      · left
        have := congrArg Multiplicative.toAdd e
        simpa using this
      · right
        have := congrArg Multiplicative.toAdd e
        simp only [toAdd_ofAdd, toAdd_inv] at this
        exact this
    have k1 := key 1 one_ne_zero (by norm_num)
    have k2 := key 2 two_ne_zero (by norm_num)
    omega

/-- 锚点：$0$ 与邻点 $2$ 共处于以 $1$ 为心、半径 $1$ 的球面上，$0$、$2$ 都在球面上不算在球内，成立；半径上限取 $1/2$ 时不成立。 -/
theorem supportBallsOf_anchor :
    SupportBallsOf (N := fun _ : Unit => Unit) anchorAbsDist (fun _ => 0) (fun _ _ => 2) {0, 2} 1 ∧
      ¬ SupportBallsOf (N := fun _ : Unit => Unit) anchorAbsDist (fun _ => 0) (fun _ _ => 2) {0, 2} (1 / 2) := by
  constructor
  · intro _ _
    refine ⟨1, 1, le_rfl, by norm_num [anchorAbsDist], by norm_num [anchorAbsDist], fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [anchorAbsDist]
  · intro h
    obtain ⟨c, ρ, hρ, h0, h2, -⟩ := h () ()
    simp only [anchorAbsDist, sub_zero] at h0 h2
    have t := abs_sub_le (0 : ℝ) c 2
    rw [abs_sub_comm 0 c, sub_zero, h0, h2] at t
    norm_num at t
    linarith

/-- 锚点：两个基点 $0$、$1$ 相距恰为 $1$，阈值 $1$ 时成立。 -/
theorem separatedOf_anchor : SeparatedOf (fun (_ : Unit) (x : ℝ) => x) anchorAbsDist ![(0 : ℝ), 1] 1 := by
  intro v w hvw _
  fin_cases v <;> fin_cases w <;> simp_all [anchorAbsDist]

/-- 锚点：步长 $1$ 的平移群里长度取 $|n|$，下界 $1$ 成立，$3/2$ 不成立。 -/
theorem systoleOf_anchor :
    SystoleOf (fun _ : Multiplicative ℤ => False) (fun g => |((Multiplicative.toAdd g : ℤ) : ℝ)|) 1 ∧
      ¬ SystoleOf (fun _ : Multiplicative ℤ => False) (fun g => |((Multiplicative.toAdd g : ℤ) : ℝ)|) (3 / 2) := by
  constructor
  · intro g hg _
    have hn : Multiplicative.toAdd g ≠ 0 := fun e => hg (by rw [← ofAdd_toAdd g, e]; rfl)
    have h1 : (1 : ℤ) ≤ |Multiplicative.toAdd g| := Int.one_le_abs hn
    have h2 : (1 : ℝ) ≤ ((|Multiplicative.toAdd g| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs] at h2
  · intro h
    have := h (Multiplicative.ofAdd 1) (by decide) (fun h => h)
    norm_num at this

/-- 锚点：高度函数取恒等、群平凡时，高度恰为 $1$ 的点不在 $z=1$ 的深部，高度 $2$ 的点在。 -/
theorem deepLiftOf_anchor :
    (1 : ℝ) ∉ DeepLiftOf (fun (_ : Unit) (x : ℝ) => x) id 1 ∧ (2 : ℝ) ∈ DeepLiftOf (fun (_ : Unit) (x : ℝ) => x) id 1 := by
  refine ⟨fun ⟨_, h⟩ => lt_irrefl _ h, ⟨(), by norm_num⟩⟩

/-- 锚点：$S=\{0\}$、阈值 $1$；只要求覆盖 $|x|<1/2$ 的点时成立，要求覆盖 $|x|<2$ 的点时不成立（$x=3/2$）。 -/
theorem netCoversOf_anchor :
    NetCoversOf {(0 : ℝ)} (fun x => |x| < 1 / 2) anchorAbsDist 1 ∧
      ¬ NetCoversOf {(0 : ℝ)} (fun x => |x| < 2) anchorAbsDist 1 := by
  constructor
  · intro x hx
    exact ⟨0, rfl, by unfold anchorAbsDist; rw [sub_zero]; linarith⟩
  · intro h
    obtain ⟨y, hy, hd⟩ := h (3 / 2) (by norm_num)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    norm_num [anchorAbsDist] at hd

/-- 锚点：$[0,1]\cap[1,2]$ 的 Lebesgue 测度为 $0$，$[0,2]\cap[1,3]$ 的不为 $0$。 -/
theorem nullInterOf_anchor :
    NullInterOf MeasureTheory.volume (fun _ : Unit => Set.Icc (0 : ℝ) 1) (fun _ : Unit => Set.Icc (1 : ℝ) 2) ∧
      ¬ NullInterOf MeasureTheory.volume (fun _ : Unit => Set.Icc (0 : ℝ) 2) (fun _ : Unit => Set.Icc (1 : ℝ) 3) := by
  constructor
  · intro _ _
    rw [Set.Icc_inter_Icc, Real.volume_Icc]
    norm_num
  · intro h
    have := h () ()
    rw [Set.Icc_inter_Icc, Real.volume_Icc] at this
    norm_num at this

/-- 锚点：同一集合里的两点相距 $1/10$ 也不受约束；两个不同集合 $\{0\}$、$\{1/2\}$ 相距 $1/2<1$ 时不成立。 -/
theorem sphereSepOf_anchor :
    SphereSepOf (fun (_ : Unit) (x : ℝ) => x) (fun _ : Unit => ({0, 1 / 10} : Set ℝ)) anchorAbsDist 1 ∧
      ¬ SphereSepOf (fun (_ : Unit) (x : ℝ) => x) ![({0} : Set ℝ), {1 / 2}] anchorAbsDist 1 := by
  constructor
  · intro _ _ _ h
    exact absurd (Set.image_id' _) h
  · intro h
    have hne : (fun x : ℝ => x) '' ({1 / 2} : Set ℝ) ≠ ({0} : Set ℝ) := by
      rw [Set.image_id']
      intro e
      have : (1 / 2 : ℝ) ∈ ({0} : Set ℝ) := e ▸ rfl
      norm_num at this
    have := h 0 1 () hne 0 rfl (1 / 2) ⟨1 / 2, rfl, rfl⟩
    norm_num [anchorAbsDist] at this

/-- 锚点：球心 $0$、半径 $1$。$S=\{1,5\}$、顶点 $\{1\}$ 时成立；$S=\{1/2\}$（球内有点）时不成立；顶点 $\{5\}$（不在球面上）时不成立。 -/
theorem delaunayExistsOf_anchor :
    DelaunayExistsOf (fun _ : Unit => True) (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => {1}) {1, 5} anchorAbsDist ∧
      ¬ DelaunayExistsOf (fun _ : Unit => True) (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => ∅) {1 / 2} anchorAbsDist ∧
      ¬ DelaunayExistsOf (fun _ : Unit => True) (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => {5}) {1, 5} anchorAbsDist := by
  refine ⟨fun _ _ => ⟨fun y hy => ?_, fun p hp => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rcases hy with rfl | rfl <;> norm_num [anchorAbsDist]
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨Or.inl rfl, by norm_num [anchorAbsDist]⟩
  · have := (h () trivial).1 (1 / 2) rfl
    norm_num [anchorAbsDist] at this
  · have := ((h () trivial).2 5 rfl).2
    norm_num [anchorAbsDist] at this

/-- 锚点：阈值 $s=1$、$z_-=1/2$、$z_+=2$。紧胞半径恰为 $1$、非紧胞半径 $1/2$ 时成立；非紧胞半径恰为 $1$ 时不成立。 -/
theorem delaunaySmallOf_anchor :
    DelaunaySmallOf (fun t : Bool => t = true) (fun _ => (0 : ℝ)) (fun t => if t then 1 else 1 / 2) {10}
        anchorAbsDist 1 (1 / 2) 2 ∧
      ¬ DelaunaySmallOf (fun t : Bool => t = true) (fun _ => (0 : ℝ)) (fun _ => 1) {10} anchorAbsDist 1 (1 / 2) 2 := by
  constructor
  · intro t
    cases t
    · refine ⟨fun h => absurd h (by decide), fun _ => ⟨by norm_num, ?_, fun y hy => ?_⟩⟩
      · have he : (1 : ℝ) - 1 / 2 ≤ Real.exp (-(1 / 2)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ))
          linarith
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        norm_num [anchorAbsDist]
    · exact ⟨fun _ => by norm_num, fun h => absurd rfl h⟩
  · intro h
    have := ((h false).2 (by decide)).1
    norm_num at this

namespace KnotData

variable (D : KnotData)

/-- $V_K$：$M_0=S^3\setminus K$ 的体积。 -/
def volK : ℝ := D.vol 0

/-- $j_N(K)=P_N(K;e^{2\pi i/N})$（原稿第 34 行）。 -/
noncomputable def jN (N : ℕ) : ℂ := jNOf D.coeffP N

/-- 偶色 Turaev–Viro 状态和 $U_r(P;q)$，$q=e^{2\pi ia/r}$（原稿第 97 行）：[6] 定义 2.8 的状态和取 `D` 的理想剖分，
量子整数 $[n]=(q^n-q^{-n})/(q-q^{-1})$。 -/
noncomputable def U (a r : ℕ) : ℂ := stateSumOf D.tetEdge D.faceEdge (qBracket (qOf a r)) r

/-- 外部 $P=M_j$ 的基本群。 -/
abbrev ΓP : Type := D.Γ D.drillCount

/-- $b_1(M_i)=\dim_{\mathbb Q}H_1(M_i;\mathbb Q)$。 -/
noncomputable def b1 (i : ℕ) : ℕ := Module.finrank ℚ (D.H1 i)

/-- 有理同调映射的核 $\ker(\pi_1(M_i)\to H_1(M_i;\mathbb Q))$（原稿第 599 行）。 -/
def kerH (i : ℕ) : Subgroup (D.Γ i) := (D.hur i).ker

/-- $X^n$，$X=$ `pairG₁` 给出的提升轴螺旋元（原稿第 597 行）。 -/
def pairX {i : ℕ} (pr : D.LiftPair i) (n : ℕ) : D.Γ i := D.pairG₁ pr ^ n

/-- $Y^n$，$Y=$ `pairG₂` 给出的提升轴螺旋元（原稿第 597 行）。 -/
def pairY {i : ℕ} (pr : D.LiftPair i) (n : ℕ) : D.Γ i := D.pairG₂ pr ^ n

/-- 引理 8.1 的 $A=XY^{-1}$（原稿第 597 行）。 -/
def kerA {i : ℕ} (pr : D.LiftPair i) (n : ℕ) : D.Γ i := D.pairX pr n * (D.pairY pr n)⁻¹

/-- 引理 8.1 的 $Y^{-1}AY$，即 $Y^{-1}X$（原稿第 597 行）。 -/
def kerB {i : ℕ} (pr : D.LiftPair i) (n : ℕ) : D.Γ i := (D.pairY pr n)⁻¹ * D.kerA pr n * D.pairY pr n

/-- $d(X^nx,Y^nx)$，$x$ 是公垂中点（原稿第 599 行）。 -/
noncomputable def dispFwd {i : ℕ} (pr : D.LiftPair i) (n : ℕ) : ℝ :=
  dist (D.pairX pr n • D.midPt pr) (D.pairY pr n • D.midPt pr)

/-- $d(X^{-n}x,Y^{-n}x)$（原稿第 599 行）。 -/
noncomputable def dispBwd {i : ℕ} (pr : D.LiftPair i) (n : ℕ) : ℝ :=
  dist ((D.pairX pr n)⁻¹ • D.midPt pr) ((D.pairY pr n)⁻¹ • D.midPt pr)

/-- 群元素 $g$ 在 $\partial\mathbb H^3$ 上的不动点集。 -/
def fixSet {i : ℕ} (g : D.Γ i) : Set D.Bdry := MulAction.fixedBy D.Bdry g

/-- 外部 $P$ 的腰长 $W$。 -/
noncomputable def waist : ℝ := waistOf (D.cusps D.drillCount)

/-- 顶层网点个数 $b$。 -/
def topNum : ℕ := topNumOf D.topCusp

/-- 两个邻点的双曲距离（原稿第 728 行），取两个提升之间的距离。 -/
noncomputable def nbrDist {v : D.NetPt} (h₁ h₂ : D.Nbr v) : ℝ := dist (D.nbrPt h₁) (D.nbrPt h₂)

/-- 例外图：两个邻点距离严格小于 $s$ 时连边（原稿第 736 行）。 -/
noncomputable def excGraph (v : D.NetPt) : SimpleGraph (D.Nbr v) := excGraphOf (fun h₁ h₂ : D.Nbr v => D.nbrDist h₁ h₂) sepS

/-- 例外图的连通分量个数（原稿第 736 行「连续轨道链」的个数）。 -/
noncomputable def chainCount (v : D.NetPt) : ℕ := chainCountOf (D.excGraph v)

/-- 例外图第 $i$ 个连通分量的点数。 -/
noncomputable def chainSize (v : D.NetPt) (i : Fin (D.chainCount v)) : ℕ := chainSizeOf (D.excGraph v) i

/-- 网的提升：各网点提升在 $\Gamma_P$ 下的轨道之并（原稿第 714 行「网」）。 -/
def NetLift : Set D.HPt := orbitUnionOf (fun (γ : D.ΓP) (x : D.HPt) => γ • x) D.netBase

/-- 「$\Gamma_P$ 中在网的每个点处位移小于 $s$ 的非平凡元至多为本原元 $g$ 与 $g^{-1}$」（原稿第 720 行）。 -/
def ShortCyclic : Prop :=
  ShortCyclicOf (fun (g : D.ΓP) (x : D.HPt) => g • x) (fun x y : D.HPt => dist x y) D.NetLift D.IsParabolic sepS

/-- 「每个邻点都落在某颗半径至多为 $s$ 的空支撑球上」（原稿第 718 行）。 -/
def SupportBalls : Prop :=
  SupportBallsOf (N := D.Nbr) (fun x y : D.HPt => dist x y) D.netBase (fun v (h : D.Nbr v) => D.nbrPt h) D.NetLift sepS

/-- 「不同网点的提升，与任一覆盖变换的像，相距至少 $s$」（原稿第 714 行「$s$-分离网」）。 -/
def NetSeparated : Prop :=
  SeparatedOf (fun (γ : D.ΓP) (x : D.HPt) => γ • x) (fun x y : D.HPt => dist x y) D.netBase sepS

/-- 「非平凡非抛物元的平移长至少为 $L$」（原稿第 700 行「闭测地线长度均不小于 $L$」）。 -/
def Systole : Prop := SystoleOf D.IsParabolic D.transLen lenL

/-- 尖点 $c$ 的深部：某个 $\Gamma_P$ 平移之后尖点 $c$ 的高度大于 $z_+$ 的点（原稿第 782 行）。 -/
noncomputable def DeepLift (c : D.Cusp) : Set D.HPt := DeepLiftOf (fun (γ : D.ΓP) (x : D.HPt) => γ • x) (D.horoHeight c) zPlus

/-- 「不在任何深部里的点，离某个网点的提升小于 $s$」（原稿第 714 行「紧部覆盖由网的极大性保证」，深部除外）。 -/
def NetCovers : Prop :=
  NetCoversOf D.NetLift (fun x => ∀ c : D.Cusp, x ∉ D.DeepLift c) (fun x y : D.HPt => dist x y) sepS

/-- 「核心区域与深部在 $P$ 里的测度为零的交」（原稿第 782 行）。 -/
def DeepDisjoint : Prop := NullInterOf D.volP D.coreRegion D.deepRegion

/-- 尖点 $c$ 的基准顶层极限球面：尖点 $c$ 的高度为 $1$ 的点（整个极限球面）。 -/
def TopSphere (c : D.Cusp) : Set D.HPt := {x | D.horoHeight c x = 1}

/-- 「不同顶层极限球的提升之间距离至少为 $s$」（原稿第 704 行）。 -/
def TopSep : Prop :=
  SphereSepOf (fun (γ : D.ΓP) (x : D.HPt) => γ • x) D.TopSphere (fun x y : D.HPt => dist x y) sepS

/-- DeBlois 给出的部分（原稿第 716 行「每个紧三维胞均有……空外接球（球内不含网点，胞顶点均在球面上）」）：
紧胞的外接球内部不含网点提升，胞顶点是网点提升且在球面上。非紧胞的球由作者构造，见 `ConstructionFacts.noncompact_cell`。 -/
def DelaunayExists : Prop :=
  DelaunayExistsOf D.cellCompact D.cellCenter D.cellRad D.cellVert D.NetLift (fun x y : D.HPt => dist x y)

/-- 原稿第 716 行的结论：紧胞的外接球半径不超过 $s$；非紧胞的球半径小于 $s$、底端（球心高度 $z_+$ 乘 $e^{-r}$）在 $z_-$ 以上，
且内部不含网点提升。 -/
def DelaunaySmall : Prop :=
  DelaunaySmallOf D.cellCompact D.cellCenter D.cellRad D.NetLift (fun x y : D.HPt => dist x y) sepS zMinus zPlus

/-- 尖点 $c$ 的平移格：基 $(W,0)$、$(\tau,H)$（原稿第 706 行）。 -/
noncomputable def cuspLat (c : D.Cusp) : AddSubgroup (ℝ × ℝ) := AddSubgroup.closure {(D.waist, 0), (D.latTau c, D.latH c)}

/-- 四面体第 $i$ 条棱的两个角（编号）：$(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)$。 -/
def slotEnds : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- 混合剖分的边是有限边：两端都是有限网点。 -/
def IsFinEdge (e : D.MEdge) : Prop := (D.edgeEnds e).1.isLeft = true ∧ (D.edgeEnds e).2.isLeft = true

open Classical in
/-- 森林里的有限边（原稿第 766 行「其余 $m-b$ 个非顶层点……每点向低一层选一条有限边」）。 -/
noncomputable def forestFin : Finset D.MEdge := D.forest.filter D.IsFinEdge

/-- 四面体 $t$ 里被选中的有限棱，看成 $t$ 的四个角上的图。 -/
def selGraph (t : D.Tet) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => ∃ i, slotEnds i = (a, b) ∧ D.tetEdgeM t i ∈ D.forestFin

open Classical in
/-- 含选中边（有限或理想）的四面体（原稿第 766 行）。 -/
noncomputable def killedTets : Finset D.Tet := Finset.univ.filter fun t => ∃ i, D.tetEdgeM t i ∈ D.forest

/-- 两邻点方向的夹角 $\vartheta$。 -/
noncomputable def nbrAngle {v : D.NetPt} (h₁ h₂ : D.Nbr v) : ℝ :=
  InnerProductGeometry.angle (D.nbrPos h₁) (D.nbrPos h₂)

/-- 例外边数：距离严格小于 $s$ 的邻点对数（原稿第 736 行）。 -/
noncomputable def excEdgeCount (v : D.NetPt) : ℕ := excEdgeCountOf (fun h₁ h₂ : D.Nbr v => D.nbrDist h₁ h₂) sepS

/-- 原稿第 706 行「调整整数 $i\pmod n$……必可在长 $p/2$ 的闭弧内选得使其距 $p\mathbb Z$ 之距离 $u\in[p/4,p/2]$」：
整数 $i<n$ 满足这个条件（$p=W/3$，$n=\lfloor H/a\rfloor$）。 -/
def TopShiftOK (c : D.Cusp) (i : ℕ) : Prop :=
  i < (⌊D.latH c / latA⌋).toNat ∧ ∃ m : ℤ,
    D.waist / 3 / 4 ≤ |D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
        i * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)) - m * (D.waist / 3)| ∧
    |D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
        i * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)) - m * (D.waist / 3)| ≤ D.waist / 3 / 2

open Classical in
/-- 构造里选定的整数 $i$：有满足 `TopShiftOK` 的 $i$ 时取其中一个，否则取 $0$。 -/
noncomputable def topShift (c : D.Cusp) : ℕ := if h : ∃ i, D.TopShiftOK c i then Classical.choose h else 0

/-- 尖点 $c$ 的顶层网点在高度 $1$ 的平坦平面里的提升：超晶格，基为 $(p,0)$ 与 $((\tau+ip)/n,H/n)$
（原稿第 706 行），$i$ 取 `topShift c`。 -/
noncomputable def topLattice (c : D.Cusp) : Set (ℝ × ℝ) :=
  latticeOf (D.waist / 3, 0)
    (D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
        D.topShift c * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)),
      D.latH c / ((⌊D.latH c / latA⌋).toNat : ℝ))

/-- 尖点 $c$ 的顶层超晶格，与 `topLattice` 同基：$(p,0)$、$((\tau+ip)/n,H/n)$（原稿第 706 行）。 -/
noncomputable def superLat (c : D.Cusp) : AddSubgroup (ℝ × ℝ) :=
  AddSubgroup.closure {(D.waist / 3, 0),
    (D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
        D.topShift c * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)),
      D.latH c / ((⌊D.latH c / latA⌋).toNat : ℝ))}

/-- 顶层网点的平面覆盖半径的平方（原稿第 706 至 709 行）。 -/
noncomputable def planarCovSq (c : D.Cusp) : ℝ := covRadSq (D.topLattice c)

/-- 原稿第 714 行「整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」，在上半空间模型里陈述。 -/
def BandCovered : Prop := ∀ (c : D.Cusp) (w : ℝ × ℝ) (z : ℝ), zMinus ≤ z → z ≤ zPlus →
  ∃ w₀ ∈ D.topLattice c, uhsDist (w, z) (w₀, 1) < sepS

/-- 混合剖分的四面体数 $M$。 -/
def mixedTetra : ℕ := Fintype.card D.Tet

open Classical in
/-- 有限网点 $v$ 处的四面体角数（按入射重数计，同一四面体的几个角可落在同一点），即 $v$ 的链环的三角形数。 -/
noncomputable def linkTris (v : D.NetPt) : ℕ :=
  (Finset.univ.filter fun x : D.Tet × Fin 4 => D.cornerAt x.1 x.2 = Sum.inl v).card

open Classical in
/-- 尖点 $c$ 的理想顶点处的四面体角数，即该尖点链环的三角形数。 -/
noncomputable def cuspLinkTris (c : D.Cusp) : ℕ :=
  (Finset.univ.filter fun x : D.Tet × Fin 4 => D.cornerAt x.1 x.2 = Sum.inr c).card

/-- 含理想顶点的四面体个数。 -/
noncomputable def idealTetCount : ℕ :=
  (Finset.univ.filter fun t : D.Tet => ∃ i, (D.cornerAt t i).isRight).card

/-- 四面体 $t$ 落在理想顶点的角数。 -/
def idealCorners (t : D.Tet) : ℕ := (Finset.univ.filter fun i : Fin 4 => (D.cornerAt t i).isRight).card

end KnotData

/-! ### 前提里用到的谓词 -/

/-- 子群 $H\le\Gamma_i$ 的 Margulis 数至少为 $\mu$，用位移形式（原稿第 599 行的说法）：$H$ 中两个不交换元素在任一点的位移不同时小于 $\mu$。
文献（Futer–Purcell–Schleimer 定义 1.4）用薄部形式：$\epsilon$-薄部的每个分支是管或尖点。位移形式由薄部形式推出：
两元在 $x$ 处位移都小于 $\epsilon<\mu(M)$ 时，它们都保持薄部原像里含 $x$ 的分支，该分支的稳定子是阿贝尔群，所以两元交换。 -/
def MargulisSub (D : KnotData) {i : ℕ} (H : Subgroup (D.Γ i)) (μ : ℝ) : Prop :=
  MargulisAtOf (fun g h : H => Commute (g : D.Γ i) h) (fun (g : H) (x : D.HPt) => dist ((g : D.Γ i) • x) x) μ

/-- $\Gamma_P$ 里在一点位移都小于 $\mu$ 的两个元素交换。 -/
def ShortCommuteP (D : KnotData) (μ : ℝ) : Prop :=
  ShortCommuteOf (fun g h : D.ΓP => Commute g h) (fun (g : D.ΓP) (x : D.HPt) => dist (g • x) x) μ

/-- 命题 2.1 对一个固定的 $a$ 的假设，取 `D.sixj`。 -/
def SixjBoundAt (D : KnotData) (c : ℝ) (a : ℕ) (Ca ba : ℝ) (r₀ : ℕ) : Prop := SixjBoundAtOf D.sixj c a Ca ba r₀

/-! ### 标准事实

教科书里的一般结果，按一般形式陈述；每个字段的注释写「标准事实」与一个出处。原稿套用这些结果算出的具体式子
（覆盖半径公式代入参数、透镜面积、球冠并的面积估计、四面体角的双计数）不在这里，写成 `Proposition91.lean` 里的定理，
从这些字段照原稿的步骤推出。平面晶格与单位球面的具体对象见 `GeomStandardDefs.lean`。球面透镜没有在 Lean 里构造，
以 `KnotData` 的数据（`lensExt`、`lensArc` 等）代表，字段断言 Gauss–Bonnet 公式、边角关系、小圆的弧长与测地曲率对这些
数据成立；透镜面积 $O$ 不在任何字段里，由 `lens_overlap` 推出。三角剖分以不透明谓词 `IsSphereTriangulation`、
`IsTorusTriangulation` 代表，这里只写面数公式的一般形式，「链环是这样的三角剖分」是 `ConstructionFacts` 的字段。 -/

open Classical Pointwise in
/-- 第 8、9 节用到的标准事实，连同第 9 节第一步钻孔与尖点计数、晶格与拓扑的标准事实。 -/
structure GeomStandard (D : KnotData) : Prop where
  /-- 标准事实（平面晶格的覆盖半径）：以 $b_1,b_2$ 为基的平面晶格沿对角线 $b_1b_2$ 剖分成全等三角形，平面上每一点落在
  某个三角形里，到它的某个顶点的距离不超过外接圆半径，所以覆盖半径不超过三角形 $(0,b_1,b_2)$ 的外接圆半径。
  对任意基成立，不要求三角形不钝；三角形不钝时等号成立（Delaunay 三角形）。出处：J. H. Conway, N. J. A. Sloane,
  *Sphere Packings, Lattices and Groups*，第 2 章（覆盖半径与 Delaunay 胞的外接球），节号待查。
  `lattice_covers_circumradius` 另有 Lean 证明，只供玩具模型用。 -/
  lattice_cover : ∀ b₁ b₂ : ℝ × ℝ, b₁.1 * b₂.2 - b₁.2 * b₂.1 ≠ 0 →
    CoversWithin (latticeOf b₁ b₂) (triCircumRadSq b₁ b₂)
  /-- 标准事实：单位球面的面积为 $4\pi$（`sphereArea_univ` 已证）。 -/
  sphere_area : sphereArea Set.univ = ENNReal.ofReal (4 * π)
  /-- 标准事实：单位球面上的球冠面积公式，与纽结数据无关，见 `SphereCapArea`。 -/
  sphere_cap : SphereCapArea
  /-- 标准事实：冠心角距不小于 $2\alpha$ 的两个角半径 $\alpha$ 的球冠内部不交，交集面积为 $0$（球面距离的三角不等式；
  `sphCap_inter_eq_empty` 已证）。 -/
  cap_inter_null : ∀ e f : EuclideanSpace ℝ (Fin 3), e ≠ 0 → f ≠ 0 → ∀ α : ℝ, 0 ≤ α →
    2 * α ≤ InnerProductGeometry.angle e f → sphereArea (sphCap e α ∩ sphCap f α) = 0
  /-- 标准事实（面积在旋转下不变）：两个角半径 $\alpha=\arcsin U$ 的球冠的交集面积只依赖冠心角距，
  这个函数就是 `capOverlap`。出处：球面面积测度的旋转不变性，见 W. Rudin, *Real and Complex Analysis*，第 8 章，节号待查。 -/
  cap_inter_eq : ∀ e f : EuclideanSpace ℝ (Fin 3), e ≠ 0 → f ≠ 0 →
    sphereArea (sphCap e (Real.arcsin capU) ∩ sphCap f (Real.arcsin capU)) =
      ENNReal.ofReal (D.capOverlap (InnerProductGeometry.angle e f))
  /-- 标准事实（Gauss–Bonnet 公式，单位球面上 $K=1$）：单连通区域的面积、边界测地曲率积分与各角外转角之和为 $2\pi$。
  这里用于冠心角距 $\vartheta\in(0,2\alpha)$ 时两球冠的交集：边界是两段小圆弧，有两个角点。出处：M. P. do Carmo,
  *Differential Geometry of Curves and Surfaces*，第 4-5 节（Gauss–Bonnet 定理）。 -/
  gauss_bonnet_lens : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 2 * Real.arcsin capU →
    D.capOverlap ϑ + 2 * D.lensArcCurv ϑ + 2 * D.lensExt ϑ = 2 * π
  /-- 标准事实：单位球面上角半径 $\alpha$ 的小圆是半径 $\sin\alpha$ 的圆，张角 $\varphi$ 的弧长为 $\varphi\sin\alpha$。
  出处同上，第 4-4 节（节号待查）。 -/
  small_circle_length : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 2 * Real.arcsin capU →
    D.lensArcLen ϑ = Real.sin (Real.arcsin capU) * D.lensArc ϑ
  /-- 标准事实：单位球面上角半径 $\alpha$ 的小圆的测地曲率恒为 $\cot\alpha$，所以弧上的测地曲率积分等于 $\cot\alpha$ 乘弧长。
  出处同上，第 4-4 节（节号待查）。 -/
  small_circle_curvature : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 2 * Real.arcsin capU →
    D.lensArcCurv ϑ = Real.cos (Real.arcsin capU) / Real.sin (Real.arcsin capU) * D.lensArcLen ϑ
  /-- 标准事实（直角球面三角形的边角关系，Napier 法则）：斜边 $c$、直角边 $a$ 时，$a$ 的对角 $A$ 满足 $\sin A=\sin a/\sin c$。
  这里用于冠心、透镜角点、两冠心连线中点构成的三角形：直角在中点，斜边 $\alpha$，直角边 $\vartheta/2$，$A$ 是角点处的角。
  出处：I. Todhunter, *Spherical Trigonometry*，直角三角形一章（节号待查）。 -/
  right_triangle_sin : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 2 * Real.arcsin capU →
    0 ≤ D.lensHalfCorner ϑ ∧ D.lensHalfCorner ϑ ≤ π / 2 ∧
      Real.sin (D.lensHalfCorner ϑ) = Real.sin (ϑ / 2) / Real.sin (Real.arcsin capU)
  /-- 标准事实（同上）：斜边 $c$、直角边 $a$ 时，$a$ 与斜边的夹角 $B$ 满足 $\cos B=\tan a/\tan c$；用于同一三角形，
  $B$ 是冠心处的角。出处同上。 -/
  right_triangle_cos : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 2 * Real.arcsin capU →
    0 ≤ D.lensHalfCenter ϑ ∧ D.lensHalfCenter ϑ ≤ π / 2 ∧
      Real.cos (D.lensHalfCenter ϑ) = Real.tan (ϑ / 2) / Real.tan (Real.arcsin capU)
  /-- 标准事实（Euler 公式的推论）：$p$ 个顶点的二维球面三角剖分有 $2p-4$ 个三角形。出处：M. A. Armstrong,
  *Basic Topology*，第 7 章（节号待查）。 -/
  sphere_triangulation_faces : ∀ p f : ℕ, D.IsSphereTriangulation p f → f + 4 = 2 * p
  /-- 标准事实（Euler 公式的推论）：$p$ 个顶点的环面三角剖分有 $2p$ 个三角形。出处同上。 -/
  torus_triangulation_faces : ∀ p f : ℕ, D.IsTorusTriangulation p f → f = 2 * p
  /-- 标准事实（Poincaré 球模型的距离公式，原稿第 728 行「结合 Poincaré 距离公式」）：以任一点 $o$ 为原点的 Poincaré 球坐标里，
  $\sinh(d(x,y)/2)=|x-y|/\sqrt{(1-|x|^2)(1-|y|^2)}$。以 $P$ 双曲为条件（$P$ 双曲是本文推出的结论，不作无条件给定）。
  出处：J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*，第 4.5 节（节号待查）。 -/
  ball_dist : D.hypM D.drillCount → ∀ o x y : D.HPt,
    Real.sinh (dist x y / 2) =
      ‖D.ballCoord o x - D.ballCoord o y‖ /
        Real.sqrt ((1 - ‖D.ballCoord o x‖ ^ 2) * (1 - ‖D.ballCoord o y‖ ^ 2))
  /-- 标准事实（原稿第 700 行「经 $j$ 次后流形有 $j+1$ 个尖点」的起点）：纽结外部有一个尖点。 -/
  cusps_zero : D.cusps 0 = 1
  /-- 标准事实（钻去一条简单闭测地线多一个尖点，原稿第 700 行）：$i<j$ 时钻孔一次，尖点数加一。 -/
  cusps_drill : ∀ i < D.drillCount, D.cusps (i + 1) = D.cusps i + 1
  /-- 标准事实（原稿第 674 行隐含）：所钻的闭测地线有正的最大嵌入管半径，管是嵌入的，所以测地线是简单的。
  原稿没有单独写出「简单」，第 680 行引 Gabai–Meyerhoff–Milley 时用到它。 -/
  drilled_simple : ∀ i < D.drillCount, 0 < D.tube i → D.drillSimple i
  /-- 标准事实（原稿第 650 行「因此最大嵌入管半径 $R\ge r_0$」）：最大嵌入管半径等于各对提升轴半距的下确界，原稿默认。 -/
  tube_ge_of_pairs : ∀ i < D.drillCount, ∀ ρ : ℝ, (∀ pr : D.LiftPair i, ρ < D.pairR pr) → ρ ≤ D.tube i
  /-- 标准事实（原稿第 704 行默认）：能同时嵌入的腰长往下封闭，更小的极限球照样嵌入。 -/
  embeds_mono : ∀ w w' : ℝ, D.cuspEmbeds w → 0 < w' → w' ≤ w → D.cuspEmbeds w'
  /-- 标准事实（二维晶格的 Gauss 约化基，原稿第 706 行「取其平坦晶格基 $(W,0)$ 与 $(\tau,H)$，满足 $|\tau|\le W/2$、$H\ge\sqrt3W/2$」）：
  基满足 $|\tau|\le W/2$；$H\ge\sqrt3W/2$ 由它与 $\tau^2+H^2\ge W^2$ 推出，原稿未写这一步。 -/
  reduced_basis : ∀ c : D.Cusp, |D.latTau c| ≤ D.waist / 2 ∧ Real.sqrt 3 * D.waist / 2 ≤ D.latH c
  /-- 标准事实（原稿第 718 行「$P$ 不可约可定向」）：完备双曲流形的普适覆盖是 $\mathbb H^3$，故不可约；$S^3$ 里链环的外部可定向。
  字段以 $P$（即 $M_j$）双曲为条件：不可约依赖双曲性。$P$ 双曲由 `Proposition91.lean` 的 `s4c_hypM_le` 推出，不作为前提。
  原稿只断言。出处待查。 -/
  irreducible_orientable : D.hypM D.drillCount → D.irredOrient
  /-- 标准事实（Hurewicz 定理与万有系数：$H_1(M;\mathbb Q)=\pi_1^{\rm ab}\otimes\mathbb Q$，所以 $\pi_1$ 的像张成全空间）。
  出处：Hatcher, *Algebraic Topology*，定理 2A.1，节号待核。 -/
  hur_span : ∀ i ≤ D.drillCount,
    Submodule.span ℚ (Set.range fun g : D.Γ i => Multiplicative.toAdd (D.hur i g)) = ⊤
  /-- 标准事实（原稿第 599 行「对应无穷体积覆盖」）：指数为 $0$（无穷）的子群对应无穷次覆盖，体积无穷；
  体积的有限与正性要用 $M_i$ 是有限体积双曲流形。以 $M_i$ 双曲为条件（`Proposition91.lean` 的 `s4c_hypM_le` 推出，不作无条件给定）。出处待查。 -/
  infVol_of_index : ∀ i ≤ D.drillCount, D.hypM i → ∀ H : Subgroup (D.Γ i), H.index = 0 → D.InfVol i H
  /-- 标准事实（原稿第 595 行「紧核 Euler 示性数为 $0$」，边界全是环面）：$b_0-b_1+b_2-b_3=0$。出处待查。 -/
  core_euler : ∀ i ≤ D.drillCount, D.coreB0 i + D.coreB2 i = D.b1 i + D.coreB3 i
  /-- 标准事实（紧核连通）。出处待查。 -/
  core_b0 : ∀ i ≤ D.drillCount, D.coreB0 i = 1
  /-- 标准事实（紧核的边界非空，三维流形的 $H_3$ 为零）。出处待查。 -/
  core_b3 : ∀ i ≤ D.drillCount, D.coreB3 i = 0
  /-- 标准事实（原稿第 595 行「由同调长正合列，边界基本类在二阶有理同调中张成 $k-1$ 维空间」）：$k\le b_2+1$。出处待查。 -/
  boundary_span : ∀ i ≤ D.drillCount, D.cusps i ≤ D.coreB2 i + 1
  /-- 标准事实（原稿第 597 行「二者不交换」，作者只写了结论、没写理由）：无挠离散群里交换的非平凡斜驶元同轴，
  两条提升轴不同，所以 $X^n$ 与 $Y^n$ 不交换。以 $M_i$ 双曲为条件（无挠离散群的前提；$M_i$ 双曲是本文推出的结论，不作无条件给定）。
  出处待查（候选 Ratcliffe 第 5.5 节）。 -/
  pair_noncomm : ∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    ¬ Commute (D.pairX pr n) (D.pairY pr n)
  /-- 标准事实（无挠离散群里交换的非平凡元不动点集相同），以原稿第 597 行套用的 $A$、$B=Y^{-1}AY$ 陈述。
  以 $M_i$ 双曲为条件（同上）。出处待查。 -/
  commute_fix : ∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    Commute (D.kerA pr n) (D.kerB pr n) → D.fixSet (D.kerB pr n) = D.fixSet (D.kerA pr n)
  /-- 标准事实（原稿第 597 行「双曲元轴稳定子与抛物元不动点稳定子皆为阿贝尔群」），以作者套用的 $Y^{-1}$ 与 $A$ 陈述。
  以 $M_i$ 双曲为条件（同上）。出处待查。 -/
  fix_stab_commute : ∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    (D.pairY pr n)⁻¹ • D.fixSet (D.kerA pr n) = D.fixSet (D.kerA pr n) →
      Commute (D.pairY pr n)⁻¹ (D.kerA pr n)
  /-- 标准事实（原稿第 597、601、607 行）：轴对可用等距放到 `HyperboloidModel.lean` 的标准位置，$Y=\rho X\rho^{-1}$，
  双曲面模型距离 $\cosh d=-\langle u,v\rangle$。只取证明链用到的方向（$\le$），参数取值范围是放置时的约定。
  以 $M_i$ 双曲为条件（双曲面模型是双曲三维空间的模型，同上）。出处待查。 -/
  model_placement : ∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    0 ≤ D.pairR pr ∧ 0 ≤ D.pairTheta pr ∧ D.pairTheta pr ≤ π ∧ 0 ≤ D.pairP pr ∧ D.pairP pr ≤ π ∧
    Real.cosh (D.dispFwd pr n) ≤ -lorentzInner (helixPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
        (halfTurn (D.pairP pr) *ᵥ helixPt n (D.len i) (D.pairTheta pr) (D.pairR pr)) ∧
    Real.cosh (D.dispBwd pr n) ≤ -lorentzInner (helixInvPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
        (halfTurn (D.pairP pr) *ᵥ helixInvPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
  /-- 标准事实加构造（原稿第 782 行）：上半空间体积元 $dx\,dy\,dz/z^3$；深部是晶格基本域（面积 $WH$）乘 $(z_+,\infty)$。
  以 $P$ 双曲为条件（体积元 $dx\,dy\,dz/z^3$ 是 $P$ 的双曲体积元；$P$ 双曲是本文推出的结论，不作无条件给定）。 -/
  deep_vol : D.hypM D.drillCount → ∀ c : D.Cusp, D.deepVol c = D.waist * D.latH c * ∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)
  /-- 标准事实（原稿第 728 行「$0<b\le c\le\tanh s$」的来源，Poincaré 球模型原点处的距离公式）：
  以 $o$ 为原点的 Poincaré 球坐标的欧氏模长是 $\tanh(d(o,x)/2)$。以 $P$ 双曲为条件。
  出处：J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*，第 4.5 节（节号待查）。 -/
  ball_norm : D.hypM D.drillCount → ∀ o x : D.HPt, ‖D.ballCoord o x‖ = Real.tanh (dist o x / 2)
  /-- 标准事实（原稿第 728 行「支撑 $v$ 与 $cf$ 的空球在该模型中为过原点的欧氏球」）：以 $o$ 为原点，以 $c$ 为心、
  半径 $\rho=d(c,o)$ 的双曲球是过原点的欧氏球，其直径向量 $w$ 满足 $|w|=\tanh\rho$；点 $x$ 在球内当且仅当 $|x|^2<x\cdot w$，
  在球面上当且仅当 $|x|^2=x\cdot w$。以 $P$ 双曲为条件。出处：Ratcliffe，第 4.5 节（节号待查）。 -/
  ball_sphere : D.hypM D.drillCount → ∀ o c : D.HPt, ∃ w : EuclideanSpace ℝ (Fin 3),
    ‖w‖ = Real.tanh (dist c o) ∧ ∀ x : D.HPt,
      (dist c x < dist c o ↔ ‖D.ballCoord o x‖ ^ 2 < inner ℝ (D.ballCoord o x) w) ∧
      (dist c x = dist c o ↔ ‖D.ballCoord o x‖ ^ 2 = inner ℝ (D.ballCoord o x) w)
  /-- 标准事实（原稿第 736 行「相隔 $j$ 步的两点距离至少为 $|j|L$」的来源）：非平凡双曲元 $g$ 的 $k$ 次幂把任一点移动至少 $|k|\ell(g)$。
  以 $P$ 双曲为条件。出处：Ratcliffe，第 5 章（节号待查）。 -/
  trans_disp : D.hypM D.drillCount → ∀ (g : D.ΓP), g ≠ 1 → ¬ D.IsParabolic g → ∀ (x : D.HPt) (k : ℤ),
    |(k : ℝ)| * D.transLen g ≤ dist x ((g ^ k) • x)
  /-- 标准事实（原稿第 742 行「等号迫使 $w$ 落于 $g$ 轴上」）：$k\ne0$ 时，$g^k$ 对 $x$ 的位移恰为 $|k|\ell(g)$，则 $x$ 在 $g$ 的轴上。
  以 $P$ 双曲为条件。出处：Ratcliffe，第 4.7 节（斜驶元的位移，节号待查）。 -/
  trans_disp_eq : D.hypM D.drillCount → ∀ (g : D.ΓP), g ≠ 1 → ¬ D.IsParabolic g → ∀ (x : D.HPt) (k : ℤ), k ≠ 0 →
    dist x ((g ^ k) • x) = |(k : ℝ)| * D.transLen g → D.OnAxis g x
  /-- 标准事实（原稿第 742 行「$v$ 为 $w,g^8w$ 的中点 $g^4w$」，本文用到的实例）：$x$ 在 $g$ 的轴上时，$g^m$ 沿轴平移 $|m|\ell(g)$，
  所以 $g^mx$ 是 $x$ 与 $g^{2m}x$ 的中点；双曲空间唯一测地，中点唯一：到两端距离都是 $|m|\ell(g)$ 的点只有 $g^mx$。
  以 $P$ 双曲为条件。出处：Ratcliffe，第 1.4 节（唯一测地）与第 4.7 节（节号待查）。 -/
  axis_midpoint : D.hypM D.drillCount → ∀ (g : D.ΓP), g ≠ 1 → ¬ D.IsParabolic g → ∀ x : D.HPt, D.OnAxis g x →
    ∀ (m : ℤ) (y : D.HPt), dist x y = |(m : ℝ)| * D.transLen g → dist y ((g ^ (2 * m)) • x) = |(m : ℝ)| * D.transLen g →
      y = (g ^ m) • x
  /-- 标准事实（原稿第 720 行「若非平凡则必属同一双曲轴的循环稳定子」）：无挠离散群里非平凡非抛物元的中心化子是无穷循环群，
  由一个非抛物元 $k$ 生成。以 $P$ 双曲为条件。出处待查（候选 Ratcliffe 第 5.5 节）。 -/
  centralizer_cyclic : D.hypM D.drillCount → ∀ g : D.ΓP, g ≠ 1 → ¬ D.IsParabolic g →
    ∃ k : D.ΓP, ¬ D.IsParabolic k ∧ ∀ h : D.ΓP, Commute g h → ∃ n : ℤ, h = k ^ n
  /-- 标准事实（原稿第 726 行「改变该极限球的覆盖变换」的另一半：保持极限球面的非平凡元）：无挠离散群里保持一个极限球面的非平凡元
  是抛物元。以 $P$ 双曲为条件。出处待查（候选 Ratcliffe 第 5.5 节）。 -/
  stab_parabolic : D.hypM D.drillCount → ∀ (c : D.Cusp) (γ : D.ΓP), γ ≠ 1 →
    (fun y => γ • y) '' D.TopSphere c = D.TopSphere c → D.IsParabolic γ
  /-- 标准事实（原稿第 720 行「抛物元在高度 $z$ 处的位移」）：在尖点 $c$ 的图卡区域里作水平平移 $b$ 的元素 $p$，
  在全空间是同一个上半空间平移，任一点 $y$ 处位移满足 $\cosh d(y,py)=1+|b|^2/(2z^2)$，$z$ 是 $y$ 的高度。
  以 $P$ 双曲为条件。出处：Ratcliffe，第 4.5、5.5 节（节号待查）。 -/
  para_disp : D.hypM D.drillCount → ∀ (c : D.Cusp) (p : D.ΓP) (b : ℝ × ℝ), (D.cuspRegion c).Nonempty →
    (∀ x ∈ D.cuspRegion c, p • x ∈ D.cuspRegion c ∧
      D.cuspChart c (p • x) = (((D.cuspChart c x).1.1 + b.1, (D.cuspChart c x).1.2 + b.2), (D.cuspChart c x).2)) →
    ∀ y : D.HPt, Real.cosh (dist y (p • y)) = 1 + (b.1 ^ 2 + b.2 ^ 2) / (2 * D.horoHeight c y ^ 2)
  /-- 标准事实（上半空间里高度的对数是 $1$-Lipschitz 函数，即 Busemann 函数的 Lipschitz 性；同 `log_ratio_le_uhsDist`）：
  距离小于 $1$ 的两点，高度之比的对数绝对值不超过距离。以 $P$ 双曲为条件。出处：Ratcliffe，第 4.6 节（节号待查）。 -/
  horo_lip : D.hypM D.drillCount → ∀ (c : D.Cusp) (x y : D.HPt), dist x y < 1 →
    |Real.log (D.horoHeight c x / D.horoHeight c y)| ≤ dist x y
  /-- 标准事实加作者推理（原稿第 704 行「因 $We^{s/2}$ 在两种情形下分别为 $1$ 与 $16/15\le2/\sqrt3$，所选截面（称顶层）界定的
  极限球内部不交，且普适覆盖中不同顶层极限球间距至少为 $s$」）：腰长 $We^{s/2}$ 的截面可同时嵌入时，不同于基准顶层极限球面的
  顶层极限球面上的点，在尖点 $c$ 的高度不超过 $e^{-s}$。从「外扩 $s/2$ 仍嵌入」到「内缩后间距至少为 $s$」这一步（腰长随高度
  反比缩放，外扩 $s/2$ 的极限球高度为 $e^{-s/2}$）是作者的推理，原文没有写出，这里与极限球几何一并给定。以 $P$ 双曲为条件。
  出处：极限球几何，Ratcliffe 第 4.6 节（节号待查）。 -/
  other_top_height : D.hypM D.drillCount → D.cuspEmbeds (D.waist * Real.exp (sepS / 2)) →
    ∀ (c c' : D.Cusp) (γ : D.ΓP), (fun y => γ • y) '' D.TopSphere c' ≠ D.TopSphere c →
      ∀ y ∈ (fun y => γ • y) '' D.TopSphere c', D.horoHeight c y ≤ Real.exp (-sepS)
  /-- 标准事实（极坐标体积公式，原稿第 720 行「核心体积」）：$\operatorname{Vol}(D_v\cap B(v,L))=\int_0^L\Omega_v(x)\sinh^2x\,dx$。
  以 $P$ 双曲为条件。出处：Ratcliffe，第 6 章（节号待查）。 -/
  core_polar : D.hypM D.drillCount → ∀ v : D.NetPt,
    D.coreVol v = ∫ x in (0 : ℝ)..lenL, D.solidAngle v x * Real.sinh x ^ 2
  /-- 标准事实（原稿第 720 行「在距心 $x\ge L/2$ 的球面上，单球缺所占立体角至多为 $2\pi(1-\tanh(L/2)/\tanh x)$」所用的球缺公式）：
  半径 $x$ 的球面上离网点提升 $t$ 比离 $v$ 更近的点满足 $d(v,t)<2x$；每个这样的 $t$ 切去立体角
  $2\pi(1-\tanh(d(v,t)/2)/\tanh x)$ 的球缺（直角三角形 $\cos A=\tanh b/\tanh c$）。所以有限点集 $T$ 包含所有 $d(v,t)<2x$ 的网点提升
  （$v$ 本身除外）时，$\Omega_v(x)\ge4\pi-\sum_{t\in T}2\pi\max\bigl(0,1-\tanh(d(v,t)/2)/\tanh x\bigr)$；截在 $0$ 以后 $T$ 多含点只让下界变弱。
  「$T$ 含所有近的网点」是对原文「至多被两个球缺切去」的具体化，「只有 $g^{\pm1}v$ 切到」留给定理去证。以 $P$ 双曲为条件。
  出处：双曲截面立体角公式，Ratcliffe 第 4 章（节号待查）。 -/
  solid_angle_bound : D.hypM D.drillCount → ∀ (v : D.NetPt) (x : ℝ), 0 < x → x ≤ lenL → ∀ T : Finset D.HPt,
    (∀ y ∈ D.NetLift, y ≠ D.netBase v → dist (D.netBase v) y < 2 * x → y ∈ T) →
    4 * π - ∑ t ∈ T, 2 * π * max 0 (1 - Real.tanh (dist (D.netBase v) t / 2) / Real.tanh x) ≤ D.solidAngle v x
  /-- 标准事实（立体角不超过整个球面，原稿第 726 行「整球」）：$\Omega_v(x)\le4\pi$。以 $P$ 双曲为条件。出处：同上。 -/
  solid_angle_le : D.hypM D.drillCount → ∀ (v : D.NetPt) (x : ℝ), 0 < x → D.solidAngle v x ≤ 4 * π
  /-- 标准事实（极坐标积分的被积函数可积，原稿第 720 行「对体积元 $\sinh^2x\,dx\,d\omega$ 积分」）。以 $P$ 双曲为条件。出处：同上。 -/
  solid_angle_integrable : D.hypM D.drillCount → ∀ v : D.NetPt,
    IntervalIntegrable (fun x => D.solidAngle v x * Real.sinh x ^ 2) MeasureTheory.volume 0 lenL
  /-- 标准事实（商映射，原稿第 782 行「深部与核心球内部不交」所用的投影性质）：两点投影相同当且仅当它们在同一 $\Gamma_P$ 轨道里。
  以 $P$ 双曲为条件。出处：覆盖空间理论（节号待查）。 -/
  proj_eq_iff : D.hypM D.drillCount → ∀ x y : D.HPt, D.proj x = D.proj y ↔ ∃ γ : D.ΓP, γ • x = y
  /-- 标准事实（原稿第 766 行「总和为 $2\pi$」）：几何剖分里绕一条有限边的四面体二面角之和为 $2\pi$。以 $P$ 双曲为条件。
  出处：Thurston 讲义第 4 章（剖分的粘合条件，节号待查）。 -/
  dihedral_sum : D.hypM D.drillCount → ∀ e : D.MEdge, D.IsFinEdge e →
    ∑ x ∈ Finset.univ.filter (fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e), D.dihedral x.1 x.2 = 2 * π

/-- 原稿第 700 行「经 $j$ 次后流形有 $j+1$ 个尖点」：由 `cusps_zero` 与 `cusps_drill` 归纳得出。 -/
theorem GeomStandard.cusps_succ {D : KnotData} (std : GeomStandard D) :
    ∀ i ≤ D.drillCount, D.cusps i = i + 1 := by
  intro i
  induction i with
  | zero => intro _; simp [std.cusps_zero]
  | succ k ih =>
    intro hk
    have hk' : k < D.drillCount := by omega
    rw [std.cusps_drill k hk', ih (by omega)]

/-- 第 2 节用到的纽结理论标准事实，连同链环外部的第二 Betti 数（`KnotData.b2`）。 -/
structure Sec2Standard (D : KnotData) : Prop where
  /-- 标准事实（纽结理论，出处待查）：原稿第 109 行「给 $B$ 的每个分支赋以 $1$ 维平凡表示等价于删去 $B$」。
  证明要有色 Jones 多项式的定义（Reshetikhin–Turaev 构造），本项目与 Mathlib 都没有。节点 ③ 的独立审查指出，
  复数相等比证明链需要的强。量词取原稿用到的范围。 -/
  trivial_color_deletes_B : ∀ a : ℕ, IsPowTwoGe4 a → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N →
    N ≤ (r - 1) / 2 → D.Jmulti a r (Fin.cons N fun _ => 1) = D.Junred a r N
  /-- 标准事实（纽结理论，出处待查）：原稿第 109 行「此时给 $K$ 赋色 $N$ 对应的未约化值为 $[N]P_N(K;q^2)$」。
  证明链只用模，所以写成模的等式，不受归一化里单位模因子的影响。量词取原稿用到的范围。 -/
  unreduced_value : ∀ a : ℕ, IsPowTwoGe4 a → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N →
    N ≤ (r - 1) / 2 → ‖D.Junred a r N‖ = ‖qBracket (qOf a r) N‖ * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖
  /-- 标准事实（链环外部的同调）：$b_2=n-1$，其中 $n$ 是分支数，$n=n_B+1$。原稿第 103 行只写了指数 $n-1$，$b_2=n-1$ 是作者当已知、没写出的中间步；出处待查。 -/
  link_b2 : D.b2 = D.nB

/-! ### 文献定理

文献定理的适用条件（$M_i$ 双曲、骨架是 spine、网是分离网……）由作者结构的字段供给，文献字段只放定理本身。

逐字核过原文（arXiv 版 TeX 源码）的字段：`margulis_log_three`、`margulis_0292`、`tube_area`、`deBlois`、
`boyer_rolfsen_wiest`、`martelli_alm`、`gmm_drill`。只核到转述的字段：`adams`（原文不在 arXiv，核到摘要转述）、
`matveev_ideal`（核到 Francaviglia–Frigerio–Martelli 命题 4.13 证明里的转述，Matveev 原书没读）。只核了 arXiv 版，
期刊版的定理编号没有核；以上核对由节点 ③ 独立审查完成。

Jørgensen 不等式（原稿 [12]）单列为 `jorgensen_ineq`。Hodgson–Kerckhoff 定理 6.2、6.5（[11]）没有单列文献字段：数据里没有闭流形与
Dehn 填充序列，单列的字段不会有引用处。原稿用到它的一处（第 674 至 680 行的体积增量）写成作者字段，
注释写明依赖哪条文献。第 704 行嵌入论证的给定部分是作者断言 `AuthorAssertions.jorgensen_pair`。 -/

/-- 第 2 节引用的文献定理。 -/
structure Sec2Literature (D : KnotData) : Prop where
  /-- Detcherry–Kalfagianni–Yang（原稿 [6] Quantum Topology 2018，arXiv:1701.07818，定理 1.1(2)；原稿第 103 行未写出这一条，作者当已知，出处待查）：
  $r\ge3$ 为奇数、$A$ 为本原 $2r$ 次单位根、$q=A^2$、$t=A^4=q^2$ 时，$TV_r(S^3\setminus L,q)=2^{n-1}(\eta'_r)^2\sum_{1\le\mathbf i\le(r-1)/2}|J_{L,\mathbf i}(t)|^2$，
  其中 $L=K\cup B$ 有 $n=n_B+1$ 个分支，$2^{n-1}=2^{n_B}$，$(\eta'_r)^2=|q-q^{-1}|^2/r$（$|q|=1$）。 -/
  tv_thm11 : ∀ a r : ℕ, Odd r → 3 ≤ r → (∃ A : ℂ, IsPrimitiveRoot A (2 * r) ∧ A ^ 2 = qOf a r) →
    D.TVr a r = 2 ^ D.nB * ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) *
      ∑ i ∈ colorBox D.nB ((r - 1) / 2), ((‖D.Jmulti a r i‖ ^ 2 : ℝ) : ℂ)
  /-- Detcherry–Kalfagianni–Yang（原稿 [6]，定理 2.9；原稿第 103 行）：$TV_r(S^3\setminus L,q)=TV_3\cdot TV'_r$，
  其中 $TV'_r$ 是定义 2.8 的状态和 $U_r(P;q)$（`KnotData.U`）。 -/
  tv_thm29 : ∀ a r : ℕ, Odd r → 3 ≤ r → (∃ A : ℂ, IsPrimitiveRoot A (2 * r) ∧ A ^ 2 = qOf a r) →
    D.TVr a r = D.TV3 * D.U a r
  /-- Detcherry–Kalfagianni–Yang（原稿 [6]，定理 2.9 中的 $TV_3$；原稿第 103 行只写了因子 $2^{n-1}$，$TV_3$ 的值是作者当已知、没写出的中间步，出处待查）：有边界的连通流形 $TV_3=2^{b_2}$。 -/
  tv3_pow : D.TV3 = 2 ^ D.b2
  /-- Garoufalidis–Lê（原稿 [9] Geom. Topol. 2011，命题 6.1、定理 6.3；原稿第 123 行）：存在 $A_0\ge1$ 与 $D'_0>0$，
  $P_N(K;t)$ 的非零项满足 $|k|\le D'_0N^2$，且 $\sum_k|c_{N,k}|\le A_0^N$。 -/
  garoufalidis_le : ∃ A₀ D₀ : ℝ, 1 ≤ A₀ ∧ 0 < D₀ ∧ ∀ N : ℕ, 1 ≤ N →
    (∀ k ∈ (D.coeffP N).support, |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2) ∧
      (D.coeffP N).sum (fun _ c => ‖c‖) ≤ A₀ ^ N

/-- 原稿第 103 行：约去公因子 $2^{n-1}$ 后得 $U_r(P;q)=(\eta'_r)^2\sum_{\mathbf i}|J_{K\cup B,\mathbf i}(q^2)|^2$，即定义 2.8 的状态和。
原稿只写了因子 $2^{n-1}$，没有写出它的来源：由 `tv_thm11`、`tv_thm29` 与 `tv3_pow`、`Sec2Standard.link_b2` 得 $TV_3=2^{n_B}$，两边约去非零的 $2^{n_B}$。 -/
theorem Sec2Literature.dky {D : KnotData} (lit : Sec2Literature D) (s2 : Sec2Standard D) :
    ∀ a r : ℕ, Odd r → 3 ≤ r → (∃ A : ℂ, IsPrimitiveRoot A (2 * r) ∧ A ^ 2 = qOf a r) →
      D.U a r = ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) *
        ∑ i ∈ colorBox D.nB ((r - 1) / 2), ((‖D.Jmulti a r i‖ ^ 2 : ℝ) : ℂ) := by
  intro a r hodd hr hA
  have h1 := lit.tv_thm11 a r hodd hr hA
  have h2 := lit.tv_thm29 a r hodd hr hA
  rw [lit.tv3_pow, s2.link_b2] at h2
  have hne : (2 : ℂ) ^ D.nB ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ hne
  rw [← h2, h1]
  ring

/-- 第 3 节引用的文献定理。 -/
structure Sec3Literature (D : KnotData) : Prop where
  /-- Racah 阶乘公式（原稿 [5] R. Detcherry, E. Kalfagianni, Ann. Sci. ÉNS 2020，arXiv:1705.09964，第 3.1 节式 (4)；
  原稿第 169 至 172 行）：$r\ge3$ 为奇数、$q=e^{2\pi i/r}$（$a=1$）时的量子 $6j$-符号
  $\zeta_r^{-1}(\sqrt{-1})^\lambda\prod_{i=1}^4\Delta(F_i)\sum_{z=\max_iT_i}^{\min_jQ_j}\frac{(-1)^z\{z+1\}!}{\prod_i\{z-T_i\}!\prod_j\{Q_j-z\}!}$，
  $\{n\}=2\sin(2n\pi/r)$。取模并把 $\{n\}$ 换成 $[n]$ 后 $\zeta_r$ 的幂消去，得式 (3.1) 的显式和（上限 $\min_jQ_j$）的模。 -/
  racah : ∀ r : ℕ, 3 ≤ r → Odd r → ∀ col : Fin 6 → ℕ, Admissible r col →
    D.sixj 1 r col = |∑ k ∈ Finset.Icc (kMin col) (qMin col), racahTerm (stepH 1 r) col k|

/-- 第 8、9 节引用的文献定理，连同第 8、9 节用到的标准事实（`std`）。 -/
structure GeomLiterature (D : KnotData) : Prop where
  /-- 第 8、9 节用到的标准事实。 -/
  std : GeomStandard D
  /-- Futer–Purcell–Schleimer（原稿 [8] Geom. Topol. 2022，定理 1.5(3)；原稿第 599、704 行）：
  覆盖 $M_i$ 的子群 $H\le\Gamma_i$ 对应的覆盖 $\mathbb H^3/H$ 体积无穷、或 $H=\Gamma_i$ 且 $\dim H_1(M_i;\mathbb Q)\ge3$ 时，
  $H$ 的 Margulis 数至少为 $\log3$。原定理对双曲三维流形陈述，这里限于覆盖 $M_i$ 的流形，并以 $M_i$ 双曲为条件
  （$M_i$ 双曲是本文推出的结论，`Proposition91.lean` 的 `s4c_hypM_le`，不作无条件给定）。
  FPS 定理 1.5(3) 的证明依赖 tameness，要求基本群有限生成；核 $\ker(\pi_1\to H_1)$ 一般不是有限生成（待查）。
  原稿第 599 行同样对整个核引用。位移形式对两元生成的子群是否仍可得到，待查。 -/
  margulis_log_three : ∀ i ≤ D.drillCount, D.hypM i → ∀ H : Subgroup (D.Γ i),
    (D.InfVol i H ∨ (H = ⊤ ∧ 3 ≤ D.b1 i)) → MargulisSub D H (Real.log 3)
  /-- Futer–Purcell–Schleimer（原稿 [8]，定理 1.5(4)；原稿第 720 行）：$\dim H_1(M_i;\mathbb Q)\ge1$ 时，整个群 $\Gamma_i$ 的 Margulis 数至少为 $0.292$。
  以 $M_i$ 双曲为条件（同 `margulis_log_three`）。 -/
  margulis_0292 : ∀ i ≤ D.drillCount, D.hypM i → 1 ≤ D.b1 i → MargulisSub D (⊤ : Subgroup (D.Γ i)) (292 / 1000)
  /-- 管面积定理（原稿 [8]，定理 4.21；原稿第 652 行）：完备有限体积双曲流形里长 $\ell$ 的闭测地线的最大嵌入管半径 $R$
  满足 $2\pi\ell\ge h_1(R)$。这里对每次钻孔的测地线陈述。同处引用的引理 4.22（$h_1$ 的单峰性）不进前提，
  `tubeH1_unimodal` 已证。 -/
  tube_area : ∀ i < D.drillCount, D.hypM i → tubeH1 (D.tube i) ≤ 2 * π * D.len i
  /-- Adams（原稿 [1] J. London Math. Soc. 1988；原稿第 700 行）：$n$ 尖点双曲流形体积至少为 $nv_3$。
  这里对钻孔序列的每个 $M_i$ 陈述。 -/
  adams : ∀ i ≤ D.drillCount, D.hypM i → (D.cusps i : ℝ) * v3 ≤ D.vol i
  /-- DeBlois（原稿 [4] Math. Proc. Cambridge Philos. Soc. 2018，定理 6.23、推论 6.26；原稿第 716 行）：
  双曲流形里的有限分离网导出等变 Delaunay 分解。 -/
  deBlois : D.hypM D.drillCount → D.NetSeparated → D.DelaunayExists
  /-- Boyer–Rolfsen–Wiest（原稿 [3] Ann. Inst. Fourier 2005，arXiv 版定理 1.1(1) 及其后一段；原稿第 718 行）：
  紧、连通、$P^2$-不可约且 $b_1>0$ 的三维流形的基本群可左序。可定向且不可约蕴含 $P^2$-不可约。$P$ 不紧，
  用于 $P$ 时换成它的紧核（与 $P$ 同伦等价，基本群相同）。 -/
  boyer_rolfsen_wiest : 0 < D.b1 D.drillCount → D.irredOrient → D.leftOrd
  /-- Martelli（原稿 [14] B. Martelli, AGT 2010，定理 7.5；原稿第 774 行）：对每个紧三维流形 $M$，
  $c^{\rm alm}(M)=c(M)$（几乎单 spine 的最少真顶点数等于单 spine 的）。用于 $P$ 的紧核。 -/
  martelli_alm : D.complexityAlm = D.complexity
  /-- Matveev 的定理（原稿第 774 行转引 [7] Francaviglia–Frigerio–Martelli, J. Topol. 2012，命题 4.13 的证明）：
  紧三维流形 $N$ 的内部有完备有限体积双曲结构时，复杂度 $c(N)$ 等于 $N$ 的理想剖分的最少四面体数。用于 $P$ 的紧核。 -/
  matveev_ideal : D.hypM D.drillCount → D.minIdealTets = D.complexity
  /-- Gabai–Meyerhoff–Milley（原稿 [10]；arXiv 版 math/0606072 第 1 节引理 1.7，原稿引作引理 1.9，期刊版编号待查；
  原稿第 680 行）：完备有限体积双曲三维流形里钻去一条简单闭测地线，所得流形有完备有限体积双曲结构。
  这里对每次钻孔陈述（$M_{i+1}$ 是 $M_i$ 钻去第 $i$ 条测地线）。 -/
  gmm_drill : ∀ i < D.drillCount, D.hypM i → D.drillSimple i → D.hypM (i + 1)
  /-- Jørgensen 不等式（原稿 [12] Amer. J. Math. 1976，出处待查）：$\langle A,B\rangle$ 离散且非初等时，
  $|\operatorname{tr}^2A-4|+|\operatorname{tr}[A,B]-2|\ge1$。这里 $A=A_l$、$B=B_m$（`jorgA`、`jorgB`，$l,m\in\mathbb C$）。
  `JorgDisc` 是「离散且非初等」的不透明谓词。$A_l$ 是抛物元，$\operatorname{tr}A_l=2$，故第一项为零，
  得 $|\operatorname{tr}[A_l,B_m]-2|\ge1$；字段保留原式，这一步在证明里做。 -/
  jorgensen_ineq : ∀ l m : ℂ, D.JorgDisc l m → 1 ≤ ‖(jorgA l).trace ^ 2 - 4‖ + ‖(jorgComm l m).trace - 2‖

/-- 原稿引用的全部文献定理，按节分组；第 8、9 节的标准事实在 `geom.std`。 -/
structure LiteraturePremises (D : KnotData) : Prop where
  /-- 第 2 节。 -/
  sec2 : Sec2Literature D
  /-- 第 3 节。 -/
  sec3 : Sec3Literature D
  /-- 第 8、9 节。 -/
  geom : GeomLiterature D

/-! ### 定理前提、构造与作者断言

定理 1.2 的前提由 `TheoremPremises`、`LiteraturePremises`、`GeomStandard`、`Sec2Standard`、`ConstructionFacts`、
`AuthorAssertions`、`AuthorArgumentsUnverified` 共同给出。构造、作者断言、作者的论证的字段都是本形式化不机器验证的断言。 -/

/-- 定理 1.2 的前提：「$K$ 是双曲纽结」（原稿第 29 行）。这不是论证。 -/
structure TheoremPremises (D : KnotData) : Prop where
  /-- 定理的前提「$K$ 是双曲纽结」（原稿第 29 行）：$M_0=S^3\setminus K$ 是完备有限体积双曲流形。 -/
  knot_hyperbolic : D.hypM 0

open Classical Pointwise in
/-- 构造：作者对钻孔、网、剖分、骨架的构造按定义满足的性质。构造的存在由 `KnotData` 的数据预设：钻孔的终止性由
`drillCount` 预设（见文件头「两处建模预设」）；网点、四面体与骨架由 `KnotData` 的数据表示，下面的字段只给出构造满足的性质。
每个字段的注释写原稿哪一句是它的构造定义。 -/
structure ConstructionFacts (D : KnotData) : Prop where
  /-- 原稿第 666、700 行（构造）：$P$ 是 $K$ 与钻去的 $j$ 条闭测地线组成的链环的外部，$B$ 有 $j$ 个分支。 -/
  link_components : D.nB = D.drillCount
  /-- 原稿第 674、700 行（构造）：「只要当前流形存在长度小于 $L$ 的闭测地线便重复钻孔」，每次钻去最短的本原闭测地线。 -/
  drilled_length : ∀ i < D.drillCount, 0 < D.len i ∧ D.len i < lenL
  /-- 原稿第 700 行（构造的终止条件）：「$P$ 中所有闭测地线长度均不小于 $L$」。 -/
  final_systole : D.Systole
  /-- 建模胶水：`Cusp` 的元素个数等于 $P$ 的尖点数 $j+1$（原稿第 700 行「经 $j$ 次后流形有 $j+1$ 个尖点」）。 -/
  card_cusp : Fintype.card D.Cusp = D.cusps D.drillCount
  /-- 原稿第 714 行（构造）：「逐点添加距已有商流形网点至少为 $s$ 的点直至极大，得有限 $s$-分离网」。 -/
  net_separated : D.NetSeparated
  /-- 原稿第 718 行（构造）：「按此序从各紧胞及多边形的最小顶点向不含该顶点的面递归取锥……由此得到兼含有限顶点与理想顶点的
  混合剖分」：取锥只在同一个 Delaunay 胞的顶点之间连边，不添新顶点，所以 $v$ 与它的每个有限邻点（的某个共同平移像）同是某个
  代表胞的顶点；平移 $\gamma$ 是剖分的等变性。取锥用到网点提升的全序，所以以 $\pi_1(P)$ 可左序为条件。
  「每条有限边的两端点均共处于某颗半径至多为 $s$ 的空支撑球上」由此推出，见定理 `KnotData.support_balls`。 -/
  nbr_in_cell : D.leftOrd → ∀ (v : D.NetPt) (h : D.Nbr v), ∃ (t : D.Cell) (γ : D.ΓP),
    γ • D.netBase v ∈ D.cellVert t ∧ γ • D.nbrPt h ∈ D.cellVert t
  /-- 原稿第 760 行「非顶层点 $v$ 的球面链环」（构造加标准事实）：有限网点 $v$ 的链环是二维球面的三角剖分，
  三角形就是落在 $v$ 的四面体角。 -/
  link_is_sphere : ∀ v : D.NetPt, D.IsSphereTriangulation (D.linkVerts v) (D.linkTris v)
  /-- 原稿第 760 行「每个含理想顶点的四面体底面为顶层环面三角形」（构造加标准事实）：尖点的链环是环面的三角剖分，
  三角形就是落在该理想顶点的四面体角。 -/
  cusp_link_is_torus : ∀ c : D.Cusp, D.IsTorusTriangulation (D.cuspLinkVerts c) (D.cuspLinkTris c)
  /-- 原稿第 760 行（构造）：非顶层点 $v$ 的球面链环有 $k_v$ 个顶点，顶层点另多一个理想点方向。 -/
  link_vertices : ∀ v : D.NetPt, D.linkVerts v = D.kv v + if (D.topCusp v).isSome then 1 else 0
  /-- 原稿第 760 行（构造）：尖点的链环的顶点就是该尖点的顶层网点。 -/
  cusp_link_vertices : ∀ c : D.Cusp,
    D.cuspLinkVerts c = (Finset.univ.filter fun v : D.NetPt => D.topCusp v = some c).card
  /-- 原稿第 718 行「非紧胞则在下边界三角形上向理想顶点取锥」（构造）：每个四面体至多一个角落在理想顶点。 -/
  one_ideal_corner : ∀ t : D.Tet, D.idealCorners t ≤ 1
  /-- 原稿第 774 行「故存在拓扑理想剖分满足 $T\le\ldots$」（构造的选取）：第 2 节用的理想剖分取四面体数最少的那个。 -/
  triangulation_minimal : D.T = D.minIdealTets
  /-- 原稿第 774 行：$c^{\rm alm}$ 的定义（几乎单 spine 真顶点数的最小值）用于坍缩所得的 spine：$c^{\rm alm}(P)$ 不超过它的真顶点数。 -/
  spine_complexity : D.isSpine → D.complexityAlm ≤ D.trueVerts
  /-- 原稿第 597 行「两共轭螺旋元」（构造）：两条提升轴是同一条测地线的提升，$Y$ 与 $X$ 共轭。 -/
  pair_conj : ∀ i < D.drillCount, ∀ pr : D.LiftPair i, ∃ γ : D.Γ i, D.pairG₂ pr = γ * D.pairG₁ pr * γ⁻¹
  /-- 原稿第 706 行「构造超晶格基……每个尖点商截面含 $3n$ 个网点」（构造）：尖点 $c$ 的顶层网点与「超晶格模尖点平移格」一一对应，
  个数是指数 $[\text{superLat}:\text{cuspLat}]$；这些点就是该尖点的顶层网点。指数等于 $3n$ 由定理 `KnotData.top_index` 推出。 -/
  top_count : ∀ c : D.Cusp, D.topCount c = (D.cuspLat c).relIndex (D.superLat c) ∧
    (Finset.univ.filter fun v : D.NetPt => D.topCusp v = some c).card = D.topCount c
  /-- 原稿第 728 行「$0<b$」（构造）：邻点的提升与网点的提升不同，距离为正。 -/
  nbr_pos : ∀ (v : D.NetPt) (h : D.Nbr v), 0 < dist (D.netBase v) (D.nbrPt h)
  /-- 原稿第 718、728 行（构造）：「$v$ 的全体有限邻点」是剖分里与 $v$ 相邻的网点提升，属于网。 -/
  nbr_mem : ∀ (v : D.NetPt) (h : D.Nbr v), D.nbrPt h ∈ D.NetLift
  /-- 原稿第 718、728 行（构造）：不同的邻点是不同的网点提升。 -/
  nbr_inj : ∀ v : D.NetPt, Function.Injective fun h : D.Nbr v => D.nbrPt h
  /-- 原稿第 728 行「在以 $v$ 为原点的 Poincaré 球模型中记两点为 $be,cf$」（构造）：邻点坐标就是邻点提升在以 $v$ 的提升为原点的
  Poincaré 球坐标。球模型的距离公式是标准事实 `GeomStandard.ball_dist`、`ball_norm`、`ball_sphere`。 -/
  nbr_pos_coord : ∀ (v : D.NetPt) (h : D.Nbr v), D.nbrPos h = D.ballCoord (D.netBase v) (D.nbrPt h)
  /-- 桥接（构造）：尖点基准区域里距离小于 $1$、或图卡里上半空间距离小于 $1$ 的两点，距离等于它们在图卡里的上半空间距离。
  原稿第 714 行的顶层高度带在上半空间模型里计算，这条把它接回提升。图卡在区域里是上半空间坐标，两个方向都成立。 -/
  chart_isometry : ∀ (c : D.Cusp) (x y : D.HPt), x ∈ D.cuspRegion c → y ∈ D.cuspRegion c →
    (dist x y < 1 ∨ uhsDist (D.cuspChart c x) (D.cuspChart c y) < 1) →
    dist x y = uhsDist (D.cuspChart c x) (D.cuspChart c y)
  /-- 桥接（构造，原稿第 706 行「将顶层置于高度 $1$」）：高度函数取正值（上半空间的高度坐标）。 -/
  horo_pos : ∀ (c : D.Cusp) (x : D.HPt), 0 < D.horoHeight c x
  /-- 桥接（构造）：在基准区域里，图卡的高度坐标就是高度函数。 -/
  chart_height : ∀ (c : D.Cusp) (x : D.HPt), x ∈ D.cuspRegion c → (D.cuspChart c x).2 = D.horoHeight c x
  /-- 桥接（构造，区域的选取）：基准区域包含高度大于 $z_-e^{-1}$ 的全部点，所以包含整个深部、整个顶层极限球面，以及高度不低于
  $z_-$ 的点的 $1$-邻域（高度对数 $1$-Lipschitz，`GeomStandard.horo_lip`）。 -/
  region_mem : ∀ (c : D.Cusp) (x : D.HPt), zMinus * Real.exp (-1) < D.horoHeight c x → x ∈ D.cuspRegion c
  /-- 原稿第 714 行（构造）：「在距各顶层极限球至少为 $g$ 的紧区域中」：任一点要么在紧区域的提升里，要么某个平移之后离某个
  顶层极限球不到 $g$，即该尖点的高度不低于 $e^{-g}=z_-$。 -/
  region_decomp : ∀ x : D.HPt, x ∈ D.compactLift ∨ ∃ (c : D.Cusp) (γ : D.ΓP), zMinus ≤ D.horoHeight c (γ • x)
  /-- 原稿第 714 行（构造）：「逐点添加距已有商流形网点至少为 $s$ 的点直至极大」：紧区域里每一点离某个网点提升小于 $s$
  （否则还能再添一点）。 -/
  compact_maximal : ∀ x ∈ D.compactLift, ∃ y ∈ D.NetLift, dist x y < sepS
  /-- 原稿第 706 行（构造）：「将顶层置于高度 $1$」：顶层网点的提升落在所属尖点的基准顶层极限球面上。 -/
  top_on_sphere : ∀ (v : D.NetPt) (c : D.Cusp), D.topCusp v = some c → D.netBase v ∈ D.TopSphere c
  /-- 原稿第 706 行（构造）：顶层网点就是超晶格：基准顶层极限球面上的网点提升，图卡像的水平坐标正好组成 `topLattice c`。 -/
  top_lattice_lift : ∀ (c : D.Cusp) (w : ℝ × ℝ), w ∈ D.topLattice c ↔
    ∃ y ∈ D.NetLift, y ∈ D.TopSphere c ∧ (D.cuspChart c y).1 = w
  /-- 原稿第 714、716 行（构造）：非顶层网点取在距各顶层极限球至少为 $g$ 的紧区域里，所以它的每个提升在每个尖点的高度都
  不超过 $e^{-g}=z_-$。 -/
  nontop_height : ∀ v : D.NetPt, (D.topCusp v).isNone → ∀ (γ : D.ΓP) (c : D.Cusp),
    D.horoHeight c (γ • D.netBase v) ≤ zMinus
  /-- 原稿第 702、706 行（构造）：「腰长（截面环面上最短非平凡平坦闭测地线长）」与图卡的选取：每个非平凡抛物元共轭到某个尖点
  的稳定子里，在该尖点的图卡区域里是平坦晶格的平移 $b$，$|b|$ 不小于腰长 $W$。「抛物子群都共轭到尖点子群」是标准事实
  （出处待查，候选 Ratcliffe 第 12 章），在这里与图卡的构造一并给定。 -/
  para_conj : ∀ g : D.ΓP, D.IsParabolic g → g ≠ 1 → ∃ (c : D.Cusp) (γ : D.ΓP) (b : ℝ × ℝ),
    D.waist ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 ∧ (D.cuspRegion c).Nonempty ∧ ∀ x ∈ D.cuspRegion c,
      (γ⁻¹ * g * γ) • x ∈ D.cuspRegion c ∧
      D.cuspChart c ((γ⁻¹ * g * γ) • x) =
        (((D.cuspChart c x).1.1 + b.1, (D.cuspChart c x).1.2 + b.2), (D.cuspChart c x).2)
  /-- 原稿第 782 行（构造）：核心区域落在网点提升的闭 $L$-球的投影里。 -/
  core_in_ball : ∀ v : D.NetPt, D.coreRegion v ⊆ D.proj '' Metric.closedBall (D.netBase v) lenL
  /-- 原稿第 782 行（构造）：深部区域是深部提升的投影。 -/
  deep_proj : ∀ c : D.Cusp, D.deepRegion c = D.proj '' D.DeepLift c
  /-- 构造（测度）：核心区域的体积测度等于 $\operatorname{Vol}(D_v\cap B(v,L))$（原稿第 720 行）。 -/
  core_measure : ∀ v : D.NetPt, D.volP (D.coreRegion v) = ENNReal.ofReal (D.coreVol v)
  /-- 构造（测度）：深部区域的体积测度等于 $\mathrm{deepVol}$（原稿第 782 行）。 -/
  deep_measure : ∀ c : D.Cusp, D.volP (D.deepRegion c) = ENNReal.ofReal (D.deepVol c)
  /-- 构造（测度）：$P$ 的全体积等于 $\mathrm{vol}\,P$（原稿第 784 行）。 -/
  vol_measure : D.volP Set.univ = ENNReal.ofReal (D.vol D.drillCount)
  /-- 构造（Dirichlet 胞）：不同网点的核心区域测度为零地不交（原稿第 784 行「不同 Dirichlet 胞两两内部不交」）。 -/
  core_ae_disjoint : ∀ v w : D.NetPt, v ≠ w → D.volP (D.coreRegion v ∩ D.coreRegion w) = 0
  /-- 构造（测度，原稿第 784 行）：核心区域可测（零测意义下）。 -/
  core_meas : ∀ v : D.NetPt, MeasureTheory.NullMeasurableSet (D.coreRegion v) D.volP
  /-- 构造（测度，原稿第 784 行）：深部区域可测（零测意义下）。 -/
  deep_meas : ∀ c : D.Cusp, MeasureTheory.NullMeasurableSet (D.deepRegion c) D.volP
  /-- 构造（原稿第 784 行「各深尖点两两内部不交」）：不同尖点的深部测度为零地不交。 -/
  deep_ae_disjoint : ∀ c c' : D.Cusp, c ≠ c' → D.volP (D.deepRegion c ∩ D.deepRegion c') = 0
  /-- 原稿第 716 行（构造）：「非紧胞为尖点顶层网点的闭凸包，下边界为平坦 Delaunay 多边形（取球心在平坦空圆心正上方高度 $z_+$ 处……）」：
  非紧胞的球是作者在尖点 $c$ 的图卡里造的。球心在区域里、图卡坐标为 $(w_c,z_+)$，$w_c$ 是顶层晶格的平坦空圆圆心（晶格点 $w_0$ 是
  离它最近的晶格点之一）；半径是到 $(w_0,1)$ 的上半空间距离；胞顶点是基准顶层极限球面上的网点提升，落在同一平坦圆上。
  球的空性、「半径小于 $s$ 且底端在 $z_-$ 以上」是作者由此推出的，写成定理 `KnotData.delaunay_small`。 -/
  noncompact_cell : ∀ t : D.Cell, ¬ D.cellCompact t → ∃ (c : D.Cusp) (wc w₀ : ℝ × ℝ),
    w₀ ∈ D.topLattice c ∧
    (∀ w ∈ D.topLattice c, (w₀.1 - wc.1) ^ 2 + (w₀.2 - wc.2) ^ 2 ≤ (w.1 - wc.1) ^ 2 + (w.2 - wc.2) ^ 2) ∧
    D.cellCenter t ∈ D.cuspRegion c ∧ D.cuspChart c (D.cellCenter t) = (wc, zPlus) ∧
    D.cellRad t = uhsDist (wc, zPlus) (w₀, 1) ∧
    ∀ p ∈ D.cellVert t, p ∈ D.NetLift ∧ p ∈ D.TopSphere c ∧
      ((D.cuspChart c p).1.1 - wc.1) ^ 2 + ((D.cuspChart c p).1.2 - wc.2) ^ 2 = (w₀.1 - wc.1) ^ 2 + (w₀.2 - wc.2) ^ 2
  /-- 原稿第 766 行（构造）：「其余 $m-b$ 个非顶层点……每点向低一层选一条有限边，所得 $m-b$ 条有限边」。 -/
  forest_fin_card : D.forestFin.card = Fintype.card D.NetPt - D.topNum
  /-- 原稿第 766 行（构造）：「每条边的入射四面体均为全有限片」。 -/
  forest_fin_finite_tets : ∀ (t : D.Tet) (i : Fin 6), D.tetEdgeM t i ∈ D.forestFin → D.idealCorners t = 0
  /-- 原稿第 766 行（构造）：「先将每个顶层点沿一条理想边连向对应尖点……全部 $2b$ 个含理想点的四面体亦含选中理想边」：
  含理想顶点的四面体底面三个顶层点各自的理想边就是这个四面体的棱，其中有选中的。 -/
  ideal_tet_selected : ∀ t : D.Tet, D.idealCorners t = 1 → ∃ i, D.tetEdgeM t i ∈ D.forest
  /-- 原稿第 766 行（构造）：「所得 $m-b$ 条有限边无环」，提升到普适覆盖仍无环，提升四面体的四个角互不相同，
  所以一个四面体里被选中的有限棱在它的四个角上组成无环图（「单个提升四面体至多含 $3$ 条无环选边」所用的无环）。 -/
  forest_lift_acyclic : ∀ t : D.Tet, (D.selGraph t).IsAcyclic

/-- 作者断言：作者写了结论、没写理由，又不是教科书结果。本形式化照作者的结论使用，不机器验证。 -/
structure AuthorAssertions (D : KnotData) : Prop where
  /-- 原稿第 169 行把 [5] 第 3.1 节的式子用到 $a=2^k$（作者引 [5] 第 3.1 节，超出原文 $a=1$ 的范围；原文陈述见 `Sec3Literature.racah`）。
  求和上限照 [5] 取 $\min_jQ_j$。它同时用在第 2 节式 (2.1) 的证明里（`AuthorAssertions.stateSum_bound`）。 -/
  racah_pow_two : ∀ a : ℕ, IsPowTwoGe4 a → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ col : Fin 6 → ℕ,
    Admissible r col → D.sixj a r col = |∑ k ∈ Finset.Icc (kMin col) (qMin col), racahTerm (stepH a r) col k|
  /-- 原稿第 744 行「两球冠在冠心距 $2\beta$ 处重叠面积最大」：重叠面积随冠心角距单调不增。原稿只断言、没写理由；
  由透镜面积公式对冠心角距求导可验证，出处待查。 -/
  cap_overlap_antitone : ∀ ϑ₁ ϑ₂ : ℝ, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ ≤ π → D.capOverlap ϑ₂ ≤ D.capOverlap ϑ₁
  /-- 作者断言（原稿第 704 行括号）：「否则两扩张极限球相交处两不交换抛物元位移均小于 $\log3$」整段。
  腰长 $2/\sqrt3$ 的截面不能同时嵌入时，两个扩张极限球交于一点 $x$；它们的最短抛物元不动点不同，所以不交换；
  过 $x$ 的极限球面上两者的平移长都小于腰长，而 $2\sinh(d/2)$ 等于平移长。这条给定把上述论证整段放进来，没有拆开；
  `margulis_embedding` 检验的只是 $2\sinh(d/2)<2/\sqrt3\Rightarrow d<\log3$ 的数值换算。以 $P$ 双曲为条件（同 `jorgensen_pair`）。出处待查。 -/
  horoball_overlap : D.hypM D.drillCount → ¬ D.cuspEmbeds (2 / Real.sqrt 3) → ∃ (g h : D.ΓP) (x : D.HPt), ¬ Commute g h ∧
    2 * Real.sinh (dist (g • x) x / 2) < 2 / Real.sqrt 3 ∧ 2 * Real.sinh (dist (h • x) x / 2) < 2 / Real.sqrt 3
  /-- 作者断言（原稿第 704 行「由 Jørgensen 不等式 [12]，腰长为 $1$ 的尖点邻域总可同时嵌入（……对应矩阵最短平移参数 $l,m$ 满足 $|lm|\ge1$）」）：
  它装的是括号里只写了结论的极限球计算与规范化，即将两抛物不动点置为 $\infty$ 与 $0$ 后的参数 $l,m\in\mathbb C$；
  未嵌入时存在 $|lm|<1$ 的抛物对，它生成离散非初等群。它与 `jorgensen_ineq` 合起来逻辑等价于 `cuspEmbeds 1`，
  机器检验到的只有迹恒等式 `jorgComm_trace` 与由它推出矛盾的那一步。以 $P$ 双曲为条件。出处待查。 -/
  jorgensen_pair : D.hypM D.drillCount → ¬ D.cuspEmbeds 1 → ∃ l m : ℂ, ‖l * m‖ < 1 ∧ D.JorgDisc l m
  /-- 作者断言（原稿第 714 行括号）：「对深度超过 $z_+$ 的尖点区域，最近网点必属本顶层且位于同一平坦圆上（在双曲空间中共面，
  不张成紧三维胞）」。给定比原文多走一步：紧胞的顶点就是它外接球心的最近网点（外接球内部不含网点、顶点在球面上），
  所以球心若在深部，紧胞的顶点共面，不张成紧三维胞；于是紧胞的外接球心不在深部。原文只给了结论，没有写出推导。
  以 $P$ 双曲为条件。出处：作者，待查。 -/
  delaunay_center_not_deep : D.hypM D.drillCount → ∀ t : D.Cell, D.cellCompact t → ∀ c : D.Cusp,
    D.cellCenter t ∉ D.DeepLift c
  /-- 作者断言（原稿第 766 行「围绕任一有限边的非退化提升四面体二面角严格小于 $\pi$」）：「非退化」是作者的断言，
  非退化四面体二面角小于 $\pi$ 是标准事实，两者合在一起给定。 -/
  dihedral_lt_pi : ∀ (t : D.Tet) (i : Fin 6), D.IsFinEdge (D.tetEdgeM t i) → D.dihedral t i < π
  /-- 作者断言（原稿第 768 行「每个含选边的四面体对应的骨架顶点因链环缺棱而不再为真顶点」）：对偶骨架的顶点对应四面体，
  含选边的四面体不再是真顶点，所以真顶点数加含选边的四面体数不超过四面体总数 $M$。原文只写了「因链环缺棱」。 -/
  collapse_kills : D.trueVerts + D.killedTets.card ≤ D.mixedTetra

open Classical in
/-- 作者写了论证、本项目尚未转写的断言（第 8、9 节）。与之对应的构造、作者断言、标准事实分别在 `ConstructionFacts`、
`AuthorAssertions`、`GeomStandard` 里。本形式化未机器验证这些字段。 -/
structure GeomAuthor (D : KnotData) : Prop where
  /-- 原稿第 674 至 680 行：Hodgson–Kerckhoff（原稿 [11] Ann. of Math. 2005，定理 6.2、6.5）的体积增量公式，
  连同第 680 行作者对已有尖点的流形「沿长度趋于无穷的斜率……取极限即得同一公式，细节从略」的推广：
  管半径大于 $0.531$ 时，每次钻孔的体积增量不超过 $\frac k4\int_{B^{-1}(2\pi\ell)}^1N/D\,dz'$（$B^{-1}$ 取递减支）。
  原稿每次钻孔都发生在已有尖点的流形上，所以这一步用到的是作者的推广，不是文献原定理本身。 -/
  drill_volume_increment : ∀ i < D.drillCount, 531 / 1000 < D.tube i → ∀ z₀ : ℝ,
    Real.sqrt (Real.sqrt 5 - 2) ≤ z₀ → z₀ ≤ 1 → hkB z₀ = 2 * π * D.len i →
      D.vol (i + 1) - D.vol i ≤ tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z
  /-- 原稿第 744 行「由球面等腰三角形……（两小圆弧张角各 $2\arccos t$，两角外转角各 $2\arcsin v_0$……）」里的等腰三角形论证：
  两冠心与透镜角点构成腰长 $\alpha$ 的等腰三角形，被底边上的高分成两个全等的直角三角形；关于两冠心所在大圆对称，
  每段弧的张角是冠心处那个角的两倍；切线垂直于半径，角点处的外转角等于两条半径的夹角，是角点处那个角的两倍。 -/
  lens_isosceles : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 2 * Real.arcsin capU →
    D.lensExt ϑ = 2 * D.lensHalfCorner ϑ ∧ D.lensArc ϑ = 2 * D.lensHalfCenter ϑ
  /-- 原稿第 768 行：「随后在每个穿孔面的特征圆盘内将剩余环带向边界坍缩……得一几乎单骨架」：坍缩所得的多面体是 $P$ 的
  几乎单 spine（「按森林由根至叶依次接入，补分量保持为边界环面的乘积领」）。 -/
  collapse_is_spine : D.isSpine

/-- 作者的论证，本形式化未机器验证。其中字段是作者写了论证、本项目尚未转写的（第二、三批再转）。 -/
structure AuthorArgumentsUnverified (D : KnotData) : Prop where
  /-- 第 8、9 节。 -/
  geom : GeomAuthor D

end LinearVolumeBound
