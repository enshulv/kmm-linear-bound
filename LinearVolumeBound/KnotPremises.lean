module

public import LinearVolumeBound.HyperboloidModel
public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.StateSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import LinearVolumeBound.Section9Packing
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# 纽结数据与两个前提结构

本项目没有纽结、有色 Jones 多项式、Turaev–Viro 不变量、双曲流形的定义。一个双曲纽结 $K$ 在原稿证明里出现的
全部对象，由 `KnotData` 的字段承载（不透明数据）。关于这些对象的断言分两类，各写成一个前提结构：

- `LiteraturePremises`：原稿引用的文献定理。每个字段的文档注释写出处与原稿行号。
- `AuthorArgumentsUnverified`：作者的论证，本形式化未机器验证。包括作者自己的几何、拓扑、组合论证，
  以及作者对钻孔过程、网、剖分的构造本身。每个字段的文档注释写原稿行号与原文。

不需要纽结理论与双曲几何就能证的断言不进这两个结构，写成要证的定理（`Section2.lean`、`HyperboloidModel.lean`、
`Proposition91.lean`）。主定理以两个结构为前提，不用全局 `axiom`。

## 数据的组织

- 第 2 节：$P_N(K;t)$ 的系数、$U_r(P;q)$、多色与未约化 Jones 值、对称量子 $6j$-符号的模、剖分的四面体数 $T$。
  $U_r$、Jones 值、$6j$ 都以 $(a,r)$ 为下标，$q=e^{2\pi ia/r}$。
- 第 9 节第一步：钻孔序列 $M_0=S^3\setminus K,\ M_1,\ldots,M_j=P$ 的体积、尖点数、所钻测地线长度与管半径。
  $V_K$ 定义为 $M_0$ 的体积（`volK`）。
- 引理 8.1：每次钻孔时测地线的提升轴对、螺旋元的位移；Klein 群、其元素、交换关系与位移（只为陈述 Margulis 数）。
- 第 9 节第二至五步：尖点、网点、邻点在 Poincaré 球模型里的坐标、核心体积、深尖点体积、剖分计数。
- 定性的中间断言（「顶层极限球间距至少为 $s$」「网覆盖」「Delaunay 分解存在」等）用不透明命题字段表示，
  两个前提结构只断言它们之间的推出关系；数值部分由第 8、9 节已证的定理接上。

## 约定值

- `laurentEval` 用整数次幂 `t ^ k`，$t=0$ 时 $0^{k}$ 对负 $k$ 按约定取 $0$；本项目只在 $t=e^{i\phi}\ne0$ 处求值。
- `excEdgeCount` 对有序对计数再除以 2，用自然数除法；距离对称（由 `poincare_distance` 推出），有序对个数为偶数，不截断。
- `jN 0` 与 `LLe` 里的 $2\pi/N$：$N=0$ 时 $2\pi i/0=0$、$2\pi/0=0$；命题 2.1 只对 $N\ge1$ 陈述，`LLe` 只看充分大的 $N$。
- `stepH a 0 = 0`（除以 0）：所有用到 `stepH` 的陈述都要求 $r\ge3$ 或 $r$ 充分大。
- `poincare_distance` 的根号：$\|x\|>1$ 时 `Real.sqrt` 对负数取 0、再除以 0 得 0；`nbr_norm` 给出 $\|x\|\le\tanh s<1$，
  证明链只在这个范围里用它。
- `nbrAngle` 遇零向量时 `InnerProductGeometry.angle` 取 $\pi/2$；`nbr_norm` 给出邻点坐标的模为正，证明链只在这时用它。
- `planar_cover` 里 $\lfloor H/a\rfloor=0$ 时除以 0；`reduced_basis` 与 `row_count_and_spacing` 给出 $\lfloor H/a\rfloor\ge2$。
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

/-! ### 纽结数据 -/

/-- 一个双曲纽结 $K$ 在原稿第 2、8、9 节的证明里出现的全部对象：不透明数据，加上理想剖分的组合数据与两条组合约束
（`tetFace_edges`、`face_two`）。两条约束是断言，不在两个前提结构里。状态和 $U_r$ 不是字段，由剖分数据定义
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
  /-- 第 $i$ 次钻孔时，该测地线的两条不同提升轴构成的轴对。 -/
  LiftPair : ℕ → Type
  /-- 两轴半距 $r$。 -/
  pairR : ∀ {i : ℕ}, LiftPair i → ℝ
  /-- 螺旋转角 $\theta$。 -/
  pairTheta : ∀ {i : ℕ}, LiftPair i → ℝ
  /-- 两轴夹角之半 $p$。 -/
  pairP : ∀ {i : ℕ}, LiftPair i → ℝ
  /-- $d(X^nx,Y^nx)$，$X,Y$ 是两轴上的本原共轭螺旋元，$x$ 是公垂中点。 -/
  dispFwd : ∀ {i : ℕ}, LiftPair i → ℕ → ℝ
  /-- $d(X^{-n}x,Y^{-n}x)$。 -/
  dispBwd : ∀ {i : ℕ}, LiftPair i → ℕ → ℝ
  /-- 无挠离散 Klein 群（双曲三维流形的覆盖）。 -/
  Kl : Type
  /-- 商流形体积无穷。 -/
  KlInfVol : Kl → Prop
  /-- $\dim H_1(\,\cdot\,;\mathbb Q)$。 -/
  KlB1 : Kl → ℕ
  /-- 群元素。 -/
  KlElt : Kl → Type
  /-- 两元素交换。 -/
  KlComm : ∀ {G : Kl}, KlElt G → KlElt G → Prop
  /-- 双曲空间的点。 -/
  HPt : Type
  /-- 元素在一点的位移 $d(gx,x)$。 -/
  KlDisp : ∀ {G : Kl}, KlElt G → HPt → ℝ
  /-- $\pi_1(M_i)$。 -/
  groupM : ℕ → Kl
  /-- 有理同调映射的核对应的覆盖（原稿第 599 行）。 -/
  kerGroup : ∀ {i : ℕ}, LiftPair i → ℕ → Kl
  /-- $A=XY^{-1}$。 -/
  kerA : ∀ {i : ℕ} (pr : LiftPair i) (n : ℕ), KlElt (kerGroup pr n)
  /-- $Y^{-1}AY=Y^{-1}X$。 -/
  kerB : ∀ {i : ℕ} (pr : LiftPair i) (n : ℕ), KlElt (kerGroup pr n)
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
  /-- 顶层网点的平面覆盖半径的平方（原稿第 706 至 709 行）。 -/
  planarCovSq : Cusp → ℝ
  /-- 每个尖点商截面的顶层网点数。 -/
  topCount : Cusp → ℕ
  /-- 商流形里的有限网点。 -/
  NetPt : Type
  [netFintype : Fintype NetPt]
  /-- 顶层网点所在的尖点；非顶层网点为 `none`。 -/
  topCusp : NetPt → Option Cusp
  /-- 有限邻点数 $k_v$。 -/
  kv : NetPt → ℕ
  /-- $v$ 的有限邻点（固定 $v$ 的一个提升）。 -/
  Nbr : NetPt → Type
  [nbrFintype : ∀ v, Fintype (Nbr v)]
  /-- 邻点在以 $v$ 为原点的 Poincaré 球模型里的坐标（原稿第 728 行的 $be$、$cf$）。 -/
  nbrPos : ∀ {v : NetPt}, Nbr v → EuclideanSpace ℝ (Fin 3)
  /-- 两邻点的双曲距离。 -/
  nbrDist : ∀ {v : NetPt}, Nbr v → Nbr v → ℝ
  /-- 例外图（只连距离小于 $s$ 的点对）的连通分量个数。 -/
  chainCount : NetPt → ℕ
  /-- 各连通分量的点数。 -/
  chainSize : ∀ v, Fin (chainCount v) → ℕ
  /-- 两个半径 $\alpha$ 的球冠在冠心角距 $\vartheta$ 时的重叠面积。 -/
  capOverlap : ℝ → ℝ
  /-- 核心体积 $\operatorname{Vol}(D_v\cap B(v,L))$。 -/
  coreVol : NetPt → ℝ
  /-- 尖点高度 $z_+$ 以上的深部体积。 -/
  deepVol : Cusp → ℝ
  /-- 混合剖分的四面体数 $M$。 -/
  mixedTetra : ℕ
  /-- 骨架坍缩后几乎单骨架的真顶点数。 -/
  trueVerts : ℕ
  /-- 「普适覆盖中不同顶层极限球间距至少为 $s$，极限球内部不交」（原稿第 704 行）。 -/
  topSep : Prop
  /-- 「整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」（原稿第 714 行）。 -/
  bandCovered : Prop
  /-- 「网点的 $s$-球覆盖全部有限体积部分」（原稿第 714 行）。 -/
  netCovers : Prop
  /-- 「网导出等变 Delaunay 分解」（原稿第 716 行）。 -/
  delaunayExists : Prop
  /-- 「每个紧胞有半径不超过 $s$ 的空外接球；非紧胞下边界有半径小于 $s$ 且底端在 $z_-$ 以上的空球」（原稿第 716 行）。 -/
  delaunaySmall : Prop
  /-- 「$P$ 不可约可定向」（原稿第 718 行）。 -/
  irredOrient : Prop
  /-- 「$\pi_1(P)$ 可左序」（原稿第 718 行）。 -/
  leftOrd : Prop
  /-- 「混合剖分中每条有限边的两端点均共处于某颗半径至多为 $s$ 的空支撑球上」（原稿第 718 行）。 -/
  supportBalls : Prop
  /-- 「$P$ 中所有闭测地线长度均不小于 $L$」（原稿第 700 行）。 -/
  systoleP : Prop
  /-- 「在 $v$ 处位移小于 $s$ 的非平凡覆盖变换至多为本原元 $g$ 与 $g^{-1}$」（原稿第 720 行）。 -/
  shortCyclic : Prop
  /-- 「各尖点高度大于 $z_+$ 的深部与所有核心球均内部不交」（原稿第 782 行）。 -/
  deepDisjoint : Prop
  /-- 「$M_i$ 是完备、可定向、有限体积的双曲三维流形」。 -/
  hypM : ℕ → Prop
  /-- 「所造的网是有限 $s$-分离网」（原稿第 714 行）。 -/
  netSeparated : Prop
  /-- 「骨架坍缩所得的多面体是 $P$ 的几乎单 spine，真顶点数为 `trueVerts`」（原稿第 768 行）。 -/
  isSpine : Prop

attribute [instance] KnotData.cuspFintype KnotData.netFintype KnotData.nbrFintype

attribute [instance] KnotData.edgeFintype KnotData.faceFintype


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
def groupP : D.Kl := D.groupM D.drillCount

/-- 外部 $P$ 的腰长 $W$。 -/
noncomputable def waist : ℝ := waistOf (D.cusps D.drillCount)

/-- 顶层网点个数 $b$。 -/
def topNum : ℕ := topNumOf D.topCusp

/-- 两邻点方向的夹角 $\vartheta$。 -/
noncomputable def nbrAngle {v : D.NetPt} (h₁ h₂ : D.Nbr v) : ℝ :=
  InnerProductGeometry.angle (D.nbrPos h₁) (D.nbrPos h₂)

/-- 例外边数：距离严格小于 $s$ 的邻点对数（原稿第 736 行）。 -/
noncomputable def excEdgeCount (v : D.NetPt) : ℕ := excEdgeCountOf (fun h₁ h₂ : D.Nbr v => D.nbrDist h₁ h₂) sepS

end KnotData

/-! ### 前提里用到的谓词 -/

/-- 群 $G$ 的 Margulis 数至少为 $\mu$。 -/
def MargulisAt (D : KnotData) (G : D.Kl) (μ : ℝ) : Prop :=
  MargulisAtOf (fun g h : D.KlElt G => D.KlComm g h) (fun g x => D.KlDisp g x) μ

/-- 群 $G$ 里在一点位移都小于 $\mu$ 的两个元素交换。 -/
def ShortCommute (D : KnotData) (G : D.Kl) (μ : ℝ) : Prop :=
  ShortCommuteOf (fun g h : D.KlElt G => D.KlComm g h) (fun g x => D.KlDisp g x) μ

/-- 命题 2.1 对一个固定的 $a$ 的假设，取 `D.sixj`。 -/
def SixjBoundAt (D : KnotData) (c : ℝ) (a : ℕ) (Ca ba : ℝ) (r₀ : ℕ) : Prop := SixjBoundAtOf D.sixj c a Ca ba r₀

/-! ### 文献定理

字段的陈述照原稿的转述写，未对照文献原文，节点 ③ 要逐条核对。文献定理的适用条件（$M_i$ 双曲、骨架是 spine、
网是分离网……）由作者结构的字段供给，文献字段只放定理本身。

Jørgensen 不等式（原稿 [12]）、Hodgson–Kerckhoff 定理 6.2、6.5（[11]）、Gabai–Meyerhoff–Milley 引理 1.9（[10]）
没有单列文献字段：数据里没有矩阵、闭流形与 Dehn 填充序列，单列的字段不会被用到。原稿用到它们的三处
（第 704 行的嵌入、第 674 至 680 行的体积增量、第 680 行的钻孔双曲性）都写成作者字段，注释写明依赖哪条文献。 -/

/-- 第 2 节引用的文献定理。 -/
structure Sec2Literature (D : KnotData) : Prop where
  /-- Detcherry–Kalfagianni–Yang（原稿 [6] Quantum Topology 2018，arXiv:1701.07818，定理 1.1(2) 与定理 2.9；
  原稿第 103 至 107 行）：$r\ge3$ 为奇数、$A$ 为本原 $2r$ 次单位根、$q=A^2$、$t=A^4$ 时，定理 1.1(2) 给出
  $TV_r(S^3\setminus L,q)=2^{n-1}(\eta'_r)^2\sum_{1\le\mathbf i\le(r-1)/2}|J_{L,\mathbf i}(t)|^2$；定理 2.9 给出
  $TV_r=TV_3\cdot TV'_r$，有边界的连通流形 $TV_3=2^{b_2}$，链环外部 $b_2=n-1$。两式相除得定义 2.8 的状态和
  $TV'_r=U_r(P;q)=(\eta'_r)^2\sum_{\mathbf i}|J_{K\cup B,\mathbf i}(q^2)|^2$，$(\eta'_r)^2=|q-q^{-1}|^2/r$（$|q|=1$）。 -/
  dky : ∀ a r : ℕ, Odd r → 3 ≤ r → (∃ A : ℂ, IsPrimitiveRoot A (2 * r) ∧ A ^ 2 = qOf a r) →
    D.U a r = ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) *
      ∑ i ∈ colorBox D.nB ((r - 1) / 2), ((‖D.Jmulti a r i‖ ^ 2 : ℝ) : ℂ)
  /-- Garoufalidis–Lê（原稿 [9] Geom. Topol. 2011，命题 6.1、定理 6.3；原稿第 123 行）：存在 $A_0\ge1$ 与 $D'_0>0$，
  $P_N(K;t)$ 的非零项满足 $|k|\le D'_0N^2$，且 $\sum_k|c_{N,k}|\le A_0^N$。 -/
  garoufalidis_le : ∃ A₀ D₀ : ℝ, 1 ≤ A₀ ∧ 0 < D₀ ∧ ∀ N : ℕ, 1 ≤ N →
    (∀ k ∈ (D.coeffP N).support, |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2) ∧
      (D.coeffP N).sum (fun _ c => ‖c‖) ≤ A₀ ^ N

/-- 第 3 节引用的文献定理。 -/
structure Sec3Literature (D : KnotData) : Prop where
  /-- Racah 阶乘公式（原稿 [5] R. Detcherry, E. Kalfagianni, Ann. Sci. ÉNS 2020，arXiv:1705.09964，第 3.1 节式 (4)；
  原稿第 169 至 172 行）：$r\ge3$ 为奇数、$q=e^{2\pi i/r}$（$a=1$）时的量子 $6j$-符号
  $\zeta_r^{-1}(\sqrt{-1})^\lambda\prod_{i=1}^4\Delta(F_i)\sum_{z=\max_iT_i}^{\min_jQ_j}\frac{(-1)^z\{z+1\}!}{\prod_i\{z-T_i\}!\prod_j\{Q_j-z\}!}$，
  $\{n\}=2\sin(2n\pi/r)$。取模并把 $\{n\}$ 换成 $[n]$ 后 $\zeta_r$ 的幂消去，得式 (3.1) 的显式和（上限 $\min_jQ_j$）的模。 -/
  racah : ∀ r : ℕ, 3 ≤ r → Odd r → ∀ col : Fin 6 → ℕ, Admissible r col →
    D.sixj 1 r col = |∑ k ∈ Finset.Icc (kMin col) (qMin col), racahTerm (stepH 1 r) col k|

/-- 第 8、9 节引用的文献定理。 -/
structure GeomLiterature (D : KnotData) : Prop where
  /-- Futer–Purcell–Schleimer（原稿 [8] Geom. Topol. 2022，定理 1.5(3)；原稿第 599、704 行）：
  无穷体积、或 $\dim H_1(M;\mathbb Q)\ge3$ 的双曲三维流形，Margulis 数至少为 $\log3$。 -/
  margulis_log_three : ∀ G : D.Kl, (D.KlInfVol G ∨ 3 ≤ D.KlB1 G) → MargulisAt D G (Real.log 3)
  /-- Futer–Purcell–Schleimer（原稿 [8]，定理 1.5(4)；原稿第 720 行）：$\dim H_1(M;\mathbb Q)\ge1$ 时 Margulis 数至少为 $0.292$。 -/
  margulis_0292 : ∀ G : D.Kl, 1 ≤ D.KlB1 G → MargulisAt D G (292 / 1000)
  /-- 管面积定理（原稿 [8]，定理 4.21；原稿第 652 行）：完备有限体积双曲流形里长 $\ell$ 的闭测地线的最大嵌入管半径 $R$
  满足 $2\pi\ell\ge h_1(R)$。这里对每次钻孔的测地线陈述。同处引用的引理 4.22（$h_1$ 的单峰性）不进前提，
  `tubeH1_unimodal` 已证。 -/
  tube_area : ∀ i < D.drillCount, D.hypM i → tubeH1 (D.tube i) ≤ 2 * π * D.len i
  /-- Adams（原稿 [1] J. London Math. Soc. 1988；原稿第 700 行）：$n$ 尖点双曲流形体积至少为 $nv_3$。
  这里对钻孔序列的每个 $M_i$ 陈述。 -/
  adams : ∀ i ≤ D.drillCount, D.hypM i → (D.cusps i : ℝ) * v3 ≤ D.vol i
  /-- DeBlois（原稿 [4] Math. Proc. Cambridge Philos. Soc. 2018，定理 6.23、推论 6.26；原稿第 716 行）：
  双曲流形里的有限分离网导出等变 Delaunay 分解。 -/
  deBlois : D.hypM D.drillCount → D.netSeparated → D.delaunayExists
  /-- Boyer–Rolfsen–Wiest（原稿 [3] Ann. Inst. Fourier 2005；原稿第 718 行）：
  $b_1>0$ 的不可约可定向三维流形的基本群可左序。 -/
  boyer_rolfsen_wiest : 0 < D.KlB1 D.groupP → D.irredOrient → D.leftOrd
  /-- Matveev 复杂度定理（原稿 [14] B. Martelli, AGT 2010，定理 7.5；[7] Francaviglia–Frigerio–Martelli,
  J. Topol. 2012，命题 4.13 的证明；原稿第 774 行）：有尖点有限体积双曲流形的最小理想四面体数等于几乎单 spine 的
  最少真顶点数，所以 $P$ 有拓扑理想剖分，四面体数不超过任一几乎单 spine 的真顶点数。 -/
  matveev : D.hypM D.drillCount → D.isSpine → D.T ≤ D.trueVerts

/-- 原稿引用的全部文献定理，按节分组。 -/
structure LiteraturePremises (D : KnotData) : Prop where
  /-- 第 2 节。 -/
  sec2 : Sec2Literature D
  /-- 第 3 节。 -/
  sec3 : Sec3Literature D
  /-- 第 8、9 节。 -/
  geom : GeomLiterature D

/-! ### 作者的论证 -/

/-- 作者的论证，本形式化未机器验证：原稿第 2、3 节里作者对文献的引用超出文献陈述的部分，以及不靠纽结理论
证不了的断言。式 (2.1) 不在这里：`Sec2Author.stateSum_bound` 由状态和的定义加原稿第 169 行的作者字段
`racah_pow_two` 证出。 -/
structure Sec2Author (D : KnotData) : Prop where
  /-- 原稿第 169 行把 [5] 第 3.1 节的式子用到 $a=2^k$；[5] 原文对 $a=1$ 陈述（`Sec3Literature.racah`）。
  求和上限照 [5] 取 $\min_jQ_j$。它同时用在第 2 节式 (2.1) 的证明里（经 `symSixj_eq`）。 -/
  racah_pow_two : ∀ a : ℕ, IsPowTwoGe4 a → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ col : Fin 6 → ℕ,
    Admissible r col → D.sixj a r col = |∑ k ∈ Finset.Icc (kMin col) (qMin col), racahTerm (stepH a r) col k|
  /-- 原稿第 109 行：「给 $B$ 的每个分支赋以 $1$ 维平凡表示等价于删去 $B$」。量词取原稿用到的范围。 -/
  trivial_color_deletes_B : ∀ a : ℕ, IsPowTwoGe4 a → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N →
    N ≤ (r - 1) / 2 → D.Jmulti a r (Fin.cons N fun _ => 1) = D.Junred a r N
  /-- 原稿第 109 行：「此时给 $K$ 赋色 $N$ 对应的未约化值为 $[N]P_N(K;q^2)$」。证明链只用模，所以写成模的等式，
  不受归一化里单位模因子（标架、符号、$A$ 的幂）的影响。量词取原稿用到的范围。 -/
  unreduced_value : ∀ a : ℕ, IsPowTwoGe4 a → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N →
    N ≤ (r - 1) / 2 → ‖D.Junred a r N‖ = ‖qBracket (qOf a r) N‖ * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖

open Classical in
/-- 作者的论证，本形式化未机器验证：原稿第 8、9 节里没有文献出处、不靠双曲几何证不了的断言，
以及作者对钻孔过程、网与剖分的构造。 -/
structure GeomAuthor (D : KnotData) : Prop where
  /-- 定理的前提「$K$ 是双曲纽结」（原稿第 29 行）：$M_0=S^3\setminus K$ 是完备有限体积双曲流形。这不是论证，
  放在这里是为了让文献字段的适用条件都由本结构供给。 -/
  knot_hyperbolic : D.hypM 0
  /-- 原稿第 680 行：钻去短的简单闭测地线后流形仍是双曲的（原稿引 Gabai–Meyerhoff–Milley [10, 引理 1.9]
  的「简单闭测地线钻孔双曲性」，未单列文献字段）。 -/
  drill_hyperbolic : ∀ i < D.drillCount, D.hypM i → D.hypM (i + 1)
  /-- 原稿第 666、700 行（构造）：$P$ 是 $K$ 与钻去的 $j$ 条闭测地线组成的链环的外部，$B$ 有 $j$ 个分支。 -/
  link_components : D.nB = D.drillCount
  /-- 原稿第 674、700 行（构造）：「只要当前流形存在长度小于 $L$ 的闭测地线便重复钻孔」，每次钻去最短的本原闭测地线。 -/
  drilled_length : ∀ i < D.drillCount, 0 < D.len i ∧ D.len i < lenL
  /-- 原稿第 700 行：「经 $j$ 次后流形有 $j+1$ 个尖点」。 -/
  cusps_succ : ∀ i ≤ D.drillCount, D.cusps i = i + 1
  /-- 原稿第 700 行（构造的终止条件）：「$P$ 中所有闭测地线长度均不小于 $L$」。 -/
  final_systole : D.systoleP
  /-- 原稿第 595 行：「$M$ 的紧核具有 $k\ge1$ 个环面边界……得 $b_1(M)\ge k\ge1$」。 -/
  b1_ge_cusps : ∀ i ≤ D.drillCount, 1 ≤ D.cusps i → D.cusps i ≤ D.KlB1 (D.groupM i)
  /-- 原稿第 597 行：「二者不交换……若 $A$ 与 $Y^{-1}AY$ 交换……进而 $X,Y$ 交换，矛盾」：$A$ 与 $Y^{-1}AY$ 不交换。 -/
  lift_noncommuting : ∀ i < D.drillCount, ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    ¬ D.KlComm (D.kerA pr n) (D.kerB pr n)
  /-- 原稿第 599 行：「有理同调映射的核在 $\Gamma$ 中指数无穷，对应无穷体积覆盖」（指数无穷来自 $b_1(M)\ge1$）。 -/
  kernel_infinite_volume : ∀ i < D.drillCount, ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    1 ≤ D.KlB1 (D.groupM i) → D.KlInfVol (D.kerGroup pr n)
  /-- 原稿第 599 行：「改写回 $X,Y$」：$A$ 在 $x$ 的位移是 $d(X^{-1}x,Y^{-1}x)$，$Y^{-1}AY$ 的是 $d(Xx,Yx)$。 -/
  displacement_rewrite : ∀ i < D.drillCount, ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    D.KlDisp (D.kerA pr n) (D.midPt pr) = D.dispBwd pr n ∧ D.KlDisp (D.kerB pr n) (D.midPt pr) = D.dispFwd pr n
  /-- 原稿第 597、601、607 行：「$r\ge0$ 为两轴半距」「选取空间定向使螺旋转角 $\theta\in[0,\pi]$……夹角为 $2p$（$0\le p\le\pi$）」
  「在双曲面模型中，令第一空间坐标沿公垂方向」：轴对可放进 `HyperboloidModel.lean` 的标准位置，
  $X^{\pm n}x$、$Y^{\pm n}x$ 的距离由模型里的 Minkowski 内积给出（$\cosh d=-\langle\cdot,\cdot\rangle$）。 -/
  model_placement : ∀ i < D.drillCount, ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    0 ≤ D.pairR pr ∧ 0 ≤ D.pairTheta pr ∧ D.pairTheta pr ≤ π ∧ 0 ≤ D.pairP pr ∧ D.pairP pr ≤ π ∧
    Real.cosh (D.dispFwd pr n) =
      -lorentzInner (helixPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
        (halfTurn (D.pairP pr) *ᵥ helixPt n (D.len i) (D.pairTheta pr) (D.pairR pr)) ∧
    Real.cosh (D.dispBwd pr n) =
      -lorentzInner (helixInvPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
        (halfTurn (D.pairP pr) *ᵥ helixInvPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
  /-- 原稿第 650 行：「因此最大嵌入管半径 $R\ge r_0$」：$R$ 不小于各轴对半距的下确界。 -/
  tube_ge_of_pairs : ∀ i < D.drillCount, ∀ ρ : ℝ, (∀ pr : D.LiftPair i, ρ < D.pairR pr) → ρ ≤ D.tube i
  /-- 原稿第 674 至 680 行：Hodgson–Kerckhoff（原稿 [11] Ann. of Math. 2005，定理 6.2、6.5）的体积增量公式，
  连同第 680 行作者对已有尖点的流形「沿长度趋于无穷的斜率……取极限即得同一公式，细节从略」的推广：
  管半径大于 $0.531$ 时，每次钻孔的体积增量不超过 $\frac k4\int_{B^{-1}(2\pi\ell)}^1N/D\,dz'$（$B^{-1}$ 取递减支）。
  原稿每次钻孔都发生在已有尖点的流形上，所以这一步用到的是作者的推广，不是文献原定理本身。 -/
  drill_volume_increment : ∀ i < D.drillCount, 531 / 1000 < D.tube i → ∀ z₀ : ℝ,
    Real.sqrt (Real.sqrt 5 - 2) ≤ z₀ → z₀ ≤ 1 → hkB z₀ = 2 * π * D.len i →
      D.vol (i + 1) - D.vol i ≤ tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z
  /-- 原稿第 704 行：「由 Jørgensen 不等式 [12]，腰长为 $1$ 的尖点邻域总可同时嵌入（将两抛物不动点置为 $\infty$ 与 $0$，
  对应矩阵最短平移参数 $l,m$ 满足 $|lm|\ge1$）」。Jørgensen 不等式本身（原稿 [12] Amer. J. Math. 1976）没有单列字段。 -/
  jorgensen_embedding : D.cuspEmbeds 1
  /-- 原稿第 704 行：「由 [8, 定理 1.5] 可用 Margulis 数 $\log3$ 将同时嵌入的腰长提至 $2/\sqrt3$
  （否则两扩张极限球相交处两不交换抛物元位移均小于 $\log3$）」。 -/
  margulis_embedding : MargulisAt D D.groupP (Real.log 3) → D.cuspEmbeds (2 / Real.sqrt 3)
  /-- 能同时嵌入的腰长往下封闭（原稿第 704 行由 $We^{s/2}\le$ 可嵌入腰长推出嵌入时默认）。 -/
  embeds_mono : ∀ w w' : ℝ, D.cuspEmbeds w → 0 < w' → w' ≤ w → D.cuspEmbeds w'
  /-- 原稿第 704 行：「因 $We^{s/2}$……所选截面（称顶层）界定的极限球内部不交，且普适覆盖中不同顶层极限球间距至少为 $s$」。 -/
  top_separated : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)) → D.topSep
  /-- $P$ 的尖点数（构造）。 -/
  card_cusp : Fintype.card D.Cusp = D.cusps D.drillCount
  /-- 原稿第 706 行：「取其平坦晶格基 $(W,0)$ 与 $(\tau,H)$，满足 $|\tau|\le W/2$、$H\ge\sqrt3W/2$」。 -/
  reduced_basis : ∀ c : D.Cusp, |D.latTau c| ≤ D.waist / 2 ∧ Real.sqrt 3 * D.waist / 2 ≤ D.latH c
  /-- 原稿第 706 行：「每个尖点商截面含 $3n$ 个网点」，$n=\lfloor H/a\rfloor$；这些点就是该尖点的顶层网点。 -/
  top_count : ∀ c : D.Cusp, D.topCount c = 3 * (⌊D.latH c / latA⌋).toNat ∧
    (Finset.univ.filter fun v : D.NetPt => D.topCusp v = some c).card = D.topCount c
  /-- 原稿第 706 至 709 行：「构造超晶格基……调整整数 $i$……若选得 $u\in[p/4,p/2]$……沿短对角线剖分网格平行四边形，
  得平面覆盖半径平方满足 $\le\frac{(h^2+u^2)(h^2+(p-u)^2)}{4h^2}$」，$p=W/3$、$n=\lfloor H/a\rfloor$、$h=H/n$。 -/
  planar_cover : ∀ c : D.Cusp,
    (∃ i : ℕ, i < (⌊D.latH c / latA⌋).toNat ∧ ∃ m : ℤ,
        D.waist / 3 / 4 ≤ |D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
            i * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)) - m * (D.waist / 3)| ∧
        |D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
            i * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)) - m * (D.waist / 3)| ≤ D.waist / 3 / 2) →
      ∃ u : ℝ, D.waist / 3 / 4 ≤ u ∧ u ≤ D.waist / 3 / 2 ∧
        D.planarCovSq c ≤ ((D.latH c / ⌊D.latH c / latA⌋) ^ 2 + u ^ 2) *
          ((D.latH c / ⌊D.latH c / latA⌋) ^ 2 + (D.waist / 3 - u) ^ 2) / (4 * (D.latH c / ⌊D.latH c / latA⌋) ^ 2)
  /-- 原稿第 714 行：「逐点添加距已有商流形网点至少为 $s$ 的点直至极大，得有限 $s$-分离网」。 -/
  net_separated : D.netSeparated
  /-- 原稿第 714 行：「点 $(w,z')$ 到顶层点 $(w_0,1)$ 距离不超过 $s$ 等价于 $|w-w_0|^2\le2z'\cosh s-z'^2-1$……
  知整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」。 -/
  band_covered : (∀ c : D.Cusp, ∀ z : ℝ, zMinus ≤ z → z ≤ zPlus →
      D.planarCovSq c < 2 * z * Real.cosh sepS - z ^ 2 - 1) → D.bandCovered
  /-- 原稿第 714 行：「而紧部覆盖由网的极大性保证。对深度超过 $z_+$ 的尖点区域，最近网点必属本顶层」。 -/
  net_covers : D.bandCovered → D.netCovers
  /-- 原稿第 716 行：「每个紧三维胞均有半径不超过 $s$ 的空外接球……非紧胞……（取球心在平坦空圆心正上方高度 $z_+$ 处，
  结合前文覆盖估计即得半径小于 $s$ 且底端在 $z_-$ 以上的空球）」。 -/
  delaunay_small : D.netCovers → D.delaunayExists →
    (∀ c : D.Cusp, D.planarCovSq c < 2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1) → D.delaunaySmall
  /-- 原稿第 718 行：「$P$ 不可约可定向」。 -/
  irreducible_orientable : D.irredOrient
  /-- 原稿第 718 行：「故可赋予全部网点提升一个覆盖变换不变的全序……由此得到兼含有限顶点与理想顶点的混合剖分，
  其中每条有限边的两端点均共处于某颗半径至多为 $s$ 的空支撑球上」。 -/
  support_balls : D.leftOrd → D.delaunaySmall → D.supportBalls
  /-- 原稿第 720 行：「任一抛物元在高度不超过 $1$ 的网点处位移亦至少为 $s$（因 $W\ge a$）……在 $v$ 处位移小于 $s$ 的覆盖变换
  彼此交换，若非平凡则必属同一双曲轴的循环稳定子；又所有闭测地线长不小于 $L=s/2$，故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。 -/
  short_elements : ShortCommute D D.groupP sepS → D.systoleP → latA ≤ D.waist → D.shortCyclic
  /-- 原稿第 720 行：「因此 $D_v\cap B(v,L)$ 至多被两个距 $v$ 至少 $L/2$ 的垂直平分面各切去一个球缺。在距心 $x\ge L/2$ 的球面上，
  单球缺所占立体角至多为 $2\pi(1-\tanh(L/2)/\tanh x)$」：核心体积不小于整球减两个这样的球缺。 -/
  core_ge_integral : D.shortCyclic → ∀ v : D.NetPt,
    (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) -
        2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 ≤
      D.coreVol v
  /-- 原稿第 726 行：「对顶层网点，改变该极限球的覆盖变换位移亦至少为 $s$，故其半径 $L$ 的整球 $B(v,L)$ 完整落于 $D_v$ 内」。 -/
  top_core_full : D.topSep → ∀ v : D.NetPt, (D.topCusp v).isSome →
    D.coreVol v = ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2
  /-- 邻点个数为 $k_v$。 -/
  nbr_card : ∀ v : D.NetPt, Fintype.card (D.Nbr v) = D.kv v
  /-- 原稿第 728 行：「$0<b\le c\le p_0:=\tanh s$」：邻点在 Poincaré 球模型里的欧氏模在 $(0,\tanh s]$ 内。 -/
  nbr_norm : D.supportBalls → ∀ (v : D.NetPt) (h : D.Nbr v), 0 < ‖D.nbrPos h‖ ∧ ‖D.nbrPos h‖ ≤ Real.tanh sepS
  /-- 原稿第 728 行：「支撑 $v$ 与 $cf$ 的空球在该模型中为过原点的欧氏球，其直径向量 $w$ 满足 $|w|\le p_0$、$w\cdot f=c$
  及 $w\cdot e\le b$（因 $be$ 不在球内）」。 -/
  support_diameter : D.supportBalls → ∀ (v : D.NetPt) (h₁ h₂ : D.Nbr v), h₁ ≠ h₂ →
    ‖D.nbrPos h₁‖ ≤ ‖D.nbrPos h₂‖ →
      ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ Real.tanh sepS ∧
        inner ℝ w (‖D.nbrPos h₂‖⁻¹ • D.nbrPos h₂) = ‖D.nbrPos h₂‖ ∧
        inner ℝ w (‖D.nbrPos h₁‖⁻¹ • D.nbrPos h₁) ≤ ‖D.nbrPos h₁‖
  /-- 原稿第 728 行：「结合 Poincaré 距离公式」：$\sinh(d/2)=|x-y|/\sqrt{(1-|x|^2)(1-|y|^2)}$。 -/
  poincare_distance : ∀ (v : D.NetPt) (h₁ h₂ : D.Nbr v),
    Real.sinh (D.nbrDist h₁ h₂ / 2) =
      ‖D.nbrPos h₁ - D.nbrPos h₂‖ / Real.sqrt ((1 - ‖D.nbrPos h₁‖ ^ 2) * (1 - ‖D.nbrPos h₂‖ ^ 2))
  /-- 原稿第 720、734、736 行：不同商流形网点间距至少为 $s$；距离小于 $s$ 的邻点对形如 $w,gw$，距离至少为 $\ell(g)\ge L$。
  所以任意两个不同邻点的距离至少为 $L$。 -/
  nbr_dist_ge : D.shortCyclic → ∀ (v : D.NetPt) (h₁ h₂ : D.Nbr v), h₁ ≠ h₂ → lenL ≤ D.nbrDist h₁ h₂
  /-- 原稿第 736 行：「这样的点对必同属一轨道……每个非平凡连通分量必为连续轨道链 $w,gw,\ldots,g^qw$」：
  例外图的连通分量是链，例外边数等于各分量点数减一之和。 -/
  chain_structure : D.shortCyclic → ∀ v : D.NetPt,
    D.excEdgeCount v = ∑ i, (D.chainSize v i - 1) ∧ ∑ i, D.chainSize v i = D.kv v ∧ ∀ i, 1 ≤ D.chainSize v i
  /-- 原稿第 736 至 742 行：「相隔 $j$ 步的两点距离至少为 $|j|L$。因全部邻点均在 $B(v,2s)$ 内……$8L\le\ldots\le4s=8L$，
  等号迫使……矛盾」：$q+1$ 点链满足 $qL<4s$。 -/
  chain_length : D.shortCyclic → ∀ (v : D.NetPt) (i : Fin (D.chainCount v)),
    ((D.chainSize v i : ℝ) - 1) * lenL < 4 * sepS
  /-- 原稿第 744 行：「两球冠在冠心距 $2\beta$ 处重叠面积最大，由球面等腰三角形与 Gauss–Bonnet 公式……
  得球面透镜面积 $O=2\pi-4\arcsin v_0-4c\arccos t$」。 -/
  lens_overlap : ∀ ϑ : ℝ, 2 * Real.arcsin capSinBeta ≤ ϑ → ϑ ≤ π → D.capOverlap ϑ ≤ lensArea
  /-- 原稿第 734、744 行：「间距不小于 $s$ 的两邻点对应球冠内部不交」「球冠并面积不超过 $4\pi$」：
  $k_vA-(\text{例外边数})\cdot O\le4\pi$。 -/
  cap_union : ∀ v : D.NetPt,
    (∀ h₁ h₂ : D.Nbr v, h₁ ≠ h₂ → sepS ≤ D.nbrDist h₁ h₂ → 2 * Real.arcsin capU ≤ D.nbrAngle h₁ h₂) →
    (∀ h₁ h₂ : D.Nbr v, h₁ ≠ h₂ → D.nbrDist h₁ h₂ < sepS → D.capOverlap (D.nbrAngle h₁ h₂) ≤ lensArea) →
      (D.kv v : ℝ) * capArea - D.excEdgeCount v * lensArea ≤ 4 * π
  /-- 原稿第 760 行：「按入射重数逐有限顶点计数四面体角……得 $4(M-2b)+3(2b)=2\sum_vk_v-4m+2b$」。 -/
  corner_count : 4 * ((D.mixedTetra : ℝ) - 2 * D.topNum) + 3 * (2 * (D.topNum : ℝ)) =
    2 * ∑ v, (D.kv v : ℝ) - 4 * (Fintype.card D.NetPt : ℝ) + 2 * D.topNum
  /-- 原稿第 766 至 772 行：生成森林、挖去对偶面、骨架坍缩，「故真顶点数至多为 $M-2b-(m-b)$」。 -/
  collapse_true_vertices : (D.trueVerts : ℝ) ≤
    D.mixedTetra - 2 * (D.topNum : ℝ) - ((Fintype.card D.NetPt : ℝ) - D.topNum)
  /-- 原稿第 768 行：「随后在每个穿孔面的特征圆盘内将剩余环带向边界坍缩……得一几乎单骨架」：坍缩所得的多面体是 $P$ 的
  几乎单 spine（「按森林由根至叶依次接入，补分量保持为边界环面的乘积领」）。 -/
  collapse_is_spine : D.isSpine
  /-- 原稿第 782 行：「因平坦晶格面积至少为 $\sqrt3W^2/2$，高度 $z_+$ 以上的深尖点体积至少为 $Q=\sqrt3W^2/(4z_+^2)$」。 -/
  deep_cusp_vol : ∀ c : D.Cusp, Real.sqrt 3 * D.waist ^ 2 / (4 * zPlus ^ 2) ≤ D.deepVol c
  /-- 原稿第 782 行：「各尖点高度大于 $z_+$ 的深部与所有核心球均内部不交（顶层球顶至多 $e^L<z_+$，非顶层网点高度至多 $z_-$，
  其 $L$-球亦不及 $z_+$）」。 -/
  deep_disjoint : Real.exp lenL < zPlus → zMinus * Real.exp lenL < zPlus → D.deepDisjoint
  /-- 原稿第 784 行：「不同 Dirichlet 胞与各深尖点两两内部不交」：核心体积与深尖点体积之和不超过 $P$ 的体积。 -/
  volume_disjoint : D.deepDisjoint →
    ∑ v, D.coreVol v + ∑ c, D.deepVol c ≤ D.vol D.drillCount

/-- 作者的论证，本形式化未机器验证，按节分组。 -/
structure AuthorArgumentsUnverified (D : KnotData) : Prop where
  /-- 第 2 节。 -/
  sec2 : Sec2Author D
  /-- 第 8、9 节。 -/
  geom : GeomAuthor D

end LinearVolumeBound
