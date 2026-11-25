module

public import LinearVolumeBound.KnotPremises
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# 第 2 节：命题 2.1（原稿第 79 至 151 行）

命题 2.1：若对称量子 $6j$-符号满足 $|\{6j\}_{e^{ih}}|\le C_ar^{b_a}e^{c/h}$，则 $|j_N(K)|\le AN^pe^{cTN/(2\pi)}$。

原稿的证明分两段：

1. 第 95 至 119 行：在奇数阶单位根 $q=e^{2\pi ia/r}$ 上估计 $P_N(K;q^2)$，得式 (2.2)。用到的几何、拓扑断言是
   $(2.1)$（作者）、Detcherry–Kalfagianni–Yang 公式（文献）、「赋平凡表示等价于删去 $B$」（作者）；
   其余（$|q^N-q^{-N}|\ge4/r$、开方吸收）是要证的定理。
2. 第 121 至 151 行：取 $2N$ 个奇数阶节点，用 Lagrange 插值与留数定理回到 $e^{2\pi i/N}$。只用
   Garoufalidis–Lê 的系数界（文献）与复分析，全部是要证的定理。

陈述照原稿的推导顺序排列，每条注释引原稿原文。

## 约定值

- $q-q^{-1}=0$ 时 `qBracket` 按除以 0 得 0；本文件只在 $r\ge3$ 为奇数、与 $a$ 互素时用它，这时 $q-q^{-1}\ne0$。
- `rNode` 用自然数减法 $2aN-(2j-1)$；节点只取 $1\le j\le N$、$a\ge1$，这时 $2j-1\le 2aN$，不截断。
- `nodeU` 在 $a=0$ 或 $N=0$ 时分母为 0、按约定取 0；陈述都要求 $a\ge1$、$N\ge1$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Complex

/-! ### 具体定义 -/

/-- $A_r=(-1)^{a+1}e^{\pi ia/r}$（原稿第 95 行）。 -/
noncomputable def aR (a r : ℕ) : ℂ := (-1) ^ (a + 1) * Complex.exp (π * Complex.I * a / r)

/-- $H=cT/(2\pi)$（原稿第 115 行）。 -/
noncomputable def hConst (c : ℝ) (T : ℕ) : ℝ := c * T / (2 * π)

/-- $G_N(z)=e^{-HN(1+z)}P_N\!\left(K;\exp\frac{2\pi i}{N(1+z)}\right)$（原稿第 126 行）。 -/
noncomputable def gN (P : ℕ → ℤ →₀ ℂ) (H : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((H : ℂ) * N * (1 + z))) * laurentEval (P N) (Complex.exp (2 * π * Complex.I / (N * (1 + z))))

/-- 节点 $u_j^\pm=\pm(j-1/2)/(aN)$（原稿第 131 行）；`true` 对应 $+$。 -/
noncomputable def nodeU (a N : ℕ) (s : Bool) (j : ℕ) : ℝ := (if s then 1 else -1) * ((j : ℝ) - 1 / 2) / (a * N)

/-- 节点对应的阶数 $r_j^\pm=2aN\pm(2j-1)$（原稿第 134 行）。 -/
def rNode (a N : ℕ) (s : Bool) (j : ℕ) : ℕ := if s then 2 * a * N + (2 * j - 1) else 2 * a * N - (2 * j - 1)

/-- 节点的下标集 $\{\pm\}\times\{1,\ldots,N\}$，共 $2N$ 个。 -/
def nodeIdx (N : ℕ) : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 N

/-- $\Omega(z)=\prod_{j=1}^N(z-u_j^+)(z-u_j^-)$（原稿第 139 行）。 -/
noncomputable def omegaC (a N : ℕ) (z : ℂ) : ℂ := ∏ x ∈ nodeIdx N, (z - (nodeU a N x.1 x.2 : ℂ))

/-- 中心插值权重 $w_x=\prod_{y\ne x}\frac{0-u_y}{u_x-u_y}$：Lagrange 基多项式在 $0$ 处的值（原稿第 145 行）。 -/
noncomputable def centerWeight (a N : ℕ) (x : Bool × ℕ) : ℝ :=
  ∏ y ∈ (nodeIdx N).erase x, (0 - nodeU a N y.1 y.2) / (nodeU a N x.1 x.2 - nodeU a N y.1 y.2)

/-- Lagrange 插值多项式在 $0$ 处的值 $I(0)=\sum_xw_xG(u_x)$（原稿第 139 行）。 -/
noncomputable def lagrangeCenter (a N : ℕ) (G : ℂ → ℂ) : ℂ :=
  ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) * G (nodeU a N x.1 x.2)

/-- 命题 2.1 的假设（原稿第 83 至 87 行）：「对每个固定的 $2$ 的幂 $a\ge4$，当奇数 $r$ 充分大时……每个可容许着色的
对称量子 $6j$-符号均满足 $|\{6j\}_{e^{ih}}|\le C_ar^{b_a}e^{c/h}$，其中 $c$ 与 $a,r$ 及具体着色无关，$C_a,b_a$ 可依赖于 $a$」。 -/
def SixjHypOf (sixj : ℕ → ℕ → (Fin 6 → ℕ) → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℕ, IsPowTwoGe4 a → ∃ Ca ba : ℝ, ∃ r₀ : ℕ, SixjBoundAtOf sixj c a Ca ba r₀

/-- 命题 2.1 的假设，取 `D.sixj`。 -/
def SixjHyp (D : KnotData) (c : ℝ) : Prop := SixjHypOf D.sixj c

/-! ### 锚点 -/

/-- 锚点：$a=1$、$r=3$ 时 $A_r=e^{\pi i/3}$。 -/
theorem aR_one_three : aR 1 3 = Complex.exp (π * Complex.I / 3) := by
  sorry

/-- 锚点：$c=2\pi$、$T=3$ 时 $H=3$。 -/
theorem hConst_two_pi : hConst (2 * π) 3 = 3 := by
  sorry

/-- 锚点：$P_1=t$、$H=1$ 时 $G_1(0)=e^{-1}\cdot e^{2\pi i}=e^{-1}$。 -/
theorem gN_anchor : gN (fun _ => Finsupp.single 1 1) 1 1 0 = Complex.exp (-1) := by
  sorry

/-- 锚点：$P_N\equiv t$、$H=0$、$N=2$、$z=1$ 时 $G_2(1)=\exp\frac{2\pi i}{2\cdot2}=i$（检验 $N(1+z)$ 的归一化）。 -/
theorem gN_anchor_two : gN (fun _ => Finsupp.single 1 1) 0 2 1 = Complex.I := by
  sorry

/-- 锚点：模恒为 $0$ 时 $c=0$ 的假设成立；模为 $e^r$ 时不成立（对固定的 $a=4$，$e^r$ 不受 $C_ar^{b_a}$ 控制）。 -/
theorem sixjHypOf_anchor :
    SixjHypOf (fun _ _ _ => 0) 0 ∧ ¬ SixjHypOf (fun _ r _ => Real.exp r) 0 := by
  sorry

/-- 锚点：$a=4$、$N=2$ 时 $u_1^+=1/16$、$u_2^-=-3/16$。 -/
theorem nodeU_anchor : nodeU 4 2 true 1 = 1 / 16 ∧ nodeU 4 2 false 2 = -3 / 16 := by
  sorry

/-- 锚点：$a=4$、$N=2$ 时 $r_1^+=17$、$r_2^-=13$。 -/
theorem rNode_anchor : rNode 4 2 true 1 = 17 ∧ rNode 4 2 false 2 = 13 := by
  sorry

/-- 锚点：$a=2$、$N=1$ 时节点为 $\pm1/4$，$\Omega(z)=z^2-1/16$，$\Omega(1)=15/16$。 -/
theorem omegaC_anchor : omegaC 2 1 1 = 15 / 16 := by
  sorry

/-- 锚点：$N=1$ 时两个节点对称，中心权重各为 $1/2$。 -/
theorem centerWeight_anchor : centerWeight 2 1 (true, 1) = 1 / 2 := by
  sorry

/-- 锚点：$N=1$、$G(z)=z+1$ 时 $I(0)=\frac12(1+\frac14)+\frac12(1-\frac14)=1$。 -/
theorem lagrangeCenter_anchor : lagrangeCenter 2 1 (fun z => z + 1) = 1 := by
  sorry

/-! ### 第 95 行：单位根 -/

/-- 「$A_r^2=q$」。 -/
theorem aR_sq (a r : ℕ) : aR a r ^ 2 = qOf a r := by
  sorry

/-- 「由于 $r$ 为奇数且与 $a$ 互素，$A_r$ 是本原 $2r$ 次单位根」。 -/
theorem aR_isPrimitiveRoot {a r : ℕ} (hr : Odd r) (hcop : Nat.Coprime a r) : IsPrimitiveRoot (aR a r) (2 * r) := by
  sorry

/-- 「相应的有色 Jones 多项式变量为 $t=A_r^4=q^2$」。 -/
theorem aR_pow_four (a r : ℕ) : aR a r ^ 4 = qOf a r ^ 2 := by
  sorry

/-! ### 第 109 至 113 行 -/

/-- 「只要 $1\le N\le m$，该项便落在上述非负平方和中，结合 (2.1) 即得」左半：
$\frac{|q^N-q^{-N}|^2}{r}|P_N(K;q^2)|^2\le U_r(P;q)$。 -/
theorem term_le_stateSum (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {a : ℕ} (ha : IsPowTwoGe4 a) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N → N ≤ (r - 1) / 2 →
      ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ ^ 2 / r * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2 ≤ ‖D.U a r‖ := by
  sorry

/-! ### 第 115 行 -/

/-- 「因为 $\gcd(2a,r)=1$ 且 $0<N<r$，角度 $2\pi aN/r$ 距 $\pi\mathbb Z$ 至少为 $\pi/r$」。 -/
theorem angle_dist_ge {a r N : ℕ} (hcop : Nat.Coprime (2 * a) r) (hN0 : 0 < N) (hNr : N < r) (k : ℤ) :
    π / r ≤ |2 * π * a * N / r - k * π| := by
  sorry

/-- 「从而 $|q^N-q^{-N}|\ge2\sin(\pi/r)$」。 -/
theorem two_sin_le_norm {a r N : ℕ} (hcop : Nat.Coprime (2 * a) r) (hN0 : 0 < N) (hNr : N < r) :
    2 * Real.sin (π / r) ≤ ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ := by
  sorry

/-- 「$2\sin(\pi/r)\ge4/r$」。 -/
theorem four_div_le_two_sin {r : ℕ} (hr : 2 ≤ r) : 4 / (r : ℝ) ≤ 2 * Real.sin (π / r) := by
  sorry

/-- 式 (2.2)：「记 $H=cT/(2\pi)$，对上式两边开方并将 $r$ 的幂吸收进前因子，得到
$|P_N(K;e^{4\pi ia/r})|\le C'_ar^{p_a}e^{Hr/(2a)}$，$1\le N\le\frac{r-1}{2}$」。 -/
theorem eq_two_two (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {c : ℝ} (hc : 0 ≤ c) {a : ℕ} (ha : IsPowTwoGe4 a) {Ca ba : ℝ} {r₀ : ℕ} (h6j : SixjBoundAt D c a Ca ba r₀) :
    ∃ C' p : ℝ, ∃ r₁ : ℕ, ∀ r : ℕ, r₁ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N → N ≤ (r - 1) / 2 →
      ‖laurentEval (D.coeffP N) (Complex.exp (4 * π * Complex.I * a / r))‖ ≤
        C' * (r : ℝ) ^ p * Real.exp (hConst c D.T * r / (2 * a)) := by
  sorry

/-- 「若令 $r=2aN$，式 (2.2) 中的单位根恰好为 $e^{2\pi i/N}$」。 -/
theorem exp_root_two_a_N {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    Complex.exp (4 * π * Complex.I * a / (2 * a * N : ℕ)) = Complex.exp (2 * π * Complex.I / N) := by
  sorry

/-! ### 第 123 至 129 行：$G_N$ 的界 -/

/-- 「它在闭圆盘 $|z|\le1/2$ 的某邻域内全纯」。 -/
theorem gN_differentiableOn (P : ℕ → ℤ →₀ ℂ) (H : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ ρ : ℝ, 1 / 2 < ρ ∧ DifferentiableOn ℂ (gN P H N) (Metric.ball 0 ρ) := by
  sorry

/-- 「在此闭圆盘上 $|1/(1+z)|\le2$ 且 $\operatorname{Re}(1+z)>0$」。 -/
theorem disk_facts {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖1 / (1 + z)‖ ≤ 2 ∧ 0 < (1 + z).re := by
  sorry

/-- 「故 $|e^{-HN(1+z)}|\le1$」（$H\ge0$）。 -/
theorem norm_exp_neg_le_one {H : ℝ} (hH : 0 ≤ H) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp (-((H : ℂ) * N * (1 + z)))‖ ≤ 1 := by
  sorry

/-- 「每个单项 $t^k$ 的模至多为 $e^{4\pi D'_0N}$」（$|k|\le D'_0N^2$）。 -/
theorem norm_monomial_le {D₀ : ℝ} {N : ℕ} (hN : 1 ≤ N) {k : ℤ} (hk : |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp (2 * π * Complex.I / (N * (1 + z))) ^ k‖ ≤ Real.exp (4 * π * D₀ * N) := by
  sorry

/-- 「记 $M=\log A_0+4\pi D'_0$，则 $|G_N(z)|\le e^{MN}$」（$|z|\le1/2$，系数满足 Garoufalidis–Lê 的两条界）。 -/
theorem norm_gN_le {P : ℕ → ℤ →₀ ℂ} {A₀ D₀ H : ℝ} {N : ℕ} (hN : 1 ≤ N) (hH : 0 ≤ H) (hA : 1 ≤ A₀)
    (hsupp : ∀ k ∈ (P N).support, |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2) (hsum : (P N).sum (fun _ c => ‖c‖) ≤ A₀ ^ N)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖gN P H N z‖ ≤ Real.exp ((Real.log A₀ + 4 * π * D₀) * N) := by
  sorry

/-! ### 第 131 至 137 行：节点 -/

/-- 「先选定仅依赖于 $K$ 的 $2$ 的幂 $a\ge4$，使 $e^M(2/(a-2))^2<1$」。 -/
theorem exists_pow_two_choice (M : ℝ) : ∃ a : ℕ, IsPowTwoGe4 a ∧ Real.exp M * (2 / ((a : ℝ) - 2)) ^ 2 < 1 := by
  sorry

/-- 「$r_j^\pm=2aN(1+u_j^\pm)=2aN\pm(2j-1)$」。 -/
theorem rNode_eq {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    (rNode a N x.1 x.2 : ℝ) = 2 * a * N * (1 + nodeU a N x.1 x.2) := by
  sorry

/-- 「这些 $r_j^\pm$ 均为与 $a$ 互素的奇数」（$a$ 为 $2$ 的幂）。 -/
theorem rNode_odd_coprime {a N : ℕ} (ha : IsPowTwoGe4 a) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    Odd (rNode a N x.1 x.2) ∧ Nat.Coprime a (rNode a N x.1 x.2) := by
  sorry

/-- 「满足 $r_j^\pm\ge(2a-2)N+1\ge2N+1$ 与 $r_j^\pm=O_a(N)$」；$O_a(N)$ 取显式界 $r_j^\pm\le(2a+2)N$。 -/
theorem rNode_bounds {a N : ℕ} (ha : 2 ≤ a) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    (2 * a - 2) * N + 1 ≤ rNode a N x.1 x.2 ∧ 2 * N + 1 ≤ (2 * a - 2) * N + 1 ∧
      rNode a N x.1 x.2 ≤ (2 * a + 2) * N := by
  sorry

/-- 「代入 (2.2) 后，指数 $Hr_j^\pm/(2a)=HN(1+u_j^\pm)$」。 -/
theorem exponent_cancel (H : ℝ) {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    H * rNode a N x.1 x.2 / (2 * a) = H * N * (1 + nodeU a N x.1 x.2) := by
  sorry

/-- 节点处 (2.2) 的单位根与 $G_N$ 的自变量对应：$e^{4\pi ia/r_j^\pm}=\exp\frac{2\pi i}{N(1+u_j^\pm)}$。 -/
theorem eval_point_node {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    Complex.exp (4 * π * Complex.I * a / (rNode a N x.1 x.2 : ℕ)) =
      Complex.exp (2 * π * Complex.I / (N * (1 + (nodeU a N x.1 x.2 : ℂ)))) := by
  sorry

/-- 「……恰好被 $G_N$ 中的归一化因子抵消，故所有节点上均有 $|G_N(u_j^\pm)|\le C''_aN^{p_a}$」
（$N$ 充分大，使 $r_j^\pm$ 落入 (2.2) 的「$r$ 充分大」范围）。 -/
theorem norm_gN_node_le (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {c : ℝ} (hc : 0 ≤ c) {a : ℕ} (ha : IsPowTwoGe4 a) {Ca ba : ℝ} {r₀ : ℕ} (h6j : SixjBoundAt D c a Ca ba r₀) :
    ∃ C'' p : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ x ∈ nodeIdx N,
      ‖gN D.coeffP (hConst c D.T) N (nodeU a N x.1 x.2)‖ ≤ C'' * (N : ℝ) ^ p := by
  sorry

/-! ### 第 139 至 142 行：插值误差 -/

/-- 「由于 $|u_j^\pm|<1/a$」。 -/
theorem abs_nodeU_lt {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    |nodeU a N x.1 x.2| < 1 / a := by
  sorry

/-- 「在圆周 $|z|=1/2$ 上有 $|\Omega(0)/\Omega(z)|\le(2/(a-2))^{2N}$」（$a\ge3$）。 -/
theorem omega_ratio_le {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    ‖omegaC a N 0 / omegaC a N z‖ ≤ (2 / ((a : ℝ) - 2)) ^ (2 * N) := by
  sorry

/-- 「对 $G_N(z)\Omega(0)/(z\Omega(z))$ 沿 $|z|=1/2$ 运用留数定理」：围道积分等于 $2\pi i\,(G(0)-I(0))$
（$G$ 在半径大于 $1/2$ 的圆盘上全纯，节点都在圆内）。 -/
theorem residue_identity {G : ℂ → ℂ} {ρ : ℝ} (hρ : 1 / 2 < ρ) (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ))
    {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) :
    (∮ z in C(0, 1 / 2), G z * omegaC a N 0 / (z * omegaC a N z)) =
      2 * π * Complex.I * (G 0 - lagrangeCenter a N G) := by
  sorry

/-- 「立得插值误差 $|G_N(0)-I(0)|\le e^{MN}(2/(a-2))^{2N}$」：圆周上 $|G|\le B$ 时误差不超过 $B(2/(a-2))^{2N}$。 -/
theorem interp_error_le {G : ℂ → ℂ} {ρ : ℝ} (hρ : 1 / 2 < ρ) (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ))
    {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) {B : ℝ} (hB : ∀ z : ℂ, ‖z‖ = 1 / 2 → ‖G z‖ ≤ B) :
    ‖G 0 - lagrangeCenter a N G‖ ≤ B * (2 / ((a : ℝ) - 2)) ^ (2 * N) := by
  sorry

/-- 「$e^{MN}(2/(a-2))^{2N}<1$」（$e^M(2/(a-2))^2<1$、$N\ge1$）。 -/
theorem interp_error_lt_one {M : ℝ} {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N)
    (hchoice : Real.exp M * (2 / ((a : ℝ) - 2)) ^ 2 < 1) :
    Real.exp (M * N) * (2 / ((a : ℝ) - 2)) ^ (2 * N) < 1 := by
  sorry

/-! ### 第 145 至 151 行：中心权重与汇总 -/

/-- 「由对称性 $|w_j^+|=|w_j^-|$」。 -/
theorem abs_centerWeight_symm {a N j : ℕ} (ha : 1 ≤ a) (hj : j ∈ Finset.Icc 1 N) :
    |centerWeight a N (true, j)| = |centerWeight a N (false, j)| := by
  sorry

/-- 「消去公共网格尺度后直接化简 Lagrange 乘积，有
$|w_j^\pm|=\frac{\prod_{l=1}^N(l-1/2)^2}{(j-1/2)(N-j)!(N+j-1)!}$」。 -/
theorem abs_centerWeight_eq {a N : ℕ} (ha : 1 ≤ a) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    |centerWeight a N x| = (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2) ^ 2) /
      (((x.2 : ℝ) - 1 / 2) * (N - x.2).factorial * (N + x.2 - 1).factorial) := by
  sorry

/-- 「$\le\frac{(N!)^2}{\frac12(N-1)!N!}=2N$」。 -/
theorem weight_formula_le {N j : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2) ^ 2) / (((j : ℝ) - 1 / 2) * (N - j).factorial * (N + j - 1).factorial) ≤
      ((N.factorial : ℝ) ^ 2) / (1 / 2 * (N - 1).factorial * N.factorial) ∧
    ((N.factorial : ℝ) ^ 2) / (1 / 2 * (N - 1).factorial * N.factorial) = 2 * N := by
  sorry

/-- 「因节点共 $2N$ 个，故 $|G_N(0)|\le1+4C''_aN^{p_a+2}$」：插值误差小于 $1$、节点值不超过 $C''N^p$ 时。 -/
theorem norm_center_le {G : ℂ → ℂ} {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {C'' p : ℝ}
    (herr : ‖G 0 - lagrangeCenter a N G‖ < 1)
    (hnode : ∀ x ∈ nodeIdx N, ‖G (nodeU a N x.1 x.2)‖ ≤ C'' * (N : ℝ) ^ p) :
    ‖G 0‖ ≤ 1 + 4 * C'' * (N : ℝ) ^ (p + 2) := by
  sorry

/-- 「还原 $G_N(0)=e^{-HN}j_N(K)$」。 -/
theorem gN_zero_eq (D : KnotData) (H : ℝ) (N : ℕ) :
    gN D.coeffP H N 0 = Complex.exp (-((H : ℂ) * N)) * D.jN N := by
  sorry

/-- 命题 2.1（原稿第 83 至 92 行）：设 $c\ge0$，对称量子 $6j$-符号满足命题的假设，则存在常数 $A,p$，
对所有 $N\ge1$ 有 $|j_N(K)|\le AN^pe^{cTN/(2\pi)}$。「将有限个尚未满足充分大条件的较小 $N$ 吸收至常数 $A$ 中」。 -/
theorem proposition_2_1 (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {c : ℝ} (hc : 0 ≤ c) (h6j : SixjHyp D c) :
    ∃ A p : ℝ, ∀ N : ℕ, 1 ≤ N → ‖D.jN N‖ ≤ A * (N : ℝ) ^ p * Real.exp (c * D.T * N / (2 * π)) := by
  sorry

end LinearVolumeBound
