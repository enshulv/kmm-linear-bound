module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Deriv

/-!
# 第 8 节引理 8.1 的数值与初等实分析部分（原稿第 591 至 658 行）

引理 8.1 的证明分两段：先反设管半径 $r\le r_0=\frac12\log 2$，用八块参数区域逐块推出 $S^2<1/3$，
与 Margulis 数 $\log 3$ 给出的 $S^2\ge 1/3$（式 (8.1)）矛盾；再用管面积函数 $h_1$ 的数值推出 $R>r_1$。

本文件只做不涉及双曲几何的部分：
- $X x$、$Y x$ 的坐标公式（第 607 行）、Margulis 数（第 599 行）、管面积定理（第 652 行）属于拓扑几何层，
  阶段 4 以文献公理接入；这里把 $A,B,C$ 与 $S^2=A^2+(C\sin p-B\cos p)^2$ 当作给定的实数式。
- 第 613 至 650 行：恒等式、(8.2)、(8.3)、八块表、精确值与有理界，结论是「处处与 (8.1) 矛盾」。
- 第 652 行：$h_1(r_0)$、$h_1(r_1)$ 的值与 $2\pi L$ 的比较。
- 第 654 至 658 行附注的数值。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-! ### 记号 -/

/-- 长度阈值 $L=\frac12\log(4/3)$（原稿第 591 行）。 -/
noncomputable def lenL : ℝ := 1 / 2 * Real.log (4 / 3)

/-- $r_0=\frac12\log 2$（原稿第 613 行）。 -/
noncomputable def tubeR0 : ℝ := 1 / 2 * Real.log 2

/-- $r_1=\operatorname{artanh}(1/2)$（原稿第 652 行）。 -/
noncomputable def tubeR1 : ℝ := Real.artanh (1 / 2)

/-- $a_n=\cosh(nL)$（原稿第 613 行）。 -/
noncomputable def aN (n : ℕ) : ℝ := Real.cosh (n * lenL)

/-- $b_n=\sinh(nL)$（原稿第 613 行）。 -/
noncomputable def bN (n : ℕ) : ℝ := Real.sinh (n * lenL)

/-- $A=(\cosh(n\ell)-\cos(n\theta))\sinh r\cosh r$（原稿第 604 行）。 -/
noncomputable def coordA (n : ℕ) (ℓ θ r : ℝ) : ℝ :=
  (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r * Real.cosh r

/-- $B=\sin(n\theta)\sinh r$（原稿第 604 行）。 -/
noncomputable def coordB (n : ℕ) (θ r : ℝ) : ℝ := Real.sin (n * θ) * Real.sinh r

/-- $C=\sinh(n\ell)\cosh r$（原稿第 604 行）。 -/
noncomputable def coordC (n : ℕ) (ℓ r : ℝ) : ℝ := Real.sinh (n * ℓ) * Real.cosh r

/-- $S^2=A^2+(C\sin p-B\cos p)^2$（原稿式 (8.1) 左端）。 -/
noncomputable def sSq (n : ℕ) (ℓ θ r p : ℝ) : ℝ :=
  coordA n ℓ θ r ^ 2 + (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p) ^ 2

/-! ### 第 610、613 行 -/

/-- 「$\sinh^2(\frac12\log 3)=\frac13$」（式 (8.1) 右端）。 -/
theorem sinh_sq_half_log_three : Real.sinh (1 / 2 * Real.log 3) ^ 2 = 1 / 3 := by
  sorry

/-- 「反设 $r\le r_0$，则 $\sinh r\le 1/(2\sqrt2)$、$\cosh r\le 3/(2\sqrt2)$」。 -/
theorem sinh_cosh_le_of_le_r0 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ tubeR0) :
    Real.sinh r ≤ 1 / (2 * Real.sqrt 2) ∧ Real.cosh r ≤ 3 / (2 * Real.sqrt 2) := by
  sorry

/-- 「恒等式 $A^2+B^2+C^2=[\cosh(n\ell)+(\cosh(n\ell)-\cos(n\theta))\sinh^2 r]^2-1$」。 -/
theorem coord_sq_sum_eq (n : ℕ) (ℓ θ r : ℝ) :
    coordA n ℓ θ r ^ 2 + coordB n θ r ^ 2 + coordC n ℓ r ^ 2 =
      (Real.cosh (n * ℓ) + (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2) ^ 2 - 1 := by
  sorry

/-- 「及 $S^2\le A^2+B^2+C^2$」。 -/
theorem sSq_le_coord_sq_sum (n : ℕ) (ℓ θ r p : ℝ) :
    sSq n ℓ θ r p ≤ coordA n ℓ θ r ^ 2 + coordB n θ r ^ 2 + coordC n ℓ r ^ 2 := by
  sorry

/-- $0\le\ell\le L$ 时 $\cosh(n\ell)\le a_n$、$0\le\sinh(n\ell)\le b_n$（原稿把 $\ell$ 换成 $L$ 时默认的单调性）。 -/
theorem cosh_sinh_le_of_le_L (n : ℕ) {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ lenL) :
    Real.cosh (n * ℓ) ≤ aN n ∧ 0 ≤ Real.sinh (n * ℓ) ∧ Real.sinh (n * ℓ) ≤ bN n := by
  sorry

/-- 式 (8.2)：「若 $\cos(n\theta)\ge q$……得 $S^2\le\left(\frac{9a_n-q}{8}\right)^2-1$」。 -/
theorem sSq_le_eight_two (n : ℕ) {ℓ θ r p q : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ lenL) (hr0 : 0 ≤ r)
    (hr1 : r ≤ tubeR0) (hq : q ≤ Real.cos (n * θ)) :
    sSq n ℓ θ r p ≤ ((9 * aN n - q) / 8) ^ 2 - 1 := by
  sorry

/-- 式 (8.3)：「若进一步满足 $v\sin(n\theta)\ge 0$，则 (8.1) 括号内两项同号相减，平方不超过各自平方的较大者」，
$v=\cos p$，$p\in[0,\pi]$。 -/
theorem sSq_le_eight_three (n : ℕ) {ℓ θ r p q : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ lenL) (hr0 : 0 ≤ r)
    (hr1 : r ≤ tubeR0) (hp0 : 0 ≤ p) (hp1 : p ≤ π) (hq : q ≤ Real.cos (n * θ))
    (hsign : 0 ≤ Real.cos p * Real.sin (n * θ)) :
    sSq n ℓ θ r p ≤ 9 / 64 * (aN n - q) ^ 2 +
      max (9 / 8 * bN n ^ 2 * (1 - Real.cos p ^ 2)) (Real.cos p ^ 2 / 8) := by
  sorry

/-! ### 第 638 行：$\cos(n\theta)$ 与 $\sin(n\theta)/\sin\theta$ 写成 $u=-\cos\theta$ 的多项式 -/

/-- 「$\cos(n\theta)$ 依次为 $-u$、$2u^2-1$、$3u-4u^3$、$1-8u^2+8u^4$」。 -/
theorem cos_mul_eq_poly (θ : ℝ) :
    Real.cos (1 * θ) = -(-Real.cos θ) ∧
    Real.cos (2 * θ) = 2 * (-Real.cos θ) ^ 2 - 1 ∧
    Real.cos (3 * θ) = 3 * (-Real.cos θ) - 4 * (-Real.cos θ) ^ 3 ∧
    Real.cos (4 * θ) = 1 - 8 * (-Real.cos θ) ^ 2 + 8 * (-Real.cos θ) ^ 4 := by
  sorry

/-- 「$\sin(n\theta)/\sin\theta$ 依次为 $1$、$-2u$、$4u^2-1$、$4u(1-2u^2)$」，写成乘积形式，$\sin\theta=0$ 时也成立
（原稿「按连续性处理」）。 -/
theorem sin_mul_eq_poly (θ : ℝ) :
    Real.sin (1 * θ) = Real.sin θ * 1 ∧
    Real.sin (2 * θ) = Real.sin θ * (-2 * (-Real.cos θ)) ∧
    Real.sin (3 * θ) = Real.sin θ * (4 * (-Real.cos θ) ^ 2 - 1) ∧
    Real.sin (4 * θ) = Real.sin θ * (4 * (-Real.cos θ) * (1 - 2 * (-Real.cos θ) ^ 2)) := by
  sorry

/-! ### 第 627 至 638 行：八块表的余弦下界与符号条件（「可直接核验」） -/

/-- 表第 1 行：$u\in[-1,1/8]$，$n=1$，$-u\ge -1/8$。 -/
theorem block1_cos {u : ℝ} (h : u ≤ 1 / 8) : -1 / 8 ≤ -u := by
  sorry

/-- 表第 2 行：$u\in[1/4,2/3]$，$n=3$，$3u-4u^3\ge 11/16$。 -/
theorem block2_cos {u : ℝ} (h0 : 1 / 4 ≤ u) (h1 : u ≤ 2 / 3) : 11 / 16 ≤ 3 * u - 4 * u ^ 3 := by
  sorry

/-- 表第 3 行：$u\in[4/5,1]$，$n=2$，$2u^2-1\ge 7/25$。 -/
theorem block3_cos {u : ℝ} (h0 : 4 / 5 ≤ u) : 7 / 25 ≤ 2 * u ^ 2 - 1 := by
  sorry

/-- 表第 4 行：$u\in[1/8,1/4]$、$v\in[-1,0]$，$n=3$：$3u-4u^3\ge 1/3$，且 $v(4u^2-1)\ge 0$。 -/
theorem block4 {u v : ℝ} (h0 : 1 / 8 ≤ u) (h1 : u ≤ 1 / 4) (hv : v ≤ 0) :
    1 / 3 ≤ 3 * u - 4 * u ^ 3 ∧ 0 ≤ v * (4 * u ^ 2 - 1) := by
  sorry

/-- 表第 5 行：$u\in[1/8,1/4]$、$v\in[0,3/4]$，$n=1$：$-u\ge -1/4$，且 $v\cdot 1\ge 0$。 -/
theorem block5 {u v : ℝ} (h1 : u ≤ 1 / 4) (hv : 0 ≤ v) : -1 / 4 ≤ -u ∧ 0 ≤ v * 1 := by
  sorry

/-- 表第 6 行：$u\in[1/8,1/4]$、$v\in[3/4,1]$，$n=4$：$1-8u^2+8u^4\ge 1/2$，且 $v\cdot 4u(1-2u^2)\ge 0$。 -/
theorem block6 {u v : ℝ} (h0 : 1 / 8 ≤ u) (h1 : u ≤ 1 / 4) (hv : 0 ≤ v) :
    1 / 2 ≤ 1 - 8 * u ^ 2 + 8 * u ^ 4 ∧ 0 ≤ v * (4 * u * (1 - 2 * u ^ 2)) := by
  sorry

/-- 表第 7 行：$u\in[2/3,4/5]$、$v\in[-1,0]$，$n=2$：$2u^2-1\ge -1/9$，且 $v(-2u)\ge 0$。 -/
theorem block7 {u v : ℝ} (h0 : 2 / 3 ≤ u) (hv : v ≤ 0) :
    -1 / 9 ≤ 2 * u ^ 2 - 1 ∧ 0 ≤ v * (-2 * u) := by
  sorry

/-- 表第 8 行：$u\in[2/3,4/5]$、$v\in[0,1]$，$n=3$：$3u-4u^3\ge 1/3$，且 $v(4u^2-1)\ge 0$。 -/
theorem block8 {u v : ℝ} (h0 : 2 / 3 ≤ u) (h1 : u ≤ 4 / 5) (hv : 0 ≤ v) :
    1 / 3 ≤ 3 * u - 4 * u ^ 3 ∧ 0 ≤ v * (4 * u ^ 2 - 1) := by
  sorry

/-- 「将参数正方形 $(u,v)\in[-1,1]^2$ 划分为如下八块」：八块覆盖整个正方形。 -/
theorem blocks_cover {u v : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    u ≤ 1 / 8 ∨ (1 / 4 ≤ u ∧ u ≤ 2 / 3) ∨ 4 / 5 ≤ u ∨
    (1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ v ≤ 0) ∨ (1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 3 / 4) ∨
    (1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ 3 / 4 ≤ v) ∨ (2 / 3 ≤ u ∧ u ≤ 4 / 5 ∧ v ≤ 0) ∨
    (2 / 3 ≤ u ∧ u ≤ 4 / 5 ∧ 0 ≤ v) := by
  sorry

/-! ### 第 638 至 648 行：精确值与有理界 -/

/-- 「因 $e^L=2/\sqrt3$」。 -/
theorem exp_lenL : Real.exp lenL = 2 / Real.sqrt 3 := by
  sorry

/-- 「有精确值」$(a_1,a_2,a_3,a_4)=\left(\frac{7}{4\sqrt3},\frac{25}{24},\frac{91}{48\sqrt3},\frac{337}{288}\right)$。 -/
theorem aN_values :
    aN 1 = 7 / (4 * Real.sqrt 3) ∧ aN 2 = 25 / 24 ∧ aN 3 = 91 / (48 * Real.sqrt 3) ∧ aN 4 = 337 / 288 := by
  sorry

/-- $(b_1,b_2,b_3,b_4)=\left(\frac{1}{4\sqrt3},\frac{7}{24},\frac{37}{48\sqrt3},\frac{175}{288}\right)$。 -/
theorem bN_values :
    bN 1 = 1 / (4 * Real.sqrt 3) ∧ bN 2 = 7 / 24 ∧ bN 3 = 37 / (48 * Real.sqrt 3) ∧ bN 4 = 175 / 288 := by
  sorry

/-- 「前三行直接验证 $9a_n-q<16/\sqrt3$」：第 1、2、3 行的 $(n,q)$ 分别是 $(1,-1/8)$、$(3,11/16)$、$(2,7/25)$。 -/
theorem rows_one_to_three :
    9 * aN 1 - (-1 / 8) < 16 / Real.sqrt 3 ∧ 9 * aN 3 - 11 / 16 < 16 / Real.sqrt 3 ∧
      9 * aN 2 - 7 / 25 < 16 / Real.sqrt 3 := by
  sorry

/-- 「由 (8.2) 得 $S^2<1/3$」：$0<9a_n-q<16/\sqrt3$ 时 $\left(\frac{9a_n-q}{8}\right)^2-1<\frac13$。 -/
theorem eight_two_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 16 / Real.sqrt 3) : (x / 8) ^ 2 - 1 < 1 / 3 := by
  sorry

/-- 「后五行代入有理上界 $a_n<(33/32,17/16,11/10,6/5)_n$ 与 $b_n<(1/6,1/3,9/20,5/8)_n$」。 -/
theorem aN_bN_rational_bounds :
    aN 1 < 33 / 32 ∧ aN 2 < 17 / 16 ∧ aN 3 < 11 / 10 ∧ aN 4 < 6 / 5 ∧
    bN 1 < 1 / 6 ∧ bN 2 < 1 / 3 ∧ bN 3 < 9 / 20 ∧ bN 4 < 5 / 8 := by
  sorry

/-- 「式 (8.3) 对应 $n=1,2,3,4$ 的右端依次不超过」所列四个数：后五行逐块，(8.3) 右端不超过所列值。
$n=1$（第 5 行，$q=-1/4$，$v\in[0,3/4]$）。 -/
theorem eight_three_rhs_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 3 / 4) :
    9 / 64 * (aN 1 - (-1 / 4)) ^ 2 + max (9 / 8 * bN 1 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (33 / 32 + 1 / 4) ^ 2 + 9 / 128 := by
  sorry

/-- $n=2$（第 7、8 行，$q\in\{-1/9,1/3\}$，$v\in[-1,1]$）。 -/
theorem eight_three_rhs_two {q v : ℝ} (hq : -1 / 9 ≤ q) (hqa : q ≤ aN 2) (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    9 / 64 * (aN 2 - q) ^ 2 + max (9 / 8 * bN 2 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (17 / 16 + 1 / 9) ^ 2 + 1 / 8 := by
  sorry

/-- $n=3$（第 4、8 行，$q=1/3$，$v\in[-1,1]$）。 -/
theorem eight_three_rhs_three {v : ℝ} (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    9 / 64 * (aN 3 - 1 / 3) ^ 2 + max (9 / 8 * bN 3 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (11 / 10 - 1 / 3) ^ 2 + 9 / 8 * (9 / 20) ^ 2 := by
  sorry

/-- $n=4$（第 6 行，$q=1/2$，$v\in[3/4,1]$）。 -/
theorem eight_three_rhs_four {v : ℝ} (hv0 : 3 / 4 ≤ v) (hv1 : v ≤ 1) :
    9 / 64 * (aN 4 - 1 / 2) ^ 2 + max (9 / 8 * bN 4 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (6 / 5 - 1 / 2) ^ 2 + 9 / 8 * (5 / 8) ^ 2 * (7 / 16) := by
  sorry

/-- 「均小于 $13/40<1/3$」。 -/
theorem eight_three_values_lt :
    9 / 64 * (33 / 32 + 1 / 4 : ℝ) ^ 2 + 9 / 128 < 13 / 40 ∧
    9 / 64 * (17 / 16 + 1 / 9 : ℝ) ^ 2 + 1 / 8 < 13 / 40 ∧
    9 / 64 * (11 / 10 - 1 / 3 : ℝ) ^ 2 + 9 / 8 * (9 / 20) ^ 2 < 13 / 40 ∧
    9 / 64 * (6 / 5 - 1 / 2 : ℝ) ^ 2 + 9 / 8 * (5 / 8) ^ 2 * (7 / 16) < 13 / 40 ∧
    (13 / 40 : ℝ) < 1 / 3 := by
  sorry

/-- 「处处与 (8.1) 矛盾。因此最大嵌入管半径 $R\ge r_0$」的数值内容：$0\le\ell\le L$、$0\le r\le r_0$ 时，
对每个 $\theta,p\in[0,\pi]$，总有某个 $n\in\{1,2,3,4\}$ 使 $S^2<1/3$。 -/
theorem exists_sSq_lt (ℓ r θ p : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ lenL) (hr0 : 0 ≤ r) (hr1 : r ≤ tubeR0)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) (hp0 : 0 ≤ p) (hp1 : p ≤ π) :
    ∃ n ∈ ({1, 2, 3, 4} : Finset ℕ), sSq n ℓ θ r p < 1 / 3 := by
  sorry

/-! ### 第 652 行：管面积函数 $h_1$ -/

/-- $k=33957/10000$（原稿第 652 行）。 -/
noncomputable def tubeK : ℝ := 33957 / 10000

/-- $h_1(r)=k\tanh r/\cosh(2r)$（原稿第 652 行）。 -/
noncomputable def tubeH1 (r : ℝ) : ℝ := tubeK * Real.tanh r / Real.cosh (2 * r)

/-- 「$h_1$ 在正半轴仅有唯一内极大点」：存在 $r^*>0$，$h_1$ 在 $[0,r^*]$ 上严格增、在 $[r^*,\infty)$ 上严格减。 -/
theorem tubeH1_unimodal :
    ∃ rs : ℝ, 0 < rs ∧ StrictMonoOn tubeH1 (Set.Icc 0 rs) ∧ StrictAntiOn tubeH1 (Set.Ici rs) := by
  sorry

/-- 「$h_1(r_0)=4k/15$、$h_1(r_1)=3k/10$」。 -/
theorem tubeH1_values : tubeH1 tubeR0 = 4 * tubeK / 15 ∧ tubeH1 tubeR1 = 3 * tubeK / 10 := by
  sorry

/-- $\operatorname{artanh}x\le x+x^3/[3(1-x^2)]$（$0\le x<1$；原稿第 682 行，第 652 行的估计也由它得到）。 -/
theorem artanh_le_add_cube {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.artanh x ≤ x + x ^ 3 / (3 * (1 - x ^ 2)) := by
  sorry

/-- 「$\log(4/3)=2\operatorname{artanh}(1/7)<2(1/7+1/1008)$」。 -/
theorem log_four_thirds_lt :
    Real.log (4 / 3) = 2 * Real.artanh (1 / 7) ∧ 2 * Real.artanh (1 / 7) < 2 * (1 / 7 + 1 / 1008) := by
  sorry

/-- 「与 $\pi<22/7$ 知二者均大于 $\pi\log(4/3)=2\pi L$」。 -/
theorem tubeH1_values_gt :
    π * Real.log (4 / 3) = 2 * π * lenL ∧ 2 * π * lenL < 4 * tubeK / 15 ∧ 2 * π * lenL < 3 * tubeK / 10 := by
  sorry

/-- 「因区间 $[r_0,r_1]$ 上无内极小点，$h_1$ 在其上恒大于 $2\pi L$」。 -/
theorem tubeH1_gt_on {r : ℝ} (h0 : tubeR0 ≤ r) (h1 : r ≤ tubeR1) : 2 * π * lenL < tubeH1 r := by
  sorry

/-- $r_0<r_1$（区间 $[r_0,r_1]$ 非空；见证）。 -/
theorem tubeR0_lt_tubeR1 : tubeR0 < tubeR1 := by
  sorry

/-! ### 第 654 至 658 行附注的数值 -/

/-- 「由 $\cosh(4/25)\le[1-(4/25)^2/2]^{-1}<71/70$」。 -/
theorem cosh_four_twentyfifths_lt :
    Real.cosh (4 / 25) ≤ (1 - (4 / 25) ^ 2 / 2)⁻¹ ∧ (1 - (4 / 25 : ℝ) ^ 2 / 2)⁻¹ < 71 / 70 := by
  sorry

/-- 「$\left(1+\frac{71}{70}\right)\frac{10000}{7599}-1<\frac53=\cosh(\log 3)$」；$\frac{10000}{7599}=\cosh^2(\operatorname{artanh}\frac{49}{100})$。 -/
theorem remark_bound :
    Real.cosh (Real.artanh (49 / 100)) ^ 2 = 10000 / 7599 ∧
    (1 + 71 / 70 : ℝ) * (10000 / 7599) - 1 < 5 / 3 ∧ Real.cosh (Real.log 3) = 5 / 3 := by
  sorry

/-- 「故最大管半径至少为 $\operatorname{artanh}(49/100)>0.531$」。 -/
theorem artanh_forty_nine_hundredths_gt : (531 / 1000 : ℝ) < Real.artanh (49 / 100) := by
  sorry

end LinearVolumeBound
