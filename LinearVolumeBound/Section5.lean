module

public import LinearVolumeBound.LobachevskyEval
public import LinearVolumeBound.Proposition41
public import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# 第 5 节：$G(s,t)$、$C_*$ 与命题 5.1（原稿第 39 至 48、350 至 439 行）

原稿第 39 至 48 行定义
$$G(s,t)=3\Lambda(s)+2\Lambda(t)-6\Lambda(s+t)+u(3s+4t-3\pi),\qquad u=\frac{97}{500},\qquad
C_*=\max_{0\le s,t\le\pi}G(s,t);$$
第 5 节另记 $a=e^u$ 与 $b(s,t)=\Lambda(s)+\Lambda(t)-2\Lambda(s+t)+u(s+t)$，证命题 5.1 的三条，再在第 439 行
完成命题 4.1 留下的 $S=4\pi$ 含大角分支。本文件只写陈述，证明全留 `sorry`，次序照原稿推导：

1. 第 362 行：直线 $s+t=\pi$ 内部不是极大点。
2. 第 364 至 392 行：命题 5.1(1)，内部驻点化成四次方程、两个正根的区间、四条边界、二阶 Taylor 余项，
   以及「较大正根是唯一全局最大点」与 $C_*$ 的数值界。
3. 第 394 至 411 行：命题 5.1(2)，窄条上的原边界、内部驻点、两条新边。
4. 第 413 至 437 行：命题 5.1(3)，$b$ 关于 $s$ 的单峰性、四个固定角的表、四个带的上界、三种情形的估计。
5. 第 439 行：$S=4\pi$ 含大角分支 $\Phi<g_*$。

原稿第 5 节的数值表只给结论，没有给求值过程；表中每一行在这里写成一条有理区间的陈述。
求值要用 `LobachevskyEval.lean` 的展开式（原稿没有指定方法）。

记号：原稿第 352 行「本节暂记 $a=e^u$」与第 2、3 节的 $a$（$2$ 的幂）同名，这里叫 `aConst`；
$G$、$b$、$J$ 分别叫 `GFn`、`bFn`、`JFn`，与第 4 节的 `gFun`（$g(w)=2\Lambda(w/2)-2\Lambda(w)$）是不同的函数。

## Lean 的约定值

- `Real.log 0 = 0`、负数取 `log |x|`：导数陈述都带 $\sin\ne0$ 的前提，表达式里的对数自变量在前提下为正。
- `sSup` 对无上界或空集取 $0$：`cStar` 是紧集上连续函数的像的上确界，像非空有界（`cStar_eq` 等陈述的证明要用到这一点），
  不落入约定值。
- `Real.arccos` 在 $[-1,1]$ 外截断：`s0Of`、`t0Of` 只在正根处使用，那里自变量是三角形的余弦，在 $[-1,1]$ 内。
- `Real.sqrt` 对负数取 $0$：`edgeRatio` 里是 $\sqrt{1+y^2}$，`t0Of` 里是 $\sqrt Z$（$Z>0$），都不落入约定值。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 定义（第 39 至 48 行、第 352 至 364 行） -/

/-- $u=97/500$（第 39 行「固定有理数 $u=97/500$」，第 352 行重述）。 -/
noncomputable def uConst : ℝ := 97 / 500

/-- $a=e^u$（第 352 行「本节暂记 $a=e^u$」）。 -/
noncomputable def aConst : ℝ := Real.exp uConst

/-- $b(s,t)=\Lambda(s)+\Lambda(t)-2\Lambda(s+t)+u(s+t)$（第 355 行）。 -/
noncomputable def bFn (s t : ℝ) : ℝ :=
  lobachevsky s + lobachevsky t - 2 * lobachevsky (s + t) + uConst * (s + t)

/-- $G(s,t)=3\Lambda(s)+2\Lambda(t)-6\Lambda(s+t)+u(3s+4t-3\pi)$（第 41 行、第 359 行）。 -/
noncomputable def GFn (s t : ℝ) : ℝ :=
  3 * lobachevsky s + 2 * lobachevsky t - 6 * lobachevsky (s + t) + uConst * (3 * s + 4 * t - 3 * π)

/-- $C_*=\max_{0\le s,t\le\pi}G(s,t)$（第 48 行），写成像集的上确界；最大值取得见 `cStar_eq`。 -/
noncomputable def cStar : ℝ :=
  sSup (Set.image2 GFn (Set.Icc 0 π) (Set.Icc 0 π))

/-- $g_*=413064/100000$（第 364 行）。 -/
noncomputable def gStar : ℝ := 413064 / 100000

/-- $\tau=\pi/12$（第 364 行）。 -/
noncomputable def tauConst : ℝ := π / 12

/-- $z_0=5\pi/6$（第 364 行）。 -/
noncomputable def zConst : ℝ := 5 * π / 6

/-! ### 定义的锚点 -/

/-- 锚点：$1.214<a<1.215$（$e^{0.194}\approx1.214096$）。 -/
theorem aConst_bounds : 1214 / 1000 < aConst ∧ aConst < 1215 / 1000 := by
  sorry

/-- 锚点：$b(\pi/4,\pi/4)=2C+\pi u/2\approx1.2207$，由第 275、346 行 $4/9<C<23/50$ 可得 $1.19<b<1.23$。 -/
theorem bFn_pi_div_four : 119 / 100 < bFn (π / 4) (π / 4) ∧ bFn (π / 4) (π / 4) < 123 / 100 := by
  sorry

/-- 锚点：$G(\pi/4,\pi/4)=5C-5\pi u/4\approx1.5281$，由 $4/9<C<23/50$ 可得 $1.46<G<1.54$。 -/
theorem GFn_pi_div_four : 146 / 100 < GFn (π / 4) (π / 4) ∧ GFn (π / 4) (π / 4) < 154 / 100 := by
  sorry

/-! ### 第 362 行：直线 $s+t=\pi$ 的内部

原文：「在直线 $s+t=\pi$ 的内部，$-\Lambda(s+t)$ 沿任一坐标的导数均趋于 $-\infty$，故该线段内部既不可能是 $G$ 或 $b$ 的
二维内部极大点，也不可能是固定一坐标后的一元内部极大点。」 -/

/-- 固定 $t$ 时，直线 $s+t=\pi$ 内部的点不是 $s\mapsto G(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_GFn_fst {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun s' => GFn s' t) s := by
  sorry

/-- 固定 $s$ 时，直线 $s+t=\pi$ 内部的点不是 $t\mapsto G(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_GFn_snd {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun t' => GFn s t') t := by
  sorry

/-- 直线 $s+t=\pi$ 内部的点不是 $G$ 的二维局部极大点。 -/
theorem not_isLocalMax_GFn {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun p : ℝ × ℝ => GFn p.1 p.2) (s, t) := by
  sorry

/-- 固定 $t$ 时，直线 $s+t=\pi$ 内部的点不是 $s\mapsto b(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_bFn_fst {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun s' => bFn s' t) s := by
  sorry

/-- 固定 $s$ 时，直线 $s+t=\pi$ 内部的点不是 $t\mapsto b(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_bFn_snd {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun t' => bFn s t') t := by
  sorry

/-- 直线 $s+t=\pi$ 内部的点不是 $b$ 的二维局部极大点。 -/
theorem not_isLocalMax_bFn {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun p : ℝ × ℝ => bFn p.1 p.2) (s, t) := by
  sorry

/-! ### 命题 5.1 的陈述（第 364 至 367 行） -/

/-- 命题 5.1(1)：在 $[0,\pi]^2$ 上 $G(s,t)<g_*$。 -/
theorem prop51_one {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : GFn s t < gStar := by
  sorry

/-- 命题 5.1(2)：$\min(s,t)\le\tau$ 时 $G(s,t)<18/5$。 -/
theorem prop51_two {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hmin : min s t ≤ tauConst) :
    GFn s t < 18 / 5 := by
  sorry

/-- 命题 5.1(3)：$z_0\le z\le\pi$ 时 $3b(s,t)+b(z,t)-4\pi u<g_*$。 -/
theorem prop51_three {s t z : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hz : z ∈ Icc zConst π) :
    3 * bFn s t + bFn z t - 4 * π * uConst < gStar := by
  sorry

/-! ### 命题 5.1(1) 的证明：内部驻点（第 369 至 383 行） -/

/-- $\partial_sG=-3\log\lvert2\sin s\rvert+6\log\lvert2\sin(s+t)\rvert+3u$。 -/
theorem hasDerivAt_GFn_fst {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => GFn s' t)
      (-3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t)| + 3 * uConst) s := by
  sorry

/-- $\partial_tG=-2\log\lvert2\sin t\rvert+6\log\lvert2\sin(s+t)\rvert+4u$。 -/
theorem hasDerivAt_GFn_snd {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => GFn s t')
      (-2 * Real.log |2 * Real.sin t| + 6 * Real.log |2 * Real.sin (s + t)| + 4 * uConst) t := by
  sorry

/-- 「$(s,t)$ 为 $G$ 的内部驻点且 $s+t\ne\pi$」（第 369 行）：两个坐标都在 $(0,\pi)$ 内、不在直线 $s+t=\pi$ 上、
两个偏导（`hasDerivAt_GFn_fst`、`hasDerivAt_GFn_snd`）为零。 -/
def IsInteriorStationaryG (s t : ℝ) : Prop :=
  s ∈ Ioo 0 π ∧ t ∈ Ioo 0 π ∧ s + t ≠ π ∧
    -3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t)| + 3 * uConst = 0 ∧
    -2 * Real.log |2 * Real.sin t| + 6 * Real.log |2 * Real.sin (s + t)| + 4 * uConst = 0

/-- 第 369 行：「令 $x=\lvert\sin(s+t)\rvert$，偏导为零给出 $\sin s=2ax^2$ 与 $\sin t=4a^2x^3$。记 $B=2ax$……三边之比均为
$B:B^2:1$」。写成 $\sin s=Bx$、$\sin t=B^2x$。 -/
theorem stationary_sin_eq {s t : ℝ} (h : IsInteriorStationaryG s t) :
    Real.sin s = 2 * aConst * |Real.sin (s + t)| ^ 2 ∧
      Real.sin t = 4 * aConst ^ 2 * |Real.sin (s + t)| ^ 3 ∧
      Real.sin s = (2 * aConst * |Real.sin (s + t)|) * |Real.sin (s + t)| ∧
      Real.sin t = (2 * aConst * |Real.sin (s + t)|) ^ 2 * |Real.sin (s + t)| := by
  sorry

/-- 第 371 行：「令 $Z=B^2$，由余弦定理，第三角余弦为 $(Z+Z^2-1)/(2Z^{3/2})$」。第三角在 $s+t<\pi$ 时是 $\pi-s-t$，
在 $s+t>\pi$ 时是 $s+t-\pi$，两种情形的余弦都是 $-\cos(s+t)$。 -/
theorem stationary_neg_cos_eq {s t : ℝ} (h : IsInteriorStationaryG s t) :
    -Real.cos (s + t) =
      ((2 * aConst * |Real.sin (s + t)|) ^ 2 + ((2 * aConst * |Real.sin (s + t)|) ^ 2) ^ 2 - 1) /
        (2 * (2 * aConst * |Real.sin (s + t)|) ^ 2 * (2 * aConst * |Real.sin (s + t)|)) := by
  sorry

/-- 四次式 $(1+a^{-2})Z^4-2Z^3-Z^2-2Z+1$（第 374 行；第 577 行写作 $1+e^{-2u}$，同一个数）。 -/
noncomputable def quarticZ (Z : ℝ) : ℝ :=
  (1 + aConst⁻¹ ^ 2) * Z ^ 4 - 2 * Z ^ 3 - Z ^ 2 - 2 * Z + 1

/-- 同一个四次式作为多项式，供 Descartes 符号法则（Mathlib `Polynomial.roots_countP_pos_le_signVariations`）使用。 -/
noncomputable def quarticPoly : ℝ[X] :=
  C (1 + aConst⁻¹ ^ 2) * X ^ 4 - C 2 * X ^ 3 - X ^ 2 - C 2 * X + 1

/-- `quarticPoly` 在 $Z$ 处的值就是 `quarticZ Z`。 -/
theorem eval_quarticPoly (Z : ℝ) : quarticPoly.eval Z = quarticZ Z := by
  sorry

/-- 第 371 至 374 行：「其正弦为 $x=\sqrt Z/(2a)$。由正余弦平方和为 $1$ 消去分母，得四次方程」。 -/
theorem stationary_quartic {s t : ℝ} (h : IsInteriorStationaryG s t) :
    quarticZ ((2 * aConst * |Real.sin (s + t)|) ^ 2) = 0 := by
  sorry

/-- 第 377 行：「按降幂排列系数仅有两次变号」。 -/
theorem signVariations_quarticPoly : quarticPoly.signVariations = 2 := by
  sorry

/-- 第 377 行：「故正根至多两个」（Descartes 符号法则，按重数计）。 -/
theorem quarticPoly_pos_roots_le : quarticPoly.roots.countP (0 < ·) ≤ 2 := by
  sorry

/-- 第 377、387 至 390 行：「下表所列两不相交区间两端异号」。四个端点处的符号：
$Z=0.38637$ 处为正、$0.38639$ 处为负、$1.79172$ 处为负、$1.79174$ 处为正（值约为 $2.6\times10^{-5}$、
$-4.0\times10^{-5}$、$-1.4\times10^{-4}$、$1.4\times10^{-4}$）。 -/
theorem quarticZ_endpoint_signs :
    0 < quarticZ (38637 / 100000) ∧ quarticZ (38639 / 100000) < 0 ∧
      quarticZ (179172 / 100000) < 0 ∧ 0 < quarticZ (179174 / 100000) := by
  sorry

/-- 第 377 行：「从而囊括全部正根」。每个正根落在两个区间之一。 -/
theorem quarticZ_pos_root_mem {Z : ℝ} (hZ : 0 < Z) (h : quarticZ Z = 0) :
    Z ∈ Ioo (38637 / 100000) (38639 / 100000) ∨ Z ∈ Ioo (179172 / 100000) (179174 / 100000) := by
  sorry

/-- 两个区间里各恰有一个根（介值定理给存在，`quarticPoly_pos_roots_le` 给唯一）。 -/
theorem quarticZ_root_unique :
    (∃! Z, Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000) ∧ quarticZ Z = 0) ∧
      (∃! Z, Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000) ∧ quarticZ Z = 0) := by
  sorry

/-- $s_0=\arccos\frac{Z^2+1-Z}{2Z}$（第 380 行）。 -/
noncomputable def s0Of (Z : ℝ) : ℝ :=
  Real.arccos ((Z ^ 2 + 1 - Z) / (2 * Z))

/-- $t_0=\arccos\frac{Z+1-Z^2}{2\sqrt Z}$（第 380 行）。 -/
noncomputable def t0Of (Z : ℝ) : ℝ :=
  Real.arccos ((Z + 1 - Z ^ 2) / (2 * Real.sqrt Z))

/-- 第 383 行：「补角点 $G(\pi-s_0,\pi-t_0)=\pi u-G(s_0,t_0)$」，对一切 $s,t$ 成立。 -/
theorem GFn_pi_sub_pi_sub (s t : ℝ) : GFn (π - s) (π - t) = π * uConst - GFn s t := by
  sorry

/-- 第 383 行：「内部驻点取值只能是 $G(s_0,t_0)$ 或其补角点」。$s+t<\pi$ 时是 $(s_0,t_0)$，$s+t>\pi$ 时是补角点，
$Z=B^2$ 是四次方程的正根。 -/
theorem stationary_eq_s0_t0 {s t : ℝ} (h : IsInteriorStationaryG s t) :
    ∃ Z, 0 < Z ∧ quarticZ Z = 0 ∧
      ((s + t < π ∧ s = s0Of Z ∧ t = t0Of Z) ∨ (π < s + t ∧ s = π - s0Of Z ∧ t = π - t0Of Z)) := by
  sorry

/-! ### 命题 5.1(1) 的证明：四条边界（第 385 行） -/

/-- $J(t)=-\Lambda(t)+ut$（第 385 行）。 -/
noncomputable def JFn (t : ℝ) : ℝ :=
  -lobachevsky t + uConst * t

/-- $\beta=\arcsin(1/(2a))$（第 385 行）。 -/
noncomputable def betaConst : ℝ :=
  Real.arcsin (1 / (2 * aConst))

/-- $M=J(\pi-\beta)$（第 385 行）。 -/
noncomputable def MConst : ℝ :=
  JFn (π - betaConst)

/-- 锚点：$J(\pi/2)=\pi u/2\approx0.304734$。 -/
theorem JFn_pi_div_two : 3047 / 10000 < JFn (π / 2) ∧ JFn (π / 2) < 3048 / 10000 := by
  sorry

/-- 第 385 行：「$J'(t)=\log(2\sin t)+u$」，$0<t<\pi$。 -/
theorem hasDerivAt_JFn {t : ℝ} (h0 : 0 < t) (h1 : t < π) :
    HasDerivAt JFn (Real.log (2 * Real.sin t) + uConst) t := by
  sorry

/-- 第 385 行：「$\max_{[0,\pi]}J=M:=J(\pi-\beta)=\Lambda(\beta)+u(\pi-\beta)\ge\pi u$」。 -/
theorem JFn_le_MConst :
    (∀ t ∈ Icc 0 π, JFn t ≤ MConst) ∧
      MConst = lobachevsky betaConst + uConst * (π - betaConst) ∧ π * uConst ≤ MConst := by
  sorry

/-- 第 385 行：四边表达式 $G(\pi,t)=4J(t)$、$G(0,t)=4J(t)-3\pi u$、$G(s,\pi)=3J(s)+\pi u$、$G(s,0)=3J(s)-3\pi u$。 -/
theorem GFn_edges (s t : ℝ) :
    GFn π t = 4 * JFn t ∧ GFn 0 t = 4 * JFn t - 3 * π * uConst ∧
      GFn s π = 3 * JFn s + π * uConst ∧ GFn s 0 = 3 * JFn s - 3 * π * uConst := by
  sorry

/-- 第 385 行：「统一受控于 $4M$」。 -/
theorem GFn_edges_le {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    GFn π t ≤ 4 * MConst ∧ GFn 0 t ≤ 4 * MConst ∧ GFn s π ≤ 4 * MConst ∧ GFn s 0 ≤ 4 * MConst := by
  sorry

/-! ### 命题 5.1(1) 的证明：根的表与 Taylor 余项（第 387 至 392 行） -/

/-- 表第一行：$Z\in(0.38637,0.38639)$ 时 $s_0\in(0.159,0.161)$、$t_0\in(0.098,0.100)$；$Z$ 是根时
$-2.8<G(s_0,t_0)<-2.6$。 -/
theorem quartic_table_row_one {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000)) :
    s0Of Z ∈ Ioo (159 / 1000 : ℝ) (161 / 1000) ∧ t0Of Z ∈ Ioo (98 / 1000 : ℝ) (100 / 1000) ∧
      (quarticZ Z = 0 → -28 / 10 < GFn (s0Of Z) (t0Of Z) ∧ GFn (s0Of Z) (t0Of Z) < -26 / 10) := by
  sorry

/-- 表第二行的区间：$Z\in(1.79172,1.79174)$ 时 $s_0\in(0.829,0.831)$、$t_0\in(1.727,1.729)$。 -/
theorem quartic_table_row_two {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000)) :
    s0Of Z ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ t0Of Z ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  sorry

/-- 表第二行的函数值：$4<G(0.830,1.728)<4.13060$（真值约 $4.1305707$）。 -/
theorem GFn_rational_point_bounds :
    4 < GFn (830 / 1000) (1728 / 1000) ∧ GFn (830 / 1000) (1728 / 1000) < 413060 / 100000 := by
  sorry

/-- 第 392 行：「在表内矩形中 $\lvert\cot s\rvert,\lvert\cot t\rvert,\lvert\cot(s+t)\rvert<2$」。 -/
theorem abs_cot_lt_two_of_mem {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) :
    |Real.cot s| < 2 ∧ |Real.cot t| < 2 ∧ |Real.cot (s + t)| < 2 := by
  sorry

/-- $G_{ss}=-3\cot s+6\cot(s+t)$：`hasDerivAt_GFn_fst` 的导数式再对 $s$ 求导。 -/
theorem hasDerivAt_GFn_ss {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun s' => -3 * Real.log |2 * Real.sin s'| + 6 * Real.log |2 * Real.sin (s' + t)| + 3 * uConst)
      (-3 * Real.cot s + 6 * Real.cot (s + t)) s := by
  sorry

/-- $G_{tt}=-2\cot t+6\cot(s+t)$。 -/
theorem hasDerivAt_GFn_tt {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun t' => -2 * Real.log |2 * Real.sin t'| + 6 * Real.log |2 * Real.sin (s + t')| + 4 * uConst)
      (-2 * Real.cot t + 6 * Real.cot (s + t)) t := by
  sorry

/-- $G_{st}=6\cot(s+t)$：$\partial_sG$ 对 $t$ 求导。 -/
theorem hasDerivAt_GFn_st {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun t' => -3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t')| + 3 * uConst)
      (6 * Real.cot (s + t)) t := by
  sorry

/-- 第 392 行：「故 $\lvert G_{ss}\rvert\le18$、$\lvert G_{tt}\rvert\le16$、$\lvert G_{st}\rvert\le12$」。 -/
theorem GFn_second_partials_le {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) :
    |-3 * Real.cot s + 6 * Real.cot (s + t)| ≤ 18 ∧ |-2 * Real.cot t + 6 * Real.cot (s + t)| ≤ 16 ∧
      |6 * Real.cot (s + t)| ≤ 12 := by
  sorry

/-- 第 392 行：「从驻点作二阶 Taylor 展开，一阶项为零，二阶余项模长不超过 $(18+24+16)\cdot10^{-6}/2=29\cdot10^{-6}$」。 -/
theorem GFn_taylor_row_two {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000))
    (hq : quarticZ Z = 0) :
    |GFn (830 / 1000) (1728 / 1000) - GFn (s0Of Z) (t0Of Z)| ≤ 29 / 1000000 := by
  sorry

/-- 第 392 行：「从而 $G(s_0,t_0)<4.130629<g_*$，其补角值亦低于 $g_*$」。 -/
theorem GFn_row_two_lt {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000))
    (hq : quarticZ Z = 0) :
    GFn (s0Of Z) (t0Of Z) < 4130629 / 1000000 ∧ (4130629 / 1000000 : ℝ) < gStar ∧
      π * uConst - GFn (s0Of Z) (t0Of Z) < gStar := by
  sorry

/-- 第 392 行：「第一行两候选值及边界上界 $4M$（其中 $M<1.027$）均严格小于 $g_*$」。 -/
theorem row_one_and_edges_lt {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000))
    (hq : quarticZ Z = 0) :
    GFn (s0Of Z) (t0Of Z) < gStar ∧ π * uConst - GFn (s0Of Z) (t0Of Z) < gStar ∧
      MConst < 1027 / 1000 ∧ 4 * MConst < gStar := by
  sorry

/-- 常规补全：$G$ 在紧集 $[0,\pi]^2$ 上取到最大值（第 48 行的「max」）。 -/
theorem exists_isMaxOn_GFn :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t := by
  sorry

/-- 命题 5.1(1) 证明的骨架：最大点在边界上，或是内部驻点（直线 $s+t=\pi$ 由第 362 行排除）。 -/
theorem isMaxOn_GFn_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ IsInteriorStationaryG s t := by
  sorry

/-- $Z_*$：四次方程的较大正根（第 577 行）。写成正根集的上确界。 -/
noncomputable def zStar : ℝ :=
  sSup {Z : ℝ | 0 < Z ∧ quarticZ Z = 0}

/-- $s_*=s_0(Z_*)$（第 577 行）。 -/
noncomputable def sStar : ℝ := s0Of zStar

/-- $t_*=t_0(Z_*)$（第 577 行）。 -/
noncomputable def tStar : ℝ := t0Of zStar

/-- 锚点：$Z_*\in(1.79172,1.79174)$，且是根（真值约 $1.7917302$）。 -/
theorem zStar_mem : zStar ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000) ∧ quarticZ zStar = 0 := by
  sorry

/-- 锚点：$s_*\in(0.829,0.831)$、$t_*\in(1.727,1.729)$（真值约 $0.8299333$、$1.7277907$）。 -/
theorem sStar_tStar_mem :
    sStar ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ tStar ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  sorry

/-- 见证：$(s_*,t_*)$ 满足 `IsInteriorStationaryG`（前提可满足）。 -/
theorem isInteriorStationaryG_sStar_tStar : IsInteriorStationaryG sStar tStar := by
  sorry

/-- 第 392 行「结合后文 $C_*>4.13$」与第 460、577 行所用的 $C_*>4.13$（真值约 $4.130571$）。
原稿没有给出这条的推导：第 392 行引「后文」，第 577 行称「第 5 节已证」，第 5 节的表只给 $G(0.830,1.728)>4$。
见报告的原稿疑点。 -/
theorem cStar_gt : 413 / 100 < cStar := by
  sorry

/-- 第 392 行：「可见较大正根对应 $G$ 在 $[0,\pi]^2$ 上的唯一全局最大点」；第 577 行：「第 5 节已证 $C_*=G(s_*,t_*)$」。 -/
theorem cStar_eq :
    sStar ∈ Icc 0 π ∧ tStar ∈ Icc 0 π ∧ cStar = GFn sStar tStar ∧
      ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, GFn s t ≤ cStar := by
  sorry

/-- 第 392 行的「唯一」：取到 $C_*$ 的点只有 $(s_*,t_*)$。 -/
theorem eq_sStar_tStar_of_GFn_eq {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (h : GFn s t = cStar) : s = sStar ∧ t = tStar := by
  sorry

/-- 第 577 行：「$4.13<C_*<4.130682$」的上界；由 `GFn_row_two_lt` 的 $4.130629$ 可得。 -/
theorem cStar_lt : cStar < 4130682 / 1000000 := by
  sorry

/-- 第 435 行用到的 $C_*<g_*$。 -/
theorem cStar_lt_gStar : cStar < gStar := by
  sorry

/-! ### 命题 5.1(2) 的证明（第 394 至 411 行） -/

/-- 第 394 行：「在窄条 $s\le\tau$ 或 $t\le\tau$ 上，原边界由 $J$ 控制（且在 $s=\pi$ 或 $t=\pi$ 而另一角在 $[0,\tau]$ 时
可直接利用 $\Lambda\ge0$）」。窄条并集在正方形边界上的四段都小于 $18/5$。 -/
theorem strip_boundary_lt :
    (∀ t ∈ Icc 0 π, GFn 0 t < 18 / 5) ∧ (∀ s ∈ Icc 0 π, GFn s 0 < 18 / 5) ∧
      (∀ t ∈ Icc 0 tauConst, GFn π t < 18 / 5) ∧ (∀ s ∈ Icc 0 tauConst, GFn s π < 18 / 5) := by
  sorry

/-- 第 394 行：「前文内部驻点中仅较小正根的非补角点落入窄条且显然满足上界」。 -/
theorem stationary_in_strip {s t : ℝ} (h : IsInteriorStationaryG s t) (hmin : min s t ≤ tauConst) :
    ∃ Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000), quarticZ Z = 0 ∧ s = s0Of Z ∧ t = t0Of Z := by
  sorry

/-- 第 396 至 398 行的分式 $\lvert c+dy\rvert^m/(1+y^2)^{(m-1)/2}$，$c=\cos\tau$、$d=\sin\tau$；
$(1+y^2)^{(m-1)/2}$ 写成 $\sqrt{1+y^2}^{\,m-1}$。 -/
noncomputable def edgeRatio (m : ℕ) (y : ℝ) : ℝ :=
  |Real.cos tauConst + Real.sin tauConst * y| ^ m / Real.sqrt (1 + y ^ 2) ^ (m - 1)

/-- 锚点：$\mathrm{edgeRatio}_2(0)=\cos^2\tau=(2+\sqrt3)/4\approx0.9330$。 -/
theorem edgeRatio_two_zero : 93 / 100 < edgeRatio 2 0 ∧ edgeRatio 2 0 < 94 / 100 := by
  sorry

/-- 锚点：$\mathrm{edgeRatio}_2(1)=(c+d)^2/\sqrt2=\frac32/\sqrt2\approx1.06066$（钉住 $\sqrt{1+y^2}$ 因子）。 -/
theorem edgeRatio_two_one : 106 / 100 < edgeRatio 2 1 ∧ edgeRatio 2 1 < 1061 / 1000 := by
  sorry

/-- 第 396 至 400 行，$t=\tau$ 的新边：「沿 $v$ 的导数符号与 $A\frac{\lvert c+dy\rvert^m}{(1+y^2)^{(m-1)/2}}-1$ 相同」，
$(m,A)=(2,2a)$、$y=\cot v$。写成导数等于 $3\log(2a\cdot\mathrm{edgeRatio}_2(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_t {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : v + tauConst ≠ π) :
    HasDerivAt (fun v' => GFn v' tauConst)
      (3 * Real.log (2 * aConst * edgeRatio 2 (Real.cot v))) v := by
  sorry

/-- 同上，$s=\tau$ 的新边：$(m,A)=(3,4a^2)$，导数等于 $2\log(4a^2\cdot\mathrm{edgeRatio}_3(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_s {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : tauConst + v ≠ π) :
    HasDerivAt (fun v' => GFn tauConst v')
      (2 * Real.log (4 * aConst ^ 2 * edgeRatio 3 (Real.cot v))) v := by
  sorry

/-- 第 402 行：「除去零点 $y=-X$，该分式的对数导数为 $[y^2-(m-1)Xy+m]/[(X+y)(1+y^2)]$」，$X=\cot\tau$。 -/
theorem hasDerivAt_log_edgeRatio {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ≠ -Real.cot tauConst) :
    HasDerivAt (fun y' => Real.log (edgeRatio m y'))
      ((y ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * y + m) /
        ((Real.cot tauConst + y) * (1 + y ^ 2))) y := by
  sorry

/-- 第 402 行：「故分式在 $y<-X$ 上递减、在 $-X<y<0$ 上递增」。 -/
theorem edgeRatio_mono {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (edgeRatio m) (Iio (-Real.cot tauConst)) ∧
      StrictMonoOn (edgeRatio m) (Ioo (-Real.cot tauConst) 0) := by
  sorry

/-- 第 402 行的数值：$c>24/25$、$d>1/4$、$a>1$。 -/
theorem cos_sin_tau_a_bounds : 24 / 25 < Real.cos tauConst ∧ 1 / 4 < Real.sin tauConst ∧ 1 < aConst := by
  sorry

/-- 第 402 行：「分子二次式的较大根（$m=2,3$ 时分别落在 $[3,13/4]$ 与 $[7,29/4]$）」。二次式
$y^2-(m-1)Xy+m$ 的较大根是 $\bigl((m-1)X+\sqrt{(m-1)^2X^2-4m}\bigr)/2$。 -/
theorem edge_quadratic_larger_root :
    (Real.cot tauConst + Real.sqrt (Real.cot tauConst ^ 2 - 8)) / 2 ∈ Icc (3 : ℝ) (13 / 4) ∧
      (2 * Real.cot tauConst + Real.sqrt ((2 * Real.cot tauConst) ^ 2 - 12)) / 2 ∈ Icc (7 : ℝ) (29 / 4) := by
  sorry

/-- 第 402 行：「在 $y\ge0$ 上，分式乘以 $A$ 恒大于 $1$」。 -/
theorem one_lt_edgeRatio_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    1 < 2 * aConst * edgeRatio 2 y ∧ 1 < 4 * aConst ^ 2 * edgeRatio 3 y := by
  sorry

/-- 第 404 行：「每条新边至多有一个内部极大点且落于 $-X<y<0$」，$t=\tau$ 的新边。 -/
theorem edge_t_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn v' tauConst) v) (hmw : IsLocalMax (fun v' => GFn v' tauConst) w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  sorry

/-- 同上，$s=\tau$ 的新边。 -/
theorem edge_s_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn tauConst v') v) (hmw : IsLocalMax (fun v' => GFn tauConst v') w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  sorry

/-- 第 404 至 409 行表第一行：「代入驻点方程定位」，$t=\tau$ 时内部极大点 $v\in(2.289,2.290)$（真值约 $2.289258$）。 -/
theorem edge_t_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000) := by
  sorry

/-- 表第一行的值：「内部极大值上界 $23/10+1/100$」（真值约 $2.29623$）。 -/
theorem edge_t_stationary_le {v : ℝ} (hv : v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000))
    (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    GFn v tauConst ≤ 23 / 10 + 1 / 100 := by
  sorry

/-- 表第二行：$s=\tau$ 时内部极大点 $v\in(2.365,2.367)$（真值约 $2.365952$）。 -/
theorem edge_s_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000) := by
  sorry

/-- 表第二行的值：「内部极大值上界 $18/5$」（真值约 $3.57820$）。这里写严格不等号：第 411 行的结论 $G<18/5$ 需要它
（见报告的原稿疑点）。 -/
theorem edge_s_stationary_lt {v : ℝ} (hv : v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000))
    (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    GFn tauConst v < 18 / 5 := by
  sorry

/-- 见证：两条新边的驻点方程在表中区间内有解（`edge_t_stationary_le` 等的前提可满足）。 -/
theorem edge_stationary_witness :
    (∃ v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000), 2 * aConst * edgeRatio 2 (Real.cot v) = 1) ∧
      (∃ v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000), 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) := by
  sorry

/-! ### 命题 5.1(3) 的证明：$b$ 关于 $s$ 的单峰性与表（第 413 至 420 行） -/

/-- 第 413 行：$\partial_sb=\log(2a\sin^2(s+t)/\sin s)$，符号同 $2a\sin^2(s+t)/\sin s-1$。 -/
theorem hasDerivAt_bFn_fst {s t : ℝ} (hs : s ∈ Ioo 0 π) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => bFn s' t)
      (Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s)) s := by
  sorry

/-- 第 413 行：「令 $y=\cot s$，……符号同 $2a(\cos t+y\sin t)^2/\sqrt{1+y^2}-1$」。 -/
theorem bFn_ratio_cot_form {s t : ℝ} (hs : s ∈ Ioo 0 π) :
    2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s =
      2 * aConst * (Real.cos t + Real.cot s * Real.sin t) ^ 2 / Real.sqrt (1 + Real.cot s ^ 2) := by
  sorry

/-- 第 413 行：「当 $\cot^2t<8$ 时，前述对数导数分子 $y^2-y\cot t+2$ 恒正」。 -/
theorem cot_quadratic_pos {t : ℝ} (h8 : Real.cot t ^ 2 < 8) (y : ℝ) :
    0 < y ^ 2 - y * Real.cot t + 2 := by
  sorry

/-- 第 413 行：「故极大值仅可能取自 $s=\pi$ 或 $(0,\pi-t)$ 内的唯一驻点 $s_t$（满足 $2a\sin^2(s_t+t)=\sin s_t$；
$s=0$ 一侧导数为正）」。 -/
theorem bFn_le_max_of_cot_sq_lt {t : ℝ} (ht : t ∈ Ioo 0 π) (h8 : Real.cot t ^ 2 < 8) :
    ∃ st ∈ Ioo 0 (π - t), 2 * aConst * Real.sin (st + t) ^ 2 = Real.sin st ∧
      (∀ s' ∈ Ioo 0 (π - t), 2 * aConst * Real.sin (s' + t) ^ 2 = Real.sin s' → s' = st) ∧
      ∀ s ∈ Icc 0 π, bFn s t ≤ max (bFn π t) (bFn st t) := by
  sorry

/-- 第 415 至 420 行表第一行：$t=\pi/8$，$\cot^2t<8$，$s_t\in(2.112,2.114)$，$b(s_t,t)\le1.63$（真值约 $2.112935$、$1.62343$）。 -/
theorem b_table_pi_div_eight :
    Real.cot (π / 8) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - π / 8), 2 * aConst * Real.sin (st + π / 8) ^ 2 = Real.sin st →
        st ∈ Ioo (2112 / 1000 : ℝ) (2114 / 1000) ∧ bFn st (π / 8) ≤ 163 / 100 := by
  sorry

/-- 表第二行：$t=\pi/6$，$s_t\in(1.951,1.952)$，$b(s_t,t)\le1.72$（真值约 $1.951341$、$1.71614$）。 -/
theorem b_table_pi_div_six :
    Real.cot (π / 6) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - π / 6), 2 * aConst * Real.sin (st + π / 6) ^ 2 = Real.sin st →
        st ∈ Ioo (1951 / 1000 : ℝ) (1952 / 1000) ∧ bFn st (π / 6) ≤ 172 / 100 := by
  sorry

/-- 表第三行：$t=\pi/3$，$s_t\in(1.403,1.404)$，$b(s_t,t)\le1.91$（真值约 $1.403480$、$1.90088$）。 -/
theorem b_table_pi_div_three :
    Real.cot (π / 3) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - π / 3), 2 * aConst * Real.sin (st + π / 3) ^ 2 = Real.sin st →
        st ∈ Ioo (1403 / 1000 : ℝ) (1404 / 1000) ∧ bFn st (π / 3) ≤ 191 / 100 := by
  sorry

/-- 表第四行：$t=5\pi/6$，$s_t\in(0.219,0.220)$，$b(s_t,t)\le1.37$（真值约 $0.219488$、$1.35755$）。 -/
theorem b_table_five_pi_div_six :
    Real.cot (5 * π / 6) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - 5 * π / 6), 2 * aConst * Real.sin (st + 5 * π / 6) ^ 2 = Real.sin st →
        st ∈ Ioo (219 / 1000 : ℝ) (220 / 1000) ∧ bFn st (5 * π / 6) ≤ 137 / 100 := by
  sorry

/-! ### 命题 5.1(3) 的证明：四个带（第 422 至 429 行） -/

/-- 第 422 行：「外边界由 $b(\pi,t)=J(t)+\pi u$ 与 $b(0,t)=J(t)$ 控制」。 -/
theorem bFn_outer_edges (t : ℝ) : bFn π t = JFn t + π * uConst ∧ bFn 0 t = JFn t := by
  sorry

/-- 第 422 行：「若 $b$ 在某二维带内部取极值，则两偏导为零给出 $\sin s=\sin t$，排除 $s+t=\pi$ 后必有 $s=t$；
令 $x=\sin t$，驻点方程化为 $x(1-x^2)=1/(8a)$」。$\partial_tb$ 由 $b$ 的对称性与 `hasDerivAt_bFn_fst` 同式。 -/
theorem bFn_stationary_eq {s t : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) (hst : s + t ≠ π)
    (h1 : Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s) = 0)
    (h2 : Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin t) = 0) :
    s = t ∧ Real.sin t * (1 - Real.sin t ^ 2) = 1 / (8 * aConst) := by
  sorry

/-- 第 422 行：「$x(1-x^2)$ 在 $[1/5,\sqrt3/2]$ 上凹且两端点值均大于 $1/8$，在 $[0,1/5]$ 上严格递增」。 -/
theorem cubic_shape :
    ConcaveOn ℝ (Icc (1 / 5) (Real.sqrt 3 / 2)) (fun x : ℝ => x * (1 - x ^ 2)) ∧
      1 / 8 < (1 / 5 : ℝ) * (1 - (1 / 5) ^ 2) ∧
      1 / 8 < Real.sqrt 3 / 2 * (1 - (Real.sqrt 3 / 2) ^ 2) ∧
      StrictMonoOn (fun x : ℝ => x * (1 - x ^ 2)) (Icc 0 (1 / 5)) := by
  sorry

/-- 第 422 行：「在带 $0\le t\le\pi/3$ 或 $5\pi/6\le t\le\pi$ 中有 $x\le\sqrt3/2$……因 $a>1$ 故仅有小根对应的锐角
$v\in(0.104,0.105)$」（真值约 $0.104274$）。 -/
theorem band_stationary_mem {t : ℝ} (ht : t ∈ Icc 0 (π / 3))
    (heq : Real.sin t * (1 - Real.sin t ^ 2) = 1 / (8 * aConst)) :
    t ∈ Ioo (104 / 1000 : ℝ) (105 / 1000) := by
  sorry

/-- 第 422 行：「满足 $b(v,v)<0$ 及 $b(\pi-v,\pi-v)<1.44$」（真值约 $-0.2068$、$1.4257$）。 -/
theorem band_stationary_values {v : ℝ} (hv : v ∈ Ioo (104 / 1000 : ℝ) (105 / 1000))
    (heq : Real.sin v * (1 - Real.sin v ^ 2) = 1 / (8 * aConst)) :
    bFn v v < 0 ∧ bFn (π - v) (π - v) < 144 / 100 := by
  sorry

/-- 第 424 至 429 行表第一行：$t\in[0,\pi/8]$ 时 $b(s,t)\le1.64$。 -/
theorem b_band_one {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 (π / 8)) : bFn s t ≤ 164 / 100 := by
  sorry

/-- 表第二行：$t\in[\pi/8,\pi/6]$ 时 $b(s,t)\le1.72$。 -/
theorem b_band_two {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc (π / 8) (π / 6)) : bFn s t ≤ 172 / 100 := by
  sorry

/-- 表第三行：$t\in[\pi/6,\pi/3]$ 时 $b(s,t)\le1.91$。 -/
theorem b_band_three {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc (π / 6) (π / 3)) : bFn s t ≤ 191 / 100 := by
  sorry

/-- 表第四行：$t\in[5\pi/6,\pi]$ 时 $b(s,t)\le1.64$。 -/
theorem b_band_four {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc (5 * π / 6) π) : bFn s t ≤ 164 / 100 := by
  sorry

/-! ### 命题 5.1(3) 的证明：三种情形（第 431 至 437 行） -/

/-- 第 432 行：「若 $t\in[0,\pi/8]\cup[5\pi/6,\pi]$，直接得 $4(1.64)-4\pi u<g_*$」。 -/
theorem case_outer_bound : 4 * (164 / 100 : ℝ) - 4 * π * uConst < gStar := by
  sorry

/-- 第 433 行：「若 $\pi/3\le t\le5\pi/6$，则 $z+t-\pi\in[\pi/6,5\pi/6]$，故 $2a\sin^2(z+t)>1/2\ge\sin z$」。 -/
theorem case_middle_sign {t z : ℝ} (ht : t ∈ Icc (π / 3) (5 * π / 6)) (hz : z ∈ Icc zConst π) :
    1 / 2 < 2 * aConst * Real.sin (z + t) ^ 2 ∧ Real.sin z ≤ 1 / 2 := by
  sorry

/-- 第 433 行：「即 $\partial_zb(z,t)>0$。最大值在 $z=\pi$ 处取得」。 -/
theorem case_middle_le {t z : ℝ} (ht : t ∈ Icc (π / 3) (5 * π / 6)) (hz : z ∈ Icc zConst π) :
    bFn z t ≤ bFn π t := by
  sorry

/-- 第 434 至 435 行：「直接展开定义恰有 $3b(s,t)+b(\pi,t)-4\pi u=G(s,t)$」，对一切 $s,t$ 成立。 -/
theorem three_bFn_add_bFn_pi (s t : ℝ) : 3 * bFn s t + bFn π t - 4 * π * uConst = GFn s t := by
  sorry

/-- 第 437 行：「令 $h_1=\pi-z\in[0,\pi/6]$，则 $\partial_zb(z,t)$ 与 $2a\sin^2(t-h_1)-\sin h_1$ 同号」：两式相等。 -/
theorem case_low_sign_eq (t z : ℝ) :
    2 * aConst * Real.sin (z + t) ^ 2 - Real.sin z =
      2 * aConst * Real.sin (t - (π - z)) ^ 2 - Real.sin (π - z) := by
  sorry

/-- 第 437 行：「由 $2a\sin^2(\pi/24)<\sin(\pi/8)$ 知导数为负」的数值不等式（约 $0.0414<0.3827$）。 -/
theorem two_a_sin_sq_pi_div_24_lt : 2 * aConst * Real.sin (π / 24) ^ 2 < Real.sin (π / 8) := by
  sorry

/-- 第 437 行：「故 $b$ 关于 $z$ 无内部极大点，只需比较 $z=\pi$（已归结为 $G$）与 $z=z_0$」。 -/
theorem case_low_le_max {t z : ℝ} (ht : t ∈ Icc (π / 8) (π / 3)) (hz : z ∈ Icc zConst π) :
    bFn z t ≤ max (bFn π t) (bFn zConst t) := by
  sorry

/-- 第 437 行：「对 $z=z_0$，在 $[\pi/8,\pi/3]$ 上 $\partial_tb(z_0,t)$ 与 $2a\sin^2(t-\pi/6)-\sin t$ 同号」：两式相等。 -/
theorem case_z0_sign_eq (t : ℝ) :
    2 * aConst * Real.sin (zConst + t) ^ 2 - Real.sin t =
      2 * aConst * Real.sin (t - π / 6) ^ 2 - Real.sin t := by
  sorry

/-- 第 437 行：「当 $t\ge\pi/6$ 时 $\sin^2(t-\pi/6)/\sin t$ 递增且在右端 $t=\pi/3$ 处 $2a\sin^2(\pi/6)/\sin(\pi/3)=a/\sqrt3<1$」。 -/
theorem case_z0_right :
    MonotoneOn (fun t => Real.sin (t - π / 6) ^ 2 / Real.sin t) (Icc (π / 6) (π / 3)) ∧
      2 * aConst * Real.sin (π / 6) ^ 2 / Real.sin (π / 3) = aConst / Real.sqrt 3 ∧
      aConst / Real.sqrt 3 < 1 := by
  sorry

/-- 第 437 行：「故 $b(z_0,t)$ 递减」，$t\in[\pi/8,\pi/3]$。 -/
theorem bFn_z0_antitoneOn : AntitoneOn (fun t => bFn zConst t) (Icc (π / 8) (π / 3)) := by
  sorry

/-- 第 437 行：「结合 $b(z_0,\pi/8)<1.19$ 与 $b(z_0,\pi/6)<0.62$」（真值约 $1.18045$、$0.60947=\pi u$）。 -/
theorem bFn_z0_values : bFn zConst (π / 8) < 119 / 100 ∧ bFn zConst (π / 6) < 62 / 100 := by
  sorry

/-- 第 437 行：「在两子区间上分别有 $3(1.72)+1.19-4\pi u<g_*$ 及 $3(1.91)+0.62-4\pi u<g_*$」（两式都约为 $3.912$）。 -/
theorem case_low_bounds :
    3 * (172 / 100 : ℝ) + 119 / 100 - 4 * π * uConst < gStar ∧
      3 * (191 / 100 : ℝ) + 62 / 100 - 4 * π * uConst < gStar := by
  sorry

/-! ### 第 439 行：$S=4\pi$ 含大角分支

原文：「若某角 $z\ge z_0$，经行列置换将其置于第四行，因 $\sum_{i,j}(x_i+y_j)=4S=16\pi$，有
$\Phi=\frac14\sum_{i,j}b(x_i,y_j)-4\pi u$。逐列应用命题 5.1(3) 并将四列取平均，立得 $\Phi<g_*$。」 -/

/-- 第 439 行：总角 $S=4\pi$ 时 $\Phi=\frac14\sum_{i,j}b(x_i,y_j)-4\pi u$。 -/
theorem octaPhi_eq_sum_bFn {x y : Fin 4 → ℝ} (hS : totalAngle x y = 4 * π) :
    octaPhi x y = 1 / 4 * ∑ i, ∑ j, bFn (x i) (y j) - 4 * π * uConst := by
  sorry

/-- 第 439 行的结论：归约后的八角配置（第 191 行）总角为 $4\pi$、有一角不小于 $z_0$ 时 $\Phi<g_*$。 -/
theorem octaPhi_lt_gStar_of_large {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : totalAngle x y = 4 * π)
    (hlarge : (∃ i, zConst ≤ x i) ∨ (∃ j, zConst ≤ y j)) :
    octaPhi x y < gStar := by
  sorry

/-- 见证：$S=4\pi$、含一角不小于 $z_0$ 的归约配置存在（$x=(11\pi/12,\pi/12,\pi/2,\pi/2)$、$y\equiv\pi/2$），
`octaPhi_lt_gStar_of_large` 的前提可满足。 -/
theorem octaPhi_lt_gStar_of_large_witness :
    Reduced ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) ∧
      totalAngle ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) = 4 * π ∧
      zConst ≤ (![11 * π / 12, π / 12, π / 2, π / 2] : Fin 4 → ℝ) 0 := by
  sorry

end LinearVolumeBound
