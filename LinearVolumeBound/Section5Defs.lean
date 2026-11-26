module

public import LinearVolumeBound.LobachevskyEval
public import LinearVolumeBound.Proposition41

/-!
# 第 5 节：$G(s,t)$、$C_*$ 与命题 5.1（原稿第 39 至 48、350 至 439 行）

原稿第 39 至 48 行定义
$$G(s,t)=3\Lambda(s)+2\Lambda(t)-6\Lambda(s+t)+u(3s+4t-3\pi),\qquad u=\frac{97}{500},\qquad
C_*=\max_{0\le s,t\le\pi}G(s,t);$$
第 5 节另记 $a=e^u$ 与 $b(s,t)=\Lambda(s)+\Lambda(t)-2\Lambda(s+t)+u(s+t)$，证命题 5.1 的三条，再在第 439 行
完成命题 4.1 留下的 $S=4\pi$ 含大角分支。本节只写陈述，证明全留 `sorry`，次序照原稿推导。本节拆成五个文件，导入关系为：`Section5Interior` 导入本文件（`Section5Defs`，定义、锚点与命题 5.1 的陈述）；`Section5Boundary` 与 `Section5Strip` 导入 `Section5Interior`；`Section5Band` 导入 `Section5Boundary`：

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
- `s+t≠π`（`IsInteriorStationaryG`、`IsInteriorStationaryB` 的一项）不能删。直线 $s+t=\pi$ 上 $\sin(s+t)=0$，对数自变量为 $0$，`Real.log 0 = 0` 使对数项取 $0$。对 `IsInteriorStationaryB`，删掉后直线上每一点都满足谓词：两条方程化为 $0=0$（$s,t\in(0,\pi)$ 时 $\sin s,\sin t\ne0$）。对 `IsInteriorStationaryG`，同样的化简给出 $\lvert2\sin s\rvert=a$ 与 $\lvert2\sin s\rvert=a^2$，两式矛盾（$a=e^u>1$），直线上没有点满足谓词，删掉这一项不增加解；这一项保留，使两个谓词的写法一致。
- `sSup` 对无上界或空集取 $0$：`cStar` 是紧集上连续函数的像的上确界，像非空有界（`cStar_eq` 等陈述的证明要用到这一点），
  不落入约定值。
- `zStar` 同样用 `sSup`：集合 $\{Z>0 : quarticZ\,Z=0\}$ 非空（`quarticZ_root_unique` 的存在部分），且以 $179174/100000$ 为上界（`quarticZ_pos_root_mem` 把每个正根放进两个开区间之一），不落入约定值。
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

/-- 锚点：$b(\pi/6,\pi/6)=2\Lambda(\pi/6)-2\Lambda(\pi/3)+\pi u/3\approx0.541470$。$s+t=\pi/3\ne\pi/2$，
$\Lambda(s+t)$ 的系数由此钉住（理由同 `GFn_pi_div_six`）。 -/
theorem bFn_pi_div_six : 5414 / 10000 < bFn (π / 6) (π / 6) ∧ bFn (π / 6) (π / 6) < 5415 / 10000 := by
  sorry

/-- 锚点：$G(\pi/4,\pi/4)=5C-5\pi u/4\approx1.5281$，由 $4/9<C<23/50$ 可得 $1.46<G<1.54$。 -/
theorem GFn_pi_div_four : 146 / 100 < GFn (π / 4) (π / 4) ∧ GFn (π / 4) (π / 4) < 154 / 100 := by
  sorry

/-- 锚点：$G(\pi/6,\pi/6)=5\Lambda(\pi/6)-6\Lambda(\pi/3)-11\pi u/6\approx-0.609889$。$s+t=\pi/3\ne\pi/2$，
$\Lambda(s+t)$ 的系数由此钉住（`GFn_pi_div_four` 的 $s+t=\pi/2$ 时 $\Lambda(s+t)=0$，钉不住它）。 -/
theorem GFn_pi_div_six :
    -6099 / 10000 < GFn (π / 6) (π / 6) ∧ GFn (π / 6) (π / 6) < -6098 / 10000 := by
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

end LinearVolumeBound
