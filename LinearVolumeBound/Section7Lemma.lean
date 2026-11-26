module

public import LinearVolumeBound.Section7Poly

/-!
# 第 7 节（二）：两个驻点的表、Taylor 余项、四条边界与引理 7.1（原稿第 545 至 571 行）

接 `Section7Poly.lean`。次序照原稿：

1. 第 545 行：由 $Q=0$ 解出 $b_\pm$，代回 $P$ 剔除增根，余弦定理定位驻角。
2. 第 547 至 552 行：表（两行）与八项截断 $S_8$ 的误差。
3. 第 554 至 561 行：第二行各分量的区间；第一行的一阶误差估计。
4. 第 563 至 569 行：第二行的二阶 Taylor 余项。
5. 第 571 行：四条边界与四个角点。
6. 引理 7.1 的组装：最大点在边界上，或是内部驻点。

表的每一行照第 5 节的写法拆成「定位」（驻点前提推出驻角所在的区间）与「求值」（区间内 $F$ 的界）两步，另配见证引理
说明驻点前提可满足。证明全部留 `sorry`。

## Lean 的约定值

- `Real.sqrt` 对负数取 $0$：`bPlus`、`bMinus` 里是 $\sqrt{w^2-4\rho\delta/w}$，用到它们的陈述都带 $w^3\ge3/16$
  或 $w$ 落在 $(0.923,0.924)$、$(1.323,1.324)$ 内，被开方数非负。余弦定理里是 $\sqrt{Vw}$、$\sqrt{Uw}$，$U,V,w>0$。
- 除以 $0$ 得 $0$：`bPlus`、`bMinus` 在 $w=0$ 时取 $\sqrt{0}/(3/2)$ 之类的值，陈述都在 $w>0$ 下；余弦定理的分母为正。
- `Real.arcsin` 在 $[-1,1]$ 外截断：边界驻点的自变量 $\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2}\approx0.4543$ 在 $[0,1]$ 内。
- `Real.cot` 在 $\sin=0$ 处取 $0$：第二行的矩形里 $\sin t$、$\sin(s+t)$ 不为零。
- `Real.log 0 = 0`：边界函数的导数陈述带 $\sin t\ne0$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 定义（第 545、552 行） -/

/-- $b_+=(w+\sqrt{w^2-4\rho\delta/w})/(2\rho)$，$\rho=3/4$、$\delta=1/16$（第 545 行）。 -/
noncomputable def bPlus (w : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w)) / (2 * (3 / 4))

/-- $b_-=(w-\sqrt{w^2-4\rho\delta/w})/(2\rho)$（第 545 行）。 -/
noncomputable def bMinus (w : ℝ) : ℝ := (w - Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w)) / (2 * (3 / 4))

/-- 八项截断 $S_8(x)=\frac12\sum_{j=1}^8\rho^j\sin(2jx)/j^2$，$\rho=3/4$（第 552 行）。求和下标从 $0$ 起，第 $j$ 项对应原稿的
$j+1$。 -/
noncomputable def sEight (x : ℝ) : ℝ :=
  1 / 2 * ∑ j ∈ Finset.range 8, (3 / 4 : ℝ) ^ (j + 1) * Real.sin (2 * ((j : ℝ) + 1) * x) / ((j : ℝ) + 1) ^ 2

/-! ### 定义的锚点 -/

/-- 锚点：$b_+(1)=(1+\sqrt{13/16})/(3/2)\approx1.267592$。 -/
theorem bPlus_one : 1267 / 1000 < bPlus 1 ∧ bPlus 1 < 1268 / 1000 := by
  sorry

/-- 锚点：$b_-(1)=(1-\sqrt{13/16})/(3/2)\approx0.065741$。 -/
theorem bMinus_one : 657 / 10000 < bMinus 1 ∧ bMinus 1 < 658 / 10000 := by
  sorry

/-- 锚点：$b_+(1.323)\approx1.727539$。排除 $\sqrt{\cdot}$ 内的 $4\rho\delta/w$ 写成乘以 $w$（乘以 $w$ 时值约 $1.699113$）。 -/
theorem bPlus_1323 : 1727537 / 1000000 < bPlus (1323 / 1000) ∧ bPlus (1323 / 1000) < 1727541 / 1000000 := by
  sorry

/-- 锚点：$b_-(1.323)\approx0.036461$。排除 $\sqrt{\cdot}$ 内的 $4\rho\delta/w$ 写成乘以 $w$（乘以 $w$ 时值约 $0.064887$）。 -/
theorem bMinus_1323 : 3646117 / 100000000 < bMinus (1323 / 1000) ∧ bMinus (1323 / 1000) < 3646125 / 100000000 := by
  sorry

/-- 锚点：$S_8(\pi/4)=\frac12(\rho-\rho^3/9+\rho^5/25-\rho^7/49)\approx0.354947$。 -/
theorem sEight_pi_div_four : 354 / 1000 < sEight (π / 4) ∧ sEight (π / 4) < 356 / 1000 := by
  sorry

/-- 锚点：$S_8(\pi/6)\approx0.374836$。 -/
theorem sEight_pi_div_six : 374 / 1000 < sEight (π / 6) ∧ sEight (π / 6) < 376 / 1000 := by
  sorry

/-- 锚点：$S_8(0.849)\approx0.339258$（第二行的有理中心 $s_c=0.849$ 处）。排除截成 7 项或 9 项：7 项约 $0.338592$，
9 项约 $0.339449$，都在区间外。 -/
theorem sEight_849 : 3392573 / 10000000 < sEight (849 / 1000) ∧ sEight (849 / 1000) < 3392581 / 10000000 := by
  sorry

/-! ### 第 545 行：两支 $b_\pm$、剔除增根、余弦定理

原文：「由 $Q=0$ 解得 $b_\pm=(w\pm\sqrt{w^2-4\rho\delta/w})/(2\rho)$。将两支分别代回 $P$ 剔除增根，并对保留分支由余弦定理
$\cos s=(V+w-U)/(2\sqrt{Vw})$、$\cos t=(U+w-V)/(2\sqrt{Uw})$ 定位驻角」。 -/

/-- 第 545 行：$w>0$、$w^3\ge3/16$ 时，$Q(w,b)=0$ 当且仅当 $b=b_+$ 或 $b=b_-$。 -/
theorem quadQ_eq_zero_iff {w b : ℝ} (hw : 0 < w) (h3 : 3 / 16 ≤ w ^ 3) :
    quadQ w b = 0 ↔ b = bPlus w ∨ b = bMinus w := by
  sorry

/-- 第 545 行的余弦定理：$s,t>0$、$s+t<\pi$ 时
$\cos s=(V+w-U)/(2\sqrt{Vw})$、$\cos t=(U+w-V)/(2\sqrt{Uw})$，$U=4\sin^2s$、$V=4\sin^2t$、$w=4\sin^2(s+t)$。 -/
theorem cos_eq_law_of_cosines {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π) :
    Real.cos s = (4 * Real.sin t ^ 2 + wSt s t - 4 * Real.sin s ^ 2) /
        (2 * Real.sqrt (4 * Real.sin t ^ 2 * wSt s t)) ∧
      Real.cos t = (4 * Real.sin s ^ 2 + wSt s t - 4 * Real.sin t ^ 2) /
        (2 * Real.sqrt (4 * Real.sin s ^ 2 * wSt s t)) := by
  sorry

/-- 表第一行「剔除分支的 $P$ 值区间 $(2,3)$」：$w\in(0.923,0.924)$ 时把 $b_+$ 代回 $P$ 得 $2<P<3$（真值约 $2.133$ 至
$2.139$）。 -/
theorem heronP_bPlus_row_one {w : ℝ} (hw : w ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bPlus w ^ 2) w ∈ Ioo (2 : ℝ) 3 := by
  sorry

/-- 表第二行「剔除分支的 $P$ 值区间 $(-1,-0.7)$」：$w\in(1.323,1.324)$ 时把 $b_-$ 代回 $P$（真值约 $-0.858$ 至 $-0.852$）。 -/
theorem heronP_bMinus_row_two {w : ℝ} (hw : w ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bMinus w ^ 2) w ∈ Ioo (-1 : ℝ) (-7 / 10) := by
  sorry

/-- 表第一行「保留分支 $b_-$」：$s+t<\pi$ 的驻点若 $w\in(0.923,0.924)$，则 $b=b_-(w)$。 -/
theorem stationary_row_one_branch {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) : bSt s t = bMinus (wSt s t) := by
  sorry

/-- 表第二行「保留分支 $b_+$」。 -/
theorem stationary_row_two_branch {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) : bSt s t = bPlus (wSt s t) := by
  sorry

/-- 第 552 行表第一行「把根夹窄」所需的数值：$R(0.92314)>0>R(0.92316)$，$R$ 在两端点之间有根。原稿没有写这一步的计算过程。 -/
theorem rFn_bracket_row_one : 0 < rFn (92314 / 100000) ∧ rFn (92316 / 100000) < 0 := by
  sorry

/-- 表第一行的定位：驻角与有理中心 $(2.603,0.038)$ 在各坐标上相差不到 $3/1000$（第 552 行）。真驻角约
$(2.602843,0.037636)$。

注：只用 $w\in(0.923,0.924)$ 定位不够，$w$ 走过这个区间时余弦定理给出的 $s$ 从约 $2.5996$ 变到 $2.6221$；证明要用驻点
处 $R(w)=0$ 把 $w$ 夹得更窄。 -/
theorem stationary_row_one_loc {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) :
    |s - 2603 / 1000| < 3 / 1000 ∧ |t - 38 / 1000| < 3 / 1000 := by
  sorry

/-- 表第二行的定位：「第二行满足 $0.848<s<0.850$、$1.678<t<1.683$」（第 552 行）。真驻角约 $(0.848551,1.680192)$。 -/
theorem stationary_row_two_loc {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) :
    s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000) ∧ t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000) := by
  sorry

/-- 见证：表第一行的驻点存在（定位陈述的前提可满足）。 -/
theorem exists_stationary_row_one :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) := by
  sorry

/-- 见证：表第二行的驻点存在。 -/
theorem exists_stationary_row_two :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  sorry

/-- 第 543 至 547 行合起来：$s+t<\pi$ 的内部驻点的 $w$ 落在表的两个窄区间之一。 -/
theorem stationary_wSt_cases {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π) :
    wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) ∨ wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  sorry

/-! ### 第 552 行：八项截断的误差

原文：「上表末列以八项截断 $S_8(x)$ 替代 $\Lambda_\rho(x)$，其绝对截断误差满足 $|S_8(x)-\Lambda_\rho(x)|\le\rho^9/[162(1-\rho)]<1/500$。」 -/

/-- 第 552 行：$\lvert S_8(x)-\Lambda_{3/4}(x)\rvert\le\rho^9/[162(1-\rho)]$（尾项 $\frac12\sum_{j\ge9}\rho^j/j^2\le\frac{1}{2\cdot81}\rho^9/(1-\rho)$）。 -/
theorem abs_sEight_sub_le (x : ℝ) :
    |sEight x - lobachevskyRho (3 / 4) x| ≤ (3 / 4 : ℝ) ^ 9 / (162 * (1 - 3 / 4)) := by
  sorry

/-- 第 552 行：$\rho^9/[162(1-\rho)]<1/500$（约 $0.001854$）。 -/
theorem trunc_bound_lt : (3 / 4 : ℝ) ^ 9 / (162 * (1 - 3 / 4)) < 1 / 500 := by
  sorry

/-! ### 第 547 至 561 行：表的数值 -/

/-- 表第一行「中心截断和区间 $(1.84,1.86)$」：$3S_8(s_c)+4S_8(t_c)-6\Lambda(s_c+t_c)-2\Lambda(t_c)$，
$(s_c,t_c)=(2.603,0.038)$（真值约 $1.846700$）。 -/
theorem row_one_centre_sum :
    3 * sEight (2603 / 1000) + 4 * sEight (38 / 1000) - 6 * lobachevsky (2603 / 1000 + 38 / 1000) -
        2 * lobachevsky (38 / 1000) ∈ Ioo (184 / 100 : ℝ) (186 / 100) := by
  sorry

/-- 第 554 至 559 行：第二行各分量的区间，$(s_c,t_c)=(0.849,1.680)$。真值约 $0.339258$、$-0.060623$、$-0.501049$、
$-0.075477$。原稿第 561 行：$\Lambda$ 值由标准级数展开配余项界求得，$S_8$ 中的正弦归约到 $[-\pi/2,\pi/2]$ 后用十五次
Taylor 多项式计算。 -/
theorem row_two_components :
    sEight (849 / 1000) ∈ Ioo (3392 / 10000 : ℝ) (3394 / 10000) ∧
      sEight (1680 / 1000) ∈ Ioo (-607 / 10000 : ℝ) (-605 / 10000) ∧
      lobachevsky (849 / 1000 + 1680 / 1000) ∈ Ioo (-5011 / 10000 : ℝ) (-5009 / 10000) ∧
      lobachevsky (1680 / 1000) ∈ Ioo (-756 / 10000 : ℝ) (-754 / 10000) := by
  sorry

/-- 表第二行「中心截断和区间 $(3.930,3.934)$」（真值约 $3.932530$），由上面四个分量的区间相加。 -/
theorem row_two_centre_sum :
    3 * sEight (849 / 1000) + 4 * sEight (1680 / 1000) - 6 * lobachevsky (849 / 1000 + 1680 / 1000) -
        2 * lobachevsky (1680 / 1000) ∈ Ioo (3930 / 1000 : ℝ) (3934 / 1000) := by
  sorry

/-! ### 第 561 行：第一行的一阶误差

原文：「在驻点与有理中心所张矩形内，由 $|\Lambda_\rho'|\le\log 4<7/5$、$|\log(2|\sin(s+t)|)|<1$、$|\log(2\sin t)|<3$ 得
$|F_s|<11$、$|F_t|<18$，一阶总误差连同七份截断误差不超过 $7/500+87/1000$，足以排除第一行。」 -/

/-- 第 561 行：$\lvert\Lambda_{3/4}'\rvert\le\log4$（$\delta+4\rho\sin^2x\in[1/16,49/16]$）。 -/
theorem abs_deriv_lobachevskyRho_le (x : ℝ) :
    |-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2)| ≤ Real.log 4 := by
  sorry

/-- 第 561 行：$\log4<7/5$。 -/
theorem log_four_lt : Real.log 4 < 7 / 5 := by
  sorry

/-- 第 561 行：第一行矩形内 $\lvert\log(2\lvert\sin(s+t)\rvert)\rvert<1$、$\lvert\log(2\sin t)\rvert<3$。 -/
theorem row_one_rect_logs {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    abs (Real.log |2 * Real.sin (s + t)|) < 1 ∧ abs (Real.log |2 * Real.sin t|) < 3 := by
  sorry

/-- 第 561 行：第一行矩形内 $\lvert F_s\rvert<11$、$\lvert F_t\rvert<18$（偏导取 `hasDerivAt_fRho_fst`、`_snd` 的值）。 -/
theorem row_one_partials_lt {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    abs (-(3 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)|) < 11 ∧
      abs (-2 * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)| + 2 * Real.log |2 * Real.sin t|) < 18 := by
  sorry

/-- 第 561 行：第一行矩形内 $F_{3/4}$ 落在中心截断和区间外扩「七份截断误差 $7/500$」与「一阶误差 $(11+18)\cdot3/1000=87/1000$」
的区间里。 -/
theorem row_one_value {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    184 / 100 - 7 / 500 - 87 / 1000 < fRho (3 / 4) s t ∧
      fRho (3 / 4) s t < 186 / 100 + 7 / 500 + 87 / 1000 := by
  sorry

/-- 第 561 行「足以排除第一行」：第一行矩形内 $\lvert F_{3/4}\rvert<79/20$。 -/
theorem row_one_abs_lt {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    |fRho (3 / 4) s t| < 79 / 20 := by
  sorry

/-! ### 第 563 至 569 行：第二行的二阶 Taylor 余项

原文：「对第二行利用驻点一阶导数为零：矩形内 $|\Lambda_\rho''|\le 2\rho/(1-\rho)^2=24$，且 $|\cot t|,|\cot(s+t)|<3$，二阶 Taylor
余项模长不超过 $\frac12[3\cdot 24+4\cdot 24+6\cdot 3(1+1)^2+2\cdot 3](3/1000)^2<1/800$。计入七份 Fourier 尾项误差，第二行上界为
$3.934+1/800+7/500<79/20$。」 -/

/-- 第 563 行：$\Lambda_\rho''(x)=-2\rho\sin2x/((1-\rho)^2+4\rho\sin^2x)$，$0\le\rho<1$（`hasDerivAt_lobachevskyRho` 的导数再求导）。 -/
theorem hasDerivAt_deriv_lobachevskyRho {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (fun y => -(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin y ^ 2))
      (-(2 * ρ * Real.sin (2 * x)) / ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) x := by
  sorry

/-- 第 563 行：$\lvert\Lambda_{3/4}''\rvert\le2\rho/(1-\rho)^2=24$。 -/
theorem abs_second_deriv_lobachevskyRho_le (x : ℝ) :
    |-(2 * (3 / 4) * Real.sin (2 * x)) / ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2)| ≤
      2 * (3 / 4) / (1 - 3 / 4) ^ 2 := by
  sorry

/-- 第 563 行：第二行矩形（驻点与有理中心所张，含于 $(0.848,0.850)\times(1.678,1.683)$）内
$\lvert\cot t\rvert<3$、$\lvert\cot(s+t)\rvert<3$。 -/
theorem row_two_rect_cot {s t : ℝ} (hs : s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000))
    (ht : t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000)) :
    |Real.cot t| < 3 ∧ |Real.cot (s + t)| < 3 := by
  sorry

/-- 第 566 行：从驻点 $(s,t)$ 到有理中心 $(0.849,1.680)$ 作二阶 Taylor 展开，一阶项为零，余项不超过
$\frac12[3\cdot24+4\cdot24+6\cdot3(1+1)^2+2\cdot3](3/1000)^2$。 -/
theorem row_two_taylor {s t : ℝ} (h : IsInteriorStationaryF s t) (hs : s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000))
    (ht : t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000)) :
    |fRho (3 / 4) s t - fRho (3 / 4) (849 / 1000) (1680 / 1000)| ≤
      1 / 2 * (3 * 24 + 4 * 24 + 6 * 3 * (1 + 1) ^ 2 + 2 * 3) * (3 / 1000) ^ 2 := by
  sorry

/-- 第 566 行：余项常数 $\frac12\cdot246\cdot9\cdot10^{-6}=0.001107<1/800$。 -/
theorem taylor_const_lt : 1 / 2 * (3 * 24 + 4 * 24 + 6 * 3 * (1 + 1) ^ 2 + 2 * 3 : ℝ) * (3 / 1000) ^ 2 < 1 / 800 := by
  sorry

/-- 第 569 行：$3.934+1/800+7/500<79/20$（$3.94925<3.95$）。 -/
theorem row_two_final_num : (3934 / 1000 : ℝ) + 1 / 800 + 7 / 500 < 79 / 20 := by
  sorry

/-- 第 569 行「第二行上界为 $3.934+1/800+7/500<79/20$」：第二行驻点处 $\lvert F_{3/4}\rvert<79/20$（真值约 $3.931335$）。 -/
theorem row_two_abs_lt {s t : ℝ} (h : IsInteriorStationaryF s t) (hs : s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000))
    (ht : t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000)) :
    |fRho (3 / 4) s t| < 79 / 20 := by
  sorry

/-! ### 第 571 行：四条边界

原文：「在 $s=0,\pi$ 上 $F_\rho=4(\Lambda_\rho(t)-2\Lambda(t))$；在 $t=0,\pi$ 上为同一函数的 $3/4$ 倍。令 $y=2\sin t$，内部驻点满足
$y^4=\delta+\rho y^2$，锐角解 $t=\arcsin(\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2})$ 与 $0.472$ 相差不到 $1/1000$，且
$4(S_8(0.472)-2\Lambda(0.472))\in(-2.59,-2.56)$；邻域内一阶导数绝对值小于 $16$，连同截断误差得两类边界上 $|F_\rho|<27/10$。
四角点取值为 $0$。」 -/

/-- 第 571 行：四条边上 $F_\rho$ 的表达式（$\Lambda_\rho(0)=\Lambda_\rho(\pi)=0$，$\Lambda(t+\pi)=\Lambda(t)$）。 -/
theorem fRho_edges (ρ x : ℝ) :
    fRho ρ 0 x = 4 * (lobachevskyRho ρ x - 2 * lobachevsky x) ∧
      fRho ρ π x = 4 * (lobachevskyRho ρ x - 2 * lobachevsky x) ∧
      fRho ρ x 0 = 3 / 4 * (4 * (lobachevskyRho ρ x - 2 * lobachevsky x)) ∧
      fRho ρ x π = 3 / 4 * (4 * (lobachevskyRho ρ x - 2 * lobachevsky x)) := by
  sorry

/-- 第 571 行「四角点取值为 $0$」。 -/
theorem fRho_corners (ρ : ℝ) :
    fRho ρ 0 0 = 0 ∧ fRho ρ 0 π = 0 ∧ fRho ρ π 0 = 0 ∧ fRho ρ π π = 0 := by
  sorry

/-- 边界函数 $4(\Lambda_{3/4}(t)-2\Lambda(t))$ 的导数，前提 $\sin t\ne0$。 -/
theorem hasDerivAt_edge {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt (fun x => 4 * (lobachevskyRho (3 / 4) x - 2 * lobachevsky x))
      (4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        2 * Real.log |2 * Real.sin t|)) t := by
  sorry

/-- 第 571 行：边界函数的内部驻点满足 $y^4=\delta+\rho y^2$，$y=2\sin t$。 -/
theorem edge_stationary_eq {t : ℝ} (ht : t ∈ Ioo 0 π)
    (h0 : -(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
      2 * Real.log |2 * Real.sin t| = 0) :
    (2 * Real.sin t) ^ 4 = (1 - 3 / 4) ^ 2 + 3 / 4 * (2 * Real.sin t) ^ 2 := by
  sorry

/-- 第 571 行：$(0,\pi)$ 内满足 $y^4=\delta+\rho y^2$ 的 $t$ 只有锐角解
$t_0=\arcsin(\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2})$ 与它的补角。 -/
theorem edge_stationary_cases {t : ℝ} (ht : t ∈ Ioo 0 π)
    (h : (2 * Real.sin t) ^ 4 = (1 - 3 / 4) ^ 2 + 3 / 4 * (2 * Real.sin t) ^ 2) :
    t = Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)) ∨
      t = π - Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)) := by
  sorry

/-- 第 571 行：锐角解与 $0.472$ 相差不到 $1/1000$（真值约 $0.471630$）。 -/
theorem edge_acute_close :
    |Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)) - 472 / 1000| <
      1 / 1000 := by
  sorry

/-- 见证：锐角解满足驻点方程 $y^4=\delta+\rho y^2$（`edge_stationary_cases` 的前提可满足）。 -/
theorem edge_acute_stationary :
    (2 * Real.sin (Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)))) ^ 4 =
      (1 - 3 / 4) ^ 2 + 3 / 4 *
        (2 * Real.sin (Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)))) ^ 2 := by
  sorry

/-- 第 571 行：$4(S_8(0.472)-2\Lambda(0.472))\in(-2.59,-2.56)$（真值约 $-2.573344$）。 -/
theorem edge_value_at_rational : 4 * (sEight (472 / 1000) - 2 * lobachevsky (472 / 1000)) ∈ Ioo (-259 / 100 : ℝ) (-256 / 100) := by
  sorry

/-- 第 571 行「邻域内一阶导数绝对值小于 $16$」：$\lvert t-0.472\rvert<1/1000$ 时边界函数的导数绝对值小于 $16$。 -/
theorem edge_deriv_lt {t : ℝ} (ht : |t - 472 / 1000| < 1 / 1000) :
    abs (4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        2 * Real.log |2 * Real.sin t|)) < 16 := by
  sorry

/-- 第 571 行：锐角驻点处边界函数的绝对值小于 $27/10$（$2.59+16/1000+4/500<2.7$）。 -/
theorem edge_value_lt {t : ℝ} (ht : |t - 472 / 1000| < 1 / 1000) :
    |4 * (lobachevskyRho (3 / 4) t - 2 * lobachevsky t)| < 27 / 10 := by
  sorry

/-- 第 571 行「两类边界上 $|F_\rho|<27/10$」（真值最大约 $2.5727$）。 -/
theorem fRho_edges_lt {x : ℝ} (hx : x ∈ Icc 0 π) :
    |fRho (3 / 4) 0 x| < 27 / 10 ∧ |fRho (3 / 4) π x| < 27 / 10 ∧
      |fRho (3 / 4) x 0| < 27 / 10 ∧ |fRho (3 / 4) x π| < 27 / 10 := by
  sorry

/-! ### 引理 7.1 的组装 -/

/-- 常规补全：$F_{3/4}$ 在紧集 $[0,\pi]^2$ 上取到最大值。 -/
theorem exists_isMaxOn_fRho :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, fRho (3 / 4) s' t' ≤ fRho (3 / 4) s t := by
  sorry

/-- 引理 7.1 证明的骨架：最大点在边界上，或是内部驻点（直线 $s+t=\pi$ 由 `not_isLocalMax_fRho` 排除）。 -/
theorem isMaxOn_fRho_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, fRho (3 / 4) s' t' ≤ fRho (3 / 4) s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ IsInteriorStationaryF s t := by
  sorry

/-- 内部驻点处 $\lvert F_{3/4}\rvert<79/20$：$s+t<\pi$ 时由表的两行，$s+t>\pi$ 时由补角对称归到前者。 -/
theorem stationary_abs_fRho_lt {s t : ℝ} (h : IsInteriorStationaryF s t) : |fRho (3 / 4) s t| < 79 / 20 := by
  sorry

/-- **引理 7.1**（第 518 行）：$\rho=3/4$ 时，对所有 $s,t\in[0,\pi]$ 有 $\lvert F_\rho(s,t)\rvert<79/20$。
数值上最大约 $3.931335$，在 $(0.8486,1.6802)$ 处取得。 -/
theorem lemma_7_1 {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : |fRho (3 / 4) s t| < 79 / 20 := by
  sorry

end LinearVolumeBound
