module

public import LinearVolumeBound.Section5Prop

/-!
# 第 7 节（一）：$F_\rho$、内部驻点与八次多项式 $R(w)$（原稿第 512 至 543 行）

原稿第 515 行定义 $F_\rho(s,t)=3\Lambda_\rho(s)+4\Lambda_\rho(t)-6\Lambda(s+t)-2\Lambda(t)$，引理 7.1（第 518 行）断言
$\rho=3/4$ 时 $\lvert F_\rho\rvert<79/20$。本文件写引理证明的前半（第 520 至 543 行）：

1. 第 520 行：奇对称性 $F_\rho(\pi-s,\pi-t)=-F_\rho(s,t)$；直线 $s+t=\pi$ 的内部无极值。
2. 第 522 至 525 行：$\Lambda_\rho'$ 的闭式；偏导为零给出 $U=(w^2-\delta)/\rho$ 与 $Q=0$。
3. 第 528 至 531 行：外接圆半径为 $1$ 的三角形与 Heron 式 $P=0$。
4. 第 534 至 541 行：用 $Q=0$ 降次、结式，得八次多项式 $R(w)$。
5. 第 543 行：$w$ 的取值范围、Descartes 符号法则、两个开区间内各恰有一根。

表、Taylor 余项、四条边界与引理 7.1 本身在 `Section7Lemma.lean`。证明全部留 `sorry`。

记号：原稿第 522 行的 $U$、$V$、$w$、$b$、$Q$ 只在本节使用。第 6 节第 452 行另有一个 $Q(s,t)$，第 460 行另有
$U=\Lambda(\pi/6)$，Lean 里分别叫 `quadQ`（本节）与 `piEndQ`（第 6 节），第 6 节的 $U$ 直接写 `lobachevsky (π / 6)`。

## Lean 的约定值

- `Real.log 0 = 0`、负数取 `log |x|`：`IsInteriorStationaryF` 要求 $s,t\in(0,\pi)$、$s+t\ne\pi$，此时 $\sin t\ne0$、
  $\sin(s+t)\ne0$，对数自变量为正。$\Lambda_\rho'$ 闭式里的自变量 $(1-\rho)^2+4\rho\sin^2x\ge(1-\rho)^2>0$（$\rho<1$）。
- `Real.sqrt` 对负数取 $0$：`bSt` 里是 $\sqrt w$，`wSt` 是平方和的四倍，非负；用到 `bSt` 的陈述都在 $\sin(s+t)\ne0$ 下，
  $w>0$。
- 除以 $0$ 得 $0$：`bSt` 在 $w=0$ 时取 $0$，同上不落入；`stationary_U_eq` 里除以常数 $3/4$。
- `tsum` 对不可和级数取 $0$。本文件的 `lobachevskyRho_pi_sub`、`fRho_pi_sub_pi_sub`、`abs_fRho_le_of_le` 对一切 $\rho$ 陈述；
  `Section7Lemma.lean` 的 `fRho_edges`、`fRho_corners` 与 `Section6PiEnd.lean` 的 `lobachevskyRho_pi` 同样。级数不可和时这些陈述
  照样为真（$\pi-x$ 处的项恰是 $x$ 处的项取负，`tsum_neg` 不要可和前提；$x=0$、$\pi$ 处每项为 $0$）。用到 $\rho=3/4$ 的陈述里，
  `lobachevskyRho` 在 $\rho=3/4$ 时绝对收敛，不落入。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 定义（第 515、522、525、531、538 行） -/

/-- $F_\rho(s,t)=3\Lambda_\rho(s)+4\Lambda_\rho(t)-6\Lambda(s+t)-2\Lambda(t)$（第 515 行）。 -/
noncomputable def fRho (ρ s t : ℝ) : ℝ :=
  3 * lobachevskyRho ρ s + 4 * lobachevskyRho ρ t - 6 * lobachevsky (s + t) - 2 * lobachevsky t

/-- $w=4\sin^2(s+t)$（第 522 行）。 -/
noncomputable def wSt (s t : ℝ) : ℝ := 4 * Real.sin (s + t) ^ 2

/-- $b=2\sin t/\sqrt w$（第 522 行）。 -/
noncomputable def bSt (s t : ℝ) : ℝ := 2 * Real.sin t / Real.sqrt (wSt s t)

/-- $Q=\rho wb^2-w^2b+\delta$，$\rho=3/4$、$\delta=(1-\rho)^2=1/16$（第 525 行）。 -/
noncomputable def quadQ (w b : ℝ) : ℝ := 3 / 4 * w * b ^ 2 - w ^ 2 * b + 1 / 16

/-- $P=2UV+2Uw+2Vw-U^2-V^2-w^2-UVw$（第 531 行）。 -/
noncomputable def heronP (U V w : ℝ) : ℝ :=
  2 * U * V + 2 * U * w + 2 * V * w - U ^ 2 - V ^ 2 - w ^ 2 - U * V * w

/-- 第 534 行「将 $P$ 化为一次式 $p_1b+p_0$」的 $p_1$。原稿没有写出，由 sympy 对 $b$ 作多项式除法得到。 -/
noncomputable def p1Fn (w : ℝ) : ℝ := -112 / 27 * w ^ 5 + 32 / 9 * w ^ 4 + 25 / 9 * w ^ 3

/-- 同上的 $p_0$。 -/
noncomputable def p0Fn (w : ℝ) : ℝ := -16 / 9 * w ^ 4 + 79 / 27 * w ^ 3 - w ^ 2 - 49 / 144 * w

/-- 八次多项式 $R(w)$（第 538 至 540 行），作为多项式供 Descartes 符号法则使用。 -/
noncomputable def rPoly : ℝ[X] :=
  C 1835008 * X ^ 8 - C 4325376 * X ^ 7 + C 2523136 * X ^ 6 - C 614400 * X ^ 5 +
    C 1576192 * X ^ 4 - C 981504 * X ^ 3 - C 184992 * X ^ 2 + C 127008 * X + C 21609

/-- $R(w)$ 的值。 -/
noncomputable def rFn (w : ℝ) : ℝ := rPoly.eval w

/-- 第 543 行对 $[p,q]=[1/2,1]$ 展开的 $(1+x)^8R((p+qx)/(1+x))$，系数由 sympy 展开，降幂为
`- + + + + + + + +`。 -/
noncomputable def descPolyLow : ℝ[X] :=
  -C 23319 * X ^ 8 + C 20184 * X ^ 7 + C 438724 * X ^ 6 + C 775832 * X ^ 5 + C 475422 * X ^ 4 +
    C 78920 * X ^ 3 + C 7636 * X ^ 2 + C 24648 * X + C 8289

/-- 第 543 行对 $[p,q]=[1,7/4]$ 展开的 $(1+x)^8R((p+qx)/(1+x))$，降幂为 `+ + + - - - - - -`。 -/
noncomputable def descPolyHigh : ℝ[X] :=
  C 15586704 * X ^ 8 + C 40583088 * X ^ 7 + C 33617196 * X ^ 6 - C 624060 * X ^ 5 -
    C 18100323 * X ^ 4 - C 12189348 * X ^ 3 - C 3623526 * X ^ 2 - C 496656 * X - C 23319

/-- 「$(s,t)$ 为 $F_{3/4}$ 的内部驻点且 $s+t\ne\pi$」（第 522 至 525 行）：两个坐标都在 $(0,\pi)$ 内、不在直线 $s+t=\pi$ 上、
两个偏导（`hasDerivAt_fRho_fst`、`hasDerivAt_fRho_snd` 在 $\rho=3/4$ 处）为零。 -/
def IsInteriorStationaryF (s t : ℝ) : Prop :=
  s ∈ Ioo 0 π ∧ t ∈ Ioo 0 π ∧ s + t ≠ π ∧
    -(3 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)| = 0 ∧
    -2 * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)| + 2 * Real.log |2 * Real.sin t| = 0

/-! ### 定义的锚点 -/

/-- 锚点：$F_{3/4}(\pi/6,\pi/6)=7\Lambda_{3/4}(\pi/6)-6\Lambda(\pi/3)-2\Lambda(\pi/6)\approx-0.423191$。
$s+t=\pi/3$，$\Lambda(s+t)$ 的系数由此钉住。 -/
theorem fRho_pi_div_six :
    -424 / 1000 < fRho (3 / 4) (π / 6) (π / 6) ∧ fRho (3 / 4) (π / 6) (π / 6) < -422 / 1000 := by
  sorry

/-- 锚点：$F_{3/4}(\pi/4,\pi/4)=7\Lambda_{3/4}(\pi/4)-2\Lambda(\pi/4)\approx1.571030$（$\Lambda_{3/4}(\pi/4)\approx0.355285$）。 -/
theorem fRho_pi_div_four :
    1570 / 1000 < fRho (3 / 4) (π / 4) (π / 4) ∧ fRho (3 / 4) (π / 4) (π / 4) < 1572 / 1000 := by
  sorry

/-- 锚点：$F_{3/4}(0.83,1.728)\approx3.927438$。$s\ne t$，排除 $s$、$t$ 的系数对调。 -/
theorem fRho_083_1728 :
    3927433 / 1000000 < fRho (3 / 4) (83 / 100) (1728 / 1000) ∧ fRho (3 / 4) (83 / 100) (1728 / 1000) < 3927442 / 1000000 := by
  sorry

/-- 锚点：$w(\pi/4,\pi/12)=4\sin^2(\pi/3)=3$。 -/
theorem wSt_anchor : wSt (π / 4) (π / 12) = 3 := by
  sorry

/-- 锚点：$b(\pi/4,\pi/12)=2\sin(\pi/12)/\sqrt3\approx0.298858$。 -/
theorem bSt_anchor : 2988 / 10000 < bSt (π / 4) (π / 12) ∧ bSt (π / 4) (π / 12) < 2989 / 10000 := by
  sorry

/-- 锚点：$Q(1,1)=3/4-1+1/16=-3/16$。 -/
theorem quadQ_one_one : quadQ 1 1 = -3 / 16 := by
  sorry

/-- 锚点：$Q(2,1/2)=-25/16$。$w=2$、$b=1/2$ 互异且都不为 $1$，排除 $w$、$b$ 的次数与系数写错。 -/
theorem quadQ_two_half : -1562502 / 1000000 < quadQ 2 (1 / 2) ∧ quadQ 2 (1 / 2) < -1562498 / 1000000 := by
  sorry

/-- 锚点：$P(1,1,1)=6-3-1=2$。 -/
theorem heronP_one_one_one : heronP 1 1 1 = 2 := by
  sorry

/-- 锚点：$P(2,3,1/2)=3/4$。三个分量互不相等且都不为 $1$，排除 $U$、$V$、$w$ 的次数与配对项写错。 -/
theorem heronP_two_three_half :
    7499992 / 10000000 < heronP 2 3 (1 / 2) ∧ heronP 2 3 (1 / 2) < 7500008 / 10000000 := by
  sorry

/-- 锚点：$p_1(1)=59/27$。 -/
theorem p1Fn_one : p1Fn 1 = 59 / 27 := by
  sorry

/-- 锚点：$p_1(2)=-1448/27\approx-53.629630$。$w=2$ 时各次幂互异，排除指数写错。 -/
theorem p1Fn_two : -5362969 / 100000 < p1Fn 2 ∧ p1Fn 2 < -5362957 / 100000 := by
  sorry

/-- 锚点：$p_0(1)=-83/432$。 -/
theorem p0Fn_one : p0Fn 1 = -83 / 432 := by
  sorry

/-- 锚点：$p_0(2)=-2099/216\approx-9.717593$。$w=2$ 时各次幂互异，排除指数写错。 -/
theorem p0Fn_two : -9717603 / 1000000 < p0Fn 2 ∧ p0Fn 2 < -9717582 / 1000000 := by
  sorry

/-- 锚点：$R(1)=-23319$、$R(1/2)=8289$。 -/
theorem rFn_anchor : rFn 1 = -23319 ∧ rFn (1 / 2) = 8289 := by
  sorry

/-- 锚点：两个变换多项式在 $0$ 处的值分别是 $R(1/2)=8289$ 与 $R(1)=-23319$。 -/
theorem descPoly_eval_zero : descPolyLow.eval 0 = 8289 ∧ descPolyHigh.eval 0 = -23319 := by
  sorry

/-! ### 第 520 行：奇对称性与直线 $s+t=\pi$

原文：「由奇对称性 $F_\rho(\pi-s,\pi-t)=-F_\rho(s,t)$，只需控制所有候选极值的绝对值。同第 5 节，直线 $s+t=\pi$ 的内部无极值。」 -/

/-- $\Lambda_\rho(\pi-x)=-\Lambda_\rho(x)$（级数逐项 $\sin(2n(\pi-x))=-\sin(2nx)$）。 -/
theorem lobachevskyRho_pi_sub (ρ x : ℝ) : lobachevskyRho ρ (π - x) = -lobachevskyRho ρ x := by
  sorry

/-- 第 520 行：$F_\rho(\pi-s,\pi-t)=-F_\rho(s,t)$。 -/
theorem fRho_pi_sub_pi_sub (ρ s t : ℝ) : fRho ρ (π - s) (π - t) = -fRho ρ s t := by
  sorry

/-- 第 520 行「只需控制所有候选极值的绝对值」：由奇对称性，$F_\rho$ 在 $[0,\pi]^2$ 上的上界也是 $\lvert F_\rho\rvert$ 的上界。 -/
theorem abs_fRho_le_of_le {ρ c : ℝ} (h : ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, fRho ρ s t ≤ c) :
    ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, |fRho ρ s t| ≤ c := by
  sorry

/-- 常规补全：$F_{3/4}$ 在 $\mathbb R^2$ 上连续（$\Lambda_{3/4}$ 的级数一致收敛）。 -/
theorem continuous_fRho_pair : Continuous (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) := by
  sorry

/-- 第 520 行「同第 5 节，直线 $s+t=\pi$ 的内部无极值」：内部点不是 $F_{3/4}$ 的二维局部极大点。 -/
theorem not_isLocalMax_fRho {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) (s, t) := by
  sorry

/-- 同上，也不是局部极小点（由奇对称性，直线 $s+t=\pi$ 映到自身，极大与极小互换）。 -/
theorem not_isLocalMin_fRho {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMin (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) (s, t) := by
  sorry

/-! ### 第 522 至 525 行：$\Lambda_\rho'$ 与驻点方程

原文：「记 $\delta=(1-\rho)^2=1/16$、$w=4\sin^2(s+t)$、$U=4\sin^2 s$、$b=2\sin t/\sqrt w$ 及 $V=4\sin^2 t=wb^2$。
由 $\Lambda_\rho'(x)=-\frac12\log(\delta+4\rho\sin^2 x)$，偏导为零给出 $U=(w^2-\delta)/\rho$，$Q:=\rho wb^2-w^2b+\delta=0$。」 -/

/-- 第 522 行：$\Lambda_\rho'(x)=-\frac12\log((1-\rho)^2+4\rho\sin^2x)$，$0\le\rho<1$。
原稿没有给推导；逐项求导后 $\sum_n\rho^n\cos(2nx)=\operatorname{Re}\frac{\rho e^{2ix}}{1-\rho e^{2ix}}$ 积分即得，
$1-2\rho\cos2x+\rho^2=(1-\rho)^2+4\rho\sin^2x$。 -/
theorem hasDerivAt_lobachevskyRho {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (lobachevskyRho ρ)
      (-(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) x := by
  sorry

/-- $F_\rho$ 对 $s$ 的偏导，前提 $0\le\rho<1$、$\sin(s+t)\ne0$。 -/
theorem hasDerivAt_fRho_fst {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => fRho ρ s' t)
      (-(3 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin s ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)|) s := by
  sorry

/-- $F_\rho$ 对 $t$ 的偏导，前提 $0\le\rho<1$、$\sin t\ne0$、$\sin(s+t)\ne0$。 -/
theorem hasDerivAt_fRho_snd {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : Real.sin t ≠ 0)
    (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => fRho ρ s t')
      (-2 * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin t ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)| + 2 * Real.log |2 * Real.sin t|) t := by
  sorry

/-- 第 522 行：$V=4\sin^2t=wb^2$，前提 $\sin(s+t)\ne0$（$w>0$）。 -/
theorem four_sin_sq_eq_wSt_mul_bSt_sq {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    4 * Real.sin t ^ 2 = wSt s t * bSt s t ^ 2 := by
  sorry

/-- 第 525 行：$s$ 的偏导为零给出 $U=(w^2-\delta)/\rho$。 -/
theorem stationary_U_eq {s t : ℝ} (h : IsInteriorStationaryF s t) :
    4 * Real.sin s ^ 2 = (wSt s t ^ 2 - 1 / 16) / (3 / 4) := by
  sorry

/-- 第 525 行：$t$ 的偏导为零给出 $Q=\rho wb^2-w^2b+\delta=0$（取正根要用 $b>0$，即 $\sin t>0$）。 -/
theorem stationary_quadQ {s t : ℝ} (h : IsInteriorStationaryF s t) :
    quadQ (wSt s t) (bSt s t) = 0 := by
  sorry

/-! ### 第 528 至 531 行：补角对称与 Heron 式

原文：「利用补角对称可设 $s+t\in(0,\pi)$，则 $s,t,\pi-s-t$ 为外接圆半径为 $1$、边长为 $\sqrt U,\sqrt V,\sqrt w$ 的欧氏三角形的内角。
将 Heron 面积公式与三边积除以 $4$ 相等化简，得 $P=0$。」 -/

/-- 第 528 行「利用补角对称」：$(s,t)$ 是驻点时 $(\pi-s,\pi-t)$ 也是；$s+t\in(\pi,2\pi)$ 的驻点由此对应到 $s+t\in(0,\pi)$。 -/
theorem isInteriorStationaryF_pi_sub {s t : ℝ} (h : IsInteriorStationaryF s t) :
    IsInteriorStationaryF (π - s) (π - t) := by
  sorry

/-- 第 528 行：$s,t>0$、$s+t<\pi$ 时，三角形的边 $2\sin s$、$2\sin t$、$2\sin(s+t)$ 的平方是 $U$、$V$、$w$
（外接圆半径为 $1$ 的正弦定理）。 -/
theorem triangle_sides {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π) :
    Real.sqrt (4 * Real.sin s ^ 2) = 2 * Real.sin s ∧ Real.sqrt (4 * Real.sin t ^ 2) = 2 * Real.sin t ∧
      Real.sqrt (wSt s t) = 2 * Real.sin (π - s - t) := by
  sorry

/-- 第 531 行：$P(U,V,w)=0$（Heron 面积公式与「面积 $=$ 三边积 $/4$」相等）。sympy 核得这个式子对一切实数 $s,t$
都成立；这里照原稿只在三角形情形陈述。 -/
theorem heronP_sin_eq_zero {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π) :
    heronP (4 * Real.sin s ^ 2) (4 * Real.sin t ^ 2) (wSt s t) = 0 := by
  sorry

/-! ### 第 534 至 541 行：降次与结式

原文：「代入 $U,V$ 后利用 $Q=0$ 降次消去 $b^2$，将 $P$ 化为一次式 $p_1b+p_0$，再计算结式因子
$\rho wp_0^2+w^2p_0p_1+\delta p_1^2$，约去 $w$ 的幂与非零常数并取本原整系数部，得八次多项式 $R(w)$。」 -/

/-- 第 534 行：代入 $U=(w^2-\delta)/\rho$、$V=wb^2$ 后，$P$ 对 $Q$ 作带余除法，余式为 $p_1b+p_0$
（商式由 sympy 求得，原稿没有写出）。 -/
theorem heronP_reduce (w b : ℝ) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * b ^ 2) w =
      -(36 * b ^ 2 * w + 48 * b * w ^ 2 + 112 * w ^ 3 - 96 * w ^ 2 - 75 * w + 3) / 27 * quadQ w b +
        (p1Fn w * b + p0Fn w) := by
  sorry

/-- 第 534 行「结式因子」：$p_1b+p_0=0$ 与 $Q=0$ 同时成立时 $\rho wp_0^2+w^2p_0p_1+\delta p_1^2=0$。 -/
theorem resultant_eq_zero {w b : ℝ} (hp : p1Fn w * b + p0Fn w = 0) (hq : quadQ w b = 0) :
    3 / 4 * w * p0Fn w ^ 2 + w ^ 2 * p0Fn w * p1Fn w + 1 / 16 * p1Fn w ^ 2 = 0 := by
  sorry

/-- 第 534 行「约去 $w$ 的幂与非零常数并取本原整系数部」：结式因子等于 $w^3R(w)/248832$（sympy 核过）。 -/
theorem resultant_eq_rFn (w : ℝ) :
    3 / 4 * w * p0Fn w ^ 2 + w ^ 2 * p0Fn w * p1Fn w + 1 / 16 * p1Fn w ^ 2 = w ^ 3 * rFn w / 248832 := by
  sorry

/-- 第 528 至 541 行合起来：$s+t\in(0,\pi)$ 的内部驻点满足 $R(w)=0$。 -/
theorem stationary_rFn_eq_zero {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π) :
    rFn (wSt s t) = 0 := by
  sorry

/-! ### 第 543 行：根的范围与 Descartes 符号法则

原文：「由 $Q$ 的判别式非负得 $w^3\ge 4\rho\delta=3/16$（故 $w>1/2$），由 $U\le 4$ 得 $w\le 7/4$，所有实根均落在
$[1/2,7/4]$。对 $[p,q]=[1/2,1]$ 与 $[1,7/4]$ 分别展开 $(1+x)^8 R((p+qx)/(1+x))$，降幂系数符号依次为 `- + + + + + + + +`
与 `+ + + - - - - - -`；两串均恰有一次变号且端点非零，由 Descartes 符号法则知两开区间内各恰有一根。」

「所有实根均落在 $[1/2,7/4]$」照字面不成立：$R$ 另有两个负实根（`rFn_has_neg_roots`）。下面照原意写成「满足驻点约束的 $w$
落在 $[1/2,7/4]$」（`stationary_wSt_mem`）。 -/

/-- 第 543 行：$Q=0$ 对实数 $b$ 有解时判别式非负，$w^4-4\rho\delta w\ge0$，于是 $w^3\ge4\rho\delta=3/16$（$w>0$）。 -/
theorem three_sixteenths_le_cube_of_quadQ {w b : ℝ} (hw : 0 < w) (hq : quadQ w b = 0) :
    3 / 16 ≤ w ^ 3 := by
  sorry

/-- 第 543 行「故 $w>1/2$」：$w^3\ge3/16>1/8$。 -/
theorem half_lt_of_three_sixteenths_le_cube {w : ℝ} (hw : 0 < w) (h : 3 / 16 ≤ w ^ 3) : 1 / 2 < w := by
  sorry

/-- 第 543 行「由 $U\le4$ 得 $w\le7/4$」：$(w^2-1/16)/(3/4)\le4$ 给出 $w^2\le49/16$。 -/
theorem le_seven_fourths_of_U_le {w : ℝ} (hw : 0 < w) (hU : (w ^ 2 - 1 / 16) / (3 / 4) ≤ 4) :
    w ≤ 7 / 4 := by
  sorry

/-- 第 543 行（照原意）：内部驻点的 $w$ 落在 $(1/2,7/4]$。 -/
theorem stationary_wSt_mem {s t : ℝ} (h : IsInteriorStationaryF s t) :
    wSt s t ∈ Ioc (1 / 2) (7 / 4) := by
  sorry

/-- 原稿疑点（第 543 行）：「所有实根均落在 $[1/2,7/4]$」照字面不成立，$R$ 在 $(-0.233,-0.232)$ 与 $(-0.188,-0.187)$
内各有一根（sympy：约 $-0.232268$、$-0.187486$）。两个负根不满足 $w>1/2$，不影响后文。 -/
theorem rFn_has_neg_roots :
    (∃ w ∈ Ioo (-233 / 1000 : ℝ) (-232 / 1000), rFn w = 0) ∧
      (∃ w ∈ Ioo (-188 / 1000 : ℝ) (-187 / 1000), rFn w = 0) := by
  sorry

/-- 第 543 行：$x>0$ 时 `descPolyLow` 的值是 $(1+x)^8R((1/2+x)/(1+x))$。 -/
theorem descPolyLow_eval {x : ℝ} (hx : 0 < x) :
    descPolyLow.eval x = (1 + x) ^ 8 * rFn ((1 / 2 + x) / (1 + x)) := by
  sorry

/-- 第 543 行：$x>0$ 时 `descPolyHigh` 的值是 $(1+x)^8R((1+\frac74x)/(1+x))$。 -/
theorem descPolyHigh_eval {x : ℝ} (hx : 0 < x) :
    descPolyHigh.eval x = (1 + x) ^ 8 * rFn ((1 + 7 / 4 * x) / (1 + x)) := by
  sorry

/-- 第 543 行：`- + + + + + + + +` 恰有一次变号。 -/
theorem signVariations_descPolyLow : descPolyLow.signVariations = 1 := by
  sorry

/-- 第 543 行：`+ + + - - - - - -` 恰有一次变号。 -/
theorem signVariations_descPolyHigh : descPolyHigh.signVariations = 1 := by
  sorry

/-- 第 543 行「端点非零」：$R(1/2)=8289$、$R(1)=-23319$、$R(7/4)=15586704$。 -/
theorem rFn_endpoints : rFn (1 / 2) = 8289 ∧ rFn 1 = -23319 ∧ rFn (7 / 4) = 15586704 := by
  sorry

/-- 第 543 行「两开区间内各恰有一根」（左区间）。Mathlib 的 Descartes 法则
（`Polynomial.roots_countP_pos_le_signVariations`）只给「至多一根」；「至少一根」由端点异号加介值定理补。 -/
theorem rFn_root_unique_low : ∃! w, w ∈ Ioo (1 / 2 : ℝ) 1 ∧ rFn w = 0 := by
  sorry

/-- 同上，右区间 $(1,7/4)$。 -/
theorem rFn_root_unique_high : ∃! w, w ∈ Ioo (1 : ℝ) (7 / 4) ∧ rFn w = 0 := by
  sorry

/-- 第 547 行表第一列「$w$ 的窄区间」的端点符号：$R(0.923)>0>R(0.924)$，$R(1.323)<0<R(1.324)$。 -/
theorem rFn_narrow_signs :
    0 < rFn (923 / 1000) ∧ rFn (924 / 1000) < 0 ∧ rFn (1323 / 1000) < 0 ∧ 0 < rFn (1324 / 1000) := by
  sorry

/-- 第 543、547 行合起来：$[1/2,7/4]$ 内 $R$ 的根只在两个窄区间里（$w=1$ 处 $R\ne0$）。 -/
theorem rFn_root_mem {w : ℝ} (hw : w ∈ Icc (1 / 2 : ℝ) (7 / 4)) (hr : rFn w = 0) :
    w ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) ∨ w ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  sorry

end LinearVolumeBound
