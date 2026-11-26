module

public import LinearVolumeBound.Section5Prop
public import LinearVolumeBound.Section67S7a

/-!
# 第 7 节（一）：$F_\rho$、内部驻点与八次多项式 $R(w)$（原稿第 512 至 543 行）

原稿第 515 行定义 $F_\rho(s,t)=3\Lambda_\rho(s)+4\Lambda_\rho(t)-6\Lambda(s+t)-2\Lambda(t)$，引理 7.1（第 518 行）断言
$\rho=3/4$ 时 $\lvert F_\rho\rvert<79/20$。本文件写引理证明的前半（第 520 至 543 行）：

1. 第 520 行：奇对称性 $F_\rho(\pi-s,\pi-t)=-F_\rho(s,t)$；直线 $s+t=\pi$ 的内部无极值。
2. 第 522 至 525 行：$\Lambda_\rho'$ 的闭式；偏导为零给出 $U=(w^2-\delta)/\rho$ 与 $Q=0$。
3. 第 528 至 531 行：外接圆半径为 $1$ 的三角形与 Heron 式 $P=0$。
4. 第 534 至 541 行：用 $Q=0$ 降次、结式，得八次多项式 $R(w)$。
5. 第 543 行：$w$ 的取值范围、Descartes 符号法则、两个开区间内各恰有一根。

表、Taylor 余项、四条边界与引理 7.1 本身在 `Section7Lemma.lean`。本文件的陈述均已证明。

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
  -- 前 18 项，$\sin(n\pi/3)$ 取精确值；$\Lambda(\pi/3)=\frac23\Lambda(\pi/6)$
  have hb := s7a_abs_lobachevskyRho_sub_partial_le (ρ := 3 / 4) (by norm_num) (by norm_num) 18 (π / 6)
  have hterm : ∀ n : ℕ, Real.sin (2 * ((n : ℝ) + 1) * (π / 6)) =
      [0, √3 / 2, √3 / 2, 0, -(√3 / 2), -(√3 / 2)].getD ((n + 1) % 6) 0 := by
    intro n
    rw [← s7a_sin_nat_mul_pi_div_three]
    congr 1
    push_cast
    ring
  simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num at hb
  have h3lo : (1.7320508 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3hi : √3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hA := lobachevsky_pi_div_six_sharp
  unfold fRho
  rw [show π / 6 + π / 6 = π / 3 by ring, lobachevsky_pi_div_three]
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  constructor <;> linarith

/-- 锚点：$F_{3/4}(\pi/4,\pi/4)=7\Lambda_{3/4}(\pi/4)-2\Lambda(\pi/4)\approx1.571030$（$\Lambda_{3/4}(\pi/4)\approx0.355285$）。 -/
theorem fRho_pi_div_four :
    1570 / 1000 < fRho (3 / 4) (π / 4) (π / 4) ∧ fRho (3 / 4) (π / 4) (π / 4) < 1572 / 1000 := by
  -- 前 18 项，$\sin(n\pi/2)$ 取精确值；$\Lambda(\pi/2)=0$
  have hb := s7a_abs_lobachevskyRho_sub_partial_le (ρ := 3 / 4) (by norm_num) (by norm_num) 18 (π / 4)
  have hterm : ∀ n : ℕ, Real.sin (2 * ((n : ℝ) + 1) * (π / 4)) =
      [0, 1, 0, -1].getD ((n + 1) % 4) 0 := by
    intro n
    rw [← s7a_sin_nat_mul_pi_div_two]
    congr 1
    push_cast
    ring
  simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num at hb
  have hA := lobachevsky_pi_div_four_sharp
  unfold fRho
  rw [show π / 4 + π / 4 = π / 2 by ring, lobachevsky_pi_div_two]
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  constructor <;> linarith

/-- 锚点：$F_{3/4}(0.83,1.728)\approx3.927438$。$s\ne t$，排除 $s$、$t$ 的系数对调。 -/
theorem fRho_083_1728 :
    392 / 100 < fRho (3 / 4) (83 / 100) (1728 / 1000) ∧ fRho (3 / 4) (83 / 100) (1728 / 1000) < 3935 / 1000 := by
  -- $\Lambda(2.558)=-\Lambda(\pi-2.558)$、$\Lambda(1.728)=-\Lambda(\pi-1.728)$，两值取第 5 节的求值
  have hA := s7a_lobachevskyRho_083
  have hB := s7a_lobachevskyRho_1728
  have hL1 := s5c_lobachevsky_pi_sub_1728
  have hL2 := s5c_lobachevsky_pi_sub_2558
  have e1 : lobachevsky (83 / 100 + 1728 / 1000) = -lobachevsky (π - 2558 / 1000) := by
    rw [show (83 / 100 : ℝ) + 1728 / 1000 = -(π - 2558 / 1000) + π by ring, lobachevsky_add_pi,
      lobachevsky_neg]
  have e2 : lobachevsky (1728 / 1000) = -lobachevsky (π - 1728 / 1000) := by
    have h := lobachevsky_add_pi (-(π - 1728 / 1000))
    rw [show -(π - 1728 / 1000) + π = 1728 / 1000 by ring, lobachevsky_neg] at h
    exact h
  unfold fRho
  rw [e1, e2]
  constructor <;> linarith

/-- 锚点：$w(\pi/4,\pi/12)=4\sin^2(\pi/3)=3$。 -/
theorem wSt_anchor : wSt (π / 4) (π / 12) = 3 := by
  unfold wSt
  rw [show π / 4 + π / 12 = π / 3 by ring, Real.sin_pi_div_three, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- 锚点：$b(\pi/4,\pi/12)=2\sin(\pi/12)/\sqrt3\approx0.298858$。 -/
theorem bSt_anchor : 2988 / 10000 < bSt (π / 4) (π / 12) ∧ bSt (π / 4) (π / 12) < 2989 / 10000 := by
  have hw := wSt_anchor
  unfold bSt
  rw [hw]
  -- $\sin(\pi/12)=\sin(\pi/3-\pi/4)=\frac{\sqrt2}{4}(\sqrt3-1)$
  have hsin : Real.sin (π / 12) = Real.sqrt 2 / 4 * (Real.sqrt 3 - 1) := by
    rw [show π / 12 = π / 3 - π / 4 by ring, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  rw [hsin]
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h3sq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2lo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2hi : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3hi : Real.sqrt 3 < 1.73206 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  -- $b=\sqrt2(\sqrt3-1)/(2\sqrt3)=\sqrt2(3-\sqrt3)/6$
  have hb : 2 * (Real.sqrt 2 / 4 * (Real.sqrt 3 - 1)) / Real.sqrt 3 = Real.sqrt 2 * (3 - Real.sqrt 3) / 6 := by
    field_simp
    nlinarith
  rw [hb]
  constructor <;> nlinarith

/-- 锚点：$Q(1,1)=3/4-1+1/16=-3/16$。 -/
theorem quadQ_one_one : quadQ 1 1 = -3 / 16 := by
  unfold quadQ
  norm_num

/-- 锚点：$Q(2,1/2)=-25/16$。$w=2$、$b=1/2$ 互异且都不为 $1$，排除 $w$、$b$ 的次数与系数写错。 -/
theorem quadQ_two_half : -1562502 / 1000000 < quadQ 2 (1 / 2) ∧ quadQ 2 (1 / 2) < -1562498 / 1000000 := by
  unfold quadQ
  norm_num

/-- 锚点：$P(1,1,1)=6-3-1=2$。 -/
theorem heronP_one_one_one : heronP 1 1 1 = 2 := by
  unfold heronP
  norm_num

/-- 锚点：$P(2,3,1/2)=3/4$。三个分量互不相等且都不为 $1$，排除 $U$、$V$、$w$ 的次数与配对项写错。 -/
theorem heronP_two_three_half :
    7499992 / 10000000 < heronP 2 3 (1 / 2) ∧ heronP 2 3 (1 / 2) < 7500008 / 10000000 := by
  unfold heronP
  norm_num

/-- 锚点：$p_1(1)=59/27$。 -/
theorem p1Fn_one : p1Fn 1 = 59 / 27 := by
  unfold p1Fn
  norm_num

/-- 锚点：$p_1(2)=-1448/27\approx-53.629630$。$w=2$ 时各次幂互异，排除指数写错。 -/
theorem p1Fn_two : -5362969 / 100000 < p1Fn 2 ∧ p1Fn 2 < -5362957 / 100000 := by
  unfold p1Fn
  norm_num

/-- 锚点：$p_0(1)=-83/432$。 -/
theorem p0Fn_one : p0Fn 1 = -83 / 432 := by
  unfold p0Fn
  norm_num

/-- 锚点：$p_0(2)=-2099/216\approx-9.717593$。$w=2$ 时各次幂互异，排除指数写错。 -/
theorem p0Fn_two : -9717603 / 1000000 < p0Fn 2 ∧ p0Fn 2 < -9717582 / 1000000 := by
  unfold p0Fn
  norm_num

/-- $R(w)$ 写成实数多项式表达式。 -/
theorem s7a_rFn_eq (w : ℝ) :
    rFn w = 1835008 * w ^ 8 - 4325376 * w ^ 7 + 2523136 * w ^ 6 - 614400 * w ^ 5 +
      1576192 * w ^ 4 - 981504 * w ^ 3 - 184992 * w ^ 2 + 127008 * w + 21609 := by
  simp [rFn, rPoly]

/-- 锚点：$R(1)=-23319$、$R(1/2)=8289$。 -/
theorem rFn_anchor : rFn 1 = -23319 ∧ rFn (1 / 2) = 8289 := by
  rw [s7a_rFn_eq, s7a_rFn_eq]
  norm_num

/-- 锚点：两个变换多项式在 $0$ 处的值分别是 $R(1/2)=8289$ 与 $R(1)=-23319$。 -/
theorem descPoly_eval_zero : descPolyLow.eval 0 = 8289 ∧ descPolyHigh.eval 0 = -23319 := by
  simp [descPolyLow, descPolyHigh]

/-! ### 第 520 行：奇对称性与直线 $s+t=\pi$

原文：「由奇对称性 $F_\rho(\pi-s,\pi-t)=-F_\rho(s,t)$，只需控制所有候选极值的绝对值。同第 5 节，直线 $s+t=\pi$ 的内部无极值。」 -/

/-- $\Lambda_\rho(\pi-x)=-\Lambda_\rho(x)$（级数逐项 $\sin(2n(\pi-x))=-\sin(2nx)$）。 -/
theorem lobachevskyRho_pi_sub (ρ x : ℝ) : lobachevskyRho ρ (π - x) = -lobachevskyRho ρ x := by
  unfold lobachevskyRho
  rw [← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun n => ?_
  have h : 2 * ((n : ℝ) + 1) * (π - x) = -(2 * ((n : ℝ) + 1) * x) + ((n + 1 : ℕ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  ring

/-- 第 520 行：$F_\rho(\pi-s,\pi-t)=-F_\rho(s,t)$。 -/
theorem fRho_pi_sub_pi_sub (ρ s t : ℝ) : fRho ρ (π - s) (π - t) = -fRho ρ s t := by
  unfold fRho
  have h1 : lobachevsky (π - s + (π - t)) = -lobachevsky (s + t) := by
    rw [show π - s + (π - t) = -(s + t) + π + π by ring, lobachevsky_add_pi, lobachevsky_add_pi,
      lobachevsky_neg]
  have h2 : lobachevsky (π - t) = -lobachevsky t := by
    rw [show π - t = -t + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  rw [lobachevskyRho_pi_sub, lobachevskyRho_pi_sub, h1, h2]
  ring

/-- 第 520 行「只需控制所有候选极值的绝对值」：由奇对称性，$F_\rho$ 在 $[0,\pi]^2$ 上的上界也是 $\lvert F_\rho\rvert$ 的上界。 -/
theorem abs_fRho_le_of_le {ρ c : ℝ} (h : ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, fRho ρ s t ≤ c) :
    ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, |fRho ρ s t| ≤ c := by
  intro s hs t ht
  have hs' : π - s ∈ Icc 0 π := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hneg := h (π - s) hs' (π - t) ht'
  rw [fRho_pi_sub_pi_sub] at hneg
  exact abs_le.2 ⟨by linarith, h s hs t ht⟩

/-- 常规补全：$0\le\rho<1$ 时 $\Lambda_\rho$ 连续（$M$ 判别法，通项被 $\rho^{n+1}$ 控制）。 -/
theorem s7a_continuous_lobachevskyRho {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Continuous (lobachevskyRho ρ) := by
  have hgeo : Summable (fun n : ℕ => ρ ^ (n + 1)) := by
    refine ((summable_geometric_of_lt_one h0 h1).mul_left ρ).congr fun n => ?_
    ring
  have hb : ∀ (n : ℕ) (y : ℝ),
      ‖ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1) ^ 2‖ ≤ ρ ^ (n + 1) := by
    intro n y
    have hp : 0 ≤ ρ ^ (n + 1) := pow_nonneg h0 _
    have hs : |Real.sin (2 * ((n : ℝ) + 1) * y)| ≤ 1 := Real.abs_sin_le_one _
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hp,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
    have hnum : ρ ^ (n + 1) * |Real.sin (2 * ((n : ℝ) + 1) * y)| ≤ ρ ^ (n + 1) := by nlinarith
    exact (div_le_self (mul_nonneg hp (abs_nonneg _)) hn).trans hnum
  have hc : Continuous (fun y => ∑' n : ℕ, ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1) ^ 2) :=
    continuous_tsum (fun n => by fun_prop) hgeo hb
  exact continuous_const.mul hc

/-- 常规补全：$F_{3/4}$ 在 $\mathbb R^2$ 上连续（$\Lambda_{3/4}$ 的级数一致收敛）。 -/
theorem continuous_fRho_pair : Continuous (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) := by
  have hR := s7a_continuous_lobachevskyRho (ρ := 3 / 4) (by norm_num) (by norm_num)
  unfold fRho
  have hL := continuous_lobachevsky
  fun_prop

/-- $\sum_{n\ge1}\rho^n\cos(2nx)/n=-\frac12\log((1-\rho)^2+4\rho\sin^2x)$，由复对数级数 $-\log(1-z)=\sum z^n/n$
取实部（$z=\rho e^{2ix}$）。 -/
theorem s7a_hasSum_cos_series {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ => ρ ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1))
      (-(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) := by
  set z : ℂ := (ρ : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) with hzdef
  have hz : ‖z‖ < 1 := by
    rw [hzdef, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0, mul_one]
    exact h1
  have H := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)
  convert H using 1
  · funext n
    have hpow : z ^ (n + 1) / ((n : ℂ) + 1) =
        ((ρ ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) *
          Complex.exp (((2 * ((n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I) := by
      rw [hzdef, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  · have hre : (1 - z).re = 1 - ρ * Real.cos (2 * x) := by
      rw [hzdef, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : (1 - z).im = -(ρ * Real.sin (2 * x)) := by
      rw [hzdef, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      ring
    have hn2 : ‖1 - z‖ ^ 2 = (1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul, Real.sin_two_mul]
      have := Real.sin_sq_add_cos_sq x
      linear_combination 4 * ρ * (Real.cos x ^ 2 * ρ - 1) * this
    rw [Complex.neg_re, Complex.log_re, ← hn2, Real.log_pow]
    push_cast
    ring

/-- $\Lambda_\rho'(x)=-\frac12\log((1-\rho)^2+4\rho\sin^2x)$，$0\le\rho<1$（`hasDerivAt_lobachevskyRho` 的证明）。 -/
theorem s7a_hasDerivAt_lobachevskyRho {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (lobachevskyRho ρ)
      (-(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) x := by
  -- 逐项求导：第 $n$ 项的导数是 $2\rho^{n+1}\cos(2(n+1)y)/(n+1)$，被 $2\rho^{n+1}$ 控制
  have hgeo : Summable (fun n : ℕ => 2 * ρ ^ (n + 1)) := by
    refine ((summable_geometric_of_lt_one h0 h1).mul_left (2 * ρ)).congr fun n => ?_
    ring
  have hd : ∀ (n : ℕ) (y : ℝ), HasDerivAt
      (fun y => ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1) ^ 2)
      (2 * (ρ ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1))) y := by
    intro n y
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h := (((hasDerivAt_id y).const_mul (2 * ((n : ℝ) + 1))).sin.const_mul (ρ ^ (n + 1))).div_const
      (((n : ℝ) + 1) ^ 2)
    convert h using 1
    · simp only [id]
    · simp only [id, mul_one]
      field_simp
  have hb : ∀ (n : ℕ) (y : ℝ),
      ‖2 * (ρ ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1))‖ ≤ 2 * ρ ^ (n + 1) := by
    intro n y
    have hp : 0 ≤ ρ ^ (n + 1) := pow_nonneg h0 _
    have hc : |Real.cos (2 * ((n : ℝ) + 1) * y)| ≤ 1 := Real.abs_cos_le_one _
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg hp,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
    have h1' : ρ ^ (n + 1) * |Real.cos (2 * ((n : ℝ) + 1) * y)| ≤ ρ ^ (n + 1) := by
      nlinarith
    have h2' : ρ ^ (n + 1) * |Real.cos (2 * ((n : ℝ) + 1) * y)| / ((n : ℝ) + 1) ≤ ρ ^ (n + 1) :=
      (div_le_self (by positivity) hn).trans h1'
    linarith
  have h00 : Summable
      (fun n : ℕ => ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * 0) / ((n : ℝ) + 1) ^ 2) := by
    simp only [mul_zero, Real.sin_zero, zero_div]
    exact summable_zero
  have hT := hasDerivAt_tsum hgeo hd hb h00 x
  have hval : ∑' n : ℕ, 2 * (ρ ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) =
      2 * (-(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) := by
    rw [tsum_mul_left, (s7a_hasSum_cos_series h0 h1).tsum_eq]
  rw [hval] at hT
  exact (hT.const_mul (1 / 2)).congr_deriv (by ring)

/-- $F_\rho$ 对 $s$ 的偏导（`hasDerivAt_fRho_fst` 的证明）。 -/
theorem s7a_hasDerivAt_fRho_fst {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => fRho ρ s' t)
      (-(3 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin s ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)|) s := by
  have hR := s7a_hasDerivAt_lobachevskyRho (x := s) h0 h1
  have hL := (hasDerivAt_lobachevsky hst).comp s ((hasDerivAt_id s).add_const t)
  unfold fRho
  have h := ((hR.const_mul 3).add_const (4 * lobachevskyRho ρ t)).sub (hL.const_mul 6)
  exact (h.sub_const (2 * lobachevsky t)).congr_deriv (by ring)

/-- 第 520 行「同第 5 节，直线 $s+t=\pi$ 的内部无极值」：内部点不是 $F_{3/4}$ 的二维局部极大点。 -/
theorem not_isLocalMax_fRho {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) (s, t) := by
  -- 同第 5 节（`not_isLocalMax_GFn`）：固定 $t$，$s$ 左侧附近 $\partial_sF<0$，故 $s$ 不是 $s\mapsto F(s,t)$ 的局部极大
  intro hmax
  have hg : ContinuousAt (fun s' : ℝ => (s', t)) s :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hloc : IsLocalMax (fun s' => fRho (3 / 4) s' t) s :=
    hmax.comp_continuous (g := fun s' : ℝ => (s', t)) (b := s) hg
  have hδ : 0 < min s (1 / 4) := lt_min hs (by norm_num)
  have hcont : Continuous (fun s' => fRho (3 / 4) s' t) := by
    have hc := continuous_fRho_pair.comp (continuous_id.prodMk (continuous_const (y := t)))
    exact hc
  -- $x\in(s-\delta,s)$ 时 $x+t\in(\pi-\delta,\pi)$，$0<\sin(x+t)<\delta\le1/4$
  have hsin : ∀ x ∈ Ioo (s - min s (1 / 4)) s, 0 < Real.sin (x + t) ∧ Real.sin (x + t) < 1 / 4 := by
    intro x hx
    have hmin1 := min_le_left s (1 / 4 : ℝ)
    have hmin2 := min_le_right s (1 / 4 : ℝ)
    have hu1 : π - min s (1 / 4) < x + t := by linarith [hx.1]
    have hu2 : x + t < π := by linarith [hx.2]
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_gt_three]) hu2, ?_⟩
    have hle := Real.sin_le (show 0 ≤ π - (x + t) by linarith)
    rw [Real.sin_pi_sub] at hle
    linarith
  refine s5b_not_isLocalMax_of_deriv_neg_left (δ := min s (1 / 4)) (f' := fun x =>
    -(3 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) +
      6 * Real.log |2 * Real.sin (x + t)|) hδ hcont.continuousOn ?_ ?_ hloc
  · intro x hx
    exact s7a_hasDerivAt_fRho_fst (by norm_num) (by norm_num) (hsin x hx).1.ne'
  · intro x hx
    obtain ⟨h1, h2⟩ := hsin x hx
    -- $\log(\delta+3\sin^2x)\ge\log(1/16)=4\log(1/2)$，$\log\lvert2\sin(x+t)\rvert<\log(1/2)$
    have hA : Real.log ((1 / 2 : ℝ) ^ 4) ≤ Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) :=
      Real.log_le_log (by norm_num) (by nlinarith [sq_nonneg (Real.sin x)])
    rw [Real.log_pow] at hA
    have hB : Real.log |2 * Real.sin (x + t)| < Real.log (1 / 2) := by
      rw [abs_of_pos (by linarith)]
      exact Real.log_lt_log (by linarith) (by linarith)
    show -(3 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) +
      6 * Real.log |2 * Real.sin (x + t)| < 0
    push_cast at hA
    linarith

/-- 同上，也不是局部极小点（由奇对称性，直线 $s+t=\pi$ 映到自身，极大与极小互换）。 -/
theorem not_isLocalMin_fRho {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMin (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) (s, t) := by
  -- 奇对称：$F\circ\varphi=-F$，$\varphi(p)=(\pi-p_1,\pi-p_2)$；$(s,t)$ 是极小则 $\varphi(s,t)$ 是极大
  intro hmin
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (π - p.1, π - p.2) with hφ
  have hφc : Continuous φ := by fun_prop
  have hneg : IsLocalMax (fun p : ℝ × ℝ => -fRho (3 / 4) p.1 p.2) (φ (π - s, π - t)) := by
    have hpt : φ (π - s, π - t) = (s, t) := by simp [hφ]
    rw [hpt]
    exact hmin.neg
  have hmax := hneg.comp_continuous hφc.continuousAt
  have hfun : ((fun p : ℝ × ℝ => -fRho (3 / 4) p.1 p.2) ∘ φ) = (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) := by
    funext p
    simp only [Function.comp_apply, hφ, fRho_pi_sub_pi_sub, neg_neg]
  rw [hfun] at hmax
  exact not_isLocalMax_fRho (by linarith) (by linarith) (by linarith) hmax

/-! ### 第 522 至 525 行：$\Lambda_\rho'$ 与驻点方程

原文：「记 $\delta=(1-\rho)^2=1/16$、$w=4\sin^2(s+t)$、$U=4\sin^2 s$、$b=2\sin t/\sqrt w$ 及 $V=4\sin^2 t=wb^2$。
由 $\Lambda_\rho'(x)=-\frac12\log(\delta+4\rho\sin^2 x)$，偏导为零给出 $U=(w^2-\delta)/\rho$，$Q:=\rho wb^2-w^2b+\delta=0$。」 -/

/-- 第 522 行：$\Lambda_\rho'(x)=-\frac12\log((1-\rho)^2+4\rho\sin^2x)$，$0\le\rho<1$。
原稿第 522 行只给公式。证明逐项求导，所得级数的和由复对数级数取实部得到（`s7a_hasSum_cos_series`），
$1-2\rho\cos2x+\rho^2=(1-\rho)^2+4\rho\sin^2x$。 -/
theorem hasDerivAt_lobachevskyRho {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (lobachevskyRho ρ)
      (-(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) x := by
  exact s7a_hasDerivAt_lobachevskyRho h0 h1

/-- $F_\rho$ 对 $s$ 的偏导，前提 $0\le\rho<1$、$\sin(s+t)\ne0$。 -/
theorem hasDerivAt_fRho_fst {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => fRho ρ s' t)
      (-(3 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin s ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)|) s := by
  exact s7a_hasDerivAt_fRho_fst h0 h1 hst

/-- $F_\rho$ 对 $t$ 的偏导，前提 $0\le\rho<1$、$\sin t\ne0$、$\sin(s+t)\ne0$。 -/
theorem hasDerivAt_fRho_snd {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : Real.sin t ≠ 0)
    (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => fRho ρ s t')
      (-2 * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin t ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)| + 2 * Real.log |2 * Real.sin t|) t := by
  have hR := hasDerivAt_lobachevskyRho (x := t) h0 h1
  have hL := (hasDerivAt_lobachevsky hst).comp t ((hasDerivAt_id t).const_add s)
  have hL2 := hasDerivAt_lobachevsky ht
  unfold fRho
  have h := (((hR.const_mul 4).const_add (3 * lobachevskyRho ρ s)).sub (hL.const_mul 6)).sub
    (hL2.const_mul 2)
  exact h.congr_deriv (by ring)

/-- 第 522 行：$V=4\sin^2t=wb^2$，前提 $\sin(s+t)\ne0$（$w>0$）。 -/
theorem four_sin_sq_eq_wSt_mul_bSt_sq {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    4 * Real.sin t ^ 2 = wSt s t * bSt s t ^ 2 := by
  have hw : 0 < wSt s t := by
    unfold wSt
    positivity
  unfold bSt
  rw [div_pow, Real.sq_sqrt hw.le]
  field_simp
  ring

/-- 内部驻点处 $\sin(s+t)\ne0$：$s+t\in(0,2\pi)$ 且 $s+t\ne\pi$。 -/
theorem s7a_sin_add_ne_zero {s t : ℝ} (h : IsInteriorStationaryF s t) : Real.sin (s + t) ≠ 0 := by
  obtain ⟨hs, ht, hne, -, -⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1, ht.1]) hlt).ne'
  · have hneg : 0 < Real.sin (s + t - π) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.2, ht.2])
    rw [Real.sin_sub_pi] at hneg
    linarith

/-- 第 525 行：$s$ 的偏导为零给出 $U=(w^2-\delta)/\rho$。 -/
theorem stationary_U_eq {s t : ℝ} (h : IsInteriorStationaryF s t) :
    4 * Real.sin s ^ 2 = (wSt s t ^ 2 - 1 / 16) / (3 / 4) := by
  have hsin := s7a_sin_add_ne_zero h
  obtain ⟨-, -, -, h1, -⟩ := h
  have hA : 0 < (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2 := by positivity
  have hB : 0 < |2 * Real.sin (s + t)| := abs_pos.2 (mul_ne_zero two_ne_zero hsin)
  -- 偏导为零即 $\log(\delta+\rho U)=4\log\lvert2\sin(s+t)\rvert=\log w^2$
  have hlog : Real.log ((1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2) =
      Real.log (|2 * Real.sin (s + t)| ^ 4) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have heq := Real.log_injOn_pos (Set.mem_Ioi.2 hA) (Set.mem_Ioi.2 (by positivity)) hlog
  have h4 : |2 * Real.sin (s + t)| ^ 4 = wSt s t ^ 2 := by
    unfold wSt
    rw [show |2 * Real.sin (s + t)| ^ 4 = (|2 * Real.sin (s + t)| ^ 2) ^ 2 by ring, sq_abs]
    ring
  rw [h4] at heq
  rw [eq_div_iff (by norm_num)]
  linarith

/-- 第 525 行：$t$ 的偏导为零给出 $Q=\rho wb^2-w^2b+\delta=0$（取正根要用 $b>0$，即 $\sin t>0$）。 -/
theorem stationary_quadQ {s t : ℝ} (h : IsInteriorStationaryF s t) :
    quadQ (wSt s t) (bSt s t) = 0 := by
  have hsin := s7a_sin_add_ne_zero h
  obtain ⟨-, ht, -, -, h2⟩ := h
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hw : 0 < wSt s t := by
    unfold wSt
    positivity
  have hb : 0 < bSt s t := by
    unfold bSt
    exact div_pos (by positivity) (Real.sqrt_pos.2 hw)
  have hA : 0 < (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2 := by positivity
  have hB : 0 < |2 * Real.sin (s + t)| := abs_pos.2 (mul_ne_zero two_ne_zero hsin)
  have hC : 0 < |2 * Real.sin t| := abs_pos.2 (mul_ne_zero two_ne_zero hst.ne')
  -- 偏导为零即 $\log(\delta+\rho V)^2=\log(\lvert2\sin(s+t)\rvert^6\lvert2\sin t\rvert^2)=\log(w^3V)$
  have hlog : Real.log (((1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) ^ 2) =
      Real.log (|2 * Real.sin (s + t)| ^ 6 * |2 * Real.sin t| ^ 2) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have heq := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) hlog
  have hV := four_sin_sq_eq_wSt_mul_bSt_sq hsin
  have h6 : |2 * Real.sin (s + t)| ^ 6 * |2 * Real.sin t| ^ 2 = (wSt s t ^ 2 * bSt s t) ^ 2 := by
    rw [show |2 * Real.sin (s + t)| ^ 6 * |2 * Real.sin t| ^ 2 =
        (|2 * Real.sin (s + t)| ^ 2) ^ 3 * |2 * Real.sin t| ^ 2 by ring, sq_abs, sq_abs]
    have hw' : (2 * Real.sin (s + t)) ^ 2 = wSt s t := by
      unfold wSt
      ring
    rw [hw', show (2 * Real.sin t) ^ 2 = 4 * Real.sin t ^ 2 by ring, hV]
    ring
  rw [h6] at heq
  -- 取正根：$\delta+\rho V>0$、$w^2b>0$
  have hroot : (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2 = wSt s t ^ 2 * bSt s t :=
    (pow_left_inj₀ hA.le (by positivity) two_ne_zero).1 heq
  unfold quadQ
  have h3 : 4 * (3 / 4 : ℝ) * Real.sin t ^ 2 = 3 / 4 * (wSt s t * bSt s t ^ 2) := by
    rw [← hV]
    ring
  rw [h3] at hroot
  linarith

/-! ### 第 528 至 531 行：补角对称与 Heron 式

原文：「利用补角对称可设 $s+t\in(0,\pi)$，则 $s,t,\pi-s-t$ 为外接圆半径为 $1$、边长为 $\sqrt U,\sqrt V,\sqrt w$ 的欧氏三角形的内角。
将 Heron 面积公式与三边积除以 $4$ 相等化简，得 $P=0$。」 -/

/-- 第 528 行「利用补角对称」：$(s,t)$ 是驻点时 $(\pi-s,\pi-t)$ 也是；$s+t\in(\pi,2\pi)$ 的驻点由此对应到 $s+t\in(0,\pi)$。 -/
theorem isInteriorStationaryF_pi_sub {s t : ℝ} (h : IsInteriorStationaryF s t) :
    IsInteriorStationaryF (π - s) (π - t) := by
  obtain ⟨hs, ht, hne, h1, h2⟩ := h
  have e1 : Real.sin (π - s) = Real.sin s := Real.sin_pi_sub s
  have e2 : Real.sin (π - t) = Real.sin t := Real.sin_pi_sub t
  have e3 : |2 * Real.sin (π - s + (π - t))| = |2 * Real.sin (s + t)| := by
    rw [show π - s + (π - t) = -(s + t) + (1 : ℕ) * (2 * π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, mul_neg, abs_neg]
  refine ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun hc => hne (by linarith), ?_, ?_⟩
  · rw [e1, e3]
    exact h1
  · rw [e2, e3]
    exact h2

/-- 第 528 行：$s,t>0$、$s+t<\pi$ 时，三角形的边 $2\sin s$、$2\sin t$、$2\sin(s+t)$ 的平方是 $U$、$V$、$w$
（外接圆半径为 $1$ 的正弦定理）。 -/
theorem triangle_sides {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π) :
    Real.sqrt (4 * Real.sin s ^ 2) = 2 * Real.sin s ∧ Real.sqrt (4 * Real.sin t ^ 2) = 2 * Real.sin t ∧
      Real.sqrt (wSt s t) = 2 * Real.sin (π - s - t) := by
  have h1 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith)
  have h2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have h3 : 0 < Real.sin (π - s - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e3 : Real.sin (π - s - t) = Real.sin (s + t) := by
    rw [show π - s - t = π - (s + t) by ring, Real.sin_pi_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 * Real.sin s ^ 2 = (2 * Real.sin s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · rw [show 4 * Real.sin t ^ 2 = (2 * Real.sin t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · unfold wSt
    rw [← e3, show 4 * Real.sin (π - s - t) ^ 2 = (2 * Real.sin (π - s - t)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]

/-- Heron 公式推导所用的余弦定理（常规补全，三角形形式）：边 $2\sin s$、$2\sin t$ 的夹角为 $\pi-s-t$，对边为 $2\sin(\pi-s-t)$，
故 $w=U+V-2\sqrt U\sqrt V\cos(\pi-s-t)$。由和角公式与 $\sin^2+\cos^2=1$ 化为三角恒等式。 -/
theorem s7a_triangle_law_cos {s t U V w : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π)
    (hU : U = 4 * Real.sin s ^ 2) (hV : V = 4 * Real.sin t ^ 2) (hw : w = wSt s t) :
    w = U + V - 2 * Real.sqrt U * Real.sqrt V * Real.cos (π - s - t) := by
  obtain ⟨hsU, hsV, -⟩ := triangle_sides hs ht hst
  rw [← hU] at hsU
  rw [← hV] at hsV
  rw [hw, hsU, hsV, hU, hV]
  unfold wSt
  rw [show π - s - t = π - (s + t) by ring, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  linear_combination 4 * Real.sin s ^ 2 * Real.sin_sq_add_cos_sq t +
    4 * Real.sin t ^ 2 * Real.sin_sq_add_cos_sq s

/-- 第 528 行的 Heron 面积公式：内角 $s,t,\pi-s-t$、边 $\sqrt U,\sqrt V,\sqrt w$ 的三角形，面积
$S=\tfrac12\sqrt U\sqrt V\sin(\pi-s-t)$ 满足 $16S^2=2UV+2Uw+2Vw-U^2-V^2-w^2$。
原文（第 528 行）：「将 Heron 面积公式与三边积除以 $4$ 相等化简，得 $P=0$。」 -/
theorem heron_area_sq {s t U V w S : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π)
    (hU : U = 4 * Real.sin s ^ 2) (hV : V = 4 * Real.sin t ^ 2) (hw : w = wSt s t)
    (hS : S = 1 / 2 * Real.sqrt U * Real.sqrt V * Real.sin (π - s - t)) :
    16 * S ^ 2 = 2 * U * V + 2 * U * w + 2 * V * w - U ^ 2 - V ^ 2 - w ^ 2 := by
  have hcos := s7a_triangle_law_cos hs ht hst hU hV hw
  have hU2 : Real.sqrt U ^ 2 = U := Real.sq_sqrt (by rw [hU]; positivity)
  have hV2 : Real.sqrt V ^ 2 = V := Real.sq_sqrt (by rw [hV]; positivity)
  have hpy := Real.sin_sq_add_cos_sq (π - s - t)
  rw [hS, hcos]
  linear_combination (4 * Real.sqrt U ^ 2 * Real.sqrt V ^ 2) * hpy +
    (4 * Real.sqrt V ^ 2) * hU2 + (4 * U) * hV2

/-- 第 528 行「面积 $=$ 三边积 $/4$」：$S=\frac12\sqrt U\sqrt V\sin(\pi-s-t)=\sqrt U\sqrt V\sqrt w/4$。
外接圆半径为 $1$ 时边长为对角正弦的二倍，由正弦定理（`triangle_sides`）推出。
原文（第 528 行）：「将 Heron 面积公式与三边积除以 $4$ 相等化简，得 $P=0$。」 -/
theorem area_eq_prod_div_four {s t U V w S : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π)
    (hU : U = 4 * Real.sin s ^ 2) (hV : V = 4 * Real.sin t ^ 2) (hw : w = wSt s t)
    (hS : S = 1 / 2 * Real.sqrt U * Real.sqrt V * Real.sin (π - s - t)) :
    S = Real.sqrt U * Real.sqrt V * Real.sqrt w / 4 := by
  obtain ⟨hsU, hsV, hsw⟩ := triangle_sides hs ht hst
  rw [← hU] at hsU
  rw [← hV] at hsV
  rw [← hw] at hsw
  rw [hS, hsU, hsV, hsw]
  ring

/-- 代数步：$S=abc/4$ 且 $16S^2$ 等于 Heron 式时，$P(U,V,w)=0$（$a^2=U$、$b^2=V$、$c^2=w$）。 -/
theorem s7a_heronP_of_area {U V w S a b c : ℝ}
    (h1 : 16 * S ^ 2 = 2 * U * V + 2 * U * w + 2 * V * w - U ^ 2 - V ^ 2 - w ^ 2)
    (h2 : S = a * b * c / 4) (hU : a ^ 2 = U) (hV : b ^ 2 = V) (hw : c ^ 2 = w) :
    heronP U V w = 0 := by
  subst hU hV hw h2
  unfold heronP
  linear_combination (-1 : ℝ) * h1

/-- 第 531 行：$P(U,V,w)=0$（Heron 面积公式与「面积 $=$ 三边积 $/4$」相等）。sympy 核得这个式子对一切实数 $s,t$
都成立；这里照原稿只在三角形情形陈述。 -/
theorem heronP_sin_eq_zero {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π) :
    heronP (4 * Real.sin s ^ 2) (4 * Real.sin t ^ 2) (wSt s t) = 0 := by
  -- 同一三角形的面积 $S$ 两次表出：Heron 式给 $16S^2$，「面积 $=$ 三边积 $/4$」给 $S=\sqrt U\sqrt V\sqrt w/4$
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 / 2 * Real.sqrt (4 * Real.sin s ^ 2) * Real.sqrt (4 * Real.sin t ^ 2) *
      Real.sin (π - s - t) := ⟨_, rfl⟩
  have hA := heron_area_sq hs ht hst rfl rfl rfl hS
  have hB := area_eq_prod_div_four hs ht hst rfl rfl rfl hS
  exact s7a_heronP_of_area hA hB (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
    (Real.sq_sqrt (by unfold wSt; positivity))

/-! ### 第 534 至 541 行：降次与结式

原文：「代入 $U,V$ 后利用 $Q=0$ 降次消去 $b^2$，将 $P$ 化为一次式 $p_1b+p_0$，再计算结式因子
$\rho wp_0^2+w^2p_0p_1+\delta p_1^2$，约去 $w$ 的幂与非零常数并取本原整系数部，得八次多项式 $R(w)$。」 -/

/-- 第 534 行：代入 $U=(w^2-\delta)/\rho$、$V=wb^2$ 后，$P$ 对 $Q$ 作带余除法，余式为 $p_1b+p_0$
（商式由 sympy 求得，原稿没有写出）。 -/
theorem heronP_reduce (w b : ℝ) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * b ^ 2) w =
      -(36 * b ^ 2 * w + 48 * b * w ^ 2 + 112 * w ^ 3 - 96 * w ^ 2 - 75 * w + 3) / 27 * quadQ w b +
        (p1Fn w * b + p0Fn w) := by
  unfold heronP quadQ p1Fn p0Fn
  ring

/-- 第 534 行「结式因子」：$p_1b+p_0=0$ 与 $Q=0$ 同时成立时 $\rho wp_0^2+w^2p_0p_1+\delta p_1^2=0$。 -/
theorem resultant_eq_zero {w b : ℝ} (hp : p1Fn w * b + p0Fn w = 0) (hq : quadQ w b = 0) :
    3 / 4 * w * p0Fn w ^ 2 + w ^ 2 * p0Fn w * p1Fn w + 1 / 16 * p1Fn w ^ 2 = 0 := by
  unfold quadQ at hq
  have h0 : p0Fn w = -(p1Fn w * b) := by linarith
  rw [h0]
  linear_combination p1Fn w ^ 2 * hq

/-- 第 534 行「约去 $w$ 的幂与非零常数并取本原整系数部」：结式因子等于 $w^3R(w)/248832$（sympy 核过）。 -/
theorem resultant_eq_rFn (w : ℝ) :
    3 / 4 * w * p0Fn w ^ 2 + w ^ 2 * p0Fn w * p1Fn w + 1 / 16 * p1Fn w ^ 2 = w ^ 3 * rFn w / 248832 := by
  rw [s7a_rFn_eq]
  unfold p0Fn p1Fn
  ring

/-- 第 528 至 541 行合起来：$s+t\in(0,\pi)$ 的内部驻点满足 $R(w)=0$。 -/
theorem stationary_rFn_eq_zero {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π) :
    rFn (wSt s t) = 0 := by
  have hsin := s7a_sin_add_ne_zero h
  have hU := stationary_U_eq h
  have hQ := stationary_quadQ h
  have hV := four_sin_sq_eq_wSt_mul_bSt_sq hsin
  obtain ⟨hs, ht, -, -, -⟩ := h
  have hP := heronP_sin_eq_zero hs.1 ht.1 hlt
  rw [hU, hV, heronP_reduce, hQ, mul_zero, zero_add] at hP
  have hres := resultant_eq_zero hP hQ
  rw [resultant_eq_rFn] at hres
  have hw : 0 < wSt s t := by
    unfold wSt
    positivity
  have hw3 : wSt s t ^ 3 ≠ 0 := by positivity
  have hmul : wSt s t ^ 3 * rFn (wSt s t) = 0 := by linarith
  rcases mul_eq_zero.1 hmul with h0 | h0
  · exact absurd h0 hw3
  · exact h0

/-! ### 第 543 行：根的范围与 Descartes 符号法则

原文：「由 $Q$ 的判别式非负得 $w^3\ge 4\rho\delta=3/16$（故 $w>1/2$），由 $U\le 4$ 得 $w\le 7/4$，所有实根均落在
$[1/2,7/4]$。对 $[p,q]=[1/2,1]$ 与 $[1,7/4]$ 分别展开 $(1+x)^8 R((p+qx)/(1+x))$，降幂系数符号依次为 `- + + + + + + + +`
与 `+ + + - - - - - -`；两串均恰有一次变号且端点非零，由 Descartes 符号法则知两开区间内各恰有一根。」

「所有实根均落在 $[1/2,7/4]$」照字面不成立：$R$ 另有两个负实根（`rFn_has_neg_roots`）。下面照原意写成「满足驻点约束的 $w$
落在 $[1/2,7/4]$」（`stationary_wSt_mem`）。 -/

/-- 第 543 行：$Q=0$ 对实数 $b$ 有解时判别式非负，$w^4-4\rho\delta w\ge0$，于是 $w^3\ge4\rho\delta=3/16$（$w>0$）。 -/
theorem three_sixteenths_le_cube_of_quadQ {w b : ℝ} (hw : 0 < w) (hq : quadQ w b = 0) :
    3 / 16 ≤ w ^ 3 := by
  unfold quadQ at hq
  -- 配方：$w(w^3-3/16)=(\frac32wb-w^2)^2-3wQ$
  have hsq : 0 ≤ (3 / 2 * w * b - w ^ 2) ^ 2 := sq_nonneg _
  have hid : w * (w ^ 3 - 3 / 16) =
      (3 / 2 * w * b - w ^ 2) ^ 2 - 3 * w * (3 / 4 * w * b ^ 2 - w ^ 2 * b + 1 / 16) := by ring
  nlinarith

/-- 第 543 行「故 $w>1/2$」：$w^3\ge3/16>1/8$。 -/
theorem half_lt_of_three_sixteenths_le_cube {w : ℝ} (hw : 0 < w) (h : 3 / 16 ≤ w ^ 3) : 1 / 2 < w := by
  by_contra hc
  have hle : w ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hw.le (not_lt.1 hc) 3
  norm_num at hle
  linarith

/-- 第 543 行「由 $U\le4$ 得 $w\le7/4$」：$(w^2-1/16)/(3/4)\le4$ 给出 $w^2\le49/16$。 -/
theorem le_seven_fourths_of_U_le {w : ℝ} (hw : 0 < w) (hU : (w ^ 2 - 1 / 16) / (3 / 4) ≤ 4) :
    w ≤ 7 / 4 := by
  have hsq : w ^ 2 ≤ 49 / 16 := by linarith
  nlinarith

/-- 第 543 行（照原意）：内部驻点的 $w$ 落在 $(1/2,7/4]$。 -/
theorem stationary_wSt_mem {s t : ℝ} (h : IsInteriorStationaryF s t) :
    wSt s t ∈ Ioc (1 / 2) (7 / 4) := by
  have hsin := s7a_sin_add_ne_zero h
  have hU := stationary_U_eq h
  have hQ := stationary_quadQ h
  have hw : 0 < wSt s t := by
    unfold wSt
    positivity
  refine ⟨half_lt_of_three_sixteenths_le_cube hw (three_sixteenths_le_cube_of_quadQ hw hQ),
    le_seven_fourths_of_U_le hw ?_⟩
  -- $U=4\sin^2s\le4$
  rw [← hU]
  nlinarith [Real.sin_sq_le_one s]

theorem s7a_continuous_rFn : Continuous rFn := rPoly.continuous

/-- 原稿疑点（第 543 行）：「所有实根均落在 $[1/2,7/4]$」照字面不成立，$R$ 在 $(-0.233,-0.232)$ 与 $(-0.188,-0.187)$
内各有一根（sympy：约 $-0.232268$、$-0.187486$）。两个负根不满足 $w>1/2$，不影响后文。 -/
theorem rFn_has_neg_roots :
    (∃ w ∈ Ioo (-233 / 1000 : ℝ) (-232 / 1000), rFn w = 0) ∧
      (∃ w ∈ Ioo (-188 / 1000 : ℝ) (-187 / 1000), rFn w = 0) := by
  have hR : ∀ w : ℝ, rFn w = 1835008 * w ^ 8 - 4325376 * w ^ 7 + 2523136 * w ^ 6 - 614400 * w ^ 5 +
      1576192 * w ^ 4 - 981504 * w ^ 3 - 184992 * w ^ 2 + 127008 * w + 21609 := s7a_rFn_eq
  constructor
  · obtain ⟨w, hw, hr⟩ : (0 : ℝ) ∈ rFn '' Ioo (-233 / 1000) (-232 / 1000) := by
      refine intermediate_value_Ioo' (by norm_num) s7a_continuous_rFn.continuousOn ?_
      rw [hR, hR]
      norm_num
    exact ⟨w, hw, hr⟩
  · obtain ⟨w, hw, hr⟩ : (0 : ℝ) ∈ rFn '' Ioo (-188 / 1000) (-187 / 1000) := by
      refine intermediate_value_Ioo (by norm_num) s7a_continuous_rFn.continuousOn ?_
      rw [hR, hR]
      norm_num
    exact ⟨w, hw, hr⟩

/-- 第 543 行：$x>0$ 时 `descPolyLow` 的值是 $(1+x)^8R((1/2+x)/(1+x))$。 -/
theorem descPolyLow_eval {x : ℝ} (hx : 0 < x) :
    descPolyLow.eval x = (1 + x) ^ 8 * rFn ((1 / 2 + x) / (1 + x)) := by
  rw [s7a_rFn_eq]
  have h : (1 + x) ≠ 0 := by positivity
  simp [descPolyLow]
  field_simp
  ring

/-- 第 543 行：$x>0$ 时 `descPolyHigh` 的值是 $(1+x)^8R((1+\frac74x)/(1+x))$。 -/
theorem descPolyHigh_eval {x : ℝ} (hx : 0 < x) :
    descPolyHigh.eval x = (1 + x) ^ 8 * rFn ((1 + 7 / 4 * x) / (1 + x)) := by
  rw [s7a_rFn_eq]
  have h : (1 + x) ≠ 0 := by positivity
  simp [descPolyHigh]
  field_simp
  ring

theorem s7a_descPolyLow_natDegree : descPolyLow.natDegree = 8 := by
  unfold descPolyLow
  compute_degree!

theorem s7a_descPolyLow_ne_zero : descPolyLow ≠ 0 := by
  intro h
  have hd := s7a_descPolyLow_natDegree
  rw [h] at hd
  simp at hd

/-- `descPolyLow` 的系数表（降幂）。 -/
theorem s7a_descPolyLow_coeffList : descPolyLow.coeffList =
    [-23319, 20184, 438724, 775832, 475422, 78920, 7636, 24648, 8289] := by
  rw [coeffList_of_ne_zero s7a_descPolyLow_ne_zero, s7a_descPolyLow_natDegree]
  simp [List.range_succ, descPolyLow, coeff_X_pow, coeff_C, coeff_X]

/-- 第 543 行：`- + + + + + + + +` 恰有一次变号。 -/
theorem signVariations_descPolyLow : descPolyLow.signVariations = 1 := by
  unfold Polynomial.signVariations
  rw [s7a_descPolyLow_coeffList, List.signVariations_congr
    (l₂ := ([-23319, 20184, 438724, 775832, 475422, 78920, 7636, 24648, 8289] : List ℤ))]
  · decide
  · norm_num [sign_neg, sign_pos]

theorem s7a_descPolyHigh_natDegree : descPolyHigh.natDegree = 8 := by
  unfold descPolyHigh
  compute_degree!

theorem s7a_descPolyHigh_ne_zero : descPolyHigh ≠ 0 := by
  intro h
  have hd := s7a_descPolyHigh_natDegree
  rw [h] at hd
  simp at hd

/-- `descPolyHigh` 的系数表（降幂）。 -/
theorem s7a_descPolyHigh_coeffList : descPolyHigh.coeffList =
    [15586704, 40583088, 33617196, -624060, -18100323, -12189348, -3623526, -496656, -23319] := by
  rw [coeffList_of_ne_zero s7a_descPolyHigh_ne_zero, s7a_descPolyHigh_natDegree]
  simp [List.range_succ, descPolyHigh, coeff_X_pow, coeff_C, coeff_X]

/-- 第 543 行：`+ + + - - - - - -` 恰有一次变号。 -/
theorem signVariations_descPolyHigh : descPolyHigh.signVariations = 1 := by
  unfold Polynomial.signVariations
  rw [s7a_descPolyHigh_coeffList, List.signVariations_congr
    (l₂ := ([15586704, 40583088, 33617196, -624060, -18100323, -12189348, -3623526, -496656, -23319] :
      List ℤ))]
  · decide
  · norm_num [sign_neg, sign_pos]

/-- 第 543 行「端点非零」：$R(1/2)=8289$、$R(1)=-23319$、$R(7/4)=15586704$。 -/
theorem rFn_endpoints : rFn (1 / 2) = 8289 ∧ rFn 1 = -23319 ∧ rFn (7 / 4) = 15586704 := by
  simp only [s7a_rFn_eq]
  norm_num

/-- Descartes 符号法则的推论：符号变化数为 $1$ 的非零多项式至多有一个正根。 -/
theorem s7a_pos_root_eq_of_signVariations_eq_one {P : ℝ[X]} (hP : P ≠ 0) (hs : P.signVariations = 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hpx : P.eval x = 0) (hpy : P.eval y = 0) : x = y := by
  by_contra hne
  have hle : ({x, y} : Multiset ℝ) ≤ P.roots := by
    rw [Multiset.le_iff_subset (by simp [hne])]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [mem_roots hP, IsRoot, *]
  have h2 : ({x, y} : Multiset ℝ).countP (0 < ·) = 2 := by
    simp [Multiset.insert_eq_cons, Multiset.countP_eq_card_filter, Multiset.filter_singleton, hx, hy]
  have h3 := Multiset.countP_le_of_le (0 < ·) hle
  have h4 := roots_countP_pos_le_signVariations (P := P)
  omega

/-- 第 543 行「两开区间内各恰有一根」（左区间）。Mathlib 的 Descartes 法则
（`Polynomial.roots_countP_pos_le_signVariations`）只给「至多一根」；「至少一根」由端点异号加介值定理补。 -/
theorem rFn_root_unique_low : ∃! w, w ∈ Ioo (1 / 2 : ℝ) 1 ∧ rFn w = 0 := by
  -- 至少一根：$R(1/2)>0>R(1)$，介值定理
  obtain ⟨w, hw, hr⟩ : (0 : ℝ) ∈ rFn '' Ioo (1 / 2) 1 := by
    refine intermediate_value_Ioo' (by norm_num) s7a_continuous_rFn.continuousOn ?_
    rw [rFn_endpoints.1, rFn_endpoints.2.1]
    norm_num
  refine ⟨w, ⟨hw, hr⟩, fun v ⟨hv, hrv⟩ => ?_⟩
  -- 至多一根：$x=(u-1/2)/(1-u)>0$ 满足 $(1/2+x)/(1+x)=u$，$R(u)=0$ 给出 `descPolyLow` 的正根
  have key : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, rFn u = 0 →
      0 < (u - 1 / 2) / (1 - u) ∧ descPolyLow.eval ((u - 1 / 2) / (1 - u)) = 0 := by
    intro u hu hru
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have hx : 0 < (u - 1 / 2) / (1 - u) := div_pos (by linarith [hu.1]) h1
    refine ⟨hx, ?_⟩
    rw [descPolyLow_eval hx]
    have hu' : (1 / 2 + (u - 1 / 2) / (1 - u)) / (1 + (u - 1 / 2) / (1 - u)) = u := by
      field_simp
      ring
    rw [hu', hru, mul_zero]
  obtain ⟨hxv, hpv⟩ := key v hv hrv
  obtain ⟨hxw, hpw⟩ := key w hw hr
  have heq := s7a_pos_root_eq_of_signVariations_eq_one s7a_descPolyLow_ne_zero
    signVariations_descPolyLow hxv hxw hpv hpw
  have h1 : 0 < 1 - v := by linarith [hv.2]
  have h2 : 0 < 1 - w := by linarith [hw.2]
  field_simp at heq
  nlinarith

/-- 同上，右区间 $(1,7/4)$。 -/
theorem rFn_root_unique_high : ∃! w, w ∈ Ioo (1 : ℝ) (7 / 4) ∧ rFn w = 0 := by
  -- 至少一根：$R(1)<0<R(7/4)$，介值定理
  obtain ⟨w, hw, hr⟩ : (0 : ℝ) ∈ rFn '' Ioo 1 (7 / 4) := by
    refine intermediate_value_Ioo (by norm_num) s7a_continuous_rFn.continuousOn ?_
    rw [rFn_endpoints.2.1, rFn_endpoints.2.2]
    norm_num
  refine ⟨w, ⟨hw, hr⟩, fun v ⟨hv, hrv⟩ => ?_⟩
  -- 至多一根：$x=(u-1)/(7/4-u)>0$ 满足 $(1+\frac74x)/(1+x)=u$
  have key : ∀ u ∈ Ioo (1 : ℝ) (7 / 4), rFn u = 0 →
      0 < (u - 1) / (7 / 4 - u) ∧ descPolyHigh.eval ((u - 1) / (7 / 4 - u)) = 0 := by
    intro u hu hru
    have h1 : 0 < 7 / 4 - u := by linarith [hu.2]
    have hx : 0 < (u - 1) / (7 / 4 - u) := div_pos (by linarith [hu.1]) h1
    refine ⟨hx, ?_⟩
    rw [descPolyHigh_eval hx]
    have hu' : (1 + 7 / 4 * ((u - 1) / (7 / 4 - u))) / (1 + (u - 1) / (7 / 4 - u)) = u := by
      have hxu : (u - 1) / (7 / 4 - u) * (7 / 4 - u) = u - 1 := div_mul_cancel₀ _ h1.ne'
      rw [div_eq_iff (by positivity)]
      linear_combination hxu
    rw [hu', hru, mul_zero]
  obtain ⟨hxv, hpv⟩ := key v hv hrv
  obtain ⟨hxw, hpw⟩ := key w hw hr
  have heq := s7a_pos_root_eq_of_signVariations_eq_one s7a_descPolyHigh_ne_zero
    signVariations_descPolyHigh hxv hxw hpv hpw
  have h1 : 0 < 7 / 4 - v := by linarith [hv.2]
  have h2 : 0 < 7 / 4 - w := by linarith [hw.2]
  rw [div_eq_div_iff h1.ne' h2.ne'] at heq
  nlinarith

/-- 第 547 行表第一列「$w$ 的窄区间」的端点符号：$R(0.923)>0>R(0.924)$，$R(1.323)<0<R(1.324)$。 -/
theorem rFn_narrow_signs :
    0 < rFn (923 / 1000) ∧ rFn (924 / 1000) < 0 ∧ rFn (1323 / 1000) < 0 ∧ 0 < rFn (1324 / 1000) := by
  simp only [s7a_rFn_eq]
  norm_num

/-- 第 543、547 行合起来：$[1/2,7/4]$ 内 $R$ 的根只在两个窄区间里（$w=1$ 处 $R\ne0$）。 -/
theorem rFn_root_mem {w : ℝ} (hw : w ∈ Icc (1 / 2 : ℝ) (7 / 4)) (hr : rFn w = 0) :
    w ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) ∨ w ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  have hs := rFn_narrow_signs
  have he := rFn_endpoints
  have hne1 : w ≠ 1 := by rintro rfl; linarith [he.2.1]
  have hne0 : w ≠ 1 / 2 := by rintro rfl; linarith [he.1]
  have hne2 : w ≠ 7 / 4 := by rintro rfl; linarith [he.2.2]
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · -- 左区间：窄区间里由介值定理有一根，唯一性给出 $w$ 就是它
    left
    obtain ⟨w0, hw0, hr0⟩ : (0 : ℝ) ∈ rFn '' Ioo (923 / 1000) (924 / 1000) :=
      intermediate_value_Ioo' (by norm_num) s7a_continuous_rFn.continuousOn ⟨hs.2.1, hs.1⟩
    have hweq := rFn_root_unique_low.unique
      ⟨⟨lt_of_le_of_ne hw.1 (Ne.symm hne0), hlt⟩, hr⟩
      ⟨⟨by linarith [hw0.1], by linarith [hw0.2]⟩, hr0⟩
    rw [hweq]
    exact hw0
  · right
    obtain ⟨w0, hw0, hr0⟩ : (0 : ℝ) ∈ rFn '' Ioo (1323 / 1000) (1324 / 1000) :=
      intermediate_value_Ioo (by norm_num) s7a_continuous_rFn.continuousOn ⟨hs.2.2.1, hs.2.2.2⟩
    have hweq := rFn_root_unique_high.unique
      ⟨⟨hgt, lt_of_le_of_ne hw.2 hne2⟩, hr⟩
      ⟨⟨by linarith [hw0.1], by linarith [hw0.2]⟩, hr0⟩
    rw [hweq]
    exact hw0

end LinearVolumeBound
