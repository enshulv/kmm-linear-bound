module

public import LinearVolumeBound.Lobachevsky
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Λ 在三个点上的有理界

原稿第 4 节（第 274 至 278 行）给出
$$\frac12 < A < \frac{51}{100},\qquad 0 < C < \frac{23}{50},\qquad 0 < \Lambda(3\pi/8) < \frac{263}{1000},$$
其中 $A = \Lambda(\pi/6)$、$C = \Lambda(\pi/4)$。第 4' 节（第 346 行）另给下界 $C > 4/9$、
$\Lambda(3\pi/8) > 3/16$。本文件证这六个界（$C > 0$ 与 $\Lambda(3\pi/8) > 0$ 被更强的下界蕴含）。

证法不走原稿的 Fourier 级数，改用初等不等式夹住被积函数再积分，理由见
`docs/决策/阶段与审查.md`〈第 4 节的有理界用初等积分估计证〉。验证的是结论，不是原稿那段推导。

这六个界同时是 Λ 的绝对数值锚点：定义与陈述若一致地写错（例如对数底），上界会证不出来。

用 Fourier 级数算得 $A \approx 0.507471$、$C \approx 0.457983$、$\Lambda(3\pi/8) \approx 0.261945$，
上界的余量只有 0.001 到 0.0025。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-! ### $A = \Lambda(\pi/6)$ -/

theorem one_half_lt_lobachevsky_pi_div_six : 1 / 2 < lobachevsky (π / 6) := by
  sorry

theorem lobachevsky_pi_div_six_lt : lobachevsky (π / 6) < 51 / 100 := by
  sorry

/-! ### $C = \Lambda(\pi/4)$ -/

/-- 第 4' 节（第 346 行）的下界。 -/
theorem four_ninths_lt_lobachevsky_pi_div_four : 4 / 9 < lobachevsky (π / 4) := by
  sorry

theorem lobachevsky_pi_div_four_lt : lobachevsky (π / 4) < 23 / 50 := by
  sorry

/-! ### $\Lambda(3\pi/8)$ -/

/-- 第 4' 节（第 346 行）的下界。 -/
theorem three_sixteenths_lt_lobachevsky_three_pi_div_eight :
    3 / 16 < lobachevsky (3 * π / 8) := by
  sorry

theorem lobachevsky_three_pi_div_eight_lt : lobachevsky (3 * π / 8) < 263 / 1000 := by
  sorry

end LinearVolumeBound
