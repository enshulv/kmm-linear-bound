module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lobachevsky 函数 Λ

原稿第 4 节开头定义并使用的函数

$$\Lambda(t) = -\int_0^t \log\lvert 2\sin w\rvert\,dw$$

与它的基本性质：奇函数、以 π 为周期、导数 $\Lambda'(t) = -\log\lvert 2\sin t\rvert$、倍角公式
$\frac12\Lambda(2x) = \Lambda(x) + \Lambda(x+\pi/2)$、$\Lambda(\pi/3) = \frac23\Lambda(\pi/6)$，
以及 $\lvert\Lambda\rvert$ 的最大值 $A = \Lambda(\pi/6)$。第 4 至 7 节都建在这些性质上。

## Lean 的约定值

`Real.log 0 = 0`，所以被积函数在 $w \in \pi\mathbb Z$（$\sin w = 0$）处取值 0，而数学上那里是 $-\infty$。
这些点是可数集、测度为零，不影响积分，所以 `lobachevsky` 的值与数学定义一致。
导数公式只在 $\sin t \ne 0$ 处陈述，那里没有约定值。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory intervalIntegral

/-- Lobachevsky 函数 $\Lambda(t) = -\int_0^t \log\lvert 2\sin w\rvert\,dw$（原稿第 4 节）。 -/
noncomputable def lobachevsky (t : ℝ) : ℝ :=
  -∫ w in (0 : ℝ)..t, Real.log |2 * Real.sin w|

/-! ### 被积函数 -/

/-- 被积函数 $\log\lvert 2\sin w\rvert$ 在任何有界区间上可积。 -/
theorem intervalIntegrable_log_abs_two_sin (a b : ℝ) :
    IntervalIntegrable (fun w => Real.log |2 * Real.sin w|) volume a b := by
  sorry

/-- $\int_0^\pi \log\lvert 2\sin w\rvert\,dw = 0$。以 π 为周期靠的就是这一条。 -/
theorem integral_log_abs_two_sin_zero_pi :
    ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| = 0 := by
  sorry

/-! ### 基本性质 -/

theorem continuous_lobachevsky : Continuous lobachevsky := by
  sorry

theorem lobachevsky_zero : lobachevsky 0 = 0 := by
  sorry

/-- Λ 是奇函数。 -/
theorem lobachevsky_neg (t : ℝ) : lobachevsky (-t) = -lobachevsky t := by
  sorry

/-- Λ 以 π 为周期。 -/
theorem lobachevsky_add_pi (t : ℝ) : lobachevsky (t + π) = lobachevsky t := by
  sorry

theorem lobachevsky_pi : lobachevsky π = 0 := by
  sorry

theorem lobachevsky_pi_div_two : lobachevsky (π / 2) = 0 := by
  sorry

/-- 导数公式 $\Lambda'(t) = -\log\lvert 2\sin t\rvert$，在 $\sin t \ne 0$ 处成立。
$t \in \pi\mathbb Z$ 处数学上导数发散，所以排除；前提可满足，见 `sin_pi_div_two_ne_zero`。 -/
theorem hasDerivAt_lobachevsky {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt lobachevsky (-Real.log |2 * Real.sin t|) t := by
  sorry

/-- 见证：`hasDerivAt_lobachevsky` 的前提可以满足（$t = \pi/2$）。 -/
theorem sin_pi_div_two_ne_zero : Real.sin (π / 2) ≠ 0 := by
  sorry

/-- 倍角公式 $\frac12\Lambda(2x) = \Lambda(x) + \Lambda(x+\pi/2)$（原稿第 4 节），两边乘 2 写出。 -/
theorem lobachevsky_two_mul (x : ℝ) :
    lobachevsky (2 * x) = 2 * lobachevsky x + 2 * lobachevsky (x + π / 2) := by
  sorry

/-- $B = 2A/3$，即 $\Lambda(\pi/3) = \frac23\Lambda(\pi/6)$（原稿第 4 节，由倍角公式与周期性）。 -/
theorem lobachevsky_pi_div_three :
    lobachevsky (π / 3) = 2 / 3 * lobachevsky (π / 6) := by
  sorry

/-! ### 最大值 $A = \Lambda(\pi/6)$ -/

/-- 锚点：$\Lambda(\pi/6) > 0$。Λ 若被定义成恒为 0，这一条证不出来。 -/
theorem lobachevsky_pi_div_six_pos : 0 < lobachevsky (π / 6) := by
  sorry

/-- $\Lambda(5\pi/6) = -\Lambda(\pi/6)$：$\lvert\Lambda\rvert$ 的最大值在 $5\pi/6$ 处也取到。 -/
theorem lobachevsky_five_pi_div_six : lobachevsky (5 * π / 6) = -lobachevsky (π / 6) := by
  sorry

/-- $A = \max_{\mathbb R}\lvert\Lambda\rvert$（原稿第 4 节）：对一切 $t$，$\lvert\Lambda(t)\rvert \le \Lambda(\pi/6)$。 -/
theorem abs_lobachevsky_le (t : ℝ) : |lobachevsky t| ≤ lobachevsky (π / 6) := by
  sorry

end LinearVolumeBound
