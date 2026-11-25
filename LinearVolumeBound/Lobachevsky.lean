module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Lobachevsky 函数 Λ

原稿第 1 节（第 39 行）引入、第 3 节（第 183 行）重述，第 4 至 7 节反复使用的函数

$$\Lambda(t) = -\int_0^t \log\lvert 2\sin w\rvert\,dw$$

与它的基本性质：奇函数、以 π 为周期、导数 $\Lambda'(t) = -\log\lvert 2\sin t\rvert$、倍角公式
$\frac12\Lambda(2x) = \Lambda(x) + \Lambda(x+\pi/2)$、$\Lambda(\pi/3) = \frac23\Lambda(\pi/6)$，
以及 $\lvert\Lambda\rvert$ 的最大值 $A = \Lambda(\pi/6)$；最后一节证明连续、$\Lambda(0) = 0$、导数公式
三条合起来唯一确定 Λ。第 4 至 7 节都建在这些性质上。

## Lean 的约定值

`Real.log 0 = 0`，所以被积函数在 $w \in \pi\mathbb Z$（$\sin w = 0$）处取值 0，而数学上那里是 $-\infty$。
这些点是可数集、测度为零，不影响积分。另外，Mathlib 的区间积分在被积函数不可积时取 0；
被积函数在任何有界区间上可积（`intervalIntegrable_log_abs_two_sin`），不落入这条约定。
所以 `lobachevsky` 的值与数学定义一致。
导数公式只在 $\sin t \ne 0$ 处陈述，那里没有约定值。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory intervalIntegral

/-- Lobachevsky 函数 $\Lambda(t) = -\int_0^t \log\lvert 2\sin w\rvert\,dw$（原稿第 39 行、第 183 行）。 -/
noncomputable def lobachevsky (t : ℝ) : ℝ :=
  -∫ w in (0 : ℝ)..t, Real.log |2 * Real.sin w|

/-! ### 被积函数 -/

/-- `sin` 的零点是可数集，所以几乎处处 `sin w ≠ 0`。 -/
private theorem ae_sin_ne_zero : ∀ᵐ w ∂(volume : Measure ℝ), Real.sin w ≠ 0 := by
  have hc : {w : ℝ | Real.sin w = 0}.Countable := by
    refine (Set.countable_range (fun n : ℤ => (n : ℝ) * π)).mono ?_
    intro w hw
    have hw' : Real.sin w = 0 := hw
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hw'
    exact ⟨n, hn⟩
  filter_upwards [hc.ae_notMem volume] with w hw
  exact hw

/-- 被积函数 $\log\lvert 2\sin w\rvert$ 在任何有界区间上可积。 -/
theorem intervalIntegrable_log_abs_two_sin (a b : ℝ) :
    IntervalIntegrable (fun w => Real.log |2 * Real.sin w|) volume a b := by
  have h1 : IntervalIntegrable (fun w => Real.log 2 + Real.log (Real.sin w)) volume a b :=
    intervalIntegrable_const.add intervalIntegrable_log_sin
  refine IntervalIntegrable.congr_ae h1 ?_
  have hae : ∀ᵐ w ∂(volume.restrict (Set.uIoc a b)), Real.sin w ≠ 0 :=
    ae_restrict_of_ae ae_sin_ne_zero
  filter_upwards [hae] with w hw
  show Real.log 2 + Real.log (Real.sin w) = Real.log |2 * Real.sin w|
  rw [Real.log_abs, Real.log_mul two_ne_zero hw]

/-- 本模块内部：`sin (2u) = 0` 的点是可数集，所以几乎处处 `sin (2u) ≠ 0`。 -/
private theorem ae_sin_two_mul_ne_zero : ∀ᵐ u ∂(volume : Measure ℝ), Real.sin (2 * u) ≠ 0 := by
  have hc : {u : ℝ | Real.sin (2 * u) = 0}.Countable := by
    refine (Set.countable_range (fun n : ℤ => (n : ℝ) * π / 2)).mono ?_
    intro u hu
    have hu' : Real.sin (2 * u) = 0 := hu
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hu'
    exact ⟨n, by show (n : ℝ) * π / 2 = u; linarith⟩
  filter_upwards [hc.ae_notMem volume] with u hu
  exact hu

/-- 本模块内部：被积函数沿 `u ↦ u + c` 平移后仍在任何区间上可积。 -/
private theorem intervalIntegrable_log_abs_two_sin_shift (c a b : ℝ) :
    IntervalIntegrable (fun u => Real.log |2 * Real.sin (u + c)|) volume a b := by
  have h := (intervalIntegrable_log_abs_two_sin (a + c) (b + c)).comp_add_right c
  simpa using h

/-- 倍角公式的积分形式：记 $I = \int_0^\pi \log\lvert 2\sin w\rvert\,dw$，由 $2\sin 2u = (2\sin u)(2\cos u)$ 与
换元得 $I = 2I$。原稿第 183 行说 $\int_0^\pi \log(2\sin t)\,dt = 0$「由倍角公式立得」，这是那一步。 -/
theorem integral_log_abs_two_sin_zero_pi_eq_two_mul :
    ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| =
      2 * ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| := by
  -- 原稿第 183 行只说「由倍角公式立得」。下面的换元与对称两步的写法为推断：
  -- 先换元得 I = 2K（K = ∫_0^{π/2} log|2 sin 2u| du），倍角公式给 K = 2J（J = ∫_0^{π/2} log|2 sin w| dw），
  -- 再由 w ↦ π - w 的对称得 I = 2J，合起来 I = 2I。
  have hsplit : ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| =
      (∫ w in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin w|) +
        ∫ w in (π / 2)..π, Real.log |2 * Real.sin w| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_abs_two_sin 0 (π / 2))
      (intervalIntegrable_log_abs_two_sin (π / 2) π)).symm
  -- 对称 w ↦ π - w，sin (π - w) = sin w
  have hrefl : ∫ w in (π / 2)..π, Real.log |2 * Real.sin w| =
      ∫ w in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin w| := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun w => Real.log |2 * Real.sin w|) (a := (0 : ℝ)) (b := π / 2) π
    have e1 : π - π / 2 = π / 2 := by ring
    rw [e1, sub_zero] at h
    simp only [Real.sin_pi_sub] at h
    exact h.symm
  -- 换元 w = 2u：I = 2K
  have hdouble : ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| =
      2 * ∫ u in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin (2 * u)| := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun w => Real.log |2 * Real.sin w|) (c := 2) (a := 0) (b := π / 2) two_ne_zero
    simp only [mul_zero, smul_eq_mul] at h
    have e : (2 : ℝ) * (π / 2) = π := by ring
    rw [e] at h
    linarith
  -- 倍角公式 log|2 sin 2u| = log|2 sin u| + log|2 cos u|，几乎处处成立
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (0 : ℝ) (π / 2) →
      Real.log |2 * Real.sin (2 * u)| =
        Real.log |2 * Real.sin u| + Real.log |2 * Real.sin (u + π / 2)| := by
    filter_upwards [ae_sin_two_mul_ne_zero] with u hu _
    have hs : Real.sin u ≠ 0 := fun h => hu (by simp [Real.sin_two_mul, h])
    have hc' : Real.cos u ≠ 0 := fun h => hu (by simp [Real.sin_two_mul, h])
    have hprod : 2 * Real.sin (2 * u) = (2 * Real.sin u) * (2 * Real.cos u) := by
      rw [Real.sin_two_mul]
      ring
    rw [Real.sin_add_pi_div_two, hprod, abs_mul,
      Real.log_mul (abs_ne_zero.2 (mul_ne_zero two_ne_zero hs))
        (abs_ne_zero.2 (mul_ne_zero two_ne_zero hc'))]
  have hF2 : ∫ u in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin (2 * u)| =
      ∫ u in (0 : ℝ)..(π / 2), (Real.log |2 * Real.sin u| + Real.log |2 * Real.sin (u + π / 2)|) :=
    intervalIntegral.integral_congr_ae hae
  have hF3 : ∫ u in (0 : ℝ)..(π / 2),
      (Real.log |2 * Real.sin u| + Real.log |2 * Real.sin (u + π / 2)|) =
      (∫ u in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin u|) +
        ∫ u in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin (u + π / 2)| :=
    intervalIntegral.integral_add (intervalIntegrable_log_abs_two_sin 0 (π / 2))
      (intervalIntegrable_log_abs_two_sin_shift (π / 2) 0 (π / 2))
  -- 平移 π/2 后的 log|2 sin(u + π/2)| 与 log|2 sin(π/2 - u)| 逐点相等（都是 log|2 cos u|），
  -- 再经 u ↦ π/2 - u 与 J 相等
  have hJ' : ∫ u in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin (u + π / 2)| =
      ∫ u in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin u| := by
    have hpt : ∀ u : ℝ, Real.log |2 * Real.sin (u + π / 2)| =
        Real.log |2 * Real.sin (π / 2 - u)| := by
      intro u
      rw [Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub]
    simp only [hpt]
    have h := intervalIntegral.integral_comp_sub_left
      (fun w => Real.log |2 * Real.sin w|) (a := (0 : ℝ)) (b := π / 2) (π / 2)
    have e1 : π / 2 - π / 2 = 0 := sub_self _
    have e2 : π / 2 - 0 = π / 2 := sub_zero _
    rw [e1, e2] at h
    exact h
  linarith

/-- $\int_0^\pi \log\lvert 2\sin w\rvert\,dw = 0$（原稿第 183 行「由倍角公式立得」）。以 π 为周期靠的就是这一条。 -/
theorem integral_log_abs_two_sin_zero_pi :
    ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| = 0 := by
  have h := integral_log_abs_two_sin_zero_pi_eq_two_mul
  linarith

/-! ### 基本性质 -/

theorem continuous_lobachevsky : Continuous lobachevsky := by
  unfold lobachevsky
  exact (intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_log_abs_two_sin a b) 0).neg

theorem lobachevsky_zero : lobachevsky 0 = 0 := by
  unfold lobachevsky
  rw [intervalIntegral.integral_same, neg_zero]

/-- 两点处 Λ 之差等于一段区间上的积分（取负）：$\Lambda(t) - \Lambda(s) = -\int_s^t \log\lvert 2\sin w\rvert\,dw$。 -/
theorem lobachevsky_sub (s t : ℝ) :
    lobachevsky t - lobachevsky s = -∫ w in s..t, Real.log |2 * Real.sin w| := by
  have h := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_log_abs_two_sin 0 t) (intervalIntegrable_log_abs_two_sin 0 s)
  unfold lobachevsky
  linarith

/-- Λ 是奇函数（原稿第 183 行）。 -/
theorem lobachevsky_neg (t : ℝ) : lobachevsky (-t) = -lobachevsky t := by
  have hev : ∀ w : ℝ, Real.log |2 * Real.sin (-w)| = Real.log |2 * Real.sin w| := by
    intro w
    rw [Real.sin_neg, mul_neg, abs_neg]
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t)
    (fun w => Real.log |2 * Real.sin w|)
  simp only [hev, neg_zero] at h1
  have h2 := lobachevsky_sub (-t) 0
  have h3 := lobachevsky_sub 0 t
  rw [lobachevsky_zero] at h2 h3
  linarith

/-- Λ 以 π 为周期（原稿第 183 行）。 -/
theorem lobachevsky_add_pi (t : ℝ) : lobachevsky (t + π) = lobachevsky t := by
  have hper : Function.Periodic (fun w => Real.log |2 * Real.sin w|) π := by
    intro w
    simp only [Real.sin_add_pi, mul_neg, abs_neg]
  have h1 : ∫ w in t..t + π, Real.log |2 * Real.sin w| = 0 := by
    rw [hper.intervalIntegral_add_eq t 0, zero_add, integral_log_abs_two_sin_zero_pi]
  have h2 := lobachevsky_sub t (t + π)
  rw [h1] at h2
  linarith

theorem lobachevsky_pi : lobachevsky π = 0 := by
  unfold lobachevsky
  rw [integral_log_abs_two_sin_zero_pi, neg_zero]

theorem lobachevsky_pi_div_two : lobachevsky (π / 2) = 0 := by
  have h1 := lobachevsky_add_pi (-(π / 2))
  have h2 : -(π / 2) + π = π / 2 := by ring
  rw [h2, lobachevsky_neg] at h1
  linarith

/-- 导数公式 $\Lambda'(t) = -\log\lvert 2\sin t\rvert$，在 $\sin t \ne 0$ 处成立。
$t \in \pi\mathbb Z$ 处数学上导数发散，所以排除；前提可满足，见 `sin_pi_div_two_ne_zero`。 -/
theorem hasDerivAt_lobachevsky {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt lobachevsky (-Real.log |2 * Real.sin t|) t := by
  have hc2 : Continuous (fun w : ℝ => |2 * Real.sin w|) :=
    (continuous_const.mul Real.continuous_sin : Continuous fun w : ℝ => 2 * Real.sin w).abs
  have hm : Measurable (fun w : ℝ => Real.log |2 * Real.sin w|) :=
    hc2.measurable.log
  have hcont : ContinuousAt (fun w : ℝ => Real.log |2 * Real.sin w|) t :=
    hc2.continuousAt.log (abs_ne_zero.2 (mul_ne_zero two_ne_zero ht))
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_log_abs_two_sin 0 t) hm.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  unfold lobachevsky
  exact hd.neg

/-- 见证：`hasDerivAt_lobachevsky` 的前提可以满足（$t = \pi/2$）。 -/
theorem sin_pi_div_two_ne_zero : Real.sin (π / 2) ≠ 0 := by
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

/-- 倍角公式 $\frac12\Lambda(2x) = \Lambda(x) + \Lambda(x+\pi/2)$（原稿第 4 节），两边乘 2 写出。 -/
theorem lobachevsky_two_mul (x : ℝ) :
    lobachevsky (2 * x) = 2 * lobachevsky x + 2 * lobachevsky (x + π / 2) := by
  have hI : ∀ s : ℝ, ∫ w in (0 : ℝ)..s, Real.log |2 * Real.sin w| = -lobachevsky s := by
    intro s
    unfold lobachevsky
    rw [neg_neg]
  -- 换元 w = 2u
  have hc : ∫ u in (0 : ℝ)..x, Real.log |2 * Real.sin (2 * u)| =
      2⁻¹ * ∫ w in (0 : ℝ)..(2 * x), Real.log |2 * Real.sin w| := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun w => Real.log |2 * Real.sin w|) (c := 2) (a := 0) (b := x) two_ne_zero
    simp only [mul_zero, smul_eq_mul] at h
    exact h
  -- sin (2u) = 2 sin u cos u，几乎处处 log|2 sin 2u| = log|2 sin u| + log|2 cos u|
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (0 : ℝ) x →
      Real.log |2 * Real.sin (2 * u)| =
        Real.log |2 * Real.sin u| + Real.log |2 * Real.sin (u + π / 2)| := by
    filter_upwards [ae_sin_two_mul_ne_zero] with u hu _
    have hs : Real.sin u ≠ 0 := fun h => hu (by simp [Real.sin_two_mul, h])
    have hc' : Real.cos u ≠ 0 := fun h => hu (by simp [Real.sin_two_mul, h])
    have hprod : 2 * Real.sin (2 * u) = (2 * Real.sin u) * (2 * Real.cos u) := by
      rw [Real.sin_two_mul]
      ring
    rw [Real.sin_add_pi_div_two, hprod, abs_mul,
      Real.log_mul (abs_ne_zero.2 (mul_ne_zero two_ne_zero hs))
        (abs_ne_zero.2 (mul_ne_zero two_ne_zero hc'))]
  have hF2 : ∫ u in (0 : ℝ)..x, Real.log |2 * Real.sin (2 * u)| =
      ∫ u in (0 : ℝ)..x, (Real.log |2 * Real.sin u| + Real.log |2 * Real.sin (u + π / 2)|) :=
    intervalIntegral.integral_congr_ae hae
  have hF3 : ∫ u in (0 : ℝ)..x, (Real.log |2 * Real.sin u| + Real.log |2 * Real.sin (u + π / 2)|) =
      (∫ u in (0 : ℝ)..x, Real.log |2 * Real.sin u|) +
        ∫ u in (0 : ℝ)..x, Real.log |2 * Real.sin (u + π / 2)| :=
    intervalIntegral.integral_add (intervalIntegrable_log_abs_two_sin 0 x)
      (intervalIntegrable_log_abs_two_sin_shift (π / 2) 0 x)
  have hF4 : ∫ u in (0 : ℝ)..x, Real.log |2 * Real.sin (u + π / 2)| =
      ∫ w in (π / 2)..(x + π / 2), Real.log |2 * Real.sin w| := by
    rw [intervalIntegral.integral_comp_add_right (fun w => Real.log |2 * Real.sin w|) (π / 2)]
    simp only [zero_add]
  have hF5 : ∫ w in (π / 2)..(x + π / 2), Real.log |2 * Real.sin w| =
      (∫ w in (0 : ℝ)..(x + π / 2), Real.log |2 * Real.sin w|) -
        ∫ w in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin w| :=
    (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_log_abs_two_sin 0 (x + π / 2))
      (intervalIntegrable_log_abs_two_sin 0 (π / 2))).symm
  linarith [hc, hF2, hF3, hF4, hF5, hI (2 * x), hI x, hI (x + π / 2), hI (π / 2),
    lobachevsky_pi_div_two]

/-- $B = 2A/3$，即 $\Lambda(\pi/3) = \frac23\Lambda(\pi/6)$（原稿第 4 节，由倍角公式与周期性）。 -/
theorem lobachevsky_pi_div_three :
    lobachevsky (π / 3) = 2 / 3 * lobachevsky (π / 6) := by
  have h1 := lobachevsky_two_mul (π / 6)
  have h2 : 2 * (π / 6) = π / 3 := by ring
  have h3 : π / 6 + π / 2 = -(π / 3) + π := by ring
  have h4 := lobachevsky_add_pi (-(π / 3))
  have h5 := lobachevsky_neg (π / 3)
  rw [h2, h3, h4, h5] at h1
  linarith

/-! ### 最大值 $A = \Lambda(\pi/6)$ -/

/-- 锚点：$\Lambda(\pi/6) > 0$。Λ 若被定义成恒为 0，这一条证不出来。 -/
theorem lobachevsky_pi_div_six_pos : 0 < lobachevsky (π / 6) := by
  have hpos : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) (π / 6) → 0 < -Real.log |2 * Real.sin x| := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hlt : Real.sin x < Real.sin (π / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hx1
    rw [Real.sin_pi_div_six] at hlt
    have h2 : 0 < 2 * Real.sin x := by linarith
    rw [abs_of_pos h2]
    have h3 : Real.log (2 * Real.sin x) < 0 := Real.log_neg h2 (by linarith)
    linarith
  have hint : IntervalIntegrable (fun x => -Real.log |2 * Real.sin x|) volume 0 (π / 6) :=
    (intervalIntegrable_log_abs_two_sin 0 (π / 6)).neg
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on hint hpos (by linarith [Real.pi_pos])
  unfold lobachevsky
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- $\Lambda(5\pi/6) = -\Lambda(\pi/6)$：$\lvert\Lambda\rvert$ 的最大值在 $5\pi/6$ 处也取到。 -/
theorem lobachevsky_five_pi_div_six : lobachevsky (5 * π / 6) = -lobachevsky (π / 6) := by
  have h1 := lobachevsky_add_pi (-(π / 6))
  have h2 : -(π / 6) + π = 5 * π / 6 := by ring
  rw [h2, lobachevsky_neg] at h1
  exact h1

/-- 本模块内部：$[0,\pi/6]$ 上 $\sin$ 落在 $[0,1/2]$。 -/
private theorem sin_mem_small {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π / 6) :
    0 ≤ Real.sin u ∧ Real.sin u ≤ 1 / 2 := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]), ?_⟩
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := u) (y := π / 6)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
  rw [Real.sin_pi_div_six] at h
  exact h

/-- 本模块内部：$[\pi/6,5\pi/6]$ 上 $\sin$ 不小于 $1/2$。 -/
private theorem half_le_sin_mid {u : ℝ} (h1 : π / 6 ≤ u) (h2 : u ≤ 5 * π / 6) :
    1 / 2 ≤ Real.sin u := by
  rcases le_total u (π / 2) with hu | hu
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := u)
      (by linarith [Real.pi_pos]) hu h1
    rw [Real.sin_pi_div_six] at h
    exact h
  · rw [← Real.sin_pi_sub u]
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π - u)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at h
    exact h

/-- 本模块内部：$[5\pi/6,\pi]$ 上 $\sin$ 落在 $[0,1/2]$。 -/
private theorem sin_mem_high {u : ℝ} (h1 : 5 * π / 6 ≤ u) (h2 : u ≤ π) :
    0 ≤ Real.sin u ∧ Real.sin u ≤ 1 / 2 := by
  have h := sin_mem_small (u := π - u) (by linarith) (by linarith)
  rw [Real.sin_pi_sub] at h
  exact h

/-- 本模块内部：$\sin u\in[0,1/2]$ 时 $\log\lvert 2\sin u\rvert\le 0$。 -/
private theorem log_abs_two_sin_nonpos {u : ℝ} (h0 : 0 ≤ Real.sin u)
    (h1 : Real.sin u ≤ 1 / 2) : Real.log |2 * Real.sin u| ≤ 0 := by
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin u by linarith)]
  exact Real.log_nonpos (by linarith) (by linarith)

/-- 本模块内部：$\sin u\ge 1/2$ 时 $\log\lvert 2\sin u\rvert\ge 0$。 -/
private theorem log_abs_two_sin_nonneg {u : ℝ} (h : 1 / 2 ≤ Real.sin u) :
    0 ≤ Real.log |2 * Real.sin u| := by
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin u by linarith)]
  exact Real.log_nonneg (by linarith)

/-- 本模块内部：区间上处处不为正的函数，其积分不为正。 -/
private theorem integral_nonpos_of_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Icc a b, f u ≤ 0) : ∫ u in a..b, f u ≤ 0 := by
  have h : 0 ≤ ∫ u in a..b, -f u :=
    intervalIntegral.integral_nonneg hab (fun u hu => neg_nonneg.2 (hf u hu))
  rw [intervalIntegral.integral_neg] at h
  linarith

/-! ### 符号与单调区间 -/

/-- $0 \le t \le \pi/2$ 时 $\Lambda(t) \ge 0$。原稿第 344 行（$2\Lambda((\pi-w)/2) \ge 0$）与第 5 节都用到。 -/
theorem lobachevsky_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 0 ≤ lobachevsky t := by
  rcases le_total t (π / 6) with ht | ht
  · have hsub := lobachevsky_sub 0 t
    rw [lobachevsky_zero] at hsub
    have hint : ∫ w in (0 : ℝ)..t, Real.log |2 * Real.sin w| ≤ 0 := by
      apply integral_nonpos_of_le h0
      intro u hu
      obtain ⟨hl, hr⟩ := sin_mem_small hu.1 (le_trans hu.2 ht)
      exact log_abs_two_sin_nonpos hl hr
    linarith
  · have hsub := lobachevsky_sub t (π / 2)
    rw [lobachevsky_pi_div_two] at hsub
    have hint : 0 ≤ ∫ w in t..(π / 2), Real.log |2 * Real.sin w| := by
      apply intervalIntegral.integral_nonneg h1
      intro u hu
      exact log_abs_two_sin_nonneg
        (half_le_sin_mid (le_trans ht hu.1) (by linarith [hu.2, Real.pi_pos]))
    linarith

/-! ### 最大值 $A = \max\lvert\Lambda\rvert$：由导数 $\Lambda' = -\log\lvert 2\sin t\rvert$ 的符号

原稿第 272 行：「又 $\Lambda'(t) = -\log\lvert 2\sin t\rvert$，故 $A = \max_{\mathbb R}\lvert\Lambda\rvert$」。
下面三条单调性由 `hasDerivAt_lobachevsky` 给出的导数符号推出，再由周期性与奇性推到全体实数。 -/

/-- Λ 在 $[0, \pi/6]$ 上单调递增（$\Lambda' = -\log(2\sin t) \ge 0$）。 -/
theorem lobachevsky_monotoneOn : MonotoneOn lobachevsky (Set.Icc 0 (π / 6)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.log |2 * Real.sin t|)
    (convex_Icc 0 (π / 6)) continuous_lobachevsky.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    have hs : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])).ne'
    exact (hasDerivAt_lobachevsky hs).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hl, hr⟩ := sin_mem_small hx.1.le hx.2.le
    exact neg_nonneg.2 (log_abs_two_sin_nonpos hl hr)

/-- Λ 在 $[\pi/6, 5\pi/6]$ 上单调递减（$\Lambda' = -\log(2\sin t) \le 0$）。 -/
theorem lobachevsky_antitoneOn : AntitoneOn lobachevsky (Set.Icc (π / 6) (5 * π / 6)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -Real.log |2 * Real.sin t|)
    (convex_Icc (π / 6) (5 * π / 6)) continuous_lobachevsky.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    have hge : 1 / 2 ≤ Real.sin x := half_le_sin_mid hx.1.le (by linarith [hx.2])
    have hs : Real.sin x ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sin x := by linarith
      exact hpos.ne'
    exact (hasDerivAt_lobachevsky hs).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact neg_nonpos.2 (log_abs_two_sin_nonneg (half_le_sin_mid hx.1.le (by linarith [hx.2])))

/-- Λ 在 $[5\pi/6, \pi]$ 上单调递增（$\Lambda' = -\log(2\sin t) \ge 0$）。 -/
theorem lobachevsky_monotoneOn_high : MonotoneOn lobachevsky (Set.Icc (5 * π / 6) π) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.log |2 * Real.sin t|)
    (convex_Icc (5 * π / 6) π) continuous_lobachevsky.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    have hs : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1]) hx.2).ne'
    exact (hasDerivAt_lobachevsky hs).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hl, hr⟩ := sin_mem_high hx.1.le hx.2.le
    exact neg_nonneg.2 (log_abs_two_sin_nonpos hl hr)

/-- $A = \max_{\mathbb R}\lvert\Lambda\rvert$（原稿第 272 行）：对一切 $t$，$\lvert\Lambda(t)\rvert \le \Lambda(\pi/6)$。
由上面三条单调性、周期性与奇性推出。 -/
theorem abs_lobachevsky_le (t : ℝ) : |lobachevsky t| ≤ lobachevsky (π / 6) := by
  have hpi := Real.pi_pos
  have hA : 0 < lobachevsky (π / 6) := lobachevsky_pi_div_six_pos
  have hfive := lobachevsky_five_pi_div_six
  -- 原稿第 272 行「故 A = max|Λ|」未给由单调性推到全体实数的做法，下面的周期归约与三段分情形为推断：
  -- 周期性把 t 移到 [0, π) 内的 y
  have hper : Function.Periodic lobachevsky π := lobachevsky_add_pi
  obtain ⟨y, ⟨hy0, hyπ⟩, hsy⟩ := hper.exists_mem_Ico₀ hpi t
  rw [hsy, abs_le]
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 (π / 6) := ⟨le_refl 0, by linarith⟩
  have hAmem : π / 6 ∈ Set.Icc 0 (π / 6) := ⟨by linarith, le_refl _⟩
  rcases le_total y (π / 6) with h1 | h1
  · -- y ∈ [0, π/6]：Λ 单调递增，Λ 0 = 0
    have hymem : y ∈ Set.Icc 0 (π / 6) := ⟨hy0, h1⟩
    have hle0 := lobachevsky_monotoneOn h0mem hymem hy0
    have hleA := lobachevsky_monotoneOn hymem hAmem h1
    rw [lobachevsky_zero] at hle0
    constructor <;> linarith
  · rcases le_total y (5 * π / 6) with h2 | h2
    · -- y ∈ [π/6, 5π/6]：Λ 单调递减，端点为 Λ(π/6) 与 Λ(5π/6) = -Λ(π/6)
      have hfmem : π / 6 ∈ Set.Icc (π / 6) (5 * π / 6) := ⟨le_refl _, by linarith⟩
      have h5mem : 5 * π / 6 ∈ Set.Icc (π / 6) (5 * π / 6) := ⟨by linarith, le_refl _⟩
      have hymem : y ∈ Set.Icc (π / 6) (5 * π / 6) := ⟨h1, h2⟩
      have hup := lobachevsky_antitoneOn hfmem hymem h1
      have hlow := lobachevsky_antitoneOn hymem h5mem h2
      constructor <;> linarith
    · -- y ∈ [5π/6, π)：Λ 单调递增，Λ(5π/6) = -Λ(π/6)，Λ π = 0
      have h5mem : 5 * π / 6 ∈ Set.Icc (5 * π / 6) π := ⟨le_refl _, by linarith⟩
      have hπmem : π ∈ Set.Icc (5 * π / 6) π := ⟨by linarith, le_refl _⟩
      have hymem : y ∈ Set.Icc (5 * π / 6) π := ⟨h2, hyπ.le⟩
      have hlow := lobachevsky_monotoneOn_high h5mem hymem h2
      have hup := lobachevsky_monotoneOn_high hymem hπmem hyπ.le
      rw [lobachevsky_pi] at hup
      constructor <;> linarith

/-! ### 唯一性：三条性质确定 Λ -/

/-- 连续、在 0 处为 0、在 $\sin t \ne 0$ 处满足导数公式的函数只有 Λ 一个。
所以只改坏 `lobachevsky` 的定义、不改 `continuous_lobachevsky`、`lobachevsky_zero`、
`hasDerivAt_lobachevsky` 这三条陈述，三条里一定有证不过的。
这个保证以导数公式 $-\log\lvert 2\sin t\rvert$ 本身写对为前提：定义与导数公式一起写错时，
本定理照样成立，要靠与原稿逐字对照来抓。 -/
theorem eq_lobachevsky_of_hasDerivAt (f : ℝ → ℝ) (hc : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ t : ℝ, Real.sin t ≠ 0 → HasDerivAt f (-Real.log |2 * Real.sin t|) t) :
    f = lobachevsky := by
  have hcount : {t : ℝ | Real.sin t = 0}.Countable := by
    refine (Set.countable_range (fun n : ℤ => (n : ℝ) * π)).mono ?_
    intro t ht
    have ht' : Real.sin t = 0 := ht
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ht'
    exact ⟨n, hn⟩
  funext t
  have hFTC : ∫ x in (0 : ℝ)..t, (-Real.log |2 * Real.sin x|) = f t - f 0 :=
    MeasureTheory.integral_eq_of_hasDerivAt_off_countable f (fun x => -Real.log |2 * Real.sin x|)
      hcount hc.continuousOn (fun x hx => hd x (fun h => hx.2 h))
      ((intervalIntegrable_log_abs_two_sin 0 t).neg)
  rw [intervalIntegral.integral_neg, h0] at hFTC
  unfold lobachevsky
  linarith

/-- 见证：`eq_lobachevsky_of_hasDerivAt` 的前提可以满足（Λ 本身满足）。 -/
theorem lobachevsky_satisfies_characterization :
    Continuous lobachevsky ∧ lobachevsky 0 = 0 ∧
      ∀ t : ℝ, Real.sin t ≠ 0 → HasDerivAt lobachevsky (-Real.log |2 * Real.sin t|) t := by
  exact ⟨continuous_lobachevsky, lobachevsky_zero, fun _ ht => hasDerivAt_lobachevsky ht⟩

end LinearVolumeBound
