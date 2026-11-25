module

public import LinearVolumeBound.Lobachevsky
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 另解（交叉验证）：Λ 三点有理界的初等积分估计

**不是原稿的论证。** 原稿第 276 至 278 行用 Λ 的 Fourier 级数与交错级数证这些界，主线照原稿写在
`LinearVolumeBound/LobachevskyBounds.lean`。本文件用 $\sin$、$\cos$ 的 Taylor 界夹住被积函数再积分，
得到同样的六个界，只用来交叉验证，不参与主线、不进外部验证报告正文。
保留理由见 `.agents/notes/implemented/方法/偏离原稿的旧证法留作交叉验证.md`，
做法摘要见 `docs/证明分析/另解记录.md` 第 1 条。
-/

@[expose] public section

namespace LinearVolumeBound.Alt

open Real

section Helpers

open MeasureTheory intervalIntegral

/-! #### 数值端点：$\pi$、$\log 2$、$\log(\pi/3)$、$\log(\pi/2)$ 的有理界 -/

/-- 本模块内部：$\pi$ 的有理界，取自 Mathlib 的 `Real.pi_gt_d4`、`Real.pi_lt_d4`。 -/
private theorem pi_bounds : (6283 / 2000 : ℝ) < π ∧ π < 3927 / 1250 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- 本模块内部：$\log 2$ 的有理界，取自 Mathlib 的 `Real.log_two_gt_d9`、`Real.log_two_lt_d9`。 -/
private theorem log_two_bounds :
    (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 69315 / 100000 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- 本模块内部：$\log(\pi/3)\ge 23/500$，由 $\exp$ 的十项级数估计（`Real.exp_bound`）得到。 -/
private theorem log_pi_div_three_ge : (23 / 500 : ℝ) ≤ Real.log (π / 3) := by
  have hpi := pi_bounds.1
  rw [Real.le_log_iff_exp_le (show (0 : ℝ) < π / 3 by positivity)]
  have h := @Real.exp_bound (23 / 500) (by norm_num) 10 (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- 本模块内部：$\log(\pi/3)\le 47/1000$，由 $\exp$ 的十项级数估计得到。 -/
private theorem log_pi_div_three_le : Real.log (π / 3) ≤ 47 / 1000 := by
  have hpi := pi_bounds.2
  rw [Real.log_le_iff_le_exp (show (0 : ℝ) < π / 3 by positivity)]
  have h := @Real.exp_bound (47 / 1000) (by norm_num) 10 (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- 本模块内部：$\log(\pi/2)\ge 903/2000$，由 $\exp$ 的十项级数估计得到。 -/
private theorem log_pi_div_two_ge : (903 / 2000 : ℝ) ≤ Real.log (π / 2) := by
  have hpi := pi_bounds.1
  rw [Real.le_log_iff_exp_le (show (0 : ℝ) < π / 2 by positivity)]
  have h := @Real.exp_bound (903 / 2000) (by norm_num) 10 (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- 本模块内部：$\log(\pi/2)\le 4517/10000$，由 $\exp$ 的十项级数估计得到。 -/
private theorem log_pi_div_two_le : Real.log (π / 2) ≤ 4517 / 10000 := by
  have hpi := pi_bounds.2
  rw [Real.log_le_iff_le_exp (show (0 : ℝ) < π / 2 by positivity)]
  have h := @Real.exp_bound (4517 / 10000) (by norm_num) 10 (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-! #### 单点夹逼：$0<w\le1$ 时 $\log\lvert 2\sin w\rvert$ 的上下界 -/

/-- 本模块内部：$\sin w\le w-w^3/6+w^5/100$。 -/
private theorem sin_le_cubic_upper {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Real.sin w ≤ w - w ^ 3 / 6 + w ^ 5 / 100 := by
  have h := Real.sin_bound (x := w) (by rw [abs_of_pos hw]; exact hw1)
  rw [abs_of_pos hw] at h
  linarith [(abs_le.1 h).2]

/-- 本模块内部：$\delta=1-\sin w/w$ 落在 $[0,w^2/6]$。 -/
private theorem one_sub_sin_div_mem {w : ℝ} (hw : 0 < w) :
    0 ≤ 1 - Real.sin w / w ∧ 1 - Real.sin w / w ≤ w ^ 2 / 6 := by
  constructor
  · have h : Real.sin w / w ≤ 1 := (div_le_one hw).2 (Real.sin_le hw.le)
    linarith
  · have h : 1 - w ^ 2 / 6 ≤ Real.sin w / w := by
      rw [le_div_iff₀ hw, show (1 - w ^ 2 / 6) * w = w - w ^ 3 / 6 by ring]
      exact (Real.sin_gt_sub_cube hw).le
    linarith

/-- 本模块内部：$\log(\sin w/w)\le -w^2/6+w^4/100$（$0<w\le1$）。 -/
private theorem log_sin_div_le {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Real.log (Real.sin w / w) ≤ -(w ^ 2 / 6) + w ^ 4 / 100 := by
  have hs : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw (by linarith [Real.pi_gt_three])
  have hpos : 0 < Real.sin w / w := div_pos hs hw
  have h1 : Real.sin w / w ≤ 1 - w ^ 2 / 6 + w ^ 4 / 100 := by
    rw [div_le_iff₀ hw,
      show (1 - w ^ 2 / 6 + w ^ 4 / 100) * w = w - w ^ 3 / 6 + w ^ 5 / 100 by ring]
    exact sin_le_cubic_upper hw hw1
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- 本模块内部：$\log(\sin w/w)\ge -(w^2/6+w^4/72+w^6/648+w^8/648)$（$0<w\le1$）。
对数用 `Real.abs_log_sub_add_sum_range_le` 展开到三项，余项由 $\delta\le w^2/6\le 1/6$ 控制。 -/
private theorem log_sin_div_ge {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    -(w ^ 2 / 6 + w ^ 4 / 72 + w ^ 6 / 648 + w ^ 8 / 648) ≤ Real.log (Real.sin w / w) := by
  obtain ⟨h0, h1⟩ := one_sub_sin_div_mem hw
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - Real.sin w / w := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = w ^ 2 / 6 := ⟨_, rfl⟩
  have hx : Real.sin w / w = 1 - δ := by rw [hδ]; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact h0
  have hδa : δ ≤ a := by rw [hδ, ha]; exact h1
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha6 : a ≤ 1 / 6 := by
    rw [ha]
    nlinarith
  have hδ1 : |δ| < 1 := by
    rw [abs_of_nonneg hδ0]
    linarith
  have hser := Real.abs_log_sub_add_sum_range_le hδ1 3
  rw [abs_of_nonneg hδ0] at hser
  have hS : ∑ i ∈ Finset.range 3, δ ^ (i + 1) / ((i : ℝ) + 1) = δ + δ ^ 2 / 2 + δ ^ 3 / 3 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hS] at hser
  have hlow := (abs_le.1 hser).1
  have hpos : 0 < 1 - δ := by linarith
  have herr : δ ^ (3 + 1) / (1 - δ) ≤ 2 * a ^ 4 := by
    rw [div_le_iff₀ hpos]
    have h4 : δ ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hδ0 hδa 4
    have h5 : 0 ≤ a ^ 4 := by positivity
    have h6 : 0 ≤ 1 - δ - 1 / 2 := by linarith
    norm_num
    nlinarith [mul_nonneg h5 h6]
  have hsq : δ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hδ0 hδa 2
  have hcu : δ ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hδ0 hδa 3
  have key : -(a + a ^ 2 / 2 + a ^ 3 / 3 + 2 * a ^ 4) ≤ Real.log (1 - δ) := by
    linarith
  have e : w ^ 2 / 6 + w ^ 4 / 72 + w ^ 6 / 648 + w ^ 8 / 648
      = a + a ^ 2 / 2 + a ^ 3 / 3 + 2 * a ^ 4 := by
    rw [ha]
    ring
  rw [hx, e]
  exact key

/-- 本模块内部：$0<w\le1$ 时 $\log\lvert 2\sin w\rvert=\log2+\log w+\log(\sin w/w)$。 -/
private theorem log_abs_two_sin_eq {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Real.log |2 * Real.sin w| = Real.log 2 + Real.log w + Real.log (Real.sin w / w) := by
  have hs : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw (by linarith [Real.pi_gt_three])
  rw [abs_of_pos (mul_pos two_pos hs), Real.log_mul two_ne_zero hs.ne',
    Real.log_div hs.ne' hw.ne']
  ring

/-- 本模块内部：被积函数在 $0<w\le1$ 上的上界。 -/
private theorem log_abs_two_sin_le {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Real.log |2 * Real.sin w| ≤ Real.log 2 + Real.log w - w ^ 2 / 6 + w ^ 4 / 100 := by
  rw [log_abs_two_sin_eq hw hw1]
  linarith [log_sin_div_le hw hw1]

/-- 本模块内部：被积函数在 $0<w\le1$ 上的下界。 -/
private theorem log_abs_two_sin_ge {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Real.log 2 + Real.log w - w ^ 2 / 6 - w ^ 4 / 72 - w ^ 6 / 648 - w ^ 8 / 648
      ≤ Real.log |2 * Real.sin w| := by
  rw [log_abs_two_sin_eq hw hw1]
  linarith [log_sin_div_ge hw hw1]

/-! #### 多项式与对数部分的积分 -/

/-- 本模块内部：$\log 2+\log x$ 在 $[0,t]$ 上可积。 -/
private theorem ii_log_shift (t : ℝ) :
    IntervalIntegrable (fun x : ℝ => Real.log 2 + Real.log x) volume 0 t :=
  intervalIntegrable_const.add intervalIntegrable_log'

/-- 本模块内部：$x^n/k$ 在 $[0,t]$ 上可积。 -/
private theorem ii_pow_div (n : ℕ) (k t : ℝ) :
    IntervalIntegrable (fun x : ℝ => x ^ n / k) volume 0 t :=
  (by fun_prop : Continuous fun x : ℝ => x ^ n / k).intervalIntegrable 0 t

/-- 本模块内部：$\int_0^t x^n/k\,dx=t^{n+1}/((n+1)k)$。 -/
private theorem integral_pow_div (n : ℕ) (k t : ℝ) :
    ∫ x in (0 : ℝ)..t, x ^ n / k = t ^ (n + 1) / ((n + 1) * k) := by
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega : n + 1 ≠ 0), sub_zero,
    div_div]

/-- 本模块内部：$\int_0^t(\log2+\log x)\,dx=t\log(2t)-t$（$t>0$）。 -/
private theorem integral_log_shift {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..t, (Real.log 2 + Real.log x) = t * Real.log (2 * t) - t := by
  rw [intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log, Real.log_mul two_ne_zero ht.ne']
  simp only [smul_eq_mul, sub_zero, zero_mul, add_zero]
  ring

/-- 本模块内部：上界被积函数在 $[0,t]$ 上的积分（闭式）。 -/
private theorem integral_up_poly {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..t, (Real.log 2 + Real.log x - x ^ 2 / 6 + x ^ 4 / 100) =
      t * Real.log (2 * t) - t - t ^ 3 / 18 + t ^ 5 / 500 := by
  rw [intervalIntegral.integral_add ((ii_log_shift t).sub (ii_pow_div 2 6 t))
      (ii_pow_div 4 100 t),
    intervalIntegral.integral_sub (ii_log_shift t) (ii_pow_div 2 6 t),
    integral_log_shift ht, integral_pow_div, integral_pow_div]
  ring

/-- 本模块内部：下界被积函数在 $[0,t]$ 上的积分（闭式）。 -/
private theorem integral_low_poly {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..t, (Real.log 2 + Real.log x - x ^ 2 / 6 - x ^ 4 / 72 - x ^ 6 / 648
      - x ^ 8 / 648) =
      t * Real.log (2 * t) - t - (t ^ 3 / 18 + t ^ 5 / 360 + t ^ 7 / 4536 + t ^ 9 / 5832) := by
  have hB2 := (ii_log_shift t).sub (ii_pow_div 2 6 t)
  have hB4 := hB2.sub (ii_pow_div 4 72 t)
  have hB6 := hB4.sub (ii_pow_div 6 648 t)
  rw [intervalIntegral.integral_sub hB6 (ii_pow_div 8 648 t),
    intervalIntegral.integral_sub hB4 (ii_pow_div 6 648 t),
    intervalIntegral.integral_sub hB2 (ii_pow_div 4 72 t),
    intervalIntegral.integral_sub (ii_log_shift t) (ii_pow_div 2 6 t),
    integral_log_shift ht, integral_pow_div, integral_pow_div, integral_pow_div,
    integral_pow_div]
  ring

/-! #### $\Lambda$ 的多项式夹逼（$0<t\le1$） -/

/-- 本模块内部：$\Lambda(t)$ 的下界。 -/
private theorem lobachevsky_ge_poly {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t - t * Real.log (2 * t) + t ^ 3 / 18 - t ^ 5 / 500 ≤ lobachevsky t := by
  have hUp : IntervalIntegrable
      (fun x : ℝ => Real.log 2 + Real.log x - x ^ 2 / 6 + x ^ 4 / 100) volume 0 t :=
    ((ii_log_shift t).sub (ii_pow_div 2 6 t)).add (ii_pow_div 4 100 t)
  have hmono : ∫ x in (0 : ℝ)..t, Real.log |2 * Real.sin x| ≤
      ∫ x in (0 : ℝ)..t, (Real.log 2 + Real.log x - x ^ 2 / 6 + x ^ 4 / 100) :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht0.le (intervalIntegrable_log_abs_two_sin 0 t)
      hUp (fun x hx => log_abs_two_sin_le hx.1 (by linarith [hx.2]))
  rw [integral_up_poly ht0] at hmono
  unfold lobachevsky
  linarith

/-- 本模块内部：$\Lambda(t)$ 的上界。 -/
private theorem lobachevsky_le_poly {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    lobachevsky t ≤
      t - t * Real.log (2 * t) + t ^ 3 / 18 + t ^ 5 / 360 + t ^ 7 / 4536 + t ^ 9 / 5832 := by
  have hLo : IntervalIntegrable
      (fun x : ℝ => Real.log 2 + Real.log x - x ^ 2 / 6 - x ^ 4 / 72 - x ^ 6 / 648
        - x ^ 8 / 648) volume 0 t :=
    ((((ii_log_shift t).sub (ii_pow_div 2 6 t)).sub (ii_pow_div 4 72 t)).sub
      (ii_pow_div 6 648 t)).sub (ii_pow_div 8 648 t)
  have hmono : ∫ x in (0 : ℝ)..t, (Real.log 2 + Real.log x - x ^ 2 / 6 - x ^ 4 / 72
      - x ^ 6 / 648 - x ^ 8 / 648) ≤ ∫ x in (0 : ℝ)..t, Real.log |2 * Real.sin x| :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht0.le hLo
      (intervalIntegrable_log_abs_two_sin 0 t)
      (fun x hx => log_abs_two_sin_ge hx.1 (by linarith [hx.2]))
  rw [integral_low_poly ht0] at hmono
  unfold lobachevsky
  linarith

/-! #### $\Lambda(3\pi/8)$ 的积分表示与夹逼 -/

/-- 本模块内部：$\Lambda(3\pi/8)=\int_0^{\pi/8}\log(2\cos t)\,dt$。
由 $\Lambda(\pi/2)=0$ 与换元 $w=\pi/2-t$ 得到。 -/
private theorem lobachevsky_three_pi_div_eight_eq :
    lobachevsky (3 * π / 8) = ∫ x in (0 : ℝ)..(π / 8), Real.log (2 * Real.cos x) := by
  have hpi2 : ∫ w in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin w| = 0 := by
    have h := lobachevsky_pi_div_two
    unfold lobachevsky at h
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_abs_two_sin 0 (3 * π / 8))
    (intervalIntegrable_log_abs_two_sin (3 * π / 8) (π / 2))
  have hL : lobachevsky (3 * π / 8) = ∫ w in (3 * π / 8)..(π / 2), Real.log |2 * Real.sin w| := by
    unfold lobachevsky
    linarith
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun w => Real.log |2 * Real.sin w|) (π / 2) (a := 0) (b := π / 8)
  have e1 : π / 2 - π / 8 = 3 * π / 8 := by ring
  have e2 : π / 2 - 0 = π / 2 := by ring
  rw [e1, e2] at hcomp
  rw [hL, ← hcomp]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ π / 8 by positivity)] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hc : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.sin_pi_div_two_sub, abs_of_pos (mul_pos two_pos hc)]

/-- 本模块内部：$\int_0^v(\log2-x^2/2+\tfrac5{96}x^4)\,dx=v\log2-v^3/6+v^5/96$。 -/
private theorem integral_cos_poly (v : ℝ) :
    ∫ x in (0 : ℝ)..v, (Real.log 2 - x ^ 2 / 2 + 5 / 96 * x ^ 4) =
      v * Real.log 2 - v ^ 3 / 6 + v ^ 5 / 96 := by
  have hA : IntervalIntegrable (fun x : ℝ => Real.log 2 - x ^ 2 / 2) volume 0 v :=
    intervalIntegrable_const.sub (ii_pow_div 2 2 v)
  have hB : IntervalIntegrable (fun x : ℝ => 5 / 96 * x ^ 4) volume 0 v :=
    (by fun_prop : Continuous fun x : ℝ => 5 / 96 * x ^ 4).intervalIntegrable 0 v
  rw [intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_sub intervalIntegrable_const (ii_pow_div 2 2 v),
    intervalIntegral.integral_const, integral_pow_div, intervalIntegral.integral_const_mul,
    integral_pow]
  simp only [smul_eq_mul]
  ring

/-- 本模块内部：$0\le x\le\pi/8$ 时 $\log(2\cos x)\le\log2-x^2/2+\tfrac5{96}x^4$。 -/
private theorem log_two_cos_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 8) :
    Real.log (2 * Real.cos x) ≤ Real.log 2 - x ^ 2 / 2 + 5 / 96 * x ^ 4 := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  have hxa : |x| ≤ 1 := by
    rw [abs_of_nonneg h0]
    linarith
  have hc : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hb := Real.cos_bound hxa
  rw [abs_of_nonneg h0] at hb
  have hcu : Real.cos x ≤ 1 - x ^ 2 / 2 + 5 / 96 * x ^ 4 := by
    linarith [(abs_le.1 hb).2]
  have hl := Real.log_le_sub_one_of_pos hc
  rw [Real.log_mul two_ne_zero hc.ne']
  linarith

/-- 本模块内部：$0\le x\le\pi/8$ 时 $1/2\le\log(2\cos x)$。 -/
private theorem half_le_log_two_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 8) :
    (1 / 2 : ℝ) ≤ Real.log (2 * Real.cos x) := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  have hxb : x ≤ 2 / 5 := by linarith
  have hx2 : x ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hxb 2
  have hcos : 9 / 10 ≤ Real.cos x := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc : 0 < Real.cos x := by linarith
  have hinv : (Real.cos x)⁻¹ ≤ 10 / 9 := by
    have h := inv_anti₀ (show (0 : ℝ) < 9 / 10 by norm_num) hcos
    norm_num at h ⊢
    linarith
  have hl := Real.one_sub_inv_le_log_of_pos hc
  have hl2 := log_two_bounds.1
  rw [Real.log_mul two_ne_zero hc.ne']
  linarith

/-- 本模块内部：$\log(2\cos x)$ 在 $[0,\pi/8]$ 上可积。 -/
private theorem intervalIntegrable_log_two_cos :
    IntervalIntegrable (fun x : ℝ => Real.log (2 * Real.cos x)) volume 0 (π / 8) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.log
  · exact (by fun_prop : Continuous fun x : ℝ => 2 * Real.cos x).continuousOn
  · intro x hx
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ π / 8 by positivity)] at hx
    have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    exact (mul_pos two_pos hc).ne'

end Helpers

/-! ### $A = \Lambda(\pi/6)$ -/

theorem one_half_lt_lobachevsky_pi_div_six_alt : 1 / 2 < lobachevsky (π / 6) := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  have ht0 : 0 < π / 6 := by positivity
  have h := lobachevsky_ge_poly ht0 (by linarith)
  have e : 2 * (π / 6) = π / 3 := by ring
  rw [e] at h
  have hm : π / 6 * Real.log (π / 3) ≤ π / 6 * (47 / 1000) :=
    mul_le_mul_of_nonneg_left log_pi_div_three_le ht0.le
  have h3 : (6283 / 12000 : ℝ) ^ 3 ≤ (π / 6) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h5 : (π / 6) ^ 5 ≤ (3927 / 7500 : ℝ) ^ 5 :=
    pow_le_pow_left₀ ht0.le (by linarith) 5
  linarith

theorem lobachevsky_pi_div_six_lt_alt : lobachevsky (π / 6) < 51 / 100 := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  have ht0 : 0 < π / 6 := by positivity
  have h := lobachevsky_le_poly ht0 (by linarith)
  have e : 2 * (π / 6) = π / 3 := by ring
  rw [e] at h
  have hm : π / 6 * (23 / 500) ≤ π / 6 * Real.log (π / 3) :=
    mul_le_mul_of_nonneg_left log_pi_div_three_ge ht0.le
  have h3 : (π / 6) ^ 3 ≤ (3927 / 7500 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le (by linarith) 3
  have h5 : (π / 6) ^ 5 ≤ (3927 / 7500 : ℝ) ^ 5 := pow_le_pow_left₀ ht0.le (by linarith) 5
  have h7 : (π / 6) ^ 7 ≤ (3927 / 7500 : ℝ) ^ 7 := pow_le_pow_left₀ ht0.le (by linarith) 7
  have h9 : (π / 6) ^ 9 ≤ (3927 / 7500 : ℝ) ^ 9 := pow_le_pow_left₀ ht0.le (by linarith) 9
  linarith

/-! ### $C = \Lambda(\pi/4)$ -/

/-- 第 4' 节（第 346 行）的下界。 -/
theorem four_ninths_lt_lobachevsky_pi_div_four_alt : 4 / 9 < lobachevsky (π / 4) := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  have ht0 : 0 < π / 4 := by positivity
  have h := lobachevsky_ge_poly ht0 (by linarith)
  have e : 2 * (π / 4) = π / 2 := by ring
  rw [e] at h
  have hm : π / 4 * Real.log (π / 2) ≤ π / 4 * (4517 / 10000) :=
    mul_le_mul_of_nonneg_left log_pi_div_two_le ht0.le
  have h3 : (6283 / 8000 : ℝ) ^ 3 ≤ (π / 4) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h5 : (π / 4) ^ 5 ≤ (3927 / 5000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ ht0.le (by linarith) 5
  linarith

theorem lobachevsky_pi_div_four_lt_alt : lobachevsky (π / 4) < 23 / 50 := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  have ht0 : 0 < π / 4 := by positivity
  have h := lobachevsky_le_poly ht0 (by linarith)
  have e : 2 * (π / 4) = π / 2 := by ring
  rw [e] at h
  have hm : π / 4 * (903 / 2000) ≤ π / 4 * Real.log (π / 2) :=
    mul_le_mul_of_nonneg_left log_pi_div_two_ge ht0.le
  have h3 : (π / 4) ^ 3 ≤ (3927 / 5000 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le (by linarith) 3
  have h5 : (π / 4) ^ 5 ≤ (3927 / 5000 : ℝ) ^ 5 := pow_le_pow_left₀ ht0.le (by linarith) 5
  have h7 : (π / 4) ^ 7 ≤ (3927 / 5000 : ℝ) ^ 7 := pow_le_pow_left₀ ht0.le (by linarith) 7
  have h9 : (π / 4) ^ 9 ≤ (3927 / 5000 : ℝ) ^ 9 := pow_le_pow_left₀ ht0.le (by linarith) 9
  linarith

/-! ### $\Lambda(3\pi/8)$ -/

/-- 第 4' 节（第 346 行）的下界。 -/
theorem three_sixteenths_lt_lobachevsky_three_pi_div_eight_alt :
    3 / 16 < lobachevsky (3 * π / 8) := by
  rw [lobachevsky_three_pi_div_eight_eq]
  have hv0 : (0 : ℝ) ≤ π / 8 := by positivity
  have hmono : ∫ x in (0 : ℝ)..(π / 8), (1 / 2 : ℝ) ≤
      ∫ x in (0 : ℝ)..(π / 8), Real.log (2 * Real.cos x) :=
    intervalIntegral.integral_mono_on hv0 intervalIntegrable_const
      intervalIntegrable_log_two_cos (fun x hx => half_le_log_two_cos hx.1 hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [Real.pi_gt_three]

theorem lobachevsky_three_pi_div_eight_lt_alt : lobachevsky (3 * π / 8) < 263 / 1000 := by
  rw [lobachevsky_three_pi_div_eight_eq]
  obtain ⟨hpi1, hpi2⟩ := pi_bounds
  obtain ⟨-, hl2b⟩ := log_two_bounds
  have hv0 : (0 : ℝ) ≤ π / 8 := by positivity
  have hpoly : IntervalIntegrable
      (fun x : ℝ => Real.log 2 - x ^ 2 / 2 + 5 / 96 * x ^ 4) MeasureTheory.volume 0 (π / 8) :=
    (intervalIntegrable_const.sub (ii_pow_div 2 2 (π / 8))).add
      ((by fun_prop : Continuous fun x : ℝ => 5 / 96 * x ^ 4).intervalIntegrable 0 (π / 8))
  have hmono : ∫ x in (0 : ℝ)..(π / 8), Real.log (2 * Real.cos x) ≤
      ∫ x in (0 : ℝ)..(π / 8), (Real.log 2 - x ^ 2 / 2 + 5 / 96 * x ^ 4) :=
    intervalIntegral.integral_mono_on hv0 intervalIntegrable_log_two_cos hpoly
      (fun x hx => log_two_cos_le hx.1 hx.2)
  rw [integral_cos_poly] at hmono
  have hm : π / 8 * Real.log 2 ≤ π / 8 * (69315 / 100000) :=
    mul_le_mul_of_nonneg_left hl2b.le hv0
  have h3 : (6283 / 16000 : ℝ) ^ 3 ≤ (π / 8) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h5 : (π / 8) ^ 5 ≤ (3927 / 10000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hv0 (by linarith) 5
  linarith

/-! ### 余项估计的望远镜证法（`tsum_tail_le` 的交叉验证） -/

/-- 本模块内部：$2/(a+3)^3 \le 1/(3a^2) - 1/(3(a+3)^2)$（$a > 0$），即 $f(x)=2/(3x+1)^3$ 在 $x$ 处的值不超过
$\int_{x-1}^{x} f$ 的显式原函数差，供 `partial_tail_le` 的望远镜求和用。 -/
private lemma tail_step_aux (a : ℝ) (ha : 0 < a) :
    2 / (a + 3) ^ 3 ≤ 1 / (3 * a ^ 2) - 1 / (3 * (a + 3) ^ 2) := by
  have key : 1 / (3 * a ^ 2) - 1 / (3 * (a + 3) ^ 2) = (2 * a + 3) / (a ^ 2 * (a + 3) ^ 2) := by
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a + 3)) (show (0 : ℝ) ≤ 9 * a + 9 by linarith)]

private lemma tail_term_le (i : ℕ) :
    2 / (3 * (((i + 1 : ℕ) : ℝ) + 3) + 1) ^ 3 ≤
      1 / (3 * (3 * ((i : ℝ) + 3) + 1) ^ 2) - 1 / (3 * (3 * (((i + 1 : ℕ) : ℝ) + 3) + 1) ^ 2) := by
  have e : 3 * (((i + 1 : ℕ) : ℝ) + 3) + 1 = 3 * ((i : ℝ) + 3) + 1 + 3 := by
    push_cast
    ring
  rw [e]
  exact tail_step_aux (3 * ((i : ℝ) + 3) + 1) (by positivity)

private lemma partial_tail_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 / (3 * ((i : ℝ) + 3) + 1) ^ 3 ≤ 2 / 10 ^ 3 + 1 / (3 * 10 ^ 2) := by
  rcases n with _ | N
  · norm_num
  · rw [Finset.sum_range_succ']
    have hv := Finset.sum_le_sum (s := Finset.range N)
      (fun i (_ : i ∈ Finset.range N) => tail_term_le i)
    rw [Finset.sum_range_sub'] at hv
    have hN : 0 ≤ 1 / (3 * (3 * (((N : ℕ) : ℝ) + 3) + 1) ^ 2) := by positivity
    generalize 1 / (3 * (3 * (((N : ℕ) : ℝ) + 3) + 1) ^ 2) = vN at hv hN
    norm_num at hv ⊢
    linarith

private lemma summable_tail_aux : Summable (fun n : ℕ => 2 / (3 * ((n : ℝ) + 3) + 1) ^ 3) :=
  summable_of_sum_range_le (fun n => by positivity) partial_tail_le

/-- `tsum_tail_le` 的陈述，证法为望远镜求和；主线 `LobachevskyBounds.lean` 的证法为积分比较。 -/
theorem tsum_tail_le_alt :
    Summable (fun j : ℕ => 2 / (3 * ((j : ℝ) + 3) + 1) ^ 3) ∧
      ∑' j : ℕ, 2 / (3 * ((j : ℝ) + 3) + 1) ^ 3 ≤ 2 / 10 ^ 3 + 1 / (3 * 10 ^ 2) :=
  ⟨summable_tail_aux, Real.tsum_le_of_sum_range_le (fun n => by positivity) partial_tail_le⟩

end LinearVolumeBound.Alt
