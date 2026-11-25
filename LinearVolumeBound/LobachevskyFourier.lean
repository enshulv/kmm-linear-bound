module

public import LinearVolumeBound.Lobachevsky
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Λ 的 Fourier 展开

原稿第 230 行定义径向正则化 Lobachevsky 函数
$$\Lambda_\rho(t) = \frac12 \sum_{n \ge 1} \frac{\rho^n \sin(2nt)}{n^2},\qquad 0 \le \rho \le 1,$$
第 233 行说「显然 $\Lambda_1 = \Lambda$」，即
$$\Lambda(t) = \frac12 \sum_{n \ge 1} \frac{\sin(2nt)}{n^2}.$$
第 4 节第 276、278 行用它算 $B = \Lambda(\pi/3)$ 与 $C = \Lambda(\pi/4)$ 的级数，第 4' 节第 346 行用它的交错级数。

原稿第 233 行只说「显然」，没有给证明，所以本文件的证法不受原稿约束。这一处登记在
`docs/证明分析/推断登记.md`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real
open MeasureTheory intervalIntegral Filter Topology

/-! ### 证明用的辅助引理（Abel 求和路线） -/

/-- 本模块内部：`sin` 的零点是可数集，所以几乎处处 `sin w ≠ 0`。 -/
private theorem ae_sin_ne_zero_fourier : ∀ᵐ w ∂(volume : Measure ℝ), Real.sin w ≠ 0 := by
  have hc : {w : ℝ | Real.sin w = 0}.Countable := by
    refine (Set.countable_range (fun n : ℤ => (n : ℝ) * π)).mono ?_
    intro w hw
    have hw' : Real.sin w = 0 := hw
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hw'
    exact ⟨n, hn⟩
  filter_upwards [hc.ae_notMem volume] with w hw
  exact hw

/-- 本模块内部：$\lvert r e^{2it}\rvert = r$（$r\ge0$）。 -/
private theorem abel_norm_point {r : ℝ} (hr0 : 0 ≤ r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr0]

/-- 本模块内部：$(re^{2it})^{n+1}/(n+1)$ 的实部是 $r^{n+1}\cos(2(n+1)t)/(n+1)$。 -/
private theorem abel_re_term {r : ℝ} (t : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) ^ (n + 1) /
        ((n : ℂ) + 1)).re =
      r ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := by
  have hpow : ((r : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) ^ (n + 1) =
      ((r ^ (n + 1) : ℝ) : ℂ) * Complex.exp (((2 * ((n : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  have hden : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hpow, hden, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- 本模块内部：$\lvert 1 - re^{2it}\rvert^2 = 1 - 2r\cos 2t + r^2$。 -/
private theorem abel_norm_sq {r : ℝ} (t : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * r * Real.cos (2 * t) + r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * t)

/-- 本模块内部：$\sum_{n\ge0} r^{n+1}\cos(2(n+1)t)/(n+1) = -\tfrac12\log(1-2r\cos 2t+r^2)$（$0\le r<1$）。 -/
private theorem abel_hasSum_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasSum (fun n : ℕ => r ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1))
      (-(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * t) + r ^ 2)) := by
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = (r : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  have hz : ‖z‖ < 1 := by
    rw [hzdef, abel_norm_point hr0 t]
    exact hr1
  have hterm : ∀ n : ℕ, (z ^ (n + 1) / ((n : ℂ) + 1)).re =
      r ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := fun n => by
    rw [hzdef]
    exact abel_re_term t n
  have hN : ‖1 - z‖ ^ 2 = 1 - 2 * r * Real.cos (2 * t) + r ^ 2 := by
    rw [hzdef]
    exact abel_norm_sq t
  have hlog : Real.log (1 - 2 * r * Real.cos (2 * t) + r ^ 2) = 2 * Real.log ‖1 - z‖ := by
    rw [← hN, Real.log_pow]
    norm_num
  have hval : (-Complex.log (1 - z)).re =
      -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * t) + r ^ 2) := by
    rw [Complex.neg_re, Complex.log_re, hlog]
    ring
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)
  rw [hval] at h
  have hfun : (fun n : ℕ => r ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)) =
      fun n : ℕ => (z ^ (n + 1) / ((n : ℂ) + 1)).re :=
    funext fun n => (hterm n).symm
  rw [hfun]
  exact h

/-- 本模块内部：控制级数 $\sum 1/(n+1)^2$ 可和。 -/
private theorem abel_summable_inv_sq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  exact h.congr fun n => by simp

/-- 本模块内部：$0\le r\le 1$ 时，Abel 项的模不超过 $1/(n+1)^2$。 -/
private theorem abel_norm_term_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : ℝ) (n : ℕ) :
    ‖r ^ (n + 1) * (Real.sin y / (2 * ((n : ℝ) + 1) ^ 2))‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have hd : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hp : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0 hr1
  have hs : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
  have h2 : |Real.sin y / (2 * ((n : ℝ) + 1) ^ 2)| ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1) ^ 2),
      div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_le_mul_of_nonneg_right hs hd.le, abs_nonneg (Real.sin y)]
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hr0 _)]
  calc r ^ (n + 1) * ‖Real.sin y / (2 * ((n : ℝ) + 1) ^ 2)‖
      ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul hp (by rw [Real.norm_eq_abs]; exact h2) (norm_nonneg _) zero_le_one
    _ = 1 / ((n : ℝ) + 1) ^ 2 := one_mul _

/-- 本模块内部：Abel 项 $r^{n+1}\sin(2(n+1)t)/(2(n+1)^2)$ 的级数绝对收敛（$0\le r\le1$）。 -/
private theorem abel_summable_term {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) :
    Summable (fun n : ℕ =>
      r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))) :=
  Summable.of_norm_bounded abel_summable_inv_sq (fun n => abel_norm_term_le hr0 hr1 _ n)

/-- 本模块内部：$s\mapsto\sum_{n\ge0} r^{n+1}\sin(2(n+1)s)/(2(n+1)^2)$ 在 $t$ 处的导数是
$-\tfrac12\log(1-2r\cos 2t+r^2)$（$0\le r<1$）。 -/
private theorem abel_hasDerivAt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑' n : ℕ,
        r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * s) / (2 * ((n : ℝ) + 1) ^ 2)))
      (-(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * t) + r ^ 2)) t := by
  have hu : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)
  have hg : ∀ (n : ℕ) (y : ℝ), HasDerivAt
      (fun s : ℝ => r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * s) / (2 * ((n : ℝ) + 1) ^ 2)))
      (r ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1)) y := by
    intro n y
    have hlin : HasDerivAt (fun s : ℝ => 2 * ((n : ℝ) + 1) * s) (2 * ((n : ℝ) + 1)) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * ((n : ℝ) + 1))
    have hd := ((hlin.sin).div_const (2 * ((n : ℝ) + 1) ^ 2)).const_mul (r ^ (n + 1))
    convert hd using 1
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hg': ∀ (n : ℕ) (y : ℝ),
      ‖r ^ (n + 1) * Real.cos (2 * ((n : ℝ) + 1) * y) / ((n : ℝ) + 1)‖ ≤ r ^ (n + 1) := by
    intro n y
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hp : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
    have hc : |Real.cos (2 * ((n : ℝ) + 1) * y)| ≤ 1 := Real.abs_cos_le_one _
    rw [norm_div, norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hn.le, Real.norm_eq_abs,
      div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (hc.trans hn1) hp
  have hg0 : Summable (fun n : ℕ =>
      r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))) :=
    abel_summable_term hr0 hr1.le t
  exact (hasDerivAt_tsum hu hg hg' hg0 t).congr_deriv (abel_hasSum_cos hr0 hr1 t).tsum_eq

/-- 本模块内部：$0<r<1$ 时 $1-2r\cos 2w+r^2>0$，因为它不小于 $(1-r)^2$。 -/
private theorem abel_N_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (w : ℝ) :
    0 < 1 - 2 * r * Real.cos (2 * w) + r ^ 2 := by
  have hc := Real.cos_le_one (2 * w)
  have hrc : 0 ≤ r * (1 - Real.cos (2 * w)) := mul_nonneg hr0 (by linarith)
  have hsq : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  nlinarith

/-- 本模块内部：固定 $0\le r<1$ 时，$w\mapsto -\tfrac12\log(1-2r\cos 2w+r^2)$ 连续。 -/
private theorem abel_cont {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun w : ℝ => -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2)) :=
  Continuous.mul continuous_const
    (Continuous.log (by fun_prop) (fun w => (abel_N_pos hr0 hr1 w).ne'))

/-- 本模块内部：$\sum_{n\ge0} r^{n+1}\sin(2(n+1)t)/(2(n+1)^2)$ 等于
$\int_0^t -\tfrac12\log(1-2r\cos 2w+r^2)\,dw$（$\tfrac12<r<1$）。 -/
private theorem abel_tsum_eq_integral {r : ℝ} (hr : 1 / 2 < r ∧ r < 1) (t : ℝ) :
    ∑' n : ℕ, r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2)) =
      ∫ w in (0 : ℝ)..t, -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2) := by
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hFTC : ∫ w in (0 : ℝ)..t, -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2) =
      (∑' n : ℕ, r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))) -
        ∑' n : ℕ, r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * 0) / (2 * ((n : ℝ) + 1) ^ 2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => abel_hasDerivAt hr0 hr.2 x)
      ((abel_cont hr0 hr.2).intervalIntegrable 0 t)
  have h0 : ∑' n : ℕ, r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * 0) / (2 * ((n : ℝ) + 1) ^ 2)) = 0 := by
    simp
  rw [h0, sub_zero] at hFTC
  exact hFTC.symm

/-- 本模块内部：$\lvert -\tfrac12\log(1-2r\cos 2w+r^2)\rvert\le\lvert\log\lvert 2\sin w\rvert\rvert+\log 2$，
当 $\tfrac12<r\le1$ 且 $\sin w\ne0$。 -/
private theorem abel_norm_log_le {r w : ℝ} (hr : 1 / 2 < r) (hr1 : r ≤ 1) (hs : Real.sin w ≠ 0) :
    ‖-(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2)‖ ≤
      |(Real.log |2 * Real.sin w|)| + Real.log 2 := by
  have hs2 : 0 < Real.sin w ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have hc2 : Real.cos (2 * w) = 1 - 2 * Real.sin w ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq w]
  have hN : 1 - 2 * r * Real.cos (2 * w) + r ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin w ^ 2 := by
    rw [hc2]
    ring
  have hlow : 2 * Real.sin w ^ 2 ≤ 1 - 2 * r * Real.cos (2 * w) + r ^ 2 := by
    rw [hN]
    nlinarith [sq_nonneg (1 - r), mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * r - 2) hs2.le]
  have hupper : 1 - 2 * r * Real.cos (2 * w) + r ^ 2 ≤ 4 := by
    have hcos : -1 ≤ Real.cos (2 * w) := Real.neg_one_le_cos _
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ Real.cos (2 * w) + 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - r) (by linarith : (0 : ℝ) ≤ r + 3)]
  have hpos : 0 < 1 - 2 * r * Real.cos (2 * w) + r ^ 2 := by
    linarith [hlow, mul_pos two_pos hs2]
  have hL1 : Real.log (2 * Real.sin w ^ 2) ≤ Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2) :=
    Real.log_le_log (mul_pos two_pos hs2) hlow
  have hL2 : Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2) ≤ Real.log 4 :=
    Real.log_le_log hpos hupper
  have hA : Real.log (2 * Real.sin w ^ 2) = 2 * Real.log |2 * Real.sin w| - Real.log 2 := by
    have h1 : 2 * Real.sin w ^ 2 = (2 * Real.sin w) ^ 2 / 2 := by ring
    rw [h1, Real.log_div (pow_ne_zero 2 (mul_ne_zero two_ne_zero hs)) two_ne_zero, Real.log_pow,
      Real.log_abs]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log |2 * Real.sin w|), abs_nonneg (Real.log |2 * Real.sin w|)]
  · linarith [le_abs_self (-Real.log |2 * Real.sin w|), abs_neg (Real.log |2 * Real.sin w|),
      abs_nonneg (Real.log |2 * Real.sin w|)]

/-- 本模块内部：$\int_0^t -\tfrac12\log(1-2r\cos 2w+r^2)\,dw\to\Lambda(t)$，$r\to1^-$（控制收敛）。 -/
private theorem abel_tendsto_integral (t : ℝ) :
    Tendsto
      (fun r : ℝ => ∫ w in (0 : ℝ)..t, -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (lobachevsky t)) := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hbound_int : IntervalIntegrable (fun w : ℝ => |(Real.log |2 * Real.sin w|)| + Real.log 2)
      volume 0 t :=
    ((intervalIntegrable_log_abs_two_sin 0 t).abs).add intervalIntegrable_const
  have hlim : lobachevsky t = ∫ w in (0 : ℝ)..t, -Real.log |2 * Real.sin w| := by
    unfold lobachevsky
    rw [intervalIntegral.integral_neg]
  rw [hlim]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun w : ℝ => |(Real.log |2 * Real.sin w|)| + Real.log 2) ?_ ?_ hbound_int ?_
  · filter_upwards [hev] with r hr
    exact (abel_cont (by linarith [hr.1]) hr.2).aestronglyMeasurable
  · filter_upwards [hev] with r hr
    filter_upwards [ae_sin_ne_zero_fourier] with w hw _
    exact abel_norm_log_le hr.1 hr.2.le hw
  · filter_upwards [ae_sin_ne_zero_fourier] with w hw _
    have hc2 : Real.cos (2 * w) = 1 - 2 * Real.sin w ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq w]
    have hsq : (1 : ℝ) - 2 * 1 * (1 - 2 * Real.sin w ^ 2) + 1 ^ 2 = (2 * Real.sin w) ^ 2 := by
      ring
    have hne : (1 : ℝ) - 2 * 1 * Real.cos (2 * w) + 1 ^ 2 ≠ 0 := by
      rw [hc2, hsq]
      exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hw)
    have hcont : ContinuousAt
        (fun r : ℝ => -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2)) 1 :=
      continuousAt_const.mul (ContinuousAt.log (by fun_prop) hne)
    have hval : -(1 / 2) * Real.log ((1 : ℝ) - 2 * 1 * Real.cos (2 * w) + 1 ^ 2) =
        -Real.log |2 * Real.sin w| := by
      rw [hc2, hsq, Real.log_pow, ← Real.log_abs (2 * Real.sin w)]
      norm_num
      ring
    have h1 : Tendsto
        (fun r : ℝ => -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 (-(1 / 2) * Real.log ((1 : ℝ) - 2 * 1 * Real.cos (2 * w) + 1 ^ 2))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval] at h1
    exact h1

/-- 本模块内部：Abel 项的级数 $\sum_{n\ge0} r^{n+1}c_n$ 在 $r\to1^-$ 时收敛到 $\sum_{n\ge0}c_n$（级数版控制收敛）。 -/
private theorem abel_tendsto_tsum (t : ℝ) :
    Tendsto
      (fun r : ℝ => ∑' n : ℕ,
        r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑' n : ℕ, Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))) := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have h := tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝[<] (1 : ℝ))
    (f := fun (r : ℝ) (n : ℕ) =>
      r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2)))
    (g := fun n : ℕ =>
      (1 : ℝ) ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2)))
    (bound := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) abel_summable_inv_sq ?_ ?_
  · simpa only [one_pow, one_mul] using h
  · intro k
    have hc : Continuous (fun r : ℝ =>
        r ^ (k + 1) * (Real.sin (2 * ((k : ℝ) + 1) * t) / (2 * ((k : ℝ) + 1) ^ 2))) := by
      fun_prop
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [hev] with r hr k
    exact abel_norm_term_le (by linarith [hr.1]) hr.2.le _ k

/-! ### 主定理 -/

/-- Λ 的 Fourier 展开 $\Lambda(t) = \frac12\sum_{n\ge1}\sin(2nt)/n^2$（原稿第 230、233 行，$\Lambda_1 = \Lambda$）。
求和下标 `n : ℕ` 对应原稿的 $n+1$。 -/
theorem hasSum_lobachevsky (t : ℝ) :
    HasSum (fun n : ℕ => Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))
      (lobachevsky t) := by
  -- 证法：Abel 求和。对 $0\le r<1$，$S_r(t)=\sum_{n\ge0}r^{n+1}\sin(2(n+1)t)/(2(n+1)^2)$ 逐项可导，
  -- 导数是 $-\tfrac12\log(1-2r\cos 2t+r^2)$（$\log(1-z)$ 的幂级数取实部），由微积分基本定理写成积分。
  -- 令 $r\to1^-$：左边由级数版控制收敛收敛到目标级数，右边由区间积分的控制收敛收敛到 $\Lambda(t)$。
  have hsum : Summable (fun n : ℕ => Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2)) := by
    refine Summable.of_norm_bounded abel_summable_inv_sq (fun n => ?_)
    have h := abel_norm_term_le (r := 1) zero_le_one le_rfl (2 * ((n : ℝ) + 1) * t) n
    simpa only [one_pow, one_mul] using h
  have hEq : (fun r : ℝ => ∫ w in (0 : ℝ)..t, -(1 / 2) * Real.log (1 - 2 * r * Real.cos (2 * w) + r ^ 2))
      =ᶠ[𝓝[<] (1 : ℝ)]
      (fun r : ℝ => ∑' n : ℕ,
        r ^ (n + 1) * (Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact (abel_tsum_eq_integral hr t).symm
  have hI := Tendsto.congr' hEq (abel_tendsto_integral t)
  have heq := tendsto_nhds_unique (abel_tendsto_tsum t) hI
  rw [← heq]
  exact hsum.hasSum

end LinearVolumeBound
