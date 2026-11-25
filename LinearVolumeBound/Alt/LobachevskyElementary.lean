module

public import LinearVolumeBound.Lobachevsky

/-!
# 另解（交叉验证）：Λ 基本性质的两条旧证法

**不是原稿的论证。** 主线照原稿写在 `LinearVolumeBound/Lobachevsky.lean`：
$\int_0^\pi \log(2\sin t)\,dt = 0$ 由倍角公式推出（原稿第 183 行），$A = \max\lvert\Lambda\rvert$ 由导数
$\Lambda' = -\log\lvert 2\sin t\rvert$ 的符号推出（原稿第 272 行）。本文件收录两条旧证法：前者直接引用
Mathlib 的 `integral_log_sin_zero_pi`，后者用被积函数的符号估计积分。只用来交叉验证，不参与主线、
不进外部验证报告正文。保留理由见 `.agents/notes/implemented/方法/偏离原稿的旧证法留作交叉验证.md`。
`abs_lobachevsky_le_alt` 的周期性仍取主线的 `lobachevsky_add_pi`，所以它只替换了 $\lvert\Lambda\rvert$ 界本身的证法。
-/

@[expose] public section

namespace LinearVolumeBound.Alt

open Real MeasureTheory intervalIntegral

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

/-- 旧证法：$\int_0^\pi \log\lvert 2\sin w\rvert\,dw = 0$，直接引用 Mathlib 的 `integral_log_sin_zero_pi`。 -/
theorem integral_log_abs_two_sin_zero_pi_alt :
    ∫ w in (0 : ℝ)..π, Real.log |2 * Real.sin w| = 0 := by
  have hae : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Set.uIoc (0 : ℝ) π →
      Real.log |2 * Real.sin w| = Real.log 2 + Real.log (Real.sin w) := by
    filter_upwards [ae_sin_ne_zero] with w hw _
    rw [Real.log_abs, Real.log_mul two_ne_zero hw]
  have hi : IntervalIntegrable (fun w => Real.log (Real.sin w)) volume 0 π :=
    intervalIntegrable_log_sin
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (intervalIntegrable_const (c := Real.log 2)) hi,
    intervalIntegral.integral_const, integral_log_sin_zero_pi]
  simp only [sub_zero, smul_eq_mul]
  ring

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

/-- 旧证法：$\lvert\Lambda(t)\rvert \le \Lambda(\pi/6)$。第一步用被积函数在三段上的符号估计积分，第二步用周期性把任一点移到 $[0,\pi)$。 -/
theorem abs_lobachevsky_le_alt (t : ℝ) : |lobachevsky t| ≤ lobachevsky (π / 6) := by
  have hA : 0 < lobachevsky (π / 6) := lobachevsky_pi_div_six_pos
  -- 第一步：[0, π] 上每一点都不超过 Λ(π/6)
  have hup_pi : ∀ s : ℝ, 0 ≤ s → s ≤ π → lobachevsky s ≤ lobachevsky (π / 6) := by
    intro s hs0 hsπ
    rcases le_total s (π / 6) with h1 | h1
    · have hsub := lobachevsky_sub s (π / 6)
      have hint : ∫ w in s..(π / 6), Real.log |2 * Real.sin w| ≤ 0 := by
        apply integral_nonpos_of_le h1
        intro u hu
        obtain ⟨hl, hr⟩ := sin_mem_small (le_trans hs0 hu.1) hu.2
        exact log_abs_two_sin_nonpos hl hr
      linarith
    · rcases le_total s (5 * π / 6) with h2 | h2
      · have hsub := lobachevsky_sub (π / 6) s
        have hint : 0 ≤ ∫ w in (π / 6)..s, Real.log |2 * Real.sin w| := by
          apply intervalIntegral.integral_nonneg h1
          intro u hu
          exact log_abs_two_sin_nonneg (half_le_sin_mid hu.1 (le_trans hu.2 h2))
        linarith
      · have hsub := lobachevsky_sub s π
        rw [lobachevsky_pi] at hsub
        have hint : ∫ w in s..π, Real.log |2 * Real.sin w| ≤ 0 := by
          apply integral_nonpos_of_le hsπ
          intro u hu
          obtain ⟨hl, hr⟩ := sin_mem_high (le_trans h2 hu.1) hu.2
          exact log_abs_two_sin_nonpos hl hr
        linarith
  -- 第二步：周期性把任一点移到 [0, π)
  have hper : Function.Periodic lobachevsky π := lobachevsky_add_pi
  have hup : ∀ s : ℝ, lobachevsky s ≤ lobachevsky (π / 6) := by
    intro s
    obtain ⟨y, hy, hsy⟩ := hper.exists_mem_Ico₀ Real.pi_pos s
    rw [hsy]
    exact hup_pi y hy.1 hy.2.le
  have hneg := hup (-t)
  rw [lobachevsky_neg] at hneg
  rw [abs_le]
  constructor
  · linarith [hup t]
  · exact hup t

end LinearVolumeBound.Alt
