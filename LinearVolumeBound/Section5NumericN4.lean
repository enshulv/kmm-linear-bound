module

public import LinearVolumeBound.Section5NumericCore
public import LinearVolumeBound.Section5Defs

/-!
# 第 5 节命题 5.1(3) 的数值辅助：三角函数与 $\Lambda$ 的有理界（辅助引理名以 `s5n4_` 开头）

供 `Section5Band.lean` 使用，三类内容：

1. 正弦、余弦在 $\lvert x\rvert\le1$ 上的十项 Taylor 界，由 `Complex.exp_bound` 经 $\exp(ix)$ 得到。
2. 有理点上 $\Lambda$ 的两侧界：展开式的九项部分和加余项（`s5c_lobPartial_nine`、`s5c_rem_le`），
   $\log(2\theta)$ 写成 $k\log2+\log y$，再用 `s5a_series_le_log`、`s5a_log_le_series` 夹住 $\log y$。
3. 正弦的有界形式：$[0,1]$ 上直接用 Taylor 界，$[1/4,1]$ 上用 $\sin2y=2\sin y\cos y$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 正弦、余弦的十项 Taylor 界 -/

/-- $\exp(ix)$ 的十项部分和的误差界（`Complex.exp_bound`，$n=10$）。 -/
theorem s5n4_exp_I_bound {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - ∑ m ∈ range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖
      ≤ |x| ^ 10 * (11 / 36288000) := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (n := 10)
    (by rw [hn]; exact hx) (by norm_num)
  rw [hn] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

/-- $\lvert\sin x-P_s(x)\rvert\le 1/3000000$，$P_s$ 是到 $x^9$ 的 Taylor 多项式，$\lvert x\rvert\le1$。 -/
theorem s5n4_sin_taylor10 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)| ≤ 1 / 3000000 := by
  have h := s5n4_exp_I_bound hx
  have him := Complex.abs_im_le_norm (Complex.exp ((x : ℂ) * Complex.I) -
    ∑ m ∈ range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))
  have hsin : (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
  have hS : (∑ m ∈ range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
    simp [Finset.sum_range_succ, Nat.factorial, Complex.mul_im, pow_succ]
    ring
  rw [Complex.sub_im, hsin, hS] at him
  have hb : |x| ^ 10 * (11 / 36288000) ≤ 1 / 3000000 := by
    have h10 : |x| ^ 10 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    nlinarith
  exact him.trans (h.trans hb)

/-- $\lvert\cos x-P_c(x)\rvert\le 1/3000000$，$P_c$ 是到 $x^8$ 的 Taylor 多项式，$\lvert x\rvert\le1$。 -/
theorem s5n4_cos_taylor10 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| ≤ 1 / 3000000 := by
  have h := s5n4_exp_I_bound hx
  have hre := Complex.abs_re_le_norm (Complex.exp ((x : ℂ) * Complex.I) -
    ∑ m ∈ range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))
  have hcos : (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
  have hS : (∑ m ∈ range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
    simp [Finset.sum_range_succ, Nat.factorial, Complex.mul_re, pow_succ]
    ring
  rw [Complex.sub_re, hcos, hS] at hre
  have hb : |x| ^ 10 * (11 / 36288000) ≤ 1 / 3000000 := by
    have h10 : |x| ^ 10 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    nlinarith
  exact hre.trans (h.trans hb)

/-- 正弦的有界形式：$0\le x\le1$ 时 $P_s(x)-\varepsilon\le\sin x\le P_s(x)+\varepsilon$。 -/
theorem s5n4_sin_bnd {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - 1 / 3000000 ≤ Real.sin x ∧
      Real.sin x ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) + 1 / 3000000 := by
  have h := s5n4_sin_taylor10 (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- 余弦的有界形式：$0\le x\le1$ 时 $P_c(x)-\varepsilon\le\cos x\le P_c(x)+\varepsilon$。 -/
theorem s5n4_cos_bnd {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - 1 / 3000000 ≤ Real.cos x ∧
      Real.cos x ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) + 1 / 3000000 := by
  have h := s5n4_cos_taylor10 (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- 倍角界：$0\le y\le1$，且两个下界因子非负时，$\sin 2y$ 夹在 $2(P_s-\varepsilon)(P_c-\varepsilon)$
与 $2(P_s+\varepsilon)(P_c+\varepsilon)$ 之间。 -/
theorem s5n4_sin_two_bnd {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (hA : 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - 1 / 3000000)
    (hB : 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - 1 / 3000000) :
    2 * ((y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - 1 / 3000000) *
        ((1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - 1 / 3000000) ≤
      Real.sin (2 * y) ∧
    Real.sin (2 * y) ≤
      2 * ((y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) + 1 / 3000000) *
        ((1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) + 1 / 3000000) := by
  rw [Real.sin_two_mul]
  obtain ⟨hs1, hs2⟩ := s5n4_sin_bnd h0 h1
  obtain ⟨hc1, hc2⟩ := s5n4_cos_bnd h0 h1
  have hs0 : 0 ≤ Real.sin y := hA.trans hs1
  have hc0 : 0 ≤ Real.cos y := hB.trans hc1
  constructor
  · have := mul_le_mul hs1 hc1 hB hs0
    linarith
  · have := mul_le_mul hs2 hc2 hc0 (by linarith)
    linarith

/-! ### 余切的平方界 -/

/-- $\sin x>1/3$ 时 $\cot^2x<8$（$\cot^2x=(1-\sin^2x)/\sin^2x$，$9\sin^2x>1$）。 -/
theorem s5n4_cot_sq_lt {x : ℝ} (hs : 1 / 3 < Real.sin x) : Real.cot x ^ 2 < 8 := by
  have hpos : 0 < Real.sin x := by linarith
  rw [Real.cot_eq_cos_div_sin, div_pow, div_lt_iff₀ (by positivity)]
  have h := Real.sin_sq_add_cos_sq x
  nlinarith

/-! ### 对数的拆分与 $\Lambda$ 的有理界 -/

/-- $x=y\cdot2^k$ 时 $\log x=\log y+k\log2$。 -/
theorem s5n4_log_split {x y : ℝ} (hy : 0 < y) (k : ℤ) (h : x = y * 2 ^ k) :
    Real.log x = Real.log y + k * Real.log 2 := by
  rw [h, Real.log_mul hy.ne' (zpow_ne_zero _ two_ne_zero), Real.log_zpow]

/-- 有理点上 $\Lambda$ 的两侧界（九项部分和加余项）；$\log(2\theta)$ 留作原子。 -/
theorem s5n4_lob_rat {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 3 / 2) :
    θ - θ * Real.log (2 * θ) + (1 / 18 * θ ^ 3 + 1 / 900 * θ ^ 5 + 1 / 19845 * θ ^ 7 +
        1 / 340200 * θ ^ 9 + 1 / 5145525 * θ ^ 11 + 691 / 49804004250 * θ ^ 13 +
        2 / 1915538625 * θ ^ 15 + 3617 / 44287253010000 * θ ^ 17 +
        43867 / 6665459527101375 * θ ^ 19) ≤ lobachevsky θ ∧
      lobachevsky θ ≤ θ - θ * Real.log (2 * θ) + (1 / 18 * θ ^ 3 + 1 / 900 * θ ^ 5 +
        1 / 19845 * θ ^ 7 + 1 / 340200 * θ ^ 9 + 1 / 5145525 * θ ^ 11 +
        691 / 49804004250 * θ ^ 13 + 2 / 1915538625 * θ ^ 15 + 3617 / 44287253010000 * θ ^ 17 +
        43867 / 6665459527101375 * θ ^ 19) +
        3 * θ * (θ / 3.14159265) ^ (2 * 9 + 2) / ((((9 : ℕ) : ℝ) + 1) * (2 * ((9 : ℕ) : ℝ) + 3)) := by
  have hπ := s5a_pi_gt
  have hθπ : θ < π := by linarith
  have hpi2 : θ ≤ π / 2 := by linarith
  have hlow := lobPartial_le_lobachevsky 9 h0 hθπ
  have hup := lobachevsky_le_lobPartial_add 9 h0 hpi2
  have hR := s5c_rem_le 9 h0.le
  rw [s5c_lobPartial_nine] at hlow hup
  constructor
  · linarith
  · linarith


/-- 有理点 $\theta=1287/1250$ 上的两侧界：$347887\cdot10^{-6}<\Lambda(\theta)<347892\cdot10^{-6}$。 -/
theorem s5n4_lob_1296 :
    (347887 / 1000000 : ℝ) < lobachevsky (1287 / 1250 : ℝ) ∧
      lobachevsky (1287 / 1250 : ℝ) < 347892 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (1287 / 1250 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (1287 / 1250 : ℝ)) (y := (1287 / 1250 : ℝ)) (by norm_num) (1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (1287 / 1250 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (1287 / 1250 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_neg (show (1 : ℝ) - (1287 / 1250 : ℝ) < 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=3927/10000$ 上的两侧界：$490934\cdot10^{-6}<\Lambda(\theta)<490939\cdot10^{-6}$。 -/
theorem s5n4_lob_3927 :
    (490934 / 1000000 : ℝ) < lobachevsky (3927 / 10000 : ℝ) ∧
      lobachevsky (3927 / 10000 : ℝ) < 490939 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (3927 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (3927 / 10000 : ℝ)) (y := (3927 / 5000 : ℝ)) (by norm_num) (0 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (3927 / 5000 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (3927 / 5000 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (3927 / 5000 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=6347/10000$ 上的两侧界：$497615\cdot10^{-6}<\Lambda(\theta)<497620\cdot10^{-6}$。 -/
theorem s5n4_lob_6347 :
    (497615 / 1000000 : ℝ) < lobachevsky (6347 / 10000 : ℝ) ∧
      lobachevsky (6347 / 10000 : ℝ) < 497620 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (6347 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (6347 / 10000 : ℝ)) (y := (6347 / 5000 : ℝ)) (by norm_num) (0 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (6347 / 5000 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (6347 / 5000 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_neg (show (1 : ℝ) - (6347 / 5000 : ℝ) < 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=11907/10000$ 上的两侧界：$254172\cdot10^{-6}<\Lambda(\theta)<254177\cdot10^{-6}$。 -/
theorem s5n4_lob_11907 :
    (254172 / 1000000 : ℝ) < lobachevsky (11907 / 10000 : ℝ) ∧
      lobachevsky (11907 / 10000 : ℝ) < 254177 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (11907 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (11907 / 10000 : ℝ)) (y := (11907 / 10000 : ℝ)) (by norm_num) (1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (11907 / 10000 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (11907 / 10000 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_neg (show (1 : ℝ) - (11907 / 10000 : ℝ) < 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=6659/10000$ 上的两侧界：$491649\cdot10^{-6}<\Lambda(\theta)<491654\cdot10^{-6}$。 -/
theorem s5n4_lob_6659 :
    (491649 / 1000000 : ℝ) < lobachevsky (6659 / 10000 : ℝ) ∧
      lobachevsky (6659 / 10000 : ℝ) < 491654 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (6659 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (6659 / 10000 : ℝ)) (y := (6659 / 5000 : ℝ)) (by norm_num) (0 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (6659 / 5000 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (6659 / 5000 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_neg (show (1 : ℝ) - (6659 / 5000 : ℝ) < 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=14029/10000$ 上的两侧界：$115583\cdot10^{-6}<\Lambda(\theta)<115588\cdot10^{-6}$。 -/
theorem s5n4_lob_14029 :
    (115583 / 1000000 : ℝ) < lobachevsky (14029 / 10000 : ℝ) ∧
      lobachevsky (14029 / 10000 : ℝ) < 115588 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (14029 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (14029 / 10000 : ℝ)) (y := (14029 / 20000 : ℝ)) (by norm_num) (2 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (14029 / 20000 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (14029 / 20000 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (14029 / 20000 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=6903/10000$ 上的两侧界：$486116\cdot10^{-6}<\Lambda(\theta)<486121\cdot10^{-6}$。 -/
theorem s5n4_lob_6903 :
    (486116 / 1000000 : ℝ) < lobachevsky (6903 / 10000 : ℝ) ∧
      lobachevsky (6903 / 10000 : ℝ) < 486121 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (6903 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (6903 / 10000 : ℝ)) (y := (6903 / 10000 : ℝ)) (by norm_num) (1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (6903 / 10000 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (6903 / 10000 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (6903 / 10000 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=22/100$ 上的两侧界：$401205\cdot10^{-6}<\Lambda(\theta)<401210\cdot10^{-6}$。 -/
theorem s5n4_lob_022 :
    (401205 / 1000000 : ℝ) < lobachevsky (22 / 100 : ℝ) ∧
      lobachevsky (22 / 100 : ℝ) < 401210 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (22 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (22 / 100 : ℝ)) (y := (22 / 25 : ℝ)) (by norm_num) (-1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (22 / 25 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (22 / 25 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (22 / 25 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=3046/10000$ 上的两侧界：$457133\cdot10^{-6}<\Lambda(\theta)<457138\cdot10^{-6}$。 -/
theorem s5n4_lob_3046 :
    (457133 / 1000000 : ℝ) < lobachevsky (3046 / 10000 : ℝ) ∧
      lobachevsky (3046 / 10000 : ℝ) < 457138 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (3046 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (3046 / 10000 : ℝ)) (y := (1523 / 1250 : ℝ)) (by norm_num) (-1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (1523 / 1250 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (1523 / 1250 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_neg (show (1 : ℝ) - (1523 / 1250 : ℝ) < 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=105/1000$ 上的两侧界：$268930\cdot10^{-6}<\Lambda(\theta)<268935\cdot10^{-6}$。 -/
theorem s5n4_lob_105 :
    (268930 / 1000000 : ℝ) < lobachevsky (105 / 1000 : ℝ) ∧
      lobachevsky (105 / 1000 : ℝ) < 268935 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (105 / 1000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (105 / 1000 : ℝ)) (y := (21 / 25 : ℝ)) (by norm_num) (-2 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (21 / 25 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (21 / 25 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (21 / 25 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=208/1000$ 上的两侧界：$390928\cdot10^{-6}<\Lambda(\theta)<390933\cdot10^{-6}$。 -/
theorem s5n4_lob_208 :
    (390928 / 1000000 : ℝ) < lobachevsky (208 / 1000 : ℝ) ∧
      lobachevsky (208 / 1000 : ℝ) < 390933 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (208 / 1000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (208 / 1000 : ℝ)) (y := (104 / 125 : ℝ)) (by norm_num) (-1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (104 / 125 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (104 / 125 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (104 / 125 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=104/1000$ 上的两侧界：$267363\cdot10^{-6}<\Lambda(\theta)<267368\cdot10^{-6}$。 -/
theorem s5n4_lob_104 :
    (267363 / 1000000 : ℝ) < lobachevsky (104 / 1000 : ℝ) ∧
      lobachevsky (104 / 1000 : ℝ) < 267368 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (104 / 1000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (104 / 1000 : ℝ)) (y := (104 / 125 : ℝ)) (by norm_num) (-2 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (104 / 125 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (104 / 125 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (104 / 125 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=21/100$ 上的两侧界：$392688\cdot10^{-6}<\Lambda(\theta)<392693\cdot10^{-6}$。 -/
theorem s5n4_lob_21 :
    (392688 / 1000000 : ℝ) < lobachevsky (21 / 100 : ℝ) ∧
      lobachevsky (21 / 100 : ℝ) < 392693 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (21 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (21 / 100 : ℝ)) (y := (21 / 25 : ℝ)) (by norm_num) (-1 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (21 / 25 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (21 / 25 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_pos (show (1 : ℝ) - (21 / 25 : ℝ) > 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-- 有理点 $\theta=1309/10000$ 上的两侧界：$306451\cdot10^{-6}<\Lambda(\theta)<306456\cdot10^{-6}$。 -/
theorem s5n4_lob_1309 :
    (306451 / 1000000 : ℝ) < lobachevsky (1309 / 10000 : ℝ) ∧
      lobachevsky (1309 / 10000 : ℝ) < 306456 / 1000000 := by
  have hk := s5n4_lob_rat (θ := (1309 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hlog := s5n4_log_split (x := 2 * (1309 / 10000 : ℝ)) (y := (1309 / 1250 : ℝ)) (by norm_num) (-2 : ℤ) (by norm_num)
  have hL := s5a_series_le_log (y := (1309 / 1250 : ℝ)) 18 (by norm_num [abs_lt])
  have hU := s5a_log_le_series (y := (1309 / 1250 : ℝ)) 18 (by norm_num [abs_lt])
  rw [hlog] at hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [abs_of_neg (show (1 : ℝ) - (1309 / 1250 : ℝ) < 0 by norm_num)] at hL hU
  norm_num [Finset.sum_range_succ] at hL hU hk ⊢
  constructor <;> linarith [hk.1, hk.2, hL, hU, hl2, hl2']

/-! ### 正弦的有界与根的符号 -/

theorem s5n4_sin_pi_div_eight_gt : 1 / 3 < Real.sin (π / 8) := by
  have h := Real.sin_gt_sub_cube (x := π / 8) (by positivity)
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have hx : π / 8 ≤ 3927 / 10000 := by linarith
  have hx0 : 0 ≤ π / 8 := by positivity
  have h3 : (π / 8) ^ 3 ≤ (3927 / 10000) ^ 3 := pow_le_pow_left₀ hx0 hx 3
  norm_num at h3
  linarith

/-- 中间值：$h(s)=2a\sin^2(s+t)-\sin s$ 在 $\mathrm{lo}$ 处为正、在 $\mathrm{hi}$ 处为负，则区间内有根。 -/
theorem s5n4_ivt {t lo hi : ℝ} (hle : lo ≤ hi)
    (hlo : 0 < 2 * aConst * Real.sin (lo + t) ^ 2 - Real.sin lo)
    (hhi : 2 * aConst * Real.sin (hi + t) ^ 2 - Real.sin hi < 0) :
    ∃ r ∈ Set.Ioo lo hi, 2 * aConst * Real.sin (r + t) ^ 2 = Real.sin r := by
  have hc : ContinuousOn (fun s : ℝ => 2 * aConst * Real.sin (s + t) ^ 2 - Real.sin s)
      (Set.Icc lo hi) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun s : ℝ => 2 * aConst * Real.sin (s + t) ^ 2 - Real.sin s) hi)
      ((fun s : ℝ => 2 * aConst * Real.sin (s + t) ^ 2 - Real.sin s) lo) := ⟨hhi, hlo⟩
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hle hc hmem
  exact ⟨r, hr, by simp only at hr0; linarith⟩

/-- 若 $S\ge L_q\ge0$、$s_0\le U_s<2\cdot1.214\cdot L_q^2$，则 $2aS^2-s_0>0$（$a>1.214$）。 -/
theorem s5n4_h_pos {a S s0 Lq Us : ℝ} (ha : 1214 / 1000 < a) (hS : Lq ≤ S) (hL : 0 ≤ Lq)
    (hs0 : s0 ≤ Us) (hnum : Us < 2 * (1214 / 1000) * Lq ^ 2) : 0 < 2 * a * S ^ 2 - s0 := by
  have h1 : Lq ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hL hS 2
  have h2 : 2 * (1214 / 1000) * Lq ^ 2 ≤ 2 * a * S ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha.le) (sq_nonneg S)]
  linarith

/-- 若 $0\le S\le U_q$、$L_0\le s_0$、$2\cdot1.215\cdot U_q^2<L_0$，则 $2aS^2-s_0<0$（$a<1.215$）。 -/
theorem s5n4_h_neg {a S s0 Uq L0 : ℝ} (ha : a < 1215 / 1000) (hS : S ≤ Uq) (hS0 : 0 ≤ S)
    (hs0 : L0 ≤ s0) (hnum : 2 * (1215 / 1000) * Uq ^ 2 < L0) : 2 * a * S ^ 2 - s0 < 0 := by
  have h1 : S ^ 2 ≤ Uq ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have h2 : 2 * a * S ^ 2 ≤ 2 * (1215 / 1000) * Uq ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha.le) (sq_nonneg S)]
  linarith

/-- 根的左端点：$h(2112/1000)>0$（$t=\pi/8$）。 -/
theorem s5n4_root_2112_pos :
    0 < 2 * aConst * Real.sin (2112 / 1000 + π / 8) ^ 2 - Real.sin (2112 / 1000) := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (2112 / 1000 + π / 8) = Real.sin (7 * π / 8 - 2112 / 1000) := by
    rw [show (2112 / 1000 + π / 8 : ℝ) = π - (7 * π / 8 - 2112 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (63689 / 100000) ≤ Real.sin (7 * π / 8 - 2112 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 63689 / 100000) (by norm_num) (by norm_num)
  have e2 : Real.sin (2112 / 1000) = Real.sin (π - 2112 / 1000) := (Real.sin_pi_sub _).symm
  have hs2 : Real.sin (π - 2112 / 1000) ≤ Real.sin (1287 / 1250) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hh := s5n4_sin_two_bnd (y := 5148 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (2 * (5148 / 10000 : ℝ)) = 1287 / 1250 by norm_num] at hh
  rw [e1, e2]
  exact s5n4_h_pos ha.1 (hqb.1.trans hq1) (by norm_num) (hs2.trans hh.2) (by norm_num)

/-- 根的右端点：$h(2114/1000)<0$（$t=\pi/8$）。 -/
theorem s5n4_root_2114_neg :
    2 * aConst * Real.sin (2114 / 1000 + π / 8) ^ 2 - Real.sin (2114 / 1000) < 0 := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (2114 / 1000 + π / 8) = Real.sin (7 * π / 8 - 2114 / 1000) := by
    rw [show (2114 / 1000 + π / 8 : ℝ) = π - (7 * π / 8 - 2114 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (7 * π / 8 - 2114 / 1000) ≤ Real.sin (6349 / 10000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 6349 / 10000) (by norm_num) (by norm_num)
  have e2 : Real.sin (2114 / 1000) = Real.sin (π - 2114 / 1000) := (Real.sin_pi_sub _).symm
  have hs2 : Real.sin (2 * (513795 / 1000000)) ≤ Real.sin (π - 2114 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hh := s5n4_sin_two_bnd (y := 513795 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [e1, e2]
  exact s5n4_h_neg ha.2 (hq1.trans hqb.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (hh.1.trans hs2) (by norm_num)

/-- 根的左端点：$h(1951/1000)>0$（$t=\pi/6$）。 -/
theorem s5n4_root_1951_pos :
    0 < 2 * aConst * Real.sin (1951 / 1000 + π / 6) ^ 2 - Real.sin (1951 / 1000) := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (1951 / 1000 + π / 6) = Real.sin (5 * π / 6 - 1951 / 1000) := by
    rw [show (1951 / 1000 + π / 6 : ℝ) = π - (5 * π / 6 - 1951 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (66699 / 100000) ≤ Real.sin (5 * π / 6 - 1951 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 66699 / 100000) (by norm_num) (by norm_num)
  have e2 : Real.sin (1951 / 1000) = Real.sin (π - 1951 / 1000) := (Real.sin_pi_sub _).symm
  have hs2 : Real.sin (π - 1951 / 1000) ≤ Real.sin (2 * (5953 / 10000)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hh := s5n4_sin_two_bnd (y := 5953 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [e1, e2]
  exact s5n4_h_pos ha.1 (hqb.1.trans hq1) (by norm_num) (hs2.trans hh.2) (by norm_num)

/-- 根的右端点：$h(1952/1000)<0$（$t=\pi/6$）。 -/
theorem s5n4_root_1952_neg :
    2 * aConst * Real.sin (1952 / 1000 + π / 6) ^ 2 - Real.sin (1952 / 1000) < 0 := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (1952 / 1000 + π / 6) = Real.sin (5 * π / 6 - 1952 / 1000) := by
    rw [show (1952 / 1000 + π / 6 : ℝ) = π - (5 * π / 6 - 1952 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (5 * π / 6 - 1952 / 1000) ≤ Real.sin (666 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 666 / 1000) (by norm_num) (by norm_num)
  have e2 : Real.sin (1952 / 1000) = Real.sin (π - 1952 / 1000) := (Real.sin_pi_sub _).symm
  have hs2 : Real.sin (2 * (594795 / 1000000)) ≤ Real.sin (π - 1952 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hh := s5n4_sin_two_bnd (y := 594795 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [e1, e2]
  exact s5n4_h_neg ha.2 (hq1.trans hqb.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (hh.1.trans hs2) (by norm_num)

/-- 根的左端点：$h(1403/1000)>0$（$t=\pi/3$）。 -/
theorem s5n4_root_1403_pos :
    0 < 2 * aConst * Real.sin (1403 / 1000 + π / 3) ^ 2 - Real.sin (1403 / 1000) := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (1403 / 1000 + π / 3) = Real.sin (2 * π / 3 - 1403 / 1000) := by
    rw [show (1403 / 1000 + π / 3 : ℝ) = π - (2 * π / 3 - 1403 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (69139 / 100000) ≤ Real.sin (2 * π / 3 - 1403 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 69139 / 100000) (by norm_num) (by norm_num)
  have hh := s5n4_sin_two_bnd (y := 7015 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (2 * (7015 / 10000 : ℝ)) = 1403 / 1000 by norm_num] at hh
  rw [e1]
  exact s5n4_h_pos ha.1 (hqb.1.trans hq1) (by norm_num) hh.2 (by norm_num)

/-- 根的右端点：$h(1404/1000)<0$（$t=\pi/3$）。 -/
theorem s5n4_root_1404_neg :
    2 * aConst * Real.sin (1404 / 1000 + π / 3) ^ 2 - Real.sin (1404 / 1000) < 0 := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (1404 / 1000 + π / 3) = Real.sin (2 * π / 3 - 1404 / 1000) := by
    rw [show (1404 / 1000 + π / 3 : ℝ) = π - (2 * π / 3 - 1404 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (2 * π / 3 - 1404 / 1000) ≤ Real.sin (6904 / 10000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 6904 / 10000) (by norm_num) (by norm_num)
  have hh := s5n4_sin_two_bnd (y := 702 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (2 * (702 / 1000 : ℝ)) = 1404 / 1000 by norm_num] at hh
  rw [e1]
  exact s5n4_h_neg ha.2 (hq1.trans hqb.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hh.1 (by norm_num)

/-- 根的左端点：$h(219/1000)>0$（$t=5\pi/6$）。 -/
theorem s5n4_root_0219_pos :
    0 < 2 * aConst * Real.sin (219 / 1000 + 5 * π / 6) ^ 2 - Real.sin (219 / 1000) := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (219 / 1000 + 5 * π / 6) = Real.sin (π / 6 - 219 / 1000) := by
    rw [show (219 / 1000 + 5 * π / 6 : ℝ) = π - (π / 6 - 219 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (30459 / 100000) ≤ Real.sin (π / 6 - 219 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 30459 / 100000) (by norm_num) (by norm_num)
  have hs0 := s5n4_sin_bnd (x := 219 / 1000) (by norm_num) (by norm_num)
  rw [e1]
  exact s5n4_h_pos ha.1 (hqb.1.trans hq1) (by norm_num) hs0.2 (by norm_num)

/-- 根的右端点：$h(220/1000)<0$（$t=5\pi/6$）。 -/
theorem s5n4_root_0220_neg :
    2 * aConst * Real.sin (220 / 1000 + 5 * π / 6) ^ 2 - Real.sin (220 / 1000) < 0 := by
  have ha := aConst_bounds
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have e1 : Real.sin (220 / 1000 + 5 * π / 6) = Real.sin (π / 6 - 220 / 1000) := by
    rw [show (220 / 1000 + 5 * π / 6 : ℝ) = π - (π / 6 - 220 / 1000) by ring, Real.sin_pi_sub]
  have hq1 : Real.sin (π / 6 - 220 / 1000) ≤ Real.sin (3036 / 10000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hqb := s5n4_sin_bnd (x := 3036 / 10000) (by norm_num) (by norm_num)
  have hs0 := s5n4_sin_bnd (x := 220 / 1000) (by norm_num) (by norm_num)
  rw [e1]
  exact s5n4_h_neg ha.2 (hq1.trans hqb.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs0.1 (by norm_num)

/-! ### $b(s,t)$ 的有理界（表的各行与带的边界） -/

/-- $s\in[2112/1000,2114/1000]$ 时 $b(s,\pi/8)\le1.63$（第 415 行表第一行的上界，取 $s$ 的区间端点夹逼）。 -/
theorem s5n4_bFn_eight_le {s : ℝ} (hs1 : 2112 / 1000 ≤ s) (hs2 : s ≤ 2114 / 1000) :
    bFn s (π / 8) ≤ 163 / 100 := by
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have hpi := Real.pi_pos
  have hA : lobachevsky s ≤ -lobachevsky (1287 / 1250) := by
    have h1 := lobachevsky_pi_sub_neg s
    have h2 := lobachevsky_antitoneOn (show π - s ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (1287 / 1250 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith
  have hB : lobachevsky (π / 8) ≤ lobachevsky (3927 / 10000) :=
    lobachevsky_monotoneOn (show π / 8 ∈ Set.Icc 0 (π / 6) from ⟨by positivity, by linarith⟩)
      (show (3927 / 10000 : ℝ) ∈ Set.Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) (by linarith)
  have hC : -2 * lobachevsky (s + π / 8) ≤ 2 * lobachevsky (6347 / 10000) := by
    have h1 := lobachevsky_antitoneOn (show s + π / 8 ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (25068 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    have h2 := lobachevsky_pi_sub_neg (25068 / 10000 : ℝ)
    have h3 := lobachevsky_antitoneOn (show (6347 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (π - 25068 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith
  have P1 := s5n4_lob_1296
  have P2 := s5n4_lob_3927
  have P3 := s5n4_lob_6347
  unfold bFn uConst
  linarith [P1.1, P2.2, P3.2]

/-- $s\in[1951/1000,1952/1000]$ 时 $b(s,\pi/6)\le1.72$。 -/
theorem s5n4_bFn_six_le {s : ℝ} (hs1 : 1951 / 1000 ≤ s) (hs2 : s ≤ 1952 / 1000) :
    bFn s (π / 6) ≤ 172 / 100 := by
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have hpi := Real.pi_pos
  have hA : lobachevsky s ≤ -lobachevsky (11907 / 10000) := by
    have h1 := lobachevsky_pi_sub_neg s
    have h2 := lobachevsky_antitoneOn (show π - s ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (11907 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith
  have hC : -2 * lobachevsky (s + π / 6) ≤ 2 * lobachevsky (6659 / 10000) := by
    have h1 := lobachevsky_antitoneOn (show s + π / 6 ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (24756 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    have h2 := lobachevsky_pi_sub_neg (24756 / 10000 : ℝ)
    have h3 := lobachevsky_antitoneOn (show (6659 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (π - 24756 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith
  have P1 := s5n4_lob_11907
  have P2 := s5n4_lob_6659
  have hpi6 := lobachevsky_pi_div_six_sharp
  unfold bFn uConst
  linarith [P1.1, P2.2, hpi6.2]

/-- $s\in[1403/1000,1404/1000]$ 时 $b(s,\pi/3)\le1.91$。 -/
theorem s5n4_bFn_three_le {s : ℝ} (hs1 : 1403 / 1000 ≤ s) (hs2 : s ≤ 1404 / 1000) :
    bFn s (π / 3) ≤ 191 / 100 := by
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have hpi := Real.pi_pos
  have hA : lobachevsky s ≤ lobachevsky (14029 / 10000) := by
    have h1 := lobachevsky_pi_sub_neg s
    have h2 := lobachevsky_antitoneOn (show π - s ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (17386 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    have h3 := lobachevsky_pi_sub_neg (17386 / 10000 : ℝ)
    have h4 := lobachevsky_antitoneOn (show (14029 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (π - 17386 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith
  have hB : lobachevsky (π / 3) ≤ 2 / 3 * (507472 / 1000000) := by
    rw [lobachevsky_pi_div_three]
    have := lobachevsky_pi_div_six_sharp.2
    linarith
  have hC : -2 * lobachevsky (s + π / 3) ≤ 2 * lobachevsky (6903 / 10000) := by
    have h1 := lobachevsky_antitoneOn (show s + π / 3 ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (24512 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    have h2 := lobachevsky_pi_sub_neg (24512 / 10000 : ℝ)
    have h3 := lobachevsky_antitoneOn (show (6903 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (show (π - 24512 / 10000 : ℝ) ∈ Set.Icc (π / 6) (5 * π / 6) from ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith
  have P1 := s5n4_lob_14029
  have P2 := s5n4_lob_6903
  unfold bFn uConst
  linarith [P1.2, P2.2]

/-- $s\in[219/1000,220/1000]$ 时 $b(s,5\pi/6)\le1.37$。 -/
theorem s5n4_bFn_five_le {s : ℝ} (hs1 : 219 / 1000 ≤ s) (hs2 : s ≤ 220 / 1000) :
    bFn s (5 * π / 6) ≤ 137 / 100 := by
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have hpi := Real.pi_pos
  have hA : lobachevsky s ≤ lobachevsky (22 / 100) :=
    lobachevsky_monotoneOn (show s ∈ Set.Icc 0 (π / 6) from ⟨by linarith, by linarith⟩)
      (show (22 / 100 : ℝ) ∈ Set.Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) (by linarith)
  have hB : lobachevsky (5 * π / 6) = -lobachevsky (π / 6) := lobachevsky_five_pi_div_six
  have hneg : lobachevsky (s - π / 6) = -lobachevsky (π / 6 - s) := by
    rw [← lobachevsky_neg]
    congr 1
    ring
  have hC : lobachevsky (s + 5 * π / 6) = -lobachevsky (π / 6 - s) := by
    rw [show s + 5 * π / 6 = (s - π / 6) + π by ring, lobachevsky_add_pi, hneg]
  have hD : lobachevsky (π / 6 - s) ≤ lobachevsky (3046 / 10000) :=
    lobachevsky_monotoneOn (show π / 6 - s ∈ Set.Icc 0 (π / 6) from ⟨by linarith, by linarith⟩)
      (show (3046 / 10000 : ℝ) ∈ Set.Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) (by linarith)
  have P1 := s5n4_lob_022
  have P2 := s5n4_lob_3046
  have hpi6 := lobachevsky_pi_div_six_sharp
  unfold bFn uConst
  rw [hB, hC]
  linarith [P1.2, P2.2, hpi6.1]

/-- $b(5\pi/6,\pi/8)<1.19$（第 437 行「$b(z_0,\pi/8)<1.19$」）。 -/
theorem s5n4_bFn_z0_eight : bFn zConst (π / 8) < 119 / 100 := by
  have hp0 := s5a_pi_gt
  have hp1 := s5a_pi_lt
  have hpi := Real.pi_pos
  unfold zConst bFn uConst
  have e : 5 * π / 6 + π / 8 = π - π / 24 := by ring
  have hA : lobachevsky (π / 8) ≤ lobachevsky (3927 / 10000) :=
    lobachevsky_monotoneOn (show π / 8 ∈ Set.Icc 0 (π / 6) from ⟨by positivity, by linarith⟩)
      (show (3927 / 10000 : ℝ) ∈ Set.Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) (by linarith)
  have hB : lobachevsky (π / 24) ≤ lobachevsky (1309 / 10000) :=
    lobachevsky_monotoneOn (show π / 24 ∈ Set.Icc 0 (π / 6) from ⟨by positivity, by linarith⟩)
      (show (1309 / 10000 : ℝ) ∈ Set.Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) (by linarith)
  have hD := lobachevsky_five_pi_div_six
  have P1 := s5n4_lob_3927
  have P2 := s5n4_lob_1309
  have hpi6 := lobachevsky_pi_div_six_sharp
  rw [e, lobachevsky_pi_sub_neg, hD]
  linarith [P1.2, P2.2, hpi6.1]

/-- $b(5\pi/6,\pi/6)=\pi u<0.62$（第 437 行「$b(z_0,\pi/6)=\pi u$」）。 -/
theorem s5n4_bFn_z0_six : bFn zConst (π / 6) < 62 / 100 := by
  have hp1 := s5a_pi_lt
  have hpi := Real.pi_pos
  unfold zConst bFn uConst
  have e : 5 * π / 6 + π / 6 = π := by ring
  rw [e, lobachevsky_pi, lobachevsky_five_pi_div_six]
  linarith

end LinearVolumeBound
