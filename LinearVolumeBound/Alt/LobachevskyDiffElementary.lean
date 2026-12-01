module

public import LinearVolumeBound.Lobachevsky

/-!
# 另解（交叉验证）：$\Lambda(s)-\Lambda(s+t)\le\ell_2t$ 的积分证法

**不是原稿的论证。** 原稿第 504 行用导数 $\Lambda'\ge-\ell_2$ 与中值定理，形式化在 `LinearVolumeBound/Section6Lemma.lean` 的 `lob_sub_lob_add_le_mvt`。本文件保留积分证法：由 $\Lambda$ 的积分定义与 $\log\lvert2\sin w\rvert\le\log2$ 直接得到差分界，不用导数，对一切 $s\in\mathbb R$、$t\ge0$ 成立，比原稿第 504 行用到的范围（$s\in[\pi/4,\pi]$、$t\in[0,\pi/12]$）宽。只用来交叉验证，不参与主线、不进外部验证报告正文。保留理由见 `.agents/notes/implemented/方法/偏离原稿的旧证法留作交叉验证.md`。
-/

@[expose] public section

namespace LinearVolumeBound.Alt

/-- 积分证法：$t\ge0$ 时 $\Lambda(s)-\Lambda(s+t)\le\ell_2t$。 -/
theorem lob_sub_lob_add_le (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lobachevsky s - lobachevsky (s + t) ≤ Real.log 2 * t := by
  have h := lobachevsky_sub s (s + t)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := intervalIntegral.integral_mono_on (by linarith : s ≤ s + t) (intervalIntegrable_log_abs_two_sin s (s + t))
    (intervalIntegrable_const (c := Real.log 2)) (fun w _ => by
      rcases eq_or_ne (|2 * Real.sin w|) 0 with h0 | h0
      · rw [h0, Real.log_zero]; exact hl2.le
      · refine Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) ?_
        rw [abs_mul, abs_two]
        nlinarith [Real.abs_sin_le_one w])
  rw [intervalIntegral.integral_const, smul_eq_mul, show s + t - s = t by ring] at hm
  linarith

end LinearVolumeBound.Alt
