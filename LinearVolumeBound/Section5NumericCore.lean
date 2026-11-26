module

public import LinearVolumeBound.LobachevskyEval
public import LinearVolumeBound.Proposition41
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 第 5 节数值表的求值引理（不依赖第 5 节的定义）

原稿第 5 节的表只给结论，没有给求值过程。这里给出表中最紧几行要用的数值界，
陈述里只出现 `Real.exp`、`lobachevsky` 与有理数，不提 `aConst`、`GFn`、`quarticZ`。
`Section5Defs.lean` 与 `Section5Interior.lean` 的锚点陈述可以直接导入本文件，不会成环。

求值方法：$\Lambda$ 用 `LobachevskyEval.lean` 的展开式的部分和与余项界；$e^{97/500}$ 用 Mathlib 的
`Real.exp_bound`（Taylor 多项式加余项）；对数用 `s5a_log_le_series`、`s5a_series_le_log`。
自变量含 $\pi$ 的点（$\pi-1.728$、$\pi-2.558$）落在 $[\pi/6,5\pi/6]$ 内，$\Lambda$ 在那里递减
（`lobachevsky_antitoneOn`），用七位小数的有理点夹住。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-! ### 求值的通用步骤 -/

/-- 截到第 9 项的部分和展开成显式多项式，$c_1,\dots,c_9$ 取 `LobachevskyEval.lean` 的有理值。 -/
theorem s5c_lobPartial_nine (θ : ℝ) :
    lobPartial 9 θ = θ - θ * Real.log (2 * θ) +
      (1 / 18 * θ ^ 3 + 1 / 900 * θ ^ 5 + 1 / 19845 * θ ^ 7 + 1 / 340200 * θ ^ 9 +
        1 / 5145525 * θ ^ 11 + 691 / 49804004250 * θ ^ 13 + 2 / 1915538625 * θ ^ 15 +
        3617 / 44287253010000 * θ ^ 17 + 43867 / 6665459527101375 * θ ^ 19) := by
  unfold lobPartial lobMain
  rw [s5a_sum_Icc_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    lobCoeff_one, lobCoeff_two, s5a_lobCoeff_three, s5a_lobCoeff_four, s5a_lobCoeff_five,
    s5a_lobCoeff_six, s5a_lobCoeff_seven, s5a_lobCoeff_eight, s5a_lobCoeff_nine]

/-- 余项界里的 $\theta/\pi$ 换成 $\theta/3.14159265$ 后变大，右端不含 $\pi$。 -/
theorem s5c_rem_le (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    3 * θ * (θ / π) ^ (2 * n + 2) / (((n : ℝ) + 1) * (2 * n + 3)) ≤
      3 * θ * (θ / 3.14159265) ^ (2 * n + 2) / (((n : ℝ) + 1) * (2 * n + 3)) := by
  have := s5a_pi_gt
  gcongr

/-- $\log(2\theta)=\bigl(3\log2+\log(\theta^2/2)\bigr)/2$：$\theta\approx\sqrt2$ 时 $\theta^2/2$ 接近 $1$，
对数级数收敛快。 -/
theorem s5c_log_two_mul_eq {θ : ℝ} (h0 : 0 < θ) :
    Real.log (2 * θ) = (3 * Real.log 2 + Real.log (θ ^ 2 / 2)) / 2 := by
  have e1 : Real.log (2 * θ) = Real.log 2 + Real.log θ := Real.log_mul (by norm_num) h0.ne'
  have e2 : Real.log (θ ^ 2 / 2) = 2 * Real.log θ - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [e1, e2]
  ring

/-! ### $a=e^{97/500}$ -/

/-- $1.21409628<e^{97/500}<1.21409629$（真值约 $1.2140962830$）。 -/
theorem s5c_exp_u_bounds :
    (121409628 / 100000000 : ℝ) < Real.exp (97 / 500) ∧
      Real.exp (97 / 500) < 121409629 / 100000000 := by
  have h := Real.exp_bound (x := (97 / 500 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 8) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 97 / 500)] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, Nat.factorial] at hl hu
  constructor <;> linarith

/-- 四次式 $(1+a^{-2})Z^4-2Z^3-Z^2-2Z+1$ 在四个端点的符号，对 $1.21409628<a<1.21409629$ 内的一切 $a$ 成立。 -/
theorem s5c_quartic_signs_of_bounds {a : ℝ} (h1 : 121409628 / 100000000 < a)
    (h2 : a < 121409629 / 100000000) :
    0 < (1 + a⁻¹ ^ 2) * (38637 / 100000) ^ 4 - 2 * (38637 / 100000) ^ 3 - (38637 / 100000) ^ 2 -
        2 * (38637 / 100000) + 1 ∧
      (1 + a⁻¹ ^ 2) * (38639 / 100000) ^ 4 - 2 * (38639 / 100000) ^ 3 - (38639 / 100000) ^ 2 -
        2 * (38639 / 100000) + 1 < 0 ∧
      (1 + a⁻¹ ^ 2) * (179172 / 100000) ^ 4 - 2 * (179172 / 100000) ^ 3 - (179172 / 100000) ^ 2 -
        2 * (179172 / 100000) + 1 < 0 ∧
      0 < (1 + a⁻¹ ^ 2) * (179174 / 100000) ^ 4 - 2 * (179174 / 100000) ^ 3 -
        (179174 / 100000) ^ 2 - 2 * (179174 / 100000) + 1 := by
  have ha0 : 0 < a := by linarith
  have hc1 : (121409629 / 100000000 : ℝ)⁻¹ ^ 2 < a⁻¹ ^ 2 :=
    pow_lt_pow_left₀ (inv_strictAnti₀ ha0 h2) (by positivity) (by norm_num)
  have hc2 : a⁻¹ ^ 2 < (121409628 / 100000000 : ℝ)⁻¹ ^ 2 :=
    pow_lt_pow_left₀ (inv_strictAnti₀ (by norm_num) h1) (by positivity) (by norm_num)
  generalize a⁻¹ ^ 2 = c at hc1 hc2 ⊢
  norm_num at hc1 hc2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### $\Lambda$ 在表第二行用到的三个点 -/

/-- $0.441559<\Lambda(0.83)<0.441560$（真值约 $0.4415592555$）。 -/
theorem s5c_lobachevsky_083 :
    (441559 / 1000000 : ℝ) < lobachevsky (83 / 100) ∧ lobachevsky (83 / 100) < 441560 / 1000000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 83 / 100 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (83 / 100)) = Real.log 2 + Real.log (83 / 100) :=
    Real.log_mul (by norm_num) (by norm_num)
  rw [s5c_lobPartial_nine, hsplit] at hlow hup
  have h1 := s5a_series_le_log (y := (83 / 100 : ℝ)) 14 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (83 / 100 : ℝ)) 14 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-- $0.108316<\Lambda(\pi-1.728)<0.108317$（真值约 $0.1083161795$）。 -/
theorem s5c_lobachevsky_pi_sub_1728 :
    (108316 / 1000000 : ℝ) < lobachevsky (π - 1728 / 1000) ∧
      lobachevsky (π - 1728 / 1000) < 108317 / 1000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  -- π - 1.728 ∈ (1.4135926, 1.4135927)，三点都在 Λ 的递减区间 [π/6, 5π/6] 内
  have hmem : ∀ x : ℝ, 14135926 / 10000000 ≤ x → x ≤ 14135927 / 10000000 →
      x ∈ Set.Icc (π / 6) (5 * π / 6) := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hp := hmem (14135926 / 10000000) le_rfl (by norm_num)
  have hq := hmem (14135927 / 10000000) (by norm_num) le_rfl
  have hx := hmem (π - 1728 / 1000) (by linarith) (by linarith)
  have hle1 := lobachevsky_antitoneOn hp hx (by linarith)
  have hle2 := lobachevsky_antitoneOn hx hq (by linarith)
  have hlow := lobPartial_le_lobachevsky 9 (θ := 14135927 / 10000000) (by norm_num) (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 (θ := 14135926 / 10000000) (by norm_num)
    (by linarith)
  have hR := s5c_rem_le 9 (θ := 14135926 / 10000000) (by norm_num)
  rw [s5c_lobPartial_nine, s5c_log_two_mul_eq (by norm_num)] at hlow hup
  have h1 := s5a_log_le_series (y := ((14135927 / 10000000 : ℝ) ^ 2 / 2)) 3 (by norm_num [abs_lt])
  have h2 := s5a_series_le_log (y := ((14135926 / 10000000 : ℝ) ^ 2 / 2)) 3 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup hle1 hle2 ⊢
  constructor <;> linarith

/-- $0.504490<\Lambda(\pi-2.558)<0.504491$（真值约 $0.5044907061$）。 -/
theorem s5c_lobachevsky_pi_sub_2558 :
    (504490 / 1000000 : ℝ) < lobachevsky (π - 2558 / 1000) ∧
      lobachevsky (π - 2558 / 1000) < 504491 / 1000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  -- π - 2.558 ∈ (0.5835926, 0.5835927)，三点都在 Λ 的递减区间 [π/6, 5π/6] 内
  have hmem : ∀ x : ℝ, 5835926 / 10000000 ≤ x → x ≤ 5835927 / 10000000 →
      x ∈ Set.Icc (π / 6) (5 * π / 6) := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hp := hmem (5835926 / 10000000) le_rfl (by norm_num)
  have hq := hmem (5835927 / 10000000) (by norm_num) le_rfl
  have hx := hmem (π - 2558 / 1000) (by linarith) (by linarith)
  have hle1 := lobachevsky_antitoneOn hp hx (by linarith)
  have hle2 := lobachevsky_antitoneOn hx hq (by linarith)
  have hlow := lobPartial_le_lobachevsky 9 (θ := 5835927 / 10000000) (by norm_num) (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 (θ := 5835926 / 10000000) (by norm_num)
    (by linarith)
  have hR := s5c_rem_le 9 (θ := 5835926 / 10000000) (by norm_num)
  rw [s5c_lobPartial_nine] at hlow hup
  have h1 := s5a_log_le_series (y := (2 * (5835927 / 10000000) : ℝ)) 12 (by norm_num [abs_lt])
  have h2 := s5a_series_le_log (y := (2 * (5835926 / 10000000) : ℝ)) 12 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num at hR hlow hup hle1 hle2 ⊢
  constructor <;> linarith

end LinearVolumeBound
